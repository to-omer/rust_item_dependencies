//! A deliberately narrow grammar for register-only inline assembly.

use rustc_ast::{AsmMacro, InlineAsmOptions as Options, InlineAsmTemplatePiece as Piece};
use rustc_hir::{InlineAsm, InlineAsmOperand, InlineAsmRegOrRegClass};
use rustc_target::asm::{InlineAsmRegClass, X86InlineAsmRegClass as X86};
use rustc_target::spec::Arch;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct RegisterAssembly {
    template: String,
    operands: Vec<(String, Direction)>,
    options: u16,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Direction {
    Input,
    Output { late: bool },
    InOut { late: bool },
    SplitInOut { late: bool },
}

impl RegisterAssembly {
    pub(super) fn collect(arch: &Arch, asm: &InlineAsm<'_>) -> Option<Self> {
        let required = Options::PURE | Options::NOMEM;
        let allowed = required | Options::NOSTACK | Options::PRESERVES_FLAGS;
        if *arch != Arch::X86_64
            || asm.asm_macro != AsmMacro::Asm
            || !asm.options.contains(required)
            || !allowed.contains(asm.options)
            || !register_template(asm.template, asm.operands.len())
        {
            return None;
        }
        let mut operands = Vec::new();
        for (operand, _) in asm.operands {
            let InlineAsmRegOrRegClass::RegClass(InlineAsmRegClass::X86(
                class @ (X86::xmm_reg | X86::ymm_reg | X86::zmm_reg),
            )) = operand.reg()?
            else {
                return None;
            };
            let direction = match *operand {
                InlineAsmOperand::In { .. } => Direction::Input,
                InlineAsmOperand::Out {
                    late,
                    expr: Some(_),
                    ..
                } => Direction::Output { late },
                InlineAsmOperand::InOut { late, .. } => Direction::InOut { late },
                InlineAsmOperand::SplitInOut {
                    late,
                    out_expr: Some(_),
                    ..
                } => Direction::SplitInOut { late },
                _ => return None,
            };
            operands.push((class.name().to_string(), direction));
        }
        Some(Self {
            template: Piece::to_string(asm.template),
            operands,
            options: asm.options.bits(),
        })
    }
}

// Only one instruction in Intel syntax. The mnemonic is the only literal
// word. Each operand must be a complete, unmodified register substitution.
// In particular, do not trim newlines or skip comments or directives.
fn register_template(pieces: &[Piece], count: usize) -> bool {
    if !(2..=3).contains(&count) || pieces.len() != 2 * count {
        return false;
    }
    let mut seen = [false; 3];
    for (index, pair) in pieces.as_chunks::<2>().0.iter().enumerate() {
        let [
            Piece::String(text),
            Piece::Placeholder {
                operand_idx,
                modifier: None,
                ..
            },
        ] = pair
        else {
            return false;
        };
        if *operand_idx >= count || std::mem::replace(&mut seen[*operand_idx], true) {
            return false;
        }
        let space = [' ', '\t'];
        let word = text.trim_matches(space);
        if index == 0 {
            if !text.ends_with(space)
                || !word.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
                || !word.bytes().all(|byte| byte.is_ascii_alphanumeric())
            {
                return false;
            }
        } else if word != "," {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_span::DUMMY_SP;

    fn register(operand_idx: usize) -> Piece {
        Piece::Placeholder {
            operand_idx,
            modifier: None,
            span: DUMMY_SP,
        }
    }

    #[test]
    fn only_complete_register_operands_can_follow_the_mnemonic() {
        let text = |s: &'static str| Piece::String(s.into());
        let mut pieces = [
            text("vpmuludq "),
            register(2),
            text(", "),
            register(0),
            text(", "),
            register(1),
        ];
        assert!(register_template(&pieces, 3));
        assert!(!register_template(&pieces, 2));
        for prefix in [
            "",
            "paddd",
            ".byte ",
            "paddd symbol, ",
            "label: paddd ",
            "nop\npaddd ",
            "nop; paddd ",
            "/* a */ paddd ",
            "paddd\r ",
        ] {
            pieces[0] = text(prefix);
            assert!(!register_template(&pieces, 3), "{prefix:?}");
        }
        pieces[0] = text("vpxor\t");
        for separator in [", symbol + ", ", [", ",\n", ", {0}, ", ", /* comment */ "] {
            pieces[2] = text(separator);
            assert!(!register_template(&pieces, 3), "{separator:?}");
        }
        pieces[2] = text(", ");
        assert!(register_template(&pieces, 3));
        pieces[1] = register(0);
        assert!(!register_template(&pieces, 3));
        pieces[1] = register(3);
        assert!(!register_template(&pieces, 3));
        pieces[1] = Piece::Placeholder {
            operand_idx: 2,
            modifier: Some('x'),
            span: DUMMY_SP,
        };
        assert!(!register_template(&pieces, 3));
    }
}

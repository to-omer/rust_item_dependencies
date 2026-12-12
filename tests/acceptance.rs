#![feature(rustc_private)]

#[cfg(rust_item_dependencies_patched)]
use rust_item_dependencies::{
    AnalysisError, Analyzer, CompilationOptions, Edition, EntryPoint, OptimizationLevel, Reduction,
    SourceInput,
};
#[cfg(rust_item_dependencies_patched)]
const CASES: &[(&str, &str, &str)] = &[
    (
        "nested items",
        include_str!("fixtures/retention/item_nested_module.input.rs"),
        include_str!("fixtures/retention/item_nested_module.expected.rs"),
    ),
    (
        "resolved use leaves",
        include_str!("fixtures/retention/use_resolution.input.rs"),
        include_str!("fixtures/retention/use_resolution.expected.rs"),
    ),
    (
        "trait and impl members",
        include_str!("fixtures/retention/trait_impl_members.input.rs"),
        include_str!("fixtures/retention/trait_impl_members.expected.rs"),
    ),
    (
        "selected impl shell",
        include_str!("fixtures/retention/impl_shells.input.rs"),
        include_str!("fixtures/retention/impl_shells.expected.rs"),
    ),
    (
        "local macro fixed point",
        include_str!("fixtures/retention/macro_fixed_point.input.rs"),
        include_str!("fixtures/retention/macro_fixed_point.expected.rs"),
    ),
    (
        "sysroot macro fixed point",
        include_str!("fixtures/retention/sysroot_macro_fixed_point.input.rs"),
        include_str!("fixtures/retention/sysroot_macro_fixed_point.expected.rs"),
    ),
    (
        "direct macro retention",
        include_str!("fixtures/retention/direct_macro_retention.input.rs"),
        include_str!("fixtures/retention/direct_macro_retention.expected.rs"),
    ),
    (
        "macro generated impl member",
        include_str!("fixtures/retention/macro_generated_impl_member.input.rs"),
        include_str!("fixtures/retention/macro_generated_impl_member.expected.rs"),
    ),
];

#[cfg(rust_item_dependencies_patched)]
const MACRO_COMPONENT_CASES: &[(&str, &str, &str, &str)] = &[
    (
        "macro template components",
        include_str!("fixtures/retention/macro_template_components.input.rs"),
        include_str!("fixtures/retention/macro_template_components.expected.rs"),
        "macro_template_components",
    ),
    (
        "macro cfg fragments",
        include_str!("fixtures/retention/macro_cfg_fragments.input.rs"),
        include_str!("fixtures/retention/macro_cfg_fragments.expected.rs"),
        "macro_cfg_fragments",
    ),
    (
        "macro repetition components",
        include_str!("fixtures/retention/macro_repetition_components.input.rs"),
        include_str!("fixtures/retention/macro_repetition_components.expected.rs"),
        "macro_repetition_components",
    ),
    (
        "nested macro components",
        include_str!("fixtures/retention/nested_macro_components.input.rs"),
        include_str!("fixtures/retention/nested_macro_components.expected.rs"),
        "nested_macro_components",
    ),
    (
        "macro generated members",
        include_str!("fixtures/retention/macro_generated_members.input.rs"),
        include_str!("fixtures/retention/macro_generated_members.expected.rs"),
        "macro_generated_members",
    ),
    (
        "macro repetition member completeness",
        include_str!("fixtures/retention/macro_repetition_member_completeness.input.rs"),
        include_str!("fixtures/retention/macro_repetition_member_completeness.expected.rs"),
        "macro_repetition_member_completeness",
    ),
    (
        "macro repetition with generated attributes",
        include_str!("fixtures/retention/macro_repeated_attributes.input.rs"),
        include_str!("fixtures/retention/macro_repeated_attributes.expected.rs"),
        "macro_repeated_attributes",
    ),
    (
        "nested generated macro rules",
        include_str!("fixtures/retention/nested_generated_macro_rules.input.rs"),
        include_str!("fixtures/retention/nested_generated_macro_rules.expected.rs"),
        "nested_generated_macro_rules",
    ),
    (
        "macro rule stability",
        include_str!("fixtures/retention/macro_rule_stability.input.rs"),
        include_str!("fixtures/retention/macro_rule_stability.expected.rs"),
        "macro_rule_stability",
    ),
    (
        "macro body definitions",
        include_str!("fixtures/retention/macro_body_definitions.input.rs"),
        include_str!("fixtures/retention/macro_body_definitions.expected.rs"),
        "macro_body_definitions",
    ),
    (
        "macro body generated owners",
        include_str!("fixtures/retention/macro_body_generated_owners.input.rs"),
        include_str!("fixtures/retention/macro_body_generated_owners.expected.rs"),
        "macro_body_generated_owners",
    ),
    (
        "macro generated path owners",
        include_str!("fixtures/retention/macro_generated_path_owners.input.rs"),
        include_str!("fixtures/retention/macro_generated_path_owners.expected.rs"),
        "macro_generated_path_owners",
    ),
    (
        "macro competing rules",
        include_str!("fixtures/retention/macro_competing_rules.input.rs"),
        include_str!("fixtures/retention/macro_competing_rules.expected.rs"),
        "macro_competing_rules",
    ),
    (
        "macro control chain",
        include_str!("fixtures/retention/macro_control_chain.input.rs"),
        include_str!("fixtures/retention/macro_control_chain.expected.rs"),
        "macro_control_chain",
    ),
    (
        "macro semantic return",
        include_str!("fixtures/retention/macro_semantic_return.input.rs"),
        include_str!("fixtures/retention/macro_semantic_return.expected.rs"),
        "macro_semantic_return",
    ),
    (
        "macro generated return",
        include_str!("fixtures/retention/macro_generated_return.input.rs"),
        include_str!("fixtures/retention/macro_generated_return.expected.rs"),
        "macro_generated_return",
    ),
    (
        "macro semantic side effect",
        include_str!("fixtures/retention/macro_semantic_side_effect.input.rs"),
        include_str!("fixtures/retention/macro_semantic_side_effect.expected.rs"),
        "macro_semantic_side_effect",
    ),
    (
        "macro unrefined child",
        include_str!("fixtures/retention/macro_unrefined_child.input.rs"),
        include_str!("fixtures/retention/macro_unrefined_child.expected.rs"),
        "macro_unrefined_child",
    ),
];

#[cfg(rust_item_dependencies_patched)]
#[test]
fn recently_stabilized_inputs_preserve_dependencies_execution_and_a_fixed_point() {
    let target = host_target();
    let options = CompilationOptions::default();
    let analyzer = Analyzer::new().unwrap();
    for (name, source, required, stdout) in [
        (
            "c_variadic",
            include_str!("fixtures/retention/c_variadic.input.rs"),
            "unsafe fn consume",
            b"42\n".as_slice(),
        ),
        (
            "stable_1_99_apis",
            include_str!("fixtures/retention/stable_1_99_apis.input.rs"),
            "fn round_trip",
            b"ok:42\n".as_slice(),
        ),
        (
            "stable_1_100_apis",
            include_str!("fixtures/retention/stable_1_100_apis.input.rs"),
            "fn handle",
            b"guard:42\n".as_slice(),
        ),
    ] {
        let original = input(source, &target);
        let reduction = analyzer
            .reduce(&original)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        assert!(!reduction.reduced_source().contains("fn unused"), "{name}");
        assert!(reduction.reduced_source().contains(required), "{name}");
        let reduced = original.with_source(reduction.reduced_source());
        let fixed = analyzer.reduce(&reduced).unwrap();
        assert_eq!(fixed.reduced_source(), reduction.reduced_source(), "{name}");
        let before = compile_and_run(&original, &options, &format!("{name}_original"));
        let after = compile_and_run(&reduced, &options, &format!("{name}_reduced"));
        assert!(before.status.success(), "{name}: {before:?}");
        assert_eq!(before.stdout, stdout, "{name}");
        assert_eq!(after.status, before.status, "{name}");
        assert_eq!(after.stdout, before.stdout, "{name}");
        assert_eq!(after.stderr, before.stderr, "{name}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn naked_variadic_functions_preserve_assembly_dependencies() {
    let source = include_str!("fixtures/retention/naked_variadic.input.rs");
    let target = host_target();
    let options = CompilationOptions::default();
    let analyzer = Analyzer::new().unwrap();
    let original = input(source, &target);
    let reduction = analyzer.reduce(&original).unwrap();
    for required in ["fn unused", "fn sum", "fn naked_sum", "naked_asm!"] {
        assert!(reduction.reduced_source().contains(required), "{required}");
    }
    let reduced = original.with_source(reduction.reduced_source());
    let fixed = analyzer.reduce(&reduced).unwrap();
    assert_eq!(fixed.reduced_source(), reduction.reduced_source());
    let before = compile_and_run(&original, &options, "naked_variadic_original");
    let after = compile_and_run(&reduced, &options, "naked_variadic_reduced");
    assert!(before.status.success());
    assert_eq!(before.stdout, b"42\n");
    assert_eq!(after.status, before.status);
    assert_eq!(after.stdout, before.stdout);
    assert_eq!(after.stderr, before.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn empty_macro_inputs_keep_independent_origins() {
    let source = concat!(
        "macro_rules! emit { () => { fn used() -> i32 { 35 } fn unused() {} }; }\n",
        "macro_rules! value { () => { 7 }; }\n",
        "macro_rules! empty { () => {}; }\n",
        "emit!(); empty!();\n",
        "fn main() { println!(\"{}\", used() + value!()); }\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let options = CompilationOptions::default();
    let original_input = input(source, &target);
    let reduction = analyzer.reduce(&original_input).unwrap();
    assert!(!reduction.reduced_source().contains("fn unused"));
    assert!(reduction.reduced_source().contains("fn used"));
    assert!(reduction.reduced_source().contains("value!()"));
    let reduced_input = original_input.with_source(reduction.reduced_source());
    let fixed = analyzer.reduce(&reduced_input).unwrap();
    assert_eq!(fixed.reduced_source(), reduction.reduced_source());
    let original = compile_and_run(&original_input, &options, "empty_macro_origins_original");
    let reduced = compile_and_run(&reduced_input, &options, "empty_macro_origins_reduced");
    assert_eq!(original.stdout, b"42\n");
    assert_eq!(reduced.status, original.status);
    assert_eq!(reduced.stdout, original.stdout);
    assert_eq!(reduced.stderr, original.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn vector_clone_keeps_the_derived_clone_and_copy_providers() {
    let source = concat!(
        "#[derive(Clone, Copy)] struct Value(u32);\n",
        "fn unused() {}\n",
        "fn main() { let values = vec![Value(42)]; let cloned = values.clone(); println!(\"{}\", cloned[0].0); }\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let options = CompilationOptions::default();
    let original_input = input(source, &target);
    let reduction = analyzer.reduce(&original_input).unwrap();
    assert!(!reduction.reduced_source().contains("fn unused"));
    assert!(reduction.reduced_source().contains("derive(Clone, Copy)"));
    let reduced_input = original_input.with_source(reduction.reduced_source());
    let fixed = analyzer.reduce(&reduced_input).unwrap();
    assert_eq!(fixed.reduced_source(), reduction.reduced_source());
    let original = compile_and_run(&original_input, &options, "vector_clone_original");
    let reduced = compile_and_run(&reduced_input, &options, "vector_clone_reduced");
    assert_eq!(original.stdout, b"42\n");
    assert_eq!(reduced.status, original.status);
    assert_eq!(reduced.stdout, original.stdout);
    assert_eq!(reduced.stderr, original.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn complex_reductions_match_handwritten_sources() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();

    for &(case, source, expected) in CASES {
        let reduction = analyzer
            .reduce(&input(source, &target))
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, expected, &reduction);
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn prefixless_use_groups_survive_reduction_with_their_imports() {
    let definitions = concat!(
        "mod subject {\n    pub fn keep() -> u32 { 42 }\n    pub fn unused() {}\n}\n",
        "use subject as alias;\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let options = CompilationOptions::default();
    for (imports, keep_alias, artifact) in [
        (
            "use {{alias::{keep, {{}}, unused}}};",
            true,
            "use_groups_live_alias",
        ),
        (
            "use {subject::keep, alias::{unused, {}}};",
            false,
            "use_groups_dead_alias",
        ),
    ] {
        let source =
            format!("{definitions}{imports}\nfn main() {{ println!(\"{{}}\", keep()); }}\n");
        let original_input = input(&source, &target);
        let reduction = analyzer.reduce(&original_input).unwrap();
        assert!(!reduction.reduced_source().contains("unused"));
        assert!(!reduction.reduced_source().contains("{{}}"));
        assert_eq!(
            reduction.reduced_source().contains("use subject as alias;"),
            keep_alias
        );
        let reduced_input = input(reduction.reduced_source(), &target);
        assert_eq!(analyzer.reduce(&reduced_input).unwrap(), reduction);
        let original = compile_and_run(&original_input, &options, &format!("{artifact}_original"));
        let reduced = compile_and_run(&reduced_input, &options, &format!("{artifact}_reduced"));
        assert!(original.status.success());
        assert_eq!(original.stdout, b"42\n");
        assert_eq!(reduced.status, original.status);
        assert_eq!(reduced.stdout, original.stdout);
        assert_eq!(reduced.stderr, original.stderr);
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn keeps_an_empty_trait_import_that_supplies_a_method() {
    let source = concat!(
        "mod methods {\n",
        "    pub trait Print { fn print(self); }\n",
        "    impl Print for u32 { fn print(self) { println!(\"{self}\"); } }\n",
        "    pub fn value() -> u32 { 42 }\n",
        "    pub fn unused() {}\n",
        "}\n",
        "use methods::{value, {Print::{}, unused}};\n",
        "fn main() { value().print(); }\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let original_input = input(source, &target);
    let reduction = analyzer.reduce(&original_input).unwrap();
    assert!(!reduction.reduced_source().contains("unused"));
    assert!(reduction.reduced_source().contains("Print::{}"));
    let reduced_input = input(reduction.reduced_source(), &target);
    assert_eq!(analyzer.reduce(&reduced_input).unwrap(), reduction);
    let options = CompilationOptions::default();
    let original = compile_and_run(&original_input, &options, "empty_trait_import_original");
    let reduced = compile_and_run(&reduced_input, &options, "empty_trait_import_reduced");
    assert!(original.status.success());
    assert_eq!(original.stdout, b"42\n");
    assert_eq!(reduced.status, original.status);
    assert_eq!(reduced.stdout, original.stdout);
    assert_eq!(reduced.stderr, original.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn generated_use_groups_preserve_retained_branches_and_their_resolution() {
    let source = concat!(
        "mod m {\n",
        "    pub mod removed { pub fn dead() {} }\n",
        "    pub mod kept {\n",
        "        pub trait Extra { fn extra(self) -> Self; }\n",
        "        impl Extra for u32 { fn extra(self) -> Self { self + 1 } }\n",
        "        pub fn number() -> u32 { 41 }\n",
        "        pub fn unused() {}\n",
        "    }\n",
        "}\n",
        "macro_rules! imports { () => { use m::{removed::{dead}, {kept::{number, Extra::{}, unused}}}; }; }\n",
        "imports!();\n",
        "fn main() { println!(\"{}\", number().extra()); }\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let original_input = input(source, &target);
    let reduction = analyzer.reduce(&original_input).unwrap();
    assert!(!reduction.reduced_source().contains("removed"));
    assert!(!reduction.reduced_source().contains("unused"));
    assert!(
        reduction
            .reduced_source()
            .contains("kept::{number, Extra::{}}")
    );
    let reduced_input = input(reduction.reduced_source(), &target);
    assert_eq!(analyzer.reduce(&reduced_input).unwrap(), reduction);
    let options = CompilationOptions::default();
    let original = compile_and_run(&original_input, &options, "generated_use_original");
    let reduced = compile_and_run(&reduced_input, &options, "generated_use_reduced");
    assert!(original.status.success());
    assert_eq!(original.stdout, b"42\n");
    assert_eq!(reduced.status, original.status);
    assert_eq!(reduced.stdout, original.stdout);
    assert_eq!(reduced.stderr, original.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn generated_use_preserves_a_shared_list_with_a_possibly_empty_repetition() {
    let source = concat!(
        "mod m {\n",
        "    pub fn f() -> u32 { 9 }\n",
        "    pub fn g() {}\n",
        "    pub mod n { pub fn h() -> u32 { 33 } }\n",
        "}\n",
        "macro_rules! imports {\n",
        "    ($($module:ident::{ $name:ident }),*) => { use crate::m::{f, $($module::{$name},)* g}; };\n",
        "}\n",
        "mod empty { imports!(); pub fn value() -> u32 { f() } }\n",
        "mod full { imports!(n::{h}); pub fn value() -> u32 { h() } }\n",
        "fn unrelated() {}\n",
        "fn main() { println!(\"{}\", empty::value() + full::value()); }\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let original_input = input(source, &target);
    let reduction = analyzer.reduce(&original_input).unwrap();
    assert!(!reduction.reduced_source().contains("unrelated"));
    assert!(reduction.reduced_source().contains("imports!(n::{h});"));
    let reduced_input = input(reduction.reduced_source(), &target);
    assert_eq!(analyzer.reduce(&reduced_input).unwrap(), reduction);
    let options = CompilationOptions::default();
    let original = compile_and_run(&original_input, &options, "repeated_use_original");
    let reduced = compile_and_run(&reduced_input, &options, "repeated_use_reduced");
    assert!(original.status.success());
    assert_eq!(original.stdout, b"42\n");
    assert_eq!(reduced.status, original.status);
    assert_eq!(reduced.stdout, original.stdout);
    assert_eq!(reduced.stderr, original.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn generated_use_handles_captured_branches_and_separators() {
    let definitions = concat!(
        "mod m {\n",
        "    pub fn f() -> u32 { 42 }\n",
        "    pub mod n { pub fn h() {} }\n",
        "}\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    for (template, keeps_n, label) in [
        (
            "macro_rules! imports { ($sep:tt) => { use m::{n::{h} $sep f}; fn unrelated() {} }; } imports!(,);",
            true,
            "captured_use_separator",
        ),
        (
            "macro_rules! imports { ($group:tt) => { use m::{$group, f}; fn unrelated() {} }; } imports!({n::{h}});",
            false,
            "captured_unused_use_branch",
        ),
        (
            "macro_rules! imports { ($group:tt) => { use m::$group; fn unrelated() {} }; } imports!({n::{h}, f});",
            true,
            "captured_use_list",
        ),
        (
            "macro_rules! imports { ($item:item) => { $item fn unrelated() {} }; } imports!(use m::{n::{h}, f};);",
            true,
            "captured_use_item",
        ),
    ] {
        let source = format!("{definitions}{template}\nfn main() {{ println!(\"{{}}\", f()); }}\n");
        let original_input = input(&source, &target);
        let reduction = analyzer.reduce(&original_input).unwrap();
        assert_eq!(reduction.reduced_source().contains("mod n"), keeps_n);
        assert!(!reduction.reduced_source().contains("unrelated"));
        let reduced_input = input(reduction.reduced_source(), &target);
        assert_eq!(analyzer.reduce(&reduced_input).unwrap(), reduction);
        let options = CompilationOptions::default();
        let original = compile_and_run(&original_input, &options, &format!("{label}_original"));
        let reduced = compile_and_run(&reduced_input, &options, &format!("{label}_reduced"));
        assert!(original.status.success());
        assert_eq!(original.stdout, b"42\n");
        assert_eq!(reduced.status, original.status);
        assert_eq!(reduced.stdout, original.stdout);
        assert_eq!(reduced.stderr, original.stderr);
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn macro_component_reductions_preserve_execution_and_reach_a_fixed_point() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let options = CompilationOptions::default();

    for &(case, source, expected, artifact) in MACRO_COMPONENT_CASES {
        let original_input = input(source, &target);
        let reduction = analyzer
            .reduce(&original_input)
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, expected, &reduction);

        let reduced_input = input(expected, &target);
        let fixed = analyzer
            .reduce(&reduced_input)
            .unwrap_or_else(|error| panic!("{case} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), expected, "{case} fixed point");

        let original_output =
            compile_and_run(&original_input, &options, &format!("{artifact}_original"));
        let reduced_output =
            compile_and_run(&reduced_input, &options, &format!("{artifact}_reduced"));
        assert!(
            original_output.status.success(),
            "{case} original execution"
        );
        assert_eq!(
            reduced_output.status, original_output.status,
            "{case} exit status"
        );
        assert_eq!(
            reduced_output.stdout, original_output.stdout,
            "{case} stdout"
        );
        assert_eq!(
            reduced_output.stderr, original_output.stderr,
            "{case} stderr"
        );
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn inlined_associated_selections_preserve_selected_overrides() {
    let options = CompilationOptions::new().with_optimization_level(OptimizationLevel::O3);
    let analyzer = Analyzer::new_with_options(options.clone())
        .expect("the optimized compilation context must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/inlined_associated_selection.input.rs");
    let original_input = input(source, &target);
    let reduction = analyzer
        .reduce(&original_input)
        .expect("the selected associated overrides must survive optimized MIR inlining");
    let reduced = reduction.reduced_source();
    assert!(!reduced.contains("Unused"));
    assert!(reduced.contains("impl<M: Transform> Storage for M"));
    assert!(reduced.contains("fn normalize(value: u32) -> u32"));
    assert!(reduced.contains("fn transform(value: u32) -> u32"));

    let reduced_input = original_input.with_source(reduced);
    let fixed = analyzer
        .reduce(&reduced_input)
        .expect("the optimized reduction must reach a fixed point");
    assert_eq!(fixed.reduced_source(), reduced);

    let original_output = compile_and_run(
        &original_input,
        &options,
        "inlined_associated_selection_original",
    );
    let reduced_output = compile_and_run(
        &reduced_input,
        &options,
        "inlined_associated_selection_reduced",
    );
    assert!(original_output.status.success());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn trait_and_macro_dependencies_survive_optimized_reduction() {
    let options = CompilationOptions::new().with_optimization_level(OptimizationLevel::O3);
    let analyzer = Analyzer::new_with_options(options.clone()).unwrap();
    let target = host_target();
    let cases = [
        (
            "anonymous_associated_types",
            include_str!("fixtures/retention/anonymous_associated_types.input.rs"),
            &["fn needed", "fn read", "methods!();", "declaration!();"][..],
            &["fn unused_required", "fn unused_async"][..],
            &b"42 42\n"[..],
        ),
        (
            "shared_reborrow",
            include_str!("fixtures/retention/shared_reborrow.input.rs"),
            &[
                "Mul<&Wrapper<T>>",
                "impl Deref for Borrowed",
                "value(&wrapped)",
            ][..],
            &["Mul<Wrapper<T>>", "99"][..],
            &b"42 7\n"[..],
        ),
        (
            "macro_optional_capture",
            include_str!("fixtures/retention/macro_optional_capture.input.rs"),
            &[
                "implement!(u32 => read",
                "#[inline]",
                "u32::scan()",
                "pub(crate) use value as read_value;",
                "use scanning::read_value as scan_value;",
                "scan_value!($read)",
            ][..],
            &["enum Kind", "u8 => read", "i32 => read", "(@convert"][..],
            &b"42\n"[..],
        ),
    ];
    for (name, source, retained, removed, stdout) in cases {
        let original = input(source, &target);
        let reduction = analyzer
            .reduce(&original)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let reduced = original.with_source(reduction.reduced_source());
        for text in retained {
            assert!(reduced.source.contains(text), "{name}: {text}");
        }
        for text in removed {
            assert!(!reduced.source.contains(text), "{name}: {text}");
        }
        assert_eq!(analyzer.reduce(&reduced).unwrap(), reduction, "{name}");

        let before = compile_and_run(&original, &options, &format!("{name}_original"));
        let after = compile_and_run(&reduced, &options, &format!("{name}_reduced"));
        assert!(before.status.success(), "{name}: {before:?}");
        assert_eq!(before.stdout, stdout, "{name}");
        assert_eq!(after.status, before.status, "{name}");
        assert_eq!(after.stdout, before.stdout, "{name}");
        assert_eq!(after.stderr, before.stderr, "{name}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn statement_repetitions_keep_only_the_drivers_they_need() {
    let options = CompilationOptions::new().with_optimization_level(OptimizationLevel::O3);
    let analyzer = Analyzer::new_with_options(options.clone()).unwrap();
    let target = host_target();
    let cases = [
        (
            "optional",
            "$($var:ident)?",
            "$($var!();)?",
            "leaf",
            "emit!();",
            "macro_rules! leaf",
            "",
        ),
        (
            "star",
            "$($var:ident)*",
            "$($var!();)*",
            "leaf",
            "emit!();",
            "$var!()",
            "",
        ),
        (
            "plus",
            "$($var:ident)+",
            "$($var!();)+",
            "leaf",
            "emit!(leaf);",
            "$var!()",
            "",
        ),
        (
            "zero",
            "$($var:ident)?",
            "$($var!(); println!(\"never\");)?",
            "",
            "emit!();",
            "never",
            "",
        ),
        (
            "sibling",
            "$($var:ident)?",
            "$($var!(); println!(\"kept\");)?",
            "leaf",
            "$var!();",
            "fn generated",
            "kept\n",
        ),
        (
            "needed",
            "$($var:ident)?",
            "$($var!(); generated();)?",
            "leaf",
            "fn generated",
            "fn unrelated",
            "called\n",
        ),
        (
            "other_use",
            "$($var:ident)?",
            "$($var!(); println!(\"{}\", stringify!($var));)?",
            "leaf",
            "stringify!($var)",
            "$var!()",
            "leaf\n",
        ),
        (
            "fixed",
            "$fixed:literal; $($var:ident)?",
            "$($var!(); println!(\"{}\", $fixed);)?",
            "42; leaf",
            "$var!();",
            "fn generated",
            "42\n",
        ),
        (
            "nested",
            "$([$($var:ident)*])*",
            "$($($var!();)+ println!(\"kept\");)*",
            "[leaf]",
            "[leaf]",
            "fn generated",
            "kept\n",
        ),
        (
            "parallel",
            "$($var:ident)*; $($other:literal)*",
            "$($var!(); println!(\"{}\", $other);)*",
            "leaf; 7",
            "$var!();",
            "fn generated",
            "7\n",
        ),
        (
            "same_sequence",
            "$($var:ident $other:literal)*",
            "$($var!(); println!(\"{}\", $other);)*",
            "leaf 7",
            "$other",
            "$var!()",
            "7\n",
        ),
        (
            "outer_semi",
            "$($var:ident)?",
            "$($var!())?; println!(\"kept\");",
            "leaf",
            "println!(\"kept\")",
            "fn unrelated",
            "kept\n",
        ),
        (
            "separator",
            "$($var:ident)*",
            "$($var!());*; println!(\"kept\");",
            "leaf",
            "println!(\"kept\")",
            "fn unrelated",
            "kept\n",
        ),
    ];
    for (name, matcher, body, args, keep, remove, expected) in cases {
        let source = format!(
            "macro_rules! leaf {{ () => {{ #[inline] fn generated() {{ println!(\"called\"); }} }} }}\n\
             macro_rules! emit {{ ({matcher}) => {{ fn run() {{ {body} }} }} }}\n\
             emit!({args});\nfn unrelated() {{}}\nfn main() {{ run(); }}\n"
        );
        let original = input(&source, &target);
        assert!(source.contains(remove), "{name}");
        let reduction = analyzer
            .reduce(&original)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let reduced = original.with_source(reduction.reduced_source());
        assert!(reduced.source.contains(keep), "{name}: {}", reduced.source);
        assert!(
            !reduced.source.contains(remove),
            "{name}: {}",
            reduced.source
        );
        assert_eq!(analyzer.reduce(&reduced).unwrap(), reduction, "{name}");
        let before = compile_and_run(&original, &options, &format!("repeat_{name}_original"));
        let after = compile_and_run(&reduced, &options, &format!("repeat_{name}_reduced"));
        assert!(before.status.success(), "{name}: {before:?}");
        assert_eq!(before.stdout, expected.as_bytes(), "{name}");
        assert_eq!(after, before, "{name}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn deleting_a_partial_macro_call_must_not_turn_its_argument_into_an_expression() {
    let source = r#"
macro_rules! ignore { ($expr:expr) => {} }
macro_rules! emit { ($($var:ident)?) => {fn run(){ probe(); $($var)?!(probe()); }} }
emit!(ignore);
fn probe() -> bool { println!("called"); true }
fn unused() {}
fn main() { run(); }
"#;
    let original = input(source, &host_target());
    let analyzer = Analyzer::new().unwrap();
    let reduction = analyzer.reduce(&original).unwrap();
    let reduced = original.with_source(reduction.reduced_source());
    assert!(!reduced.source.contains("fn unused"));
    assert_eq!(analyzer.reduce(&reduced).unwrap(), reduction);
    let options = CompilationOptions::default();
    let before = compile_and_run(&original, &options, "partial_macro_original");
    let after = compile_and_run(&reduced, &options, "partial_macro_reduced");
    assert!(before.status.success());
    assert_eq!(before.stdout, b"called\n");
    assert_eq!(after, before);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn lockstep_repetitions_keep_matching_positions_when_a_sequence_is_reused() {
    let source = r#"
macro_rules! a { () => {} }
macro_rules! longer { () => {} }
macro_rules! emit {
    ($([$($name:ident)*; $($other:ident)*])*) => {
        fn run() { $( $( $name!(); $other!(); )+ println!("ok"); )* }
        $($(fn $name() {})*)*
    }
}
emit!([longer a; a longer]);
macro_rules! values {
    ($($name:ident)*; $($value:literal)*) => { $(fn $name() -> u32 { $value })* }
}
values!(unused kept; 1 2);
fn main() { longer(); a(); run(); println!("{}", kept()); }
"#;
    let analyzer = Analyzer::new().unwrap();
    let original = input(source, &host_target());
    let reduction = analyzer.reduce(&original).unwrap();
    let reduced = original.with_source(reduction.reduced_source());
    assert!(reduced.source.contains("emit!([longer a; a longer]);"));
    assert!(reduced.source.contains("values!(kept; 2);"));
    assert_eq!(analyzer.reduce(&reduced).unwrap(), reduction);
    let options = CompilationOptions::default();
    let before = compile_and_run(&original, &options, "lockstep_original");
    let after = compile_and_run(&reduced, &options, "lockstep_reduced");
    assert!(before.status.success());
    assert_eq!(before.stdout, b"ok\n2\n");
    assert_eq!(after, before);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn shared_transcriber_plus_needs_input_in_each_surviving_call() {
    let source = r#"
macro_rules! leaf { () => {} }
macro_rules! required { () => { println!("ok"); } }
macro_rules! emit { ($name:ident; $($var:ident)?) => {fn $name(){ $($var!();)+ }} }
emit!(first; leaf);
emit!(second; required);
emit!(unused; leaf);
fn main() { first(); second(); }
"#;
    let analyzer = Analyzer::new().unwrap();
    let original = input(source, &host_target());
    let reduction = analyzer.reduce(&original).unwrap();
    let reduced = original.with_source(reduction.reduced_source());
    assert!(reduced.source.contains("emit!(first; leaf);"));
    assert!(!reduced.source.contains("emit!(unused;"));
    assert_eq!(analyzer.reduce(&reduced).unwrap(), reduction);
    let result = compile_and_run(&reduced, &CompilationOptions::default(), "shared_plus");
    assert!(result.status.success());
    assert_eq!(result.stdout, b"ok\n");
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn macro_product_identity_preserves_public_keys_across_reduction() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "trait Trait { fn value() -> u8; }\n",
        "struct Template;\n",
        "struct Input;\n",
        "macro_rules! make {\n",
        "    ($item:item) => {\n",
        "        impl Trait for Template { fn value() -> u8 { 0 } }\n",
        "        $item\n",
        "    };\n",
        "}\n",
        "make!(impl Trait for Input { fn value() -> u8 { 1 } });\n",
        "fn main() { assert_eq!(Input::value(), 1); }\n",
    );

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("removing the first product must preserve the second product's public key");
    assert!(!reduction.reduced_source().contains("for Template"));
    assert!(reduction.reduced_source().contains("for Input"));

    let fixed = analyzer
        .reduce(&input(reduction.reduced_source(), &target))
        .expect("the reduced public identity must remain stable");
    assert_eq!(fixed.reduced_source(), reduction.reduced_source());
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn inactive_cfg_components_are_removed_across_stable_syntax() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/inactive_cfg_components.input.rs");
    let expected = include_str!("fixtures/retention/inactive_cfg_components.expected.rs");
    let original_input = input(source, &target);

    let reduction = analyzer
        .reduce(&original_input)
        .expect("inactive cfg components must be reducible");
    assert_reduction("inactive cfg components", expected, &reduction);

    let reduced_input = input(expected, &target);
    let fixed = analyzer
        .reduce(&reduced_input)
        .expect("the inactive cfg reduction must be byte-idempotent");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &original_input,
        &options,
        "inactive_cfg_components_original",
    );
    let reduced_output =
        compile_and_run(&reduced_input, &options, "inactive_cfg_components_reduced");
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"456\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn associated_struct_paths_keep_the_selected_impl_and_reach_a_fixed_point() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/associated_struct_paths.input.rs");
    let expected = include_str!("fixtures/retention/associated_struct_paths.expected.rs");

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("associated struct expressions and patterns must be reducible");
    assert_reduction("associated struct paths", expected, &reduction);

    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("the associated struct reduction must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn a_complex_macro_reduction_is_deterministic_and_byte_idempotent() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let (_, source, expected) = CASES
        .iter()
        .find(|(case, _, _)| *case == "sysroot macro fixed point")
        .unwrap();

    let first = analyzer.reduce(&input(source, &target)).unwrap();
    let second = analyzer.reduce(&input(source, &target)).unwrap();
    assert_eq!(second, first);

    let fixed = analyzer
        .reduce(&input(first.reduced_source(), &target))
        .unwrap();
    assert_eq!(fixed.reduced_source(), *expected);
    assert_eq!(fixed.reduced_source(), first.reduced_source());
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn compilation_context_is_shared_by_reduction_fixed_point_and_linking() {
    let options = CompilationOptions::new()
        .with_optimization_level(OptimizationLevel::O2)
        .with_cfg("ONLINE_JUDGE")
        .with_cfg("fn");
    let analyzer = Analyzer::new_with_options(options.clone())
        .expect("the compilation options must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/compilation_context.input.rs");
    let expected = include_str!("fixtures/retention/compilation_context.expected.rs");
    let original_input = input(source, &target);

    let reduction = analyzer
        .reduce(&original_input)
        .expect("the configured source must preserve compiler decisions");
    assert_reduction("shared compilation context", expected, &reduction);

    let reduced_input = original_input.with_source(reduction.reduced_source());
    let fixed = analyzer
        .reduce(&reduced_input)
        .expect("the configured reduction must be byte-idempotent");
    assert_eq!(fixed.reduced_source(), reduction.reduced_source());

    let original_output =
        compile_and_run(&original_input, &options, "compilation_context_original");
    let reduced_output = compile_and_run(&reduced_input, &options, "compilation_context_reduced");
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"7\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn crate_codegen_and_subsystem_attributes_survive_binary_reduction() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#![no_builtins]\n",
        "#![windows_subsystem = \"windows\"]\n",
        "\n",
        "fn unused() {}\n",
        "\n",
        "fn main() {}\n",
    );
    let expected = concat!(
        "#![no_builtins]\n",
        "#![windows_subsystem = \"windows\"]\n",
        "\n",
        "\n",
        "\n",
        "fn main() {}\n",
    );
    let original_input = input(source, &target);

    let reduction = analyzer
        .reduce(&original_input)
        .expect("crate codegen and subsystem attributes must be reducible");
    assert_reduction("crate attributes", expected, &reduction);

    let reduced_input = input(expected, &target);
    let fixed = analyzer
        .reduce(&reduced_input)
        .expect("the reduced crate attributes must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(&original_input, &options, "crate_attributes_original");
    let reduced_output = compile_and_run(&reduced_input, &options, "crate_attributes_reduced");
    assert!(original_output.status.success());
    assert!(original_output.stdout.is_empty());
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn no_main_uses_existing_external_symbol_roots_without_standard_entry_roots() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#![no_std]\n",
        "#![cfg_attr(all(), no_main)]\n",
        "\n",
        "extern crate std;\n",
        "\n",
        "fn kept() -> core::ffi::c_int {\n",
        "    std::hint::black_box(0)\n",
        "}\n",
        "\n",
        "fn dead() -> core::ffi::c_int { 1 }\n",
        "\n",
        "fn main() {}\n",
        "\n",
        "#[unsafe(export_name = \"main\")]\n",
        "pub extern \"C\" fn entry(\n",
        "    _argc: core::ffi::c_int,\n",
        "    _argv: *const *const core::ffi::c_char,\n",
        ") -> core::ffi::c_int {\n",
        "    kept()\n",
        "}\n",
    );
    let expected = concat!(
        "#![no_std]\n",
        "#![cfg_attr(all(), no_main)]\n",
        "\n",
        "extern crate std;\n",
        "\n",
        "fn kept() -> core::ffi::c_int {\n",
        "    std::hint::black_box(0)\n",
        "}\n",
        "\n",
        "\n",
        "\n",
        "\n",
        "\n",
        "#[unsafe(export_name = \"main\")]\n",
        "pub extern \"C\" fn entry(\n",
        "    _argc: core::ffi::c_int,\n",
        "    _argv: *const *const core::ffi::c_char,\n",
        ") -> core::ffi::c_int {\n",
        "    kept()\n",
        "}\n",
    );
    let original_input = input(source, &target);

    let reduction = analyzer
        .reduce(&original_input)
        .expect("the no_main program must preserve compiler decisions");
    assert_reduction("no_main external entry", expected, &reduction);
    let reduced_input = input(expected, &target);
    let fixed = analyzer
        .reduce(&reduced_input)
        .expect("the no_main reduction must be byte-idempotent");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::new();
    let original_output = compile_and_run(&original_input, &options, "no_main_original");
    let reduced_output = compile_and_run(&reduced_input, &options, "no_main_reduced");
    assert!(original_output.status.success());
    assert!(original_output.stdout.is_empty());
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn unreachable_inline_assembly_is_removed_with_its_owner() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "fn unused_assembly() { unsafe { core::arch::asm!(\"\"); } }\n",
        "#[cfg(any())]\n",
        "fn inactive_assembly() { unsafe { core::arch::asm!(\"\"); } }\n",
        "fn unused_plain() {}\n",
        "fn main() { println!(\"7\"); }\n",
    );
    let expected = "\n\n\nfn main() { println!(\"7\"); }\n";

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("assembly in an unreachable owner must not block reduction");
    assert_reduction("unreachable inline assembly", expected, &reduction);

    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("the assembly-free reduction must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &input(source, &target),
        &options,
        "unreachable_assembly_original",
    );
    let reduced_output = compile_and_run(
        &input(expected, &target),
        &options,
        "unreachable_assembly_reduced",
    );
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"7\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn required_assembly_preserves_every_active_source_unit() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let cases = [
        (
            "inline assembly",
            "required_inline_assembly",
            concat!(
                "fn unused() {}\n",
                "fn main() { unsafe { core::arch::asm!(\"\"); } println!(\"ok\"); }\n",
            ),
        ),
        (
            "macro-generated inline assembly",
            "required_macro_assembly",
            concat!(
                "macro_rules! run_assembly { () => { unsafe { core::arch::asm!(\"\"); } }; }\n",
                "fn unused() {}\n",
                "fn main() { run_assembly!(); println!(\"ok\"); }\n",
            ),
        ),
        (
            "naked assembly",
            "required_naked_assembly",
            concat!(
                "#[unsafe(naked)]\n",
                "#[unsafe(no_mangle)]\n",
                "pub unsafe extern \"C\" fn rid_naked() { core::arch::naked_asm!(\"\"); }\n",
                "fn unused() {}\n",
                "fn main() { println!(\"ok\"); }\n",
            ),
        ),
        (
            "global assembly",
            "required_global_assembly",
            concat!(
                "fn assembly_function_symbol() {}\n",
                "static ASSEMBLY_STATIC_SYMBOL: u8 = 1;\n",
                "core::arch::global_asm!(\n",
                "    \"/* {} {} {} */\",\n",
                "    sym assembly_function_symbol,\n",
                "    sym ASSEMBLY_STATIC_SYMBOL,\n",
                "    const 7,\n",
                ");\n",
                "fn unused() {}\n",
                "fn main() { println!(\"ok\"); }\n",
            ),
        ),
    ];

    for (case, artifact, source) in cases {
        let source_input = input(source, &target);
        let reduction = analyzer
            .reduce(&source_input)
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, source, &reduction);
        let fixed = analyzer
            .reduce(&source_input)
            .unwrap_or_else(|error| panic!("{case} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), source, "{case}");

        let output = compile_and_run(&source_input, &CompilationOptions::default(), artifact);
        assert!(output.status.success(), "{case}: {output:?}");
        assert_eq!(output.stdout, b"ok\n", "{case}");
        assert!(output.stderr.is_empty(), "{case}: {output:?}");
    }
}

#[cfg(all(rust_item_dependencies_patched, target_arch = "x86_64"))]
#[test]
fn register_assembly_preserves_operands_and_does_not_override_opaque_assembly() {
    let source = r#"
use std::arch::x86_64::*;
fn unused() {}
fn value() -> i32 { 21 }
macro_rules! add {
    ($reg:ident, $a:ident, $b:ident) => {
        std::arch::asm!("paddd {0}, {1}", inout($reg) $a, in($reg) $b, options(pure, nomem, nostack))
    };
}
fn main() {
    unsafe {
        let mut a = _mm_set1_epi32(value());
        let b = _mm_set1_epi32(value());
        add!(xmm_reg, a, b);
        println!("{}", _mm_cvtsi128_si32(a));
    }
}
"#;
    let options = CompilationOptions::new().with_optimization_level(OptimizationLevel::O3);
    let analyzer = Analyzer::new_with_options(options.clone()).unwrap();
    let target = host_target();
    let original = input(source, &target);
    let reduction = analyzer.reduce(&original).unwrap();
    let reduced = original.with_source(reduction.reduced_source());
    assert!(reduced.source.contains("paddd {0}, {1}"));
    assert!(reduced.source.contains("fn value"));
    assert!(!reduced.source.contains("fn unused"));
    assert_eq!(analyzer.reduce(&reduced).unwrap(), reduction);
    let before = compile_and_run(&original, &options, "register_asm_original");
    let after = compile_and_run(&reduced, &options, "register_asm_reduced");
    assert!(before.status.success());
    assert_eq!(before.stdout, b"42\n");
    assert_eq!(after, before);
    for opaque in [
        source.replace("pure, nomem, ", ""),
        source.replace("paddd {0}, {1}", "paddd {0}, {1}\\npaddd {0}, {1}"),
        source.replace("paddd {0}, {1}", "paddd {0}, {1} /* hidden_symbol */"),
        source.replace("unsafe {", "unsafe { std::arch::asm!(\"\");"),
        source.replace("paddd {0}, {1}", "paddd {0:x}, {1:x}"),
        source
            .replace(
                "paddd {0}, {1}",
                "paddd {0}, xmmword ptr [rip + saved] /* {1} */",
            )
            .replace(
                "fn unused() {}",
                "#[unsafe(no_mangle)] static saved: u128 = 3; fn unused() {}",
            )
            .replace("pure, nomem, ", ""),
    ] {
        let original = input(&opaque, &target);
        let result = analyzer.reduce(&original).unwrap();
        assert_reduction("opaque assembly", &opaque, &result);
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn no_main_with_a_rust_entry_and_global_assembly_links_and_runs() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#![no_main]\n",
        "core::arch::global_asm!(\"\");\n",
        "fn unused() {}\n",
        "#[unsafe(export_name = \"main\")]\n",
        "pub extern \"C\" fn entry(\n",
        "    _argc: core::ffi::c_int,\n",
        "    _argv: *const *const core::ffi::c_char,\n",
        ") -> core::ffi::c_int { 0 }\n",
    );
    let source_input = input(source, &target);

    let reduction = analyzer
        .reduce(&source_input)
        .expect("a Rust target entry may coexist with global assembly");
    assert_reduction("no_main with global assembly", source, &reduction);
    let output = compile_and_run(
        &source_input,
        &CompilationOptions::default(),
        "no_main_global_assembly",
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn compiler_roots_keep_only_the_required_external_crate_loading_source() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let cases = [
        (
            "written declaration",
            "extern_crate_written",
            r#"#![cfg_attr(all(), no_std)]

extern crate std;
extern crate std as redundant;
extern crate self as local;

fn unused() {}

fn main() {}
"#,
            r#"#![cfg_attr(all(), no_std)]

extern crate std;





fn main() {}
"#,
        ),
        (
            "macro-generated declaration",
            "extern_crate_generated",
            r#"#![cfg_attr(all(), no_std)]

macro_rules! load_std {
    () => {
        extern crate std;
    };
}

load_std!();

fn unused() {}

fn main() {}
"#,
            r#"#![cfg_attr(all(), no_std)]

macro_rules! load_std {
    () => {
        extern crate std;
    };
}

load_std!();



fn main() {}
"#,
        ),
        (
            "injected declaration",
            "extern_crate_injected",
            "extern crate std as redundant;\nextern crate self as local;\nfn unused() {}\nfn main() {}\n",
            "\n\n\nfn main() {}\n",
        ),
        (
            "self binding",
            "extern_crate_self",
            "extern crate self as current;\nfn value() -> u8 { 7 }\nfn unused() {}\nfn main() { assert_eq!(current::value(), 7); }\n",
            "extern crate self as current;\nfn value() -> u8 { 7 }\n\nfn main() { assert_eq!(current::value(), 7); }\n",
        ),
    ];

    for (case, artifact, source, expected) in cases {
        let original_input = input(source, &target);
        let reduction = analyzer
            .reduce(&original_input)
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, expected, &reduction);

        let reduced_input = input(expected, &target);
        let fixed = analyzer
            .reduce(&reduced_input)
            .unwrap_or_else(|error| panic!("{case} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), expected, "{case}");

        let original_output = compile_and_run(
            &original_input,
            &CompilationOptions::default(),
            &format!("{artifact}_original"),
        );
        let reduced_output = compile_and_run(
            &reduced_input,
            &CompilationOptions::default(),
            &format!("{artifact}_reduced"),
        );
        assert!(
            original_output.status.success(),
            "{case}: {original_output:?}"
        );
        assert!(
            original_output.stdout.is_empty(),
            "{case}: {original_output:?}"
        );
        assert!(
            original_output.stderr.is_empty(),
            "{case}: {original_output:?}"
        );
        assert_eq!(reduced_output.status, original_output.status, "{case}");
        assert_eq!(reduced_output.stdout, original_output.stdout, "{case}");
        assert_eq!(reduced_output.stderr, original_output.stderr, "{case}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn external_symbol_roots_preserve_linked_entry_points() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/external_symbol_roots.input.rs");
    let expected = include_str!("fixtures/retention/external_symbol_roots.expected.rs");

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("external symbols must be retained as compiler roots");
    assert_reduction("external symbol roots", expected, &reduction);

    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("external symbol roots must be byte-idempotent");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &input(source, &target),
        &options,
        "external_symbols_original",
    );
    let reduced_output = compile_and_run(
        &input(expected, &target),
        &options,
        "external_symbols_reduced",
    );
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"10\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn a_global_allocator_and_its_generated_entry_points_survive_reduction() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#[global_allocator]\n",
        "static ALLOCATOR: std::alloc::System = std::alloc::System;\n",
        "\n",
        "fn unused() {}\n",
        "\n",
        "fn main() { println!(\"{}\", Box::new(7)); }\n",
    );
    let expected = concat!(
        "#[global_allocator]\n",
        "static ALLOCATOR: std::alloc::System = std::alloc::System;\n",
        "\n",
        "\n",
        "\n",
        "fn main() { println!(\"{}\", Box::new(7)); }\n",
    );

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("a global allocator must be retained through its generated entry points");
    assert_reduction("global allocator", expected, &reduction);

    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("a reduced global allocator must remain byte-idempotent");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &input(source, &target),
        &options,
        "global_allocator_original",
    );
    let reduced_output = compile_and_run(
        &input(expected, &target),
        &options,
        "global_allocator_reduced",
    );
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"7\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn foreign_items_are_reduced_independently_and_preserve_linked_behavior() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/foreign_function_blocks.input.rs");
    let expected = include_str!("fixtures/retention/foreign_function_blocks.expected.rs");

    for (edition_name, edition) in [
        ("2015", Edition::Rust2015),
        ("2018", Edition::Rust2018),
        ("2021", Edition::Rust2021),
        ("2024", Edition::Rust2024),
    ] {
        let reduction = analyzer
            .reduce(&input_with_edition(source, &target, edition))
            .unwrap_or_else(|error| panic!("Rust {edition_name}: {error:?}"));
        assert_reduction(
            &format!("foreign items in Rust {edition_name}"),
            expected,
            &reduction,
        );

        let fixed = analyzer
            .reduce(&input_with_edition(expected, &target, edition))
            .unwrap_or_else(|error| panic!("Rust {edition_name} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), expected, "Rust {edition_name}");
    }

    let options = CompilationOptions::default();
    let original_output =
        compile_and_run(&input(source, &target), &options, "foreign_block_original");
    let reduced_output =
        compile_and_run(&input(expected, &target), &options, "foreign_block_reduced");
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"7\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn native_link_directives_are_roots_without_pinning_unused_declarations() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#[cfg_attr(target_os = \"windows\", link(name = \"kernel32\"))]\n",
        "#[cfg_attr(not(target_os = \"windows\"), link(name = \"c\"))]\n",
        "unsafe extern \"C\" {\n",
        "    fn unused_foreign();\n",
        "}\n",
        "\n",
        "#[cfg(any())]\n",
        "#[link(name = \"unavailable\")]\n",
        "unsafe extern \"C\" {\n",
        "    fn inactive_foreign();\n",
        "}\n",
        "\n",
        "fn unused_local() {}\n",
        "\n",
        "fn main() {\n",
        "    println!(\"linked\");\n",
        "}\n",
    );
    let expected = format!(
        "{}{}",
        active_host_link_attribute(),
        concat!(
            "unsafe extern \"C\" {\n",
            "    \n",
            "}\n",
            "\n",
            "\n",
            "\n",
            "\n",
            "\n",
            "fn main() {\n",
            "    println!(\"linked\");\n",
            "}\n",
        )
    );

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("an active native link directive must be reducible");
    assert_reduction("native link directive", &expected, &reduction);
    let fixed = analyzer
        .reduce(&input(&expected, &target))
        .expect("a reduced native link directive must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &input(source, &target),
        &options,
        "native_link_directive_original",
    );
    let reduced_output = compile_and_run(
        &input(&expected, &target),
        &options,
        "native_link_directive_reduced",
    );
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"linked\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn native_link_and_explicit_library_entry_reduce_together() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#[cfg_attr(target_os = \"windows\", link(name = \"kernel32\"))]\n",
        "#[cfg_attr(not(target_os = \"windows\"), link(name = \"c\"))]\n",
        "unsafe extern \"C\" {\n",
        "    fn unused_foreign();\n",
        "}\n",
        "pub fn entry() {}\n",
        "fn unused_local() {}\n",
    );
    let expected = format!(
        "{}{}",
        active_host_link_attribute(),
        concat!(
            "unsafe extern \"C\" {\n",
            "    \n",
            "}\n",
            "pub fn entry() {}\n",
            "\n",
        )
    );
    let input = SourceInput::library(source, Edition::Rust2024, target.clone(), "linked_library")
        .with_entry_point(EntryPoint::new("linked_library::entry"));

    let reduction = analyzer
        .reduce(&input)
        .expect("native links and explicit library entries must be reducible together");
    assert_reduction("native link library", &expected, &reduction);
    let fixed_input = SourceInput::library(
        expected.to_owned(),
        Edition::Rust2024,
        target,
        "linked_library",
    )
    .with_entry_point(EntryPoint::new("linked_library::entry"));
    let fixed = analyzer
        .reduce(&fixed_input)
        .expect("the reduced library must remain byte-identical");
    assert_eq!(fixed.reduced_source(), expected);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn unused_functions_with_local_attributes_and_their_macros_disappear_together() {
    let source = concat!(
        "macro_rules! leaf { () => {\n",
        "    /// unused documentation\n",
        "    #[inline(always)]\n",
        "    fn unused_free() {}\n",
        "} }\n",
        "macro_rules! outer { () => { leaf!(); } }\n",
        "outer!();\n",
        "struct Useful;\n",
        "macro_rules! method { () => {\n",
        "    #[doc = \"unused method\"]\n",
        "    #[cold]\n",
        "    fn unused_method() {}\n",
        "} }\n",
        "impl Useful { method!(); fn value() -> u32 { 42 } }\n",
        "macro_rules! configured { () => {\n",
        "    #[cfg_attr(all(), inline(never))]\n",
        "    fn unused_configured() {}\n",
        "} }\n",
        "configured!();\n",
        "fn main() { println!(\"{}\", Useful::value()); }\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let original_input = input(source, &target);
    let reduction = analyzer.reduce(&original_input).unwrap();
    assert!(!reduction.reduced_source().contains("macro_rules!"));
    assert!(!reduction.reduced_source().contains("unused_"));
    let reduced_input = input(reduction.reduced_source(), &target);
    assert_eq!(analyzer.reduce(&reduced_input).unwrap(), reduction);
    let options = CompilationOptions::default();
    let original = compile_and_run(&original_input, &options, "generated_attributes_original");
    let reduced = compile_and_run(&reduced_input, &options, "generated_attributes_reduced");
    assert!(original.status.success());
    assert_eq!(original.stdout, b"42\n");
    assert_eq!(reduced.status, original.status);
    assert_eq!(reduced.stdout, original.stdout);
    assert_eq!(reduced.stderr, original.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn generated_inline_functions_keep_live_calls_and_exported_symbols() {
    let source = concat!(
        "macro_rules! emit { () => {\n",
        "    #[inline]\n",
        "    fn value() -> u32 { 42 }\n",
        "    #[cold]\n",
        "    fn unused() {}\n",
        "} }\n",
        "emit!();\n",
        "macro_rules! export { () => {\n",
        "    #[inline]\n",
        "    #[unsafe(no_mangle)]\n",
        "    pub extern \"C\" fn exported() -> u32 { 7 }\n",
        "} }\n",
        "export!();\n",
        "fn main() { println!(\"{}\", value()); }\n",
    );
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let original_input = input(source, &target);
    let reduction = analyzer.reduce(&original_input).unwrap();
    assert!(!reduction.reduced_source().contains("fn unused"));
    assert!(
        reduction
            .reduced_source()
            .contains("#[inline]\n    fn value")
    );
    assert!(reduction.reduced_source().contains("#[unsafe(no_mangle)]"));
    assert!(reduction.reduced_source().contains("fn exported()"));
    assert!(reduction.reduced_source().contains("export!();"));
    let reduced_input = input(reduction.reduced_source(), &target);
    assert_eq!(analyzer.reduce(&reduced_input).unwrap(), reduction);
    let options = CompilationOptions::default();
    let original = compile_and_run(
        &original_input,
        &options,
        "generated_attributes_live_original",
    );
    let reduced = compile_and_run(
        &reduced_input,
        &options,
        "generated_attributes_live_reduced",
    );
    assert!(original.status.success());
    assert_eq!(original.stdout, b"42\n");
    assert_eq!(reduced.status, original.status);
    assert_eq!(reduced.stdout, original.stdout);
    assert_eq!(reduced.stderr, original.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn a_macro_generated_native_link_directive_is_a_compiler_root() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "macro_rules! native_link {\n",
        "    () => {\n",
        "        #[cfg_attr(target_os = \"windows\", link(name = \"kernel32\"))]\n",
        "        #[cfg_attr(not(target_os = \"windows\"), link(name = \"c\"))]\n",
        "        unsafe extern \"C\" {\n",
        "            fn generated_unused();\n",
        "        }\n",
        "    };\n",
        "}\n",
        "native_link!();\n",
        "fn unused_local() {}\n",
        "fn main() {}\n",
    );
    let expected = concat!(
        "macro_rules! native_link {\n",
        "    () => {\n",
        "        #[cfg_attr(target_os = \"windows\", link(name = \"kernel32\"))]\n",
        "        #[cfg_attr(not(target_os = \"windows\"), link(name = \"c\"))]\n",
        "        unsafe extern \"C\" {\n",
        "            \n",
        "        }\n",
        "    };\n",
        "}\n",
        "native_link!();\n",
        "\n",
        "fn main() {}\n",
    );

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("a generated native link directive must be reducible");
    assert_reduction("generated native link directive", expected, &reduction);
    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("a reduced generated native link directive must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn an_unused_wasm_import_module_does_not_become_a_linker_root() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#[link(wasm_import_module = \"unused\")]\n",
        "unsafe extern \"C\" {\n",
        "    fn unused();\n",
        "}\n",
        "fn main() {}\n",
    );
    let expected = "\nfn main() {}\n";

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("an unused wasm import module must be reducible");
    assert_reduction("unused wasm import module", expected, &reduction);
    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("a reduced wasm import module input must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);
}

#[cfg(all(rust_item_dependencies_patched, windows))]
#[test]
fn raw_dylib_import_declarations_are_compiler_roots() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "#[link(name = \"kernel32\", kind = \"raw-dylib\")]\n",
        "unsafe extern \"system\" {\n",
        "    #[link_name = \"GetCurrentProcess\"]\n",
        "    fn retained_by_name();\n",
        "    #[link_ordinal(1)]\n",
        "    fn retained_by_ordinal();\n",
        "    static mut retained_static: u32;\n",
        "}\n",
        "fn unused_local() {}\n",
        "fn main() {}\n",
    );
    let expected = concat!(
        "#[link(name = \"kernel32\", kind = \"raw-dylib\")]\n",
        "unsafe extern \"system\" {\n",
        "    #[link_name = \"GetCurrentProcess\"]\n",
        "    fn retained_by_name();\n",
        "    #[link_ordinal(1)]\n",
        "    fn retained_by_ordinal();\n",
        "    static mut retained_static: u32;\n",
        "}\n",
        "\n",
        "fn main() {}\n",
    );

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("raw-dylib imports must be reducible without changing the import list");
    assert_reduction("raw-dylib imports", expected, &reduction);
    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("reduced raw-dylib imports must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &input(source, &target),
        &options,
        "raw_dylib_imports_original",
    );
    let reduced_output = compile_and_run(
        &input(expected, &target),
        &options,
        "raw_dylib_imports_reduced",
    );
    assert!(original_output.status.success());
    assert!(original_output.stdout.is_empty());
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn a_macro_generated_foreign_function_block_is_reducible() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = concat!(
        "macro_rules! foreign {\n",
        "    () => {\n",
        "        unsafe extern \"C\" {\n",
        "            fn abs(value: core::ffi::c_int) -> core::ffi::c_int;\n",
        "        }\n",
        "    };\n",
        "}\n",
        "foreign!();\n",
        "fn unused_local() {}\n",
        "fn main() { println!(\"{}\", unsafe { abs(-7) }); }\n",
    );
    let expected = concat!(
        "macro_rules! foreign {\n",
        "    () => {\n",
        "        unsafe extern \"C\" {\n",
        "            fn abs(value: core::ffi::c_int) -> core::ffi::c_int;\n",
        "        }\n",
        "    };\n",
        "}\n",
        "foreign!();\n",
        "\n",
        "fn main() { println!(\"{}\", unsafe { abs(-7) }); }\n",
    );

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("a generated foreign function declaration must be reducible");

    assert_reduction("generated foreign function block", expected, &reduction);

    let fixed = analyzer
        .reduce(&input(expected, &target))
        .expect("a reduced generated foreign block must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn supported_ffi_constructs_follow_the_same_reduction_rules_as_rust_items() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let cases = [
        (
            "foreign static declarations",
            concat!(
                "unsafe extern \"C\" {\n",
                "    static USED: i32;\n",
                "    static UNUSED: i32;\n",
                "}\n",
                "\n",
                "fn main() {\n",
                "    let _ = unsafe { USED };\n",
                "}\n",
            ),
            concat!(
                "unsafe extern \"C\" {\n",
                "    static USED: i32;\n",
                "    \n",
                "}\n",
                "\n",
                "fn main() {\n",
                "    let _ = unsafe { USED };\n",
                "}\n",
            ),
        ),
        (
            "foreign item macro invocations",
            concat!(
                "macro_rules! used_declaration {\n",
                "    () => {\n",
                "        fn used();\n",
                "    };\n",
                "}\n",
                "\n",
                "macro_rules! unused_declaration {\n",
                "    () => {\n",
                "        fn unused();\n",
                "    };\n",
                "}\n",
                "\n",
                "unsafe extern \"C\" {\n",
                "    used_declaration!();\n",
                "    unused_declaration!();\n",
                "}\n",
                "\n",
                "fn main() {\n",
                "    unsafe { used() }\n",
                "}\n",
            ),
            concat!(
                "macro_rules! used_declaration {\n",
                "    () => {\n",
                "        fn used();\n",
                "    };\n",
                "}\n",
                "\n",
                "\n",
                "\n",
                "unsafe extern \"C\" {\n",
                "    used_declaration!();\n",
                "    \n",
                "}\n",
                "\n",
                "fn main() {\n",
                "    unsafe { used() }\n",
                "}\n",
            ),
        ),
        (
            "non-Rust ABI definitions and function pointers",
            concat!(
                "extern \"C\" fn used(value: i32) -> i32 {\n",
                "    value + 1\n",
                "}\n",
                "\n",
                "#[cfg_attr(target_vendor = \"apple\", unsafe(link_section = \"__TEXT,__text\"))]\n",
                "#[cfg_attr(target_os = \"windows\", unsafe(link_section = \".text$rid\"))]\n",
                "#[cfg_attr(not(any(target_vendor = \"apple\", target_os = \"windows\")), unsafe(link_section = \".text.rid\"))]\n",
                "extern \"C\" fn unused() -> i32 {\n",
                "    0\n",
                "}\n",
                "\n",
                "fn call(function: extern \"C\" fn(i32) -> i32) -> i32 {\n",
                "    function(1)\n",
                "}\n",
                "\n",
                "fn main() {\n",
                "    assert_eq!(call(used), 2);\n",
                "}\n",
            ),
            concat!(
                "extern \"C\" fn used(value: i32) -> i32 {\n",
                "    value + 1\n",
                "}\n",
                "\n",
                "\n",
                "\n",
                "fn call(function: extern \"C\" fn(i32) -> i32) -> i32 {\n",
                "    function(1)\n",
                "}\n",
                "\n",
                "fn main() {\n",
                "    assert_eq!(call(used), 2);\n",
                "}\n",
            ),
        ),
    ];

    for (case, source, expected) in cases {
        let reduction = analyzer
            .reduce(&input(source, &target))
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, expected, &reduction);

        let fixed = analyzer
            .reduce(&input(expected, &target))
            .unwrap_or_else(|error| panic!("{case} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), expected, "{case}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn a_used_constructor_static_runs_before_main_after_reduction() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = r#"static INITIALIZED: core::sync::atomic::AtomicBool =
    core::sync::atomic::AtomicBool::new(false);

extern "C" fn initialize() {
    INITIALIZED.store(true, core::sync::atomic::Ordering::Relaxed);
}

fn unused() {}

#[cfg_attr(
    any(
        target_os = "android",
        target_os = "dragonfly",
        target_os = "freebsd",
        target_os = "haiku",
        target_os = "illumos",
        target_os = "linux",
        target_os = "netbsd",
        target_os = "nto",
        target_os = "qnx",
        target_os = "openbsd",
        target_os = "fuchsia",
        target_os = "managarm",
    ),
    unsafe(link_section = ".init_array")
)]
#[cfg_attr(target_vendor = "apple", unsafe(link_section = "__DATA,__mod_init_func,mod_init_funcs"))]
#[cfg_attr(target_os = "windows", unsafe(link_section = ".CRT$XCU"))]
#[used]
static INITIALIZER: extern "C" fn() = initialize;

fn main() {
    assert!(INITIALIZED.load(core::sync::atomic::Ordering::Relaxed));
    println!("initialized");
}
"#;
    const INIT_ARRAY: &str = r#"#[cfg_attr(
    any(
        target_os = "android",
        target_os = "dragonfly",
        target_os = "freebsd",
        target_os = "haiku",
        target_os = "illumos",
        target_os = "linux",
        target_os = "netbsd",
        target_os = "nto",
        target_os = "qnx",
        target_os = "openbsd",
        target_os = "fuchsia",
        target_os = "managarm",
    ),
    unsafe(link_section = ".init_array")
)]"#;
    const APPLE_INIT: &str = r#"#[cfg_attr(target_vendor = "apple", unsafe(link_section = "__DATA,__mod_init_func,mod_init_funcs"))]"#;
    const WINDOWS_INIT: &str =
        r#"#[cfg_attr(target_os = "windows", unsafe(link_section = ".CRT$XCU"))]"#;
    let mut expected = source.replace("fn unused() {}", "");
    if !cfg!(any(
        target_os = "android",
        target_os = "dragonfly",
        target_os = "freebsd",
        target_os = "haiku",
        target_os = "illumos",
        target_os = "linux",
        target_os = "netbsd",
        target_os = "nto",
        target_os = "qnx",
        target_os = "openbsd",
        target_os = "fuchsia",
        target_os = "managarm",
    )) {
        expected = expected.replace(INIT_ARRAY, "");
    }
    if !cfg!(target_vendor = "apple") {
        expected = expected.replace(APPLE_INIT, "");
    }
    if !cfg!(target_os = "windows") {
        expected = expected.replace(WINDOWS_INIT, "");
    }

    let reduction = analyzer
        .reduce(&input(source, &target))
        .expect("a used constructor static must be reducible");
    assert_reduction("used constructor static", &expected, &reduction);

    let fixed = analyzer
        .reduce(&input(&expected, &target))
        .expect("a reduced constructor static must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &input(source, &target),
        &options,
        "constructor_static_original",
    );
    let reduced_output = compile_and_run(
        &input(reduction.reduced_source(), &target),
        &options,
        "constructor_static_reduced",
    );
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"initialized\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn builtin_derives_are_reduced_by_element_without_changing_compiler_behavior() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/builtin_derive_reduction.input.rs");
    let expected = include_str!("fixtures/retention/builtin_derive_reduction.expected.rs");
    let original_input = input(source, &target);

    let reduction = analyzer
        .reduce(&original_input)
        .expect("stable builtin derives must be reducible by element");
    assert_reduction("builtin derive elements", expected, &reduction);

    let reduced_input = input(expected, &target);
    let fixed = analyzer
        .reduce(&reduced_input)
        .expect("the builtin derive reduction must remain reducible");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(&original_input, &options, "builtin_derives_original");
    let reduced_output = compile_and_run(&reduced_input, &options, "builtin_derives_reduced");
    assert!(original_output.status.success());
    assert_eq!(
        original_output.stdout,
        b"Basic(0)\ntrue\n0\nSome(Less)\nSome(Less)\nmatch\n"
    );
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn opaque_builtin_derive_boundaries_keep_their_written_source_units() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let source = include_str!("fixtures/retention/builtin_derive_boundaries.input.rs");
    let expected = include_str!("fixtures/retention/builtin_derive_boundaries.expected.rs");
    let original_input = input(source, &target);

    let reduction = analyzer
        .reduce(&original_input)
        .expect("opaque builtin derive inputs must remain reducible");
    assert_reduction("builtin derive boundaries", expected, &reduction);

    let reduced_input = input(expected, &target);
    let fixed = analyzer
        .reduce(&reduced_input)
        .expect("opaque builtin derive inputs must reach a fixed point");
    assert_eq!(fixed.reduced_source(), expected);

    let options = CompilationOptions::default();
    let original_output = compile_and_run(
        &original_input,
        &options,
        "builtin_derive_boundaries_original",
    );
    let reduced_output = compile_and_run(
        &reduced_input,
        &options,
        "builtin_derive_boundaries_reduced",
    );
    assert!(original_output.status.success());
    assert_eq!(original_output.stdout, b"ok\n");
    assert!(original_output.stderr.is_empty());
    assert_eq!(reduced_output.status, original_output.status);
    assert_eq!(reduced_output.stdout, original_output.stdout);
    assert_eq!(reduced_output.stderr, original_output.stderr);
}

#[cfg(all(rust_item_dependencies_patched, target_arch = "x86_64"))]
#[test]
fn x86_sysroot_sources_are_not_treated_as_user_inputs() {
    let cases = [
        (
            "x86 feature detection",
            concat!(
                "fn unused() {}\n",
                "fn main() {\n",
                "    let _ = std::is_x86_feature_detected!(\"avx2\");\n",
                "}\n",
            ),
            concat!(
                "\n",
                "fn main() {\n",
                "    let _ = std::is_x86_feature_detected!(\"avx2\");\n",
                "}\n",
            ),
        ),
        (
            "x86 intrinsic",
            concat!(
                "fn unused() {}\n",
                "fn main() {\n",
                "    unsafe { core::arch::x86_64::_mm_pause() };\n",
                "}\n",
            ),
            concat!(
                "\n",
                "fn main() {\n",
                "    unsafe { core::arch::x86_64::_mm_pause() };\n",
                "}\n",
            ),
        ),
    ];
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();

    for (case, source, expected) in cases {
        let reduction = analyzer
            .reduce(&input(source, &target))
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, expected, &reduction);

        let fixed = analyzer
            .reduce(&input(reduction.reduced_source(), &target))
            .unwrap_or_else(|error| panic!("{case} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), expected, "{case}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn builtin_test_attributes_are_accepted_and_their_unreachable_items_are_removed() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let cases = [
        (
            "written and cfg_attr test attributes",
            "use std::prelude::v1::test as renamed_test;#[test]fn test_only(){}#[renamed_test]fn renamed_test_only(){}#[cfg_attr(all(),test)]fn cfg_test_only(){macro_rules! local{()=>{1}}let _=local!();}#[cfg_attr(all(),derive(Clone))]struct Live;fn main(){let _=Live.clone();}",
            "#[cfg_attr(all(),derive(Clone))]struct Live;fn main(){let _=Live.clone();}",
        ),
        (
            "generated test attribute",
            "macro_rules! tests{()=>{#[test]fn generated_test(){macro_rules! local{()=>{1}}let _=local!();}}}tests!();fn main(){}",
            "fn main(){}",
        ),
        (
            "test attribute on a macro invocation",
            "macro_rules! item{()=>{fn generated(){}}}#[test]item!();fn main(){}",
            "fn main(){}",
        ),
    ];

    for (case, source, expected) in cases {
        let reduction = analyzer
            .reduce(&input(source, &target))
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, expected, &reduction);

        let fixed = analyzer
            .reduce(&input(reduction.reduced_source(), &target))
            .unwrap_or_else(|error| panic!("{case} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), reduction.reduced_source(), "{case}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn cfg_attr_wrapped_macro_invocations_resolve_their_written_source() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let target = host_target();
    let cases = [
        (
            "inactive cfg_attr on a retained item",
            "#[cfg_attr(any(),allow(dead_code))]fn main(){}",
            "fn main(){}",
        ),
        (
            "inactive cfg_attr on a retained invocation",
            "macro_rules! item{()=>{fn main(){}}}#[cfg_attr(any(),allow(dead_code))]item!();",
            "macro_rules! item{()=>{fn main(){}}}item!();",
        ),
        (
            "active cfg_attr on a retained invocation",
            "macro_rules! item{()=>{fn main(){}}}#[cfg_attr(all(),allow(dead_code))]item!();",
            "macro_rules! item{()=>{fn main(){}}}#[cfg_attr(all(),allow(dead_code))]item!();",
        ),
        (
            "cfg_attr between nested invocations",
            concat!(
                "macro_rules! inner{()=>{fn generated(){}}}",
                "macro_rules! outer{()=>{#[cfg_attr(any(),allow(dead_code))]inner!();}}",
                "outer!();fn main(){generated();}",
            ),
            concat!(
                "macro_rules! inner{()=>{fn generated(){}}}",
                "macro_rules! outer{()=>{#[cfg_attr(any(),allow(dead_code))]inner!();}}",
                "outer!();fn main(){generated();}",
            ),
        ),
        (
            "inactive cfg_attr containing derive",
            "#[cfg_attr(any(),derive(Clone))]struct Live;fn main(){let _=Live;}",
            "struct Live;fn main(){let _=Live;}",
        ),
        (
            "inactive cfg_attr on a field",
            concat!(
                "struct Live{#[cfg_attr(any(),allow(dead_code))]value:u8}",
                "fn main(){assert_eq!(Live{value:1}.value,1)}",
            ),
            "struct Live{value:u8}fn main(){assert_eq!(Live{value:1}.value,1)}",
        ),
        (
            "inactive cfg_attr beside a retained attribute",
            concat!(
                "#[cfg_attr(any(),allow(unused_variables))]",
                "#[allow(dead_code)]fn main(){}",
            ),
            "#[allow(dead_code)]fn main(){}",
        ),
        (
            "unused cfg_attr wrapped invocation",
            concat!(
                "macro_rules! item{()=>{fn generated(){}}}",
                "#[cfg_attr(any(),allow(dead_code))]item!();fn main(){}",
            ),
            "fn main(){}",
        ),
    ];

    for (case, source, expected) in cases {
        let reduction = analyzer
            .reduce(&input(source, &target))
            .unwrap_or_else(|error| panic!("{case}: {error:?}"));
        assert_reduction(case, expected, &reduction);

        let fixed = analyzer
            .reduce(&input(reduction.reduced_source(), &target))
            .unwrap_or_else(|error| panic!("{case} fixed point: {error:?}"));
        assert_eq!(fixed.reduced_source(), expected, "{case}");
    }
}

#[cfg(rust_item_dependencies_patched)]
#[test]
fn an_edition_error_is_reported_before_the_recovery_ast_is_inspected() {
    let analyzer = Analyzer::new().expect("the qualified compiler artifact must be accepted");
    let source = concat!(
        "macro_rules! array {\n",
        "    ([|$item:pat| $expression:expr]) => {};\n",
        "}\n",
        "fn main() {}\n",
    );
    let error = analyzer
        .reduce(&SourceInput::binary(
            source.to_owned(),
            Edition::Rust2024,
            host_target(),
        ))
        .unwrap_err();
    let AnalysisError::OriginalCompilationFailed(diagnostics) = error else {
        panic!("unexpected parser-error result: {error:?}");
    };
    let start = source.find("$item:pat|").unwrap() + "$item:pat".len();
    assert!(diagnostics.diagnostics().iter().any(|diagnostic| {
        diagnostic
            .range
            .is_some_and(|range| range.start as usize == start && range.end as usize == start + 1)
    }));
}

#[cfg(rust_item_dependencies_patched)]
fn assert_reduction(case: &str, expected: &str, reduction: &Reduction) {
    assert_eq!(reduction.reduced_source(), expected, "{case}");
}

#[cfg(rust_item_dependencies_patched)]
fn compile_and_run(
    input: &TestInput,
    options: &CompilationOptions,
    artifact_name: &str,
) -> std::process::Output {
    use std::process::Command;

    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("acceptance")
        .join("linked-programs");
    std::fs::create_dir_all(&directory).expect("the acceptance output directory must be writable");
    let source_path = directory.join(format!("{artifact_name}.rs"));
    std::fs::write(&source_path, &input.source).expect("the acceptance source must be writable");
    let executable = directory.join(format!("{artifact_name}{}", std::env::consts::EXE_SUFFIX));
    let mut compiler = Command::new(env!("RUST_ITEM_DEPENDENCIES_BUILD_RUSTC"));
    compiler
        .arg(source_path)
        .args(["--crate-name", "main", "--crate-type=bin"])
        .arg(format!("--edition={}", edition_name(input.edition)))
        .args(["--target", &input.target])
        .arg(format!(
            "-Copt-level={}",
            optimization_level_name(options.optimization_level())
        ));
    for cfg in options.cfgs() {
        compiler.arg(format!("--cfg=r#{cfg}"));
    }
    let compiled = compiler
        .args(["-Awarnings", "-o"])
        .arg(&executable)
        .output()
        .expect("the acceptance compiler must finish");
    assert!(
        compiled.status.success(),
        "linking {artifact_name} failed:\n{}",
        String::from_utf8_lossy(&compiled.stderr)
    );

    Command::new(executable)
        .output()
        .expect("the linked acceptance program must start")
}

#[cfg(rust_item_dependencies_patched)]
fn edition_name(edition: Edition) -> &'static str {
    match edition {
        Edition::Rust2015 => "2015",
        Edition::Rust2018 => "2018",
        Edition::Rust2021 => "2021",
        Edition::Rust2024 => "2024",
        unsupported => panic!("unsupported acceptance-test edition: {unsupported:?}"),
    }
}

#[cfg(rust_item_dependencies_patched)]
fn optimization_level_name(level: OptimizationLevel) -> &'static str {
    match level {
        OptimizationLevel::O0 => "0",
        OptimizationLevel::O1 => "1",
        OptimizationLevel::O2 => "2",
        OptimizationLevel::O3 => "3",
        OptimizationLevel::Size => "s",
        OptimizationLevel::SizeMin => "z",
        unsupported => panic!("unsupported acceptance-test optimization level: {unsupported:?}"),
    }
}

#[cfg(rust_item_dependencies_patched)]
struct TestInput {
    source: String,
    edition: Edition,
    target: String,
    input: SourceInput,
}

#[cfg(rust_item_dependencies_patched)]
impl TestInput {
    fn new(source: &str, target: &str, edition: Edition) -> Self {
        Self {
            source: source.to_owned(),
            edition,
            target: target.to_owned(),
            input: SourceInput::binary(source.to_owned(), edition, target),
        }
    }

    fn with_source(&self, source: &str) -> Self {
        Self::new(source, &self.target, self.edition)
    }
}

#[cfg(rust_item_dependencies_patched)]
impl std::ops::Deref for TestInput {
    type Target = SourceInput;

    fn deref(&self) -> &Self::Target {
        &self.input
    }
}

#[cfg(rust_item_dependencies_patched)]
fn input(source: &str, target: &str) -> TestInput {
    input_with_edition(source, target, Edition::Rust2024)
}

#[cfg(rust_item_dependencies_patched)]
fn input_with_edition(source: &str, target: &str, edition: Edition) -> TestInput {
    TestInput::new(source, target, edition)
}

#[cfg(rust_item_dependencies_patched)]
fn active_host_link_attribute() -> &'static str {
    if cfg!(target_os = "windows") {
        "#[cfg_attr(target_os = \"windows\", link(name = \"kernel32\"))]\n\n"
    } else {
        "\n#[cfg_attr(not(target_os = \"windows\"), link(name = \"c\"))]\n"
    }
}

#[cfg(rust_item_dependencies_patched)]
fn host_target() -> String {
    let output = std::process::Command::new(env!("RUST_ITEM_DEPENDENCIES_BUILD_RUSTC"))
        .arg("-Vv")
        .output()
        .expect("rustc -Vv must start");
    assert!(output.status.success());
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("host: "))
        .unwrap()
        .to_owned()
}

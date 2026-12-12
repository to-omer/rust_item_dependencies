#[cfg(rust_item_dependencies_patched)]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(rust_item_dependencies_patched)]
use rustc_hir::{ItemKind, Node};
#[cfg(rust_item_dependencies_patched)]
use rustc_interface::interface::Compiler;
#[cfg(rust_item_dependencies_patched)]
use rustc_middle::ty::{
    MacroDeclarativeExpansion, MacroInputTokenRange, MacroOutputTokenOrigin,
    MacroTranscriberComponentKind, TyCtxt,
};

#[cfg(rust_item_dependencies_patched)]
use crate::macro_output::{MacroOutputRange, ValidatedDeclarativeOutputMeaning};
#[cfg(rust_item_dependencies_patched)]
use crate::source::syntax::{ParserToken, ParserTokenRewriteGuard, tokenize_parser_tokens};
#[cfg(any(rust_item_dependencies_patched, test))]
use crate::source::{ByteRange, SourceError};
#[cfg(rust_item_dependencies_patched)]
use crate::source::{SourceInventory, SourceUnitId, WrittenUnitKind, original_span_range};

#[cfg(rust_item_dependencies_patched)]
use super::capture::{TemplateCaptureObservation, capture_observation_for_expansion};

#[cfg(rust_item_dependencies_patched)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct TemplateCandidate {
    pub(super) rule: SourceUnitId,
    pub(super) range: ByteRange,
    pub(super) kind: WrittenUnitKind,
}

#[cfg(rust_item_dependencies_patched)]
struct TemplateProjection {
    range: ByteRange,
    output: MacroOutputRange,
    kind: WrittenUnitKind,
}

#[cfg(rust_item_dependencies_patched)]
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct RepetitionDrivers {
    pub(super) by_matcher: BTreeMap<usize, Vec<ByteRange>>,
    pub(super) requires_iteration: bool,
}

#[cfg(rust_item_dependencies_patched)]
pub(super) struct TemplateExpansionCandidates {
    pub(super) candidates: Vec<TemplateCandidate>,
    pub(super) repetition_drivers: BTreeMap<ByteRange, RepetitionDrivers>,
    pub(super) blocked_template_ranges: Vec<ByteRange>,
    pub(super) captures: Option<TemplateCaptureObservation>,
    pub(super) protected_inputs: Vec<MacroInputTokenRange>,
}

#[cfg(rust_item_dependencies_patched)]
pub(super) fn crosses_repetition_boundary(
    validated: ValidatedDeclarativeOutputMeaning<'_>,
) -> bool {
    // The terminator or name of a statement macro can come from a different
    // repetition than the rest of the call. Removing just that input could
    // leave a different expression (e.g. `$($name)?!(expr)` becomes `!(expr)`).
    // A forwarded token stream may span iterations of the same repetition.
    let expansion = validated.observation();
    validated.children().iter().any(|child| {
        let range = child.output();
        let tokens = &expansion.output_tokens[range.start as usize..range.end as usize];
        let (Some(first), Some(last)) = (tokens.first(), tokens.last()) else {
            return true;
        };
        first
            .iterations
            .last()
            .map(|iteration| iteration.repetition_component)
            != last
                .iterations
                .last()
                .map(|iteration| iteration.repetition_component)
    })
}

#[cfg(rust_item_dependencies_patched)]
pub(super) fn template_candidates_for_expansion(
    compiler: &Compiler,
    tcx: TyCtxt<'_>,
    inventory: &SourceInventory,
    parser_tokens: &[ParserToken],
    rewrite_guard: &ParserTokenRewriteGuard<'_>,
    rule: SourceUnitId,
    validated: ValidatedDeclarativeOutputMeaning<'_>,
) -> Result<Option<TemplateExpansionCandidates>, SourceError> {
    let expansion = validated.observation();
    let parents = expansion
        .components
        .iter()
        .map(|component| component.parent)
        .collect::<Vec<_>>();
    let repetitions = expansion
        .components
        .iter()
        .map(|component| component.kind == MacroTranscriberComponentKind::Repetition)
        .collect::<Vec<_>>();
    let direct_repetition_outputs = expansion.output_tokens.iter().try_fold(
        vec![false; expansion.components.len()],
        |mut direct, origin| {
            if origin.component >= expansion.components.len() {
                return None;
            }
            if repetitions[origin.component] {
                direct[origin.component] = true;
            }
            Some(direct)
        },
    );
    let Some(direct_repetition_outputs) = direct_repetition_outputs else {
        return Ok(None);
    };
    let Some(repetition_output_closure) =
        component_flag_closure(&parents, &direct_repetition_outputs)
    else {
        return Ok(None);
    };
    let mut products = Vec::new();
    for definition in validated.definitions() {
        let kind = if tcx.def_kind(definition.definition()) == rustc_hir::def::DefKind::Use {
            match tcx.hir_node_by_def_id(definition.definition()) {
                Node::Item(item) if matches!(item.kind, ItemKind::Use(_)) => {
                    WrittenUnitKind::UseItem
                }
                Node::NestedUseTree(tree) => match tree.kind {
                    rustc_hir::UseKind::Nested { items } if !items.is_empty() => {
                        WrittenUnitKind::UseGroup
                    }
                    _ => WrittenUnitKind::UseLeaf,
                },
                _ => return Ok(None),
            }
        } else {
            WrittenUnitKind::NestedItem
        };
        products.push((definition.output(), kind));
    }
    for child in validated.children() {
        products.push((child.output(), WrittenUnitKind::NestedItem));
    }
    let mut use_branches = products
        .iter()
        .copied()
        .filter(|(_, kind)| matches!(kind, WrittenUnitKind::UseGroup | WrittenUnitKind::UseLeaf))
        .collect::<Vec<_>>();
    use_branches.sort_unstable_by_key(|(range, _)| (range.start, std::cmp::Reverse(range.end)));
    let discarded_outputs = validated.ledger().discarded_outputs();
    let mut output_ranges = products.clone();
    output_ranges.extend(
        discarded_outputs
            .iter()
            .copied()
            .map(|range| (range, WrittenUnitKind::NestedItem)),
    );

    let rule_range = inventory
        .units
        .get(rule.0 as usize)
        .filter(|unit| unit.id == rule && unit.kind == WrittenUnitKind::MacroRule)
        .ok_or(SourceError::InvalidInventory)?
        .full_range;
    let token_source_ranges = template_token_source_ranges(
        compiler,
        inventory,
        rule_range,
        expansion,
        &repetition_output_closure.ancestors,
        output_ranges.iter().map(|(range, _)| *range),
    )?;
    let token_ranges = TemplateTokenRangeIndex::new(&token_source_ranges)?;
    let repetition_ranges = expansion
        .components
        .iter()
        .zip(&repetitions)
        .filter(|(_, is_repetition)| **is_repetition)
        .filter_map(|(component, _)| {
            original_span_range(compiler, &inventory.offsets, component.span)
                .ok()
                .filter(|range| !range.is_empty() && rule_range.contains(*range))
        })
        .collect::<Vec<_>>();
    let protected_uses = products
        .iter()
        .filter_map(|&(range, kind)| {
            if kind != WrittenUnitKind::UseItem {
                return None;
            }
            let output = &expansion.output_tokens[range.start as usize..range.end as usize];
            let template = token_source_ranges[range.start as usize..range.end as usize]
                .iter()
                .filter_map(|&range| range)
                .reduce(|enclosing, range| ByteRange {
                    start: enclosing.start.min(range.start),
                    end: enclosing.end.max(range.end),
                });
            // Fixed item boundaries can coexist with zero or more repetitions
            // inside the item. A full item emitted in one repetition is already
            // protected by the independently observed invocation element.
            let has_inner_repetition = template.is_some_and(|item| {
                repetition_ranges
                    .iter()
                    .any(|repetition| item.contains(*repetition))
            });
            let mixed_iterations = output
                .iter()
                .skip(1)
                .any(|origin| origin.iterations != output[0].iterations);
            // A captured token in the shell supplies the syntax between
            // branches. Its spelling in the template is a metavariable.
            (has_inner_repetition
                || mixed_iterations
                || use_has_captured_separator(expansion, range, &use_branches, compiler, inventory))
            .then_some((range, template))
        })
        .collect::<Vec<_>>();
    let mut protected_inputs = protected_uses
        .iter()
        .flat_map(|(range, _)| {
            expansion.output_tokens[range.start as usize..range.end as usize]
                .iter()
                .flat_map(|token| {
                    token.input_contributors.iter().copied().chain(
                        token
                            .iterations
                            .iter()
                            .flat_map(|iteration| iteration.input_contributors.iter().copied()),
                    )
                })
        })
        .collect::<Vec<_>>();
    protected_inputs.sort_unstable_by_key(|input| (input.input_stream, input.start, input.end));
    protected_inputs.dedup();
    // A repeated branch can share its template spelling across many outputs,
    // and a captured token can supply a delimiter. In either case the written
    // and expanded comma lists cannot be edited as the same set of branches.
    let protected_use_ranges = protected_uses
        .iter()
        .filter_map(|&(_, template)| template)
        .collect::<Vec<_>>();
    output_ranges
        .retain(|&(output, _)| !protected_uses.iter().any(|(item, _)| item.contains(output)));
    let captures = if protected_uses.is_empty() {
        let ranges = output_ranges
            .iter()
            .map(|&(range, kind)| (range, kind != WrittenUnitKind::NestedItem))
            .collect::<Vec<_>>();
        capture_observation_for_expansion(
            compiler,
            inventory,
            parser_tokens,
            rewrite_guard,
            rule_range,
            expansion,
            &ranges,
        )?
    } else {
        None
    };
    let mut projected = output_ranges
        .into_iter()
        .filter_map(|(output, kind)| {
            token_ranges
                .source_range(output.start, output.end)
                .map(|range| TemplateProjection {
                    range,
                    output,
                    kind,
                })
        })
        .collect::<Vec<_>>();
    projected.sort_unstable_by_key(|candidate| {
        (
            candidate.range,
            candidate.output.start,
            std::cmp::Reverse(candidate.output.end),
        )
    });
    let mut candidates = BTreeMap::new();
    for occurrences in projected.chunk_by(|left, right| left.range == right.range) {
        let first = &occurrences[0];
        let kind = if occurrences
            .iter()
            .all(|candidate| candidate.kind == first.kind)
        {
            first.kind
        } else {
            // Several imports can share one spelling in the template, for
            // example a captured item or a captured list of branches.
            let end = occurrences
                .iter()
                .fold(first.output.end, |end, entry| end.max(entry.output.end));
            let output = MacroOutputRange {
                start: first.output.start,
                end,
            };
            if !occurrences.iter().all(|entry| {
                matches!(
                    entry.kind,
                    WrittenUnitKind::UseItem | WrittenUnitKind::UseGroup | WrittenUnitKind::UseLeaf
                )
            }) || !is_single_capture(expansion, output)
            {
                return Ok(None);
            }
            if occurrences
                .iter()
                .any(|entry| entry.kind == WrittenUnitKind::UseItem)
            {
                WrittenUnitKind::UseItem
            } else {
                WrittenUnitKind::UseLeaf
            }
        };
        candidates.insert(first.range, kind);
    }
    let mut blocked_template_ranges = protected_use_ranges;
    let mut repetition_drivers = BTreeMap::new();
    let mut drivers = BTreeMap::<usize, RepetitionDrivers>::new();
    // As in rustc's lockstep_iter_size, nested groups participate, but
    // bindings already fixed at an outer level cannot drive an inner one.
    // Use the template, including variables with zero output occurrences.
    let mut enclosing = Vec::new();
    for component in &expansion.components {
        if component.matcher_repetitions.is_empty() {
            continue;
        }
        enclosing.clear();
        let mut parent = component.parent;
        while let Some(index) = parent {
            if repetitions[index] {
                enclosing.push(index);
            }
            parent = parents[index];
        }
        let range = match original_span_range(compiler, &inventory.offsets, component.span) {
            Ok(range) if !range.is_empty() && rule_range.contains(range) => range,
            Ok(_) | Err(SourceError::InvalidSpan) => return Ok(None),
            Err(error) => return Err(error),
        };
        for (&index, &(_, matcher)) in enclosing.iter().rev().zip(&component.matcher_repetitions) {
            drivers
                .entry(index)
                .or_default()
                .by_matcher
                .entry(matcher)
                .or_default()
                .push(range);
        }
    }
    for (component, is_repetition) in repetitions.iter().copied().enumerate() {
        if !is_repetition {
            continue;
        }
        let range = match original_span_range(
            compiler,
            &inventory.offsets,
            expansion.components[component].span,
        ) {
            Ok(range) if !range.is_empty() && rule_range.contains(range) => range,
            Ok(_) | Err(SourceError::InvalidSpan) => return Ok(None),
            Err(error) => return Err(error),
        };
        let Some(mut group) = drivers.remove(&component) else {
            blocked_template_ranges.push(range);
            continue;
        };
        group.requires_iteration = expansion.components[component].requires_iteration;
        repetition_drivers.insert(range, group);
        if repetition_output_closure.descendants[component]
            || !rewrite_guard.deletion_preserves_identity(range)
            || blocked_template_ranges
                .iter()
                .any(|item| item.contains(range))
        {
            blocked_template_ranges.push(range);
            continue;
        }
        match candidates.entry(range) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(WrittenUnitKind::NestedItem);
            }
            std::collections::btree_map::Entry::Occupied(entry)
                if *entry.get() == WrittenUnitKind::NestedItem => {}
            std::collections::btree_map::Entry::Occupied(_) => return Ok(None),
        }
    }
    Ok(Some(TemplateExpansionCandidates {
        repetition_drivers,
        candidates: candidates
            .into_iter()
            .map(|(range, kind)| TemplateCandidate { rule, range, kind })
            .collect(),
        blocked_template_ranges,
        captures,
        protected_inputs,
    }))
}

#[cfg(rust_item_dependencies_patched)]
fn use_has_captured_separator(
    expansion: &MacroDeclarativeExpansion,
    item: MacroOutputRange,
    ordered_branches: &[(MacroOutputRange, WrittenUnitKind)],
    compiler: &Compiler,
    inventory: &SourceInventory,
) -> bool {
    let first = ordered_branches.partition_point(|(branch, _)| branch.start < item.start);
    let last = ordered_branches.partition_point(|(branch, _)| branch.start < item.end);
    let branches = &ordered_branches[first..last];
    let branch_starts = branches
        .iter()
        .map(|(branch, _)| expansion.output_tokens[branch.start as usize].component)
        .collect::<BTreeSet<_>>();
    let mut active = Vec::<MacroOutputRange>::new();
    let mut cursor = item.start;
    let has_captured = |start: u32, end: u32| {
        expansion.output_tokens[start as usize..end as usize]
            .iter()
            .any(|token| {
                // A capture that starts a branch can also supply its surrounding
                // list delimiters. It is one source unit for the existing edits.
                !branch_starts.contains(&token.component)
                    && capture_supplies_comma(expansion, token, compiler, inventory)
            })
    };
    let mut rest = branches;
    while let Some((&(branch, kind), remaining)) = rest.split_first() {
        rest = remaining;
        if branch.start >= item.end || !item.contains(branch) {
            break;
        }
        while active
            .last()
            .is_some_and(|parent| parent.end <= branch.start)
        {
            let parent = active.pop().expect("the end of the branch was checked");
            if has_captured(cursor, parent.end) {
                return true;
            }
            cursor = parent.end;
        }
        if has_captured(cursor, branch.start) {
            return true;
        }
        let whole_capture =
            kind == WrittenUnitKind::UseGroup && is_single_capture(expansion, branch);
        if kind == WrittenUnitKind::UseLeaf || whole_capture {
            cursor = branch.end;
            rest = &rest[rest.partition_point(|(next, _)| next.start < branch.end)..];
        } else {
            cursor = branch.start;
            active.push(branch);
        }
    }
    // Leaf paths and aliases can contain metavariables. They are part of the
    // branch's own text, not syntax that joins branches.
    has_captured(cursor, item.end)
}

#[cfg(rust_item_dependencies_patched)]
fn is_single_capture(expansion: &MacroDeclarativeExpansion, output: MacroOutputRange) -> bool {
    let tokens = &expansion.output_tokens[output.start as usize..output.end as usize];
    let component = tokens[0].component;
    expansion.components[component].kind == MacroTranscriberComponentKind::MetaVar
        && tokens.iter().all(|token| token.component == component)
}

#[cfg(rust_item_dependencies_patched)]
fn capture_supplies_comma(
    expansion: &MacroDeclarativeExpansion,
    token: &MacroOutputTokenOrigin,
    compiler: &Compiler,
    inventory: &SourceInventory,
) -> bool {
    token.input_contributors.iter().any(|input| {
        let source_tokens = expansion
            .matcher
            .as_ref()
            .and_then(|matcher| matcher.input_streams.get(input.input_stream as usize))
            .and_then(|stream| stream.tokens.get(input.start as usize..input.end as usize));
        source_tokens.is_none_or(|tokens| {
            tokens.iter().any(|&span| {
                original_span_range(compiler, &inventory.offsets, span)
                    .ok()
                    .and_then(|range| {
                        inventory
                            .original
                            .get(range.start as usize..range.end as usize)
                    })
                    .and_then(|source| tokenize_parser_tokens(source).ok())
                    .is_none_or(|spelling| spelling.iter().any(|token| token.text == ","))
            })
        })
    })
}

#[cfg(any(rust_item_dependencies_patched, test))]
pub(super) struct ComponentFlagClosure {
    pub(super) ancestors: Vec<bool>,
    pub(super) descendants: Vec<bool>,
}

#[cfg(any(rust_item_dependencies_patched, test))]
pub(super) fn component_flag_closure(
    parents: &[Option<usize>],
    marked: &[bool],
) -> Option<ComponentFlagClosure> {
    if parents.len() != marked.len() {
        return None;
    }
    // 0 is unseen, 1 is on the current parent chain, and 2 is known to reach
    // a root. Resolve the forest once and reuse its parent-before-child order
    // for the reverse descendant closure.
    let mut states = vec![0_u8; parents.len()];
    let mut ancestors = vec![false; parents.len()];
    let mut resolved = Vec::with_capacity(parents.len());
    for start in 0..parents.len() {
        if states[start] == 2 {
            continue;
        }
        let mut path = Vec::new();
        let mut current = Some(start);
        let inherited = loop {
            let Some(index) = current else {
                break false;
            };
            if index >= parents.len() {
                return None;
            }
            match states[index] {
                0 => {
                    states[index] = 1;
                    path.push(index);
                    current = parents[index];
                }
                1 => return None,
                2 => break ancestors[index],
                _ => unreachable!("component traversal state is internal"),
            }
        };
        let mut inherited = inherited;
        for index in path.into_iter().rev() {
            inherited |= marked[index];
            ancestors[index] = inherited;
            states[index] = 2;
            resolved.push(index);
        }
    }
    let mut descendants = marked.to_vec();
    for index in resolved.into_iter().rev() {
        if descendants[index]
            && let Some(parent) = parents[index]
        {
            descendants[parent] = true;
        }
    }
    Some(ComponentFlagClosure {
        ancestors,
        descendants,
    })
}

#[cfg(rust_item_dependencies_patched)]
pub(super) fn blocked_range_index(
    ranges: impl IntoIterator<Item = (SourceUnitId, ByteRange)>,
) -> Result<BTreeMap<SourceUnitId, Vec<ByteRange>>, SourceError> {
    let mut by_rule = BTreeMap::<SourceUnitId, Vec<ByteRange>>::new();
    for (rule, range) in ranges {
        if range.is_empty() {
            return Err(SourceError::IncompleteDeclarativeMacroObservation);
        }
        by_rule.entry(rule).or_default().push(range);
    }
    for ranges in by_rule.values_mut() {
        ranges.sort_by_key(|range| (range.start, std::cmp::Reverse(range.end)));
        let mut outermost = Vec::<ByteRange>::with_capacity(ranges.len());
        for range in ranges.drain(..) {
            if outermost.last().is_some_and(|outer| outer.contains(range)) {
                continue;
            }
            if outermost
                .last()
                .is_some_and(|previous| previous.end > range.start)
            {
                return Err(SourceError::IncompleteDeclarativeMacroObservation);
            }
            outermost.push(range);
        }
        *ranges = outermost;
    }
    Ok(by_rule)
}

#[cfg(rust_item_dependencies_patched)]
pub(super) fn range_index_contains(
    index: &BTreeMap<SourceUnitId, Vec<ByteRange>>,
    rule: SourceUnitId,
    range: ByteRange,
) -> bool {
    let Some(ranges) = index.get(&rule) else {
        return false;
    };
    let end = ranges.partition_point(|candidate| candidate.start <= range.start);
    end > 0 && ranges[end - 1].contains(range)
}

#[cfg(test)]
pub(super) fn component_repetition_ancestors(
    parents: &[Option<usize>],
    repetitions: &[bool],
) -> Option<Vec<bool>> {
    component_flag_closure(parents, repetitions).map(|closure| closure.ancestors)
}

#[cfg(any(rust_item_dependencies_patched, test))]
pub(super) struct TemplateTokenRangeIndex {
    token_count: u32,
    leaf_count: usize,
    invalid_prefix: Vec<u32>,
    minimum_starts: Vec<u32>,
    maximum_ends: Vec<u32>,
}

#[cfg(any(rust_item_dependencies_patched, test))]
impl TemplateTokenRangeIndex {
    pub(super) fn new(ranges: &[Option<ByteRange>]) -> Result<Self, SourceError> {
        let token_count = u32::try_from(ranges.len()).map_err(|_| SourceError::SourceTooLarge)?;
        let leaf_count = ranges
            .len()
            .max(1)
            .checked_next_power_of_two()
            .ok_or(SourceError::SourceTooLarge)?;
        let tree_len = leaf_count
            .checked_mul(2)
            .ok_or(SourceError::SourceTooLarge)?;
        let mut minimum_starts = vec![u32::MAX; tree_len];
        let mut maximum_ends = vec![0; tree_len];
        let mut invalid_prefix = Vec::with_capacity(ranges.len() + 1);
        invalid_prefix.push(0_u32);
        for (index, range) in ranges.iter().enumerate() {
            let valid = range.filter(|range| !range.is_empty());
            invalid_prefix.push(
                invalid_prefix[index]
                    .checked_add(valid.is_none() as u32)
                    .ok_or(SourceError::SourceTooLarge)?,
            );
            if let Some(range) = valid {
                minimum_starts[leaf_count + index] = range.start;
                maximum_ends[leaf_count + index] = range.end;
            }
        }
        for index in (1..leaf_count).rev() {
            minimum_starts[index] = minimum_starts[index * 2].min(minimum_starts[index * 2 + 1]);
            maximum_ends[index] = maximum_ends[index * 2].max(maximum_ends[index * 2 + 1]);
        }
        Ok(Self {
            token_count,
            leaf_count,
            invalid_prefix,
            minimum_starts,
            maximum_ends,
        })
    }

    pub(super) fn source_range(&self, start: u32, end: u32) -> Option<ByteRange> {
        if start >= end
            || end > self.token_count
            || self.invalid_prefix[end as usize] != self.invalid_prefix[start as usize]
        {
            return None;
        }
        let mut left = self.leaf_count + start as usize;
        let mut right = self.leaf_count + end as usize;
        let mut minimum_start = u32::MAX;
        let mut maximum_end = 0;
        while left < right {
            if left % 2 == 1 {
                minimum_start = minimum_start.min(self.minimum_starts[left]);
                maximum_end = maximum_end.max(self.maximum_ends[left]);
                left += 1;
            }
            if right % 2 == 1 {
                right -= 1;
                minimum_start = minimum_start.min(self.minimum_starts[right]);
                maximum_end = maximum_end.max(self.maximum_ends[right]);
            }
            left /= 2;
            right /= 2;
        }
        (minimum_start < maximum_end).then_some(ByteRange {
            start: minimum_start,
            end: maximum_end,
        })
    }
}

#[cfg(rust_item_dependencies_patched)]
fn template_token_source_ranges(
    compiler: &Compiler,
    inventory: &SourceInventory,
    rule_range: ByteRange,
    expansion: &MacroDeclarativeExpansion,
    blocked_components: &[bool],
    product_ranges: impl Iterator<Item = MacroOutputRange>,
) -> Result<Vec<Option<ByteRange>>, SourceError> {
    let mut coverage_delta = vec![0_i64; expansion.output_tokens.len() + 1];
    for range in product_ranges {
        coverage_delta[range.start as usize] += 1;
        coverage_delta[range.end as usize] -= 1;
    }
    let mut coverage = 0_i64;
    expansion
        .output_tokens
        .iter()
        .enumerate()
        .map(|(index, origin)| {
            coverage += coverage_delta[index];
            if coverage == 0 {
                return Ok(None);
            }
            if blocked_components
                .get(origin.component)
                .copied()
                .unwrap_or(true)
            {
                return Ok(None);
            }
            let component = &expansion.components[origin.component];
            match original_span_range(compiler, &inventory.offsets, component.span) {
                Ok(range) if !range.is_empty() && rule_range.contains(range) => Ok(Some(range)),
                Ok(_) | Err(SourceError::InvalidSpan) => Ok(None),
                Err(error) => Err(error),
            }
        })
        .collect()
}

#[cfg(rust_item_dependencies_patched)]
pub(super) type ClassifiedTemplate = (TemplateCandidate, Option<ByteRange>);

#[cfg(rust_item_dependencies_patched)]
pub(super) fn classify_template_candidates(
    candidates: &BTreeSet<TemplateCandidate>,
) -> (Vec<ClassifiedTemplate>, BTreeSet<SourceUnitId>) {
    let mut candidates = candidates.iter().copied().collect::<Vec<_>>();
    candidates.sort_unstable_by_key(|candidate| {
        (
            candidate.rule,
            candidate.range.start,
            std::cmp::Reverse(candidate.range.end),
        )
    });

    let mut layout = Vec::new();
    let mut unsplittable = BTreeSet::new();
    for rule in candidates.chunk_by(|left, right| left.rule == right.rule) {
        if let Some(entries) = classify_rule_templates(rule) {
            layout.extend(entries);
        } else {
            unsplittable.insert(rule[0].rule);
        }
    }
    (layout, unsplittable)
}

#[cfg(rust_item_dependencies_patched)]
fn classify_rule_templates(candidates: &[TemplateCandidate]) -> Option<Vec<ClassifiedTemplate>> {
    let mut parents = vec![None; candidates.len()];
    let mut stack = Vec::<usize>::new();
    for (index, candidate) in candidates.iter().enumerate() {
        while let Some(&ancestor) = stack.last() {
            if candidates[ancestor].range.end <= candidate.range.start {
                stack.pop();
            } else {
                break;
            }
        }
        if let Some(&parent) = stack.last() {
            let enclosing = candidates[parent].range;
            if enclosing == candidate.range || !enclosing.contains(candidate.range) {
                // Valid outputs may project onto partially overlapping text,
                // e.g. an item beginning inside a repeated attribute.
                return None;
            }
            parents[index] = Some(parent);
        }
        stack.push(index);
    }

    for (candidate, parent) in candidates.iter().zip(&parents) {
        if matches!(
            candidate.kind,
            WrittenUnitKind::UseGroup | WrittenUnitKind::UseLeaf
        ) && !parent.is_some_and(|parent| {
            matches!(
                candidates[parent].kind,
                WrittenUnitKind::UseItem | WrittenUnitKind::UseGroup
            )
        }) {
            return None;
        }
    }

    Some(
        candidates
            .iter()
            .enumerate()
            .map(|(index, candidate)| {
                (
                    *candidate,
                    parents[index].map(|parent| candidates[parent].range),
                )
            })
            .collect(),
    )
}

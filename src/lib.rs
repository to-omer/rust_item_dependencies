#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_crate_store;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_expand;
extern crate rustc_feature;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_lexer;
extern crate rustc_middle;
extern crate rustc_parse;
extern crate rustc_serialize;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_structures;
extern crate rustc_target;

mod api;
#[allow(dead_code)]
pub(crate) mod artifact;
#[allow(dead_code)]
pub(crate) mod compiler_terms;
#[allow(dead_code)]
pub(crate) mod definitions;
#[allow(dead_code)]
pub(crate) mod dependency_graph;
#[allow(dead_code)]
pub(crate) mod digest;
#[allow(dead_code)]
pub mod error;
#[allow(dead_code)]
pub(crate) mod expansions;
#[allow(dead_code)]
pub(crate) mod external;
#[allow(dead_code)]
pub(crate) mod graph;
#[allow(dead_code)]
pub(crate) mod input;
mod invocation;
#[allow(dead_code)]
pub(crate) mod macro_output;
#[allow(dead_code)]
pub(crate) mod monomorphization;
#[allow(dead_code)]
pub(crate) mod retention;
#[allow(dead_code)]
pub(crate) mod rewrite;
#[allow(dead_code)]
pub(crate) mod selection;
#[allow(dead_code)]
pub(crate) mod snapshot;
#[allow(dead_code)]
pub(crate) mod source;
pub(crate) mod target_libraries;

pub use api::{
    Analyzer, CompilationOptions, Edition, EntryPoint, OptimizationLevel, Reduction, SourceInput,
};
pub use error::{AnalysisError, EntryPointError, UnsupportedReason};
pub use invocation::CompilerInvocation;
pub use source::ByteRange;

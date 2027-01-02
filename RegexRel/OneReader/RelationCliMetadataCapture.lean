import RegexRel.OneReader.ReportBackendMetadata

/-! Forward-oriented metadata wrappers: original pinned dynamic dispatch
against the actual underlying AutomataBackend, no report-model callbacks. -/
namespace RegexRel.OneReader.RelationCliMetadata
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def nameCapture : Capture := ⟨8599,8604,
  "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::name(_1: &OrientedBackend<'_>) -> &str {",
  [(["_2 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_0 = <dyn RelationBackend as RelationBackend>::name(copy _2) -> [return: bb1, unwind unreachable];"),
   ([], "return;")]⟩
def versionCapture : Capture := ⟨8614,8619,
  "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::version(_1: &OrientedBackend<'_>) -> &str {",
  [(["_2 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_0 = <dyn RelationBackend as RelationBackend>::version(copy _2) -> [return: bb1, unwind unreachable];"),
   ([], "return;")]⟩
def orientationCapture : Capture := ⟨8629,8635,
  "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::orientation(_1: &OrientedBackend<'_>) -> &str {",
  [(["_2 = discriminant(((*_1).1: analysis::Orientation));"], "switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"),
   ([], "unreachable;"),
   (["_0 = const \"auto\";"], "goto -> bb5;"),
   (["_0 = const \"reversed\";"], "goto -> bb5;"),
   (["_3 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_0 = <dyn RelationBackend as RelationBackend>::orientation(copy _3) -> [return: bb5, unwind unreachable];"),
   ([], "return;")]⟩
def witnessOrderCapture : Capture := ⟨8703,8718,
  "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::witness_order(_1: &OrientedBackend<'_>) -> &str {",
  [(["_2 = discriminant(((*_1).1: analysis::Orientation));"], "switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"),
   ([], "unreachable;"),
   (["_8 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_5 = <dyn RelationBackend as RelationBackend>::witness_order(copy _8) -> [return: bb5, unwind unreachable];"),
   (["_9 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_0 = <dyn RelationBackend as RelationBackend>::reversed_witness_order(copy _9) -> [return: bb10, unwind unreachable];"),
   (["_10 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_0 = <dyn RelationBackend as RelationBackend>::witness_order(copy _10) -> [return: bb10, unwind unreachable];"),
   (["_4 = &_5;", "_11 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_7 = <dyn RelationBackend as RelationBackend>::reversed_witness_order(copy _11) -> [return: bb6, unwind unreachable];"),
   (["_6 = &_7;"], "_3 = <&str as PartialEq>::eq(move _4, move _6) -> [return: bb7, unwind unreachable];"),
   ([], "switchInt(move _3) -> [0: bb9, otherwise: bb8];"),
   (["_12 = no_retag copy ((*_1).0: &dyn analysis::RelationBackend);"], "_0 = <dyn RelationBackend as RelationBackend>::witness_order(copy _12) -> [return: bb10, unwind unreachable];"),
   (["_0 = const \"shortest_codepoint_length_then_orientation_specific_tie_break\";"], "goto -> bb10;"),
   ([], "return;")]⟩

end RegexRel.OneReader.RelationCliMetadata

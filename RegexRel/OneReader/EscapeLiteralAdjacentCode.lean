import RegexRel.OneReader.ParserGroupCode

namespace RegexRel.OneReader.EscapeLiteralAdjacentCode
open LinkedBodies (Capture)
open ParserGroupCode (Body)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def anyCapture : Capture := ⟨29880, 29895, "fn charset::<impl at src/charset.rs:26:1: 26:13>::any(_1: Alphabet, _2: bool) -> CharSet {", [
  ([], "_5 = Alphabet::scalar_intervals(copy _1) -> [return: bb1, unwind unreachable];"),
  ([], "_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"),
  ([], "_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"),
  ([], "switchInt(copy _2) -> [0: bb4, otherwise: bb8];"),
  (["_7 = &_3;"], "_9 = CharSet::singleton(const '\\n') -> [return: bb5, unwind unreachable];"),
  (["_8 = &_9;"], "_6 = CharSet::subtract(move _7, copy _8) -> [return: bb6, unwind unreachable];"),
  ([], "drop(_3) -> [return: bb7, unwind unreachable];"),
  (["_3 = move _6;"], "drop(_9) -> [return: bb8, unwind unreachable];"),
  (["_0 = move _3;"], "return;")]⟩
def anyHeader : Array String := #[
  "    debug alphabet => _1;",
  "    debug dot_matches_newline => _2;",
  "    let mut _0: charset::CharSet;",
  "    let mut _3: charset::CharSet;",
  "    let mut _4: std::vec::Vec<charset::Interval>;",
  "    let _5: &[charset::Interval];",
  "    let mut _6: charset::CharSet;",
  "    let mut _7: &charset::CharSet;",
  "    let _8: &charset::CharSet;",
  "    let _9: charset::CharSet;",
  "    scope 1 {",
  "        debug result => _3;",
  "    }",
  ""]
def anyTypes : List (Nat × String) := [(0, "charset::CharSet"), (1, "Alphabet"), (2, "bool"), (3, "charset::CharSet"), (4, "std::vec::Vec<charset::Interval>"), (5, "&[charset::Interval]"), (6, "charset::CharSet"), (7, "&charset::CharSet"), (8, "&charset::CharSet"), (9, "charset::CharSet")]
def anyBody : Body := ⟨anyCapture, anyHeader, anyTypes⟩
def anyRead := anyBody.lower

def cloneCapture : Capture := ⟨29194, 29200, "fn charset::<impl at src/charset.rs:21:10: 21:15>::clone(_1: &CharSet) -> CharSet {", [
  (["_3 = &((*_1).0: std::vec::Vec<charset::Interval>);"], "_2 = <Vec<Interval> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"),
  (["_0 = CharSet { intervals: move _2 };"], "return;")]⟩
def cloneHeader : Array String := #[
  "    debug self => _1;",
  "    let mut _0: charset::CharSet;",
  "    let mut _2: std::vec::Vec<charset::Interval>;",
  "    let _3: &std::vec::Vec<charset::Interval>;",
  ""]
def cloneTypes : List (Nat × String) := [(0, "charset::CharSet"), (1, "&CharSet"), (2, "std::vec::Vec<charset::Interval>"), (3, "&std::vec::Vec<charset::Interval>")]
def cloneBody : Body := ⟨cloneCapture, cloneHeader, cloneTypes⟩
def cloneRead := cloneBody.lower

end RegexRel.OneReader.EscapeLiteralAdjacentCode

namespace RegexRel.OneReader.EscapeLiteralAdjacentCode
def anyCode : List Code :=
  [⟨[],.call ⟨5,[]⟩ "Alphabet::scalar_intervals" [.at ⟨1,[]⟩] 1⟩,
   ⟨[],.call ⟨4,[]⟩ "std::slice::<impl [Interval]>::to_vec" [.at ⟨5,[]⟩] 2⟩,
   ⟨[],.call ⟨3,[]⟩ "CharSet::from_u32_intervals" [.at ⟨4,[]⟩] 3⟩,
   ⟨[],.switch (.at ⟨2,[]⟩) [(0,4)] (some 8)⟩,
   ⟨[(⟨7,[]⟩,.ref ⟨3,[]⟩)],.call ⟨9,[]⟩ "CharSet::singleton" [.char '\n'] 5⟩,
   ⟨[(⟨8,[]⟩,.ref ⟨9,[]⟩)],.call ⟨6,[]⟩ "CharSet::subtract" [.at ⟨7,[]⟩,.at ⟨8,[]⟩] 6⟩,
   ⟨[],.drop ⟨3,[]⟩ 7⟩,
   ⟨[(⟨3,[]⟩,.use (.at ⟨6,[]⟩))],.drop ⟨9,[]⟩ 8⟩,
   ⟨[(⟨0,[]⟩,.use (.at ⟨3,[]⟩))],.ret⟩]

def cloneCode : List Code :=
  [⟨[(⟨3,[]⟩,.ref ⟨1,[.deref,.field 0]⟩)],.call ⟨2,[]⟩ "<Vec<Interval> as Clone>::clone" [.at ⟨3,[]⟩] 1⟩,
   ⟨[(⟨0,[]⟩,.make "CharSet" [.at ⟨2,[]⟩])],.ret⟩]

def anyCheck (img : Array String) := anyBody.check img && decide (anyRead = some anyCode)
def cloneCheck (img : Array String) := cloneBody.check img && decide (cloneRead = some cloneCode)

theorem anyLowered {img} (ok : anyCheck img = true) : anyRead = some anyCode :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
theorem cloneLowered {img} (ok : cloneCheck img = true) : cloneRead = some cloneCode :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
end RegexRel.OneReader.EscapeLiteralAdjacentCode

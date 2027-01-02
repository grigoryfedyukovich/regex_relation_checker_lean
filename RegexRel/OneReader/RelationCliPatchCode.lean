import RegexRel.OneReader.RelationCliPatchCapture

namespace RegexRel.OneReader.RelationCliPatch
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def localTypes (n : Nat) : Option String := if n = 37 || n = 46 then some "usize" else none
def patchCode : List Code := [{ body := [({ base := 9, path := [] }, Rhs.ref { base := 2, path := [] }), ({ base := 10, path := [] }, Rhs.ref { base := 3, path := [] }), ({ base := 8, path := [] }, Rhs.make "" [Arg.at { base := 9, path := [] }, Arg.at { base := 10, path := [] }]), ({ base := 51, path := [] }, Rhs.use (Arg.at { base := 8, path := [Step.field 0] }))], last := End.call { base := 12, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<&str>" [Arg.at { base := 51, path := [] }] 1 },
  { body :=[({ base := 52, path := [] }, Rhs.use (Arg.at { base := 8, path := [Step.field 1] }))], last := End.call { base := 13, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<u128>" [Arg.at { base := 52, path := [] }] 2 },
  { body :=[({ base := 11, path := [] }, Rhs.make "[]" [Arg.at { base := 12, path := [] }, Arg.at { base := 13, path := [] }]), ({ base := 14, path := [] }, Rhs.use (Arg.str "b\"\\x01\\\"\\xc0\\x03\\\": \\xc0\\x00")), ({ base := 15, path := [] }, Rhs.ref { base := 11, path := [] })], last := End.call { base := 7, path := [] } "Arguments::<'_>::new::<9, 2>" [Arg.at { base := 14, path := [] }, Arg.at { base := 15, path := [] }] 3 },
  { body :=[], last := End.call { base := 6, path := [] } "format" [Arg.at { base := 7, path := [] }] 4 },
  { body :=[], last := End.call { base := 5, path := [] } "must_use::<std::string::String>" [Arg.at { base := 6, path := [] }] 5 },
  { body :=[({ base := 20, path := [] }, Rhs.ref { base := 2, path := [] }), ({ base := 21, path := [] }, Rhs.ref { base := 4, path := [] }), ({ base := 19, path := [] }, Rhs.make "" [Arg.at { base := 20, path := [] }, Arg.at { base := 21, path := [] }]), ({ base := 53, path := [] }, Rhs.use (Arg.at { base := 19, path := [Step.field 0] }))], last := End.call { base := 23, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<&str>" [Arg.at { base := 53, path := [] }] 6 },
  { body :=[({ base := 54, path := [] }, Rhs.use (Arg.at { base := 19, path := [Step.field 1] }))], last := End.call { base := 24, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<u128>" [Arg.at { base := 54, path := [] }] 7 },
  { body :=[({ base := 22, path := [] }, Rhs.make "[]" [Arg.at { base := 23, path := [] }, Arg.at { base := 24, path := [] }]), ({ base := 25, path := [] }, Rhs.use (Arg.str "b\"\\x01\\\"\\xc0\\x03\\\": \\xc0\\x00")), ({ base := 26, path := [] }, Rhs.ref { base := 22, path := [] })], last := End.call { base := 18, path := [] } "Arguments::<'_>::new::<9, 2>" [Arg.at { base := 25, path := [] }, Arg.at { base := 26, path := [] }] 8 },
  { body :=[], last := End.call { base := 17, path := [] } "format" [Arg.at { base := 18, path := [] }] 9 },
  { body :=[], last := End.call { base := 16, path := [] } "must_use::<std::string::String>" [Arg.at { base := 17, path := [] }] 10 },
  { body :=[({ base := 40, path := [] }, Rhs.ref { base := 1, path := [Step.deref] })], last := End.call { base := 39, path := [] } "<std::string::String as Deref>::deref" [Arg.at { base := 40, path := [] }] 15 },
  { body :=[({ base := 33, path := [] }, Rhs.make "[]" [Arg.at { base := 34, path := [] }]), ({ base := 35, path := [] }, Rhs.use (Arg.str "b\"2internal error while finalizing JSON timing field \\xc0\\x00")), ({ base := 36, path := [] }, Rhs.ref { base := 33, path := [] })], last := End.call { base := 30, path := [] } "Arguments::<'_>::new::<53, 1>" [Arg.at { base := 35, path := [] }, Arg.at { base := 36, path := [] }] 12 },
  { body :=[], last := End.call { base := 29, path := [] } "format" [Arg.at { base := 30, path := [] }] 13 },
  { body :=[], last := End.call { base := 28, path := [] } "must_use::<std::string::String>" [Arg.at { base := 29, path := [] }] 14 },
  { body :=[({ base := 27, path := [] }, Rhs.make "" [Arg.named "INTERNAL_ERROR_EXIT", Arg.at { base := 28, path := [] }]), ({ base := 0, path := [] }, Rhs.make "Err" [Arg.at { base := 27, path := [] }])], last := End.drop { base := 16, path := [] } 24 },
  { body :=[({ base := 41, path := [] }, Rhs.ref { base := 5, path := [] })], last := End.call { base := 38, path := [] } "core::str::<impl str>::find::<&std::string::String>" [Arg.at { base := 39, path := [] }, Arg.at { base := 41, path := [] }] 16 },
  { body :=[({ base := 42, path := [] }, Rhs.disc { base := 38, path := [] })], last := End.switch (Arg.at { base := 42, path := [] }) [(1, 17), (0, 18)] (some 26) },
  { body :=[({ base := 37, path := [] }, Rhs.use (Arg.at { base := 38, path := [Step.variant "Some", Step.field 0] })), ({ base := 47, path := [] }, Rhs.ref { base := 5, path := [] })], last := End.call { base := 46, path := [] } "std::string::String::len" [Arg.at { base := 47, path := [] }] 19 },
  { body :=[({ base := 32, path := [] }, Rhs.ref { base := 2, path := [] }), ({ base := 31, path := [] }, Rhs.make "," [Arg.at { base := 32, path := [] }]), ({ base := 55, path := [] }, Rhs.use (Arg.at { base := 31, path := [Step.field 0] }))], last := End.call { base := 34, path := [] } "core::fmt::rt::Argument::<'_>::new_debug::<&str>" [Arg.at { base := 55, path := [] }] 11 },
  { body :=[({ base := 48, path := [] }, Rhs.wordOp "AddWithOverflow" 64 (Arg.at { base := 37, path := [] }) (Arg.at { base := 46, path := [] }))], last := End.check false (Arg.at { base := 48, path := [Step.field 1] }) 20 },
  { body :=[({ base := 45, path := [] }, Rhs.use (Arg.at { base := 48, path := [Step.field 0] })), ({ base := 44, path := [] }, Rhs.make "Range" [Arg.at { base := 37, path := [] }, Arg.at { base := 45, path := [] }]), ({ base := 50, path := [] }, Rhs.ref { base := 16, path := [] })], last := End.call { base := 49, path := [] } "<std::string::String as Deref>::deref" [Arg.at { base := 50, path := [] }] 21 },
  { body :=[], last := End.call { base := 43, path := [] } "std::string::String::replace_range::<std::ops::Range<usize>>" [Arg.at { base := 1, path := [] }, Arg.at { base := 44, path := [] }, Arg.at { base := 49, path := [] }] 22 },
  { body :=[({ base := 0, path := [] }, Rhs.make "Ok" [Arg.unit])], last := End.drop { base := 16, path := [] } 23 },
  { body :=[], last := End.drop { base := 5, path := [] } 25 },
  { body :=[], last := End.drop { base := 5, path := [] } 25 },
  { body :=[], last := End.ret },
  { body :=[], last := End.stop }]
def check (cli : Array String) : Bool :=
  patchCapture.check cli &&
  (cli[18876-1]? == some "            let _37: usize;") &&
  (cli[18859-1]? == some "    let mut _46: usize;") &&
  decide (compileTyped localTypes patchCapture.text = some patchCode)

#guard decide (compileTyped localTypes patchCapture.text = some patchCode)

theorem compiled {cli} (gate : check cli = true) : compileTyped localTypes patchCapture.text = some patchCode := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at gate
  exact gate.2

end RegexRel.OneReader.RelationCliPatch

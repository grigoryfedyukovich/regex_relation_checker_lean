module

public import RegexRel.MatchRelA4BaseReportRuntime

@[expose] public section
namespace RegexRel.MatchRelA4Unsupported

open MatchRelA4BaseReport (Block)

structure RejectGate where
  reportUnsupported : Bool
  diagnosticInput : String

structure FrontendImage where
  startField : Nat
  endField : Nat
  fallback : String

-- Pinned library MIR SHA-256 415a276cf0046ed99c85d227a07698430ec788b53f1d6e26cce1ce9931dd91be

def pinnedUnsupported : List Block := [
  ⟨[], .call 9 .name [.reg 6] 1⟩,
  ⟨[], .call 8 .own [.reg 9] 2⟩,
  ⟨[], .call 11 .version [.reg 6] 3⟩,
  ⟨[], .call 10 .own [.reg 11] 4⟩,
  ⟨[], .call 13 .orientation [.reg 6] 5⟩,
  ⟨[], .call 12 .own [.reg 13] 6⟩,
  ⟨[.read 14 (.literal .absent), .aggregate 7 [.reg 8, .reg 10, .reg 12, .reg 14], .read 15 (.literal (.status .unsupported)), .read 16 (.literal .absent), .read 19 (.literal (.text "RR_UNSUPPORTED"))], .call 18 .own [.reg 19] 7⟩,
  ⟨[.read 21 (.field 3 1)], .call 20 .own [.reg 21] 8⟩,
  ⟨[], .call 23 .own [.reg 2] 9⟩,
  ⟨[.aggregate 22 [.reg 23], .aggregate 24 [.reg 3]], .call 25 .assumptions [.reg 4] 10⟩,
  ⟨[.aggregate 17 [.reg 18, .reg 20, .reg 22, .reg 24, .reg 25], .read 27 (.literal .absent), .read 28 (.field 4 1), .read 29 (.field 4 2), .read 30 (.field 4 0), .borrow 34 5], .call 33 .millis [.reg 34] 11⟩,
  ⟨[], .call 35 .defaultTimings [] 12⟩,
  ⟨[.aggregate 32 [.reg 33, .field 35 1, .field 35 2, .field 35 3, .field 35 4, .field 35 5, .field 35 6], .borrow 37 32], .call 36 .refresh [.reg 37] 13⟩,
  ⟨[.read 31 (.reg 32), .aggregate 26 [.literal (.number 0), .reg 27, .literal (.number 0), .literal (.number 0), .reg 28, .reg 29, .reg 30, .reg 31]], .call 38 .semantics [.reg 4, .reg 6] 14⟩,
  ⟨[.aggregate 0 [.literal (.text "1"), .literal (.text "0.1.2"), .reg 7, .reg 1, .reg 15, .reg 16, .reg 17, .reg 26, .reg 38]], .ret⟩
]

def wrongDiagnosticInput : List Block := [
  ⟨[], .call 9 .name [.reg 6] 1⟩,
  ⟨[], .call 8 .own [.reg 9] 2⟩,
  ⟨[], .call 11 .version [.reg 6] 3⟩,
  ⟨[], .call 10 .own [.reg 11] 4⟩,
  ⟨[], .call 13 .orientation [.reg 6] 5⟩,
  ⟨[], .call 12 .own [.reg 13] 6⟩,
  ⟨[.read 14 (.literal .absent), .aggregate 7 [.reg 8, .reg 10, .reg 12, .reg 14], .read 15 (.literal (.status .unsupported)), .read 16 (.literal .absent), .read 19 (.literal (.text "RR_UNSUPPORTED"))], .call 18 .own [.reg 19] 7⟩,
  ⟨[.read 21 (.field 3 1)], .call 20 .own [.reg 21] 8⟩,
  ⟨[], .call 23 .own [.reg 19] 9⟩,
  ⟨[.aggregate 22 [.reg 23], .aggregate 24 [.reg 3]], .call 25 .assumptions [.reg 4] 10⟩,
  ⟨[.aggregate 17 [.reg 18, .reg 20, .reg 22, .reg 24, .reg 25], .read 27 (.literal .absent), .read 28 (.field 4 1), .read 29 (.field 4 2), .read 30 (.field 4 0), .borrow 34 5], .call 33 .millis [.reg 34] 11⟩,
  ⟨[], .call 35 .defaultTimings [] 12⟩,
  ⟨[.aggregate 32 [.reg 33, .field 35 1, .field 35 2, .field 35 3, .field 35 4, .field 35 5, .field 35 6], .borrow 37 32], .call 36 .refresh [.reg 37] 13⟩,
  ⟨[.read 31 (.reg 32), .aggregate 26 [.literal (.number 0), .reg 27, .literal (.number 0), .literal (.number 0), .reg 28, .reg 29, .reg 30, .reg 31]], .call 38 .semantics [.reg 4, .reg 6] 14⟩,
  ⟨[.aggregate 0 [.literal (.text "1"), .literal (.text "0.1.2"), .reg 7, .reg 1, .reg 15, .reg 16, .reg 17, .reg 26, .reg 38]], .ret⟩
]

def pinnedGate : RejectGate := ⟨true, "regex"⟩

def flippedGate : RejectGate := ⟨false, "regex"⟩

def pinnedFrontend : FrontendImage := ⟨0, 1, "run 'regexrel syntax' for the supported subset"⟩

def collapsedSpan : FrontendImage := ⟨0, 0, "run 'regexrel syntax' for the supported subset"⟩

theorem unsupported_return_block : (pinnedUnsupported[14]?.map fun block =>
    match block.endWith with | .ret => true | _ => false) = some true := by decide +kernel

end RegexRel.MatchRelA4Unsupported

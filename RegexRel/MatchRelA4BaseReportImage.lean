module

public import RegexRel.MatchRelA4BaseReportMachine

@[expose] public section
namespace RegexRel.MatchRelA4BaseReport

-- Generated from rustc MIR SHA-256 415a276cf0046ed99c85d227a07698430ec788b53f1d6e26cce1ce9931dd91be

-- Selected body SHA-256 e1aefb8ee4afdf718435e67d1e426c2839148ee90283e0fefbcb26df5f865529
def pinnedBase : List Block := [
  ⟨[.borrow 15 10], .call 14 .millis [.reg 15] 1⟩,
  ⟨[.borrow 17 11], .call 16 .millis [.reg 17] 2⟩,
  ⟨[.read 18 (.field 8 5), .read 19 (.field 8 6)], .call 20 .defaultTimings [] 3⟩,
  ⟨[.aggregate 13 [.reg 14, .reg 16, .reg 18, .reg 19, .field 20 4, .field 20 5, .field 20 6], .borrow 22 13], .call 21 .refresh [.reg 22] 4⟩,
  ⟨[], .call 25 .name [.reg 12] 5⟩,
  ⟨[], .call 24 .own [.reg 25] 6⟩,
  ⟨[], .call 27 .version [.reg 12] 7⟩,
  ⟨[], .call 26 .own [.reg 27] 8⟩,
  ⟨[], .call 29 .orientation [.reg 12] 9⟩,
  ⟨[], .call 28 .own [.reg 29] 10⟩,
  ⟨[], .call 30 .selection [.reg 12] 11⟩,
  ⟨[.aggregate 23 [.reg 24, .reg 26, .reg 28, .reg 30]], .call 32 .own [.reg 4] 12⟩,
  ⟨[], .call 33 .own [.reg 5] 13⟩,
  ⟨[.read 34 (.literal .absent), .read 35 (.literal .absent)], .call 36 .assumptions [.reg 9] 14⟩,
  ⟨[.aggregate 31 [.reg 32, .reg 33, .reg 34, .reg 35, .reg 36], .read 38 (.field 8 3), .read 39 (.field 8 4), .read 40 (.field 9 1), .read 41 (.field 9 2), .read 42 (.field 9 0), .read 43 (.reg 13), .aggregate 37 [.reg 6, .reg 7, .reg 38, .reg 39, .reg 40, .reg 41, .reg 42, .reg 43]], .call 44 .semantics [.reg 9, .reg 12] 15⟩,
  ⟨[.aggregate 0 [.literal (.text "1"), .literal (.text "0.1.2"), .reg 23, .reg 1, .reg 2, .reg 3, .reg 31, .reg 37, .reg 44]], .drop 8 16⟩,
  ⟨[], .ret⟩
]

-- Selected body SHA-256 ce5c12a8a63434961cee2231abe1babacadadddb05f8a44488d4e92fdc334c08
def pinnedDefault : List Block := [
  ⟨[], .call 1 .defaultU128 [] 1⟩,
  ⟨[], .call 2 .defaultU128 [] 2⟩,
  ⟨[], .call 3 .defaultU128 [] 3⟩,
  ⟨[], .call 4 .defaultU128 [] 4⟩,
  ⟨[], .call 5 .defaultU128 [] 5⟩,
  ⟨[], .call 6 .defaultU128 [] 6⟩,
  ⟨[], .call 7 .defaultU128 [] 7⟩,
  ⟨[.aggregate 0 [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7]], .ret⟩
]

-- Selected body SHA-256 4b3d6f9560b9efa73ec28de5b211103c9a24b5ed36eb47229a356c1195acaa8f
def pinnedSemantics : List Block := [
  ⟨[], .call 3 .witnessOrder [.reg 2] 1⟩,
  ⟨[.read 4 (.field 1 4), .aggregate 0 [.literal (.text "full_string"), .reg 3, .literal (.text "ascii_defined"), .reg 4, .literal (.flag false)]], .ret⟩
]

-- Selected body SHA-256 4b95b6f10dd8785785471f70b1a93a2d2d6f0446718c41cd94e55f3af7a13ab5
def badCounter : List Block := [
  ⟨[.borrow 15 10], .call 14 .millis [.reg 15] 1⟩,
  ⟨[.borrow 17 11], .call 16 .millis [.reg 17] 2⟩,
  ⟨[.read 18 (.field 8 5), .read 19 (.field 8 6)], .call 20 .defaultTimings [] 3⟩,
  ⟨[.aggregate 13 [.reg 14, .reg 16, .reg 18, .reg 19, .field 20 4, .field 20 5, .field 20 6], .borrow 22 13], .call 21 .refresh [.reg 22] 4⟩,
  ⟨[], .call 25 .name [.reg 12] 5⟩,
  ⟨[], .call 24 .own [.reg 25] 6⟩,
  ⟨[], .call 27 .version [.reg 12] 7⟩,
  ⟨[], .call 26 .own [.reg 27] 8⟩,
  ⟨[], .call 29 .orientation [.reg 12] 9⟩,
  ⟨[], .call 28 .own [.reg 29] 10⟩,
  ⟨[], .call 30 .selection [.reg 12] 11⟩,
  ⟨[.aggregate 23 [.reg 24, .reg 26, .reg 28, .reg 30]], .call 32 .own [.reg 4] 12⟩,
  ⟨[], .call 33 .own [.reg 5] 13⟩,
  ⟨[.read 34 (.literal .absent), .read 35 (.literal .absent)], .call 36 .assumptions [.reg 9] 14⟩,
  ⟨[.aggregate 31 [.reg 32, .reg 33, .reg 34, .reg 35, .reg 36], .read 38 (.field 8 4), .read 39 (.field 8 4), .read 40 (.field 9 1), .read 41 (.field 9 2), .read 42 (.field 9 0), .read 43 (.reg 13), .aggregate 37 [.reg 6, .reg 7, .reg 38, .reg 39, .reg 40, .reg 41, .reg 42, .reg 43]], .call 44 .semantics [.reg 9, .reg 12] 15⟩,
  ⟨[.aggregate 0 [.literal (.text "1"), .literal (.text "0.1.2"), .reg 23, .reg 1, .reg 2, .reg 3, .reg 31, .reg 37, .reg 44]], .drop 8 16⟩,
  ⟨[], .ret⟩
]

-- Selected body SHA-256 47284205ecbf6069ff39cdf8f8b0a820bab09d2475bf8302e82eceac26ca9b2f
def badTiming : List Block := [
  ⟨[.borrow 15 10], .call 14 .millis [.reg 15] 1⟩,
  ⟨[.borrow 17 11], .call 16 .millis [.reg 17] 2⟩,
  ⟨[.read 18 (.field 8 5), .read 19 (.field 8 5)], .call 20 .defaultTimings [] 3⟩,
  ⟨[.aggregate 13 [.reg 14, .reg 16, .reg 18, .reg 19, .field 20 4, .field 20 5, .field 20 6], .borrow 22 13], .call 21 .refresh [.reg 22] 4⟩,
  ⟨[], .call 25 .name [.reg 12] 5⟩,
  ⟨[], .call 24 .own [.reg 25] 6⟩,
  ⟨[], .call 27 .version [.reg 12] 7⟩,
  ⟨[], .call 26 .own [.reg 27] 8⟩,
  ⟨[], .call 29 .orientation [.reg 12] 9⟩,
  ⟨[], .call 28 .own [.reg 29] 10⟩,
  ⟨[], .call 30 .selection [.reg 12] 11⟩,
  ⟨[.aggregate 23 [.reg 24, .reg 26, .reg 28, .reg 30]], .call 32 .own [.reg 4] 12⟩,
  ⟨[], .call 33 .own [.reg 5] 13⟩,
  ⟨[.read 34 (.literal .absent), .read 35 (.literal .absent)], .call 36 .assumptions [.reg 9] 14⟩,
  ⟨[.aggregate 31 [.reg 32, .reg 33, .reg 34, .reg 35, .reg 36], .read 38 (.field 8 3), .read 39 (.field 8 4), .read 40 (.field 9 1), .read 41 (.field 9 2), .read 42 (.field 9 0), .read 43 (.reg 13), .aggregate 37 [.reg 6, .reg 7, .reg 38, .reg 39, .reg 40, .reg 41, .reg 42, .reg 43]], .call 44 .semantics [.reg 9, .reg 12] 15⟩,
  ⟨[.aggregate 0 [.literal (.text "1"), .literal (.text "0.1.2"), .reg 23, .reg 1, .reg 2, .reg 3, .reg 31, .reg 37, .reg 44]], .drop 8 16⟩,
  ⟨[], .ret⟩
]

-- Selected body SHA-256 ca0eb97baed8bd06305852b3d52c1a024b211bf67d71c793ffa15657b9563ae1
def badDiagnostic : List Block := [
  ⟨[.borrow 15 10], .call 14 .millis [.reg 15] 1⟩,
  ⟨[.borrow 17 11], .call 16 .millis [.reg 17] 2⟩,
  ⟨[.read 18 (.field 8 5), .read 19 (.field 8 6)], .call 20 .defaultTimings [] 3⟩,
  ⟨[.aggregate 13 [.reg 14, .reg 16, .reg 18, .reg 19, .field 20 4, .field 20 5, .field 20 6], .borrow 22 13], .call 21 .refresh [.reg 22] 4⟩,
  ⟨[], .call 25 .name [.reg 12] 5⟩,
  ⟨[], .call 24 .own [.reg 25] 6⟩,
  ⟨[], .call 27 .version [.reg 12] 7⟩,
  ⟨[], .call 26 .own [.reg 27] 8⟩,
  ⟨[], .call 29 .orientation [.reg 12] 9⟩,
  ⟨[], .call 28 .own [.reg 29] 10⟩,
  ⟨[], .call 30 .selection [.reg 12] 11⟩,
  ⟨[.aggregate 23 [.reg 24, .reg 26, .reg 28, .reg 30]], .call 32 .own [.reg 4] 12⟩,
  ⟨[], .call 33 .own [.reg 4] 13⟩,
  ⟨[.read 34 (.literal .absent), .read 35 (.literal .absent)], .call 36 .assumptions [.reg 9] 14⟩,
  ⟨[.aggregate 31 [.reg 32, .reg 33, .reg 34, .reg 35, .reg 36], .read 38 (.field 8 3), .read 39 (.field 8 4), .read 40 (.field 9 1), .read 41 (.field 9 2), .read 42 (.field 9 0), .read 43 (.reg 13), .aggregate 37 [.reg 6, .reg 7, .reg 38, .reg 39, .reg 40, .reg 41, .reg 42, .reg 43]], .call 44 .semantics [.reg 9, .reg 12] 15⟩,
  ⟨[.aggregate 0 [.literal (.text "1"), .literal (.text "0.1.2"), .reg 23, .reg 1, .reg 2, .reg 3, .reg 31, .reg 37, .reg 44]], .drop 8 16⟩,
  ⟨[], .ret⟩
]

theorem pinned_base_reaches_return : (pinnedBase[16]?.map fun block =>
    match block.endWith with | .ret => true | _ => false) = some true := by
  decide +kernel

end RegexRel.MatchRelA4BaseReport

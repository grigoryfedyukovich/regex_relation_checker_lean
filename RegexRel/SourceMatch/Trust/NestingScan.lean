module

public import RegexRel.SourceMatch.Trust.NestProof10
public import RegexRel.SourceMatch.Trust.NestEntry10

/-! The decoder consumes the MIR blocks selected by the image check.
The evaluator follows the decoded successors for the byte-indexed poll,
escape bypass, class scan, depth test, refusal, and outer parser branch.
The compiler and the normal-return behavior of library calls remain at
the frontend boundary. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestingScan

open MatchRelA4Unsupported (FrontendError withDefault pinnedFrontend)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (defaultAddress)
open RustParserRecursive (Parsed)
open RegexRel.SourceMatch.PublicPin (Block Body Bound)
open NestMir10 (pinned readCode selected_code)

def starts : List Nat := [79011, 79298, 79556]

def scanSignature : String := "fn check_group_depth(_1: &str) -> Result<(), FrontendError> {"

def entrySignature : String :=
  "fn parse(_1: &str, _2: &Config) -> Result<Expr, FrontendError> {"

def promotionSignature : String := "const check_group_depth::promoted[0]: &usize = {"

structure Code (bodies : List Body) where
  scan : List NestCode10.Op
  entry : List NestEntry10.Op
  promoted : NestCode10.Promotion
  scanRead : readCode bodies NestCode10.decode 79298 scanSignature = some scan
  entryRead : readCode bodies NestEntry10.decode 79011 entrySignature = some entry
  promotedRead : readCode bodies NestCode10.decodePromotion 79556 promotionSignature = some [promoted]
  scan_eq : scan = NestCode10.proved
  entry_eq : entry = NestEntry10.proved

def decodeBodies (bodies : List Body) : Option (Code bodies) :=
  match hScan : readCode bodies NestCode10.decode 79298 scanSignature with
  | none => none
  | some scan =>
    match hEntry : readCode bodies NestEntry10.decode 79011 entrySignature with
    | none => none
    | some entry =>
      match hPromoted : readCode bodies NestCode10.decodePromotion 79556 promotionSignature with
      | some [promoted] =>
        if scanEq : scan = NestCode10.proved then
          if entryEq : entry = NestEntry10.proved then
            some ⟨scan, entry, promoted, hScan, hEntry, hPromoted, scanEq, entryEq⟩
          else none
        else none
      | _ => none

def admit (bodies : List Body) : Bool := (decodeBodies bodies).isSome

structure Program (rows : List String) where
  limit : Nat
  image : GuardMir.check rows starts = true
  constant : GuardMir.depthConstant rows = some limit
  limit_eq : limit = Nesting.limit
  code : Code Fix04.PublicPin.pinBodies

def decode (rows : List String) : Option (Program rows) :=
  match read : GuardMir.depthConstant rows with
  | none => none
  | some limit =>
    if image : GuardMir.check rows starts = true then
      if eq : limit = Nesting.limit then do
        let code ← decodeBodies Fix04.PublicPin.pinBodies
        return ⟨limit, image, read, eq, code⟩
      else none
    else none

theorem Program.scan_selected {rows : List String} (p : Program rows) :
    ∃ b, pinned 79298 = some b ∧ Bound b rows ∧ b.signature = scanSignature ∧
      b.blocks.mapM NestCode10.decode = some p.code.scan :=
  selected_code p.image (by decide : 79298 ∈ starts) p.code.scanRead

theorem Program.entry_selected {rows : List String} (p : Program rows) :
    ∃ b, pinned 79011 = some b ∧ Bound b rows ∧ b.signature = entrySignature ∧
      b.blocks.mapM NestEntry10.decode = some p.code.entry :=
  selected_code p.image (by decide : 79011 ∈ starts) p.code.entryRead

theorem Program.promotion_selected {rows : List String} (p : Program rows) :
    ∃ b, pinned 79556 = some b ∧ Bound b rows ∧ b.signature = promotionSignature ∧
      b.blocks.mapM NestCode10.decodePromotion = some [p.code.promoted] :=
  selected_code p.image (by decide : 79556 ∈ starts) p.code.promotedRead

def Program.scanData {rows : List String} (p : Program rows) (text : String) :
    Option (Except FrontendError Unit) :=
  NestRun10.run p.code.scan p.limit (p.code.promoted.read p.limit) text

theorem Program.scanData_eq {rows : List String} (p : Program rows) (text : String) :
    p.scanData text = some (Nesting.scan text) := by
  unfold Program.scanData
  rw [p.code.scan_eq]
  have promo : p.code.promoted.read p.limit = p.limit := by
    cases p.code.promoted <;> rfl
  rw [promo, NestRun10.run_eq, p.limit_eq]
  rfl

private theorem scan_has_hint (limit offset : Nat) (s : Nesting.State) (chars : List Char)
    {e : FrontendError} (h : Nesting.scanAt limit s offset chars = .error e) :
    withDefault pinnedFrontend e = e := by
  induction chars generalizing s offset with
  | nil => simp [Nesting.scanAt] at h
  | cons ch rest ih =>
    rw [Nesting.scanAt] at h
    split at h
    · cases h
      rfl
    · exact ih _ _ h

def Program.runData {rows : List String} (p : Program rows) (text : String) :
    Option (Except FrontendError Unit) :=
  NestEntry10.run p.code.entry (fun () => p.scanData text)
    (fun () => (.ok () : Except FrontendError Unit)) id

theorem Program.runData_eq {rows : List String} (p : Program rows) (text : String) :
    p.runData text = some (Nesting.scan text) := by
  unfold Program.runData
  simp only [p.code.entry_eq, p.scanData_eq, NestEntry10.run_eq]
  cases h : Nesting.scan text with
  | ok u => cases u; rfl
  | error e =>
    have mapped := scan_has_hint Nesting.limit 0 Nesting.initial text.toList h
    simp [mapped]

theorem Program.runData_total {rows : List String} (p : Program rows) (text : String) :
    (p.runData text).isSome := by
  rw [p.runData_eq]
  rfl

def Program.run {rows : List String} (p : Program rows) (text : String) :
    Except FrontendError Unit :=
  (p.runData text).get (p.runData_total text)

theorem Program.run_eq {rows : List String} (p : Program rows) (text : String) :
    p.run text = Nesting.scan text :=
  Option.get_of_eq_some _ (p.runData_eq text)

theorem Program.accepts_iff {rows : List String} (p : Program rows) (text : String) :
    p.run text = .ok () ↔ Nesting.deepest text ≤ 128 := by
  rw [p.run_eq]
  exact Nesting.scan_iff text

def Program.parseData {rows : List String} (p : Program rows) (cfg : NativeConfig)
    (text : String) : Option (Except FrontendError Parsed) :=
  NestEntry10.run p.code.entry (fun () => p.scanData text)
    (fun () => (Parse.execute defaultAddress cfg text).result) Parse.diagnostic

theorem Program.parseData_eq {rows : List String} (p : Program rows) (cfg : NativeConfig)
    (text : String) : p.parseData cfg text = some (Guarded.parse cfg text) := by
  unfold Program.parseData
  simp only [p.code.entry_eq, p.scanData_eq, NestEntry10.run_eq, Guarded.parse_guarded]
  cases h : Nesting.scan text with
  | ok u => cases u; rfl
  | error e =>
    have mapped := scan_has_hint Nesting.limit 0 Nesting.initial text.toList h
    simp [mapped]

theorem Program.parseData_total {rows : List String} (p : Program rows) (cfg : NativeConfig)
    (text : String) : (p.parseData cfg text).isSome := by
  rw [p.parseData_eq]
  rfl

def Program.parse {rows : List String} (p : Program rows) (cfg : NativeConfig) (text : String) :
    Except FrontendError Parsed :=
  (p.parseData cfg text).get (p.parseData_total cfg text)

theorem Program.parse_exact {rows : List String} (p : Program rows)
    (cfg : NativeConfig) (text : String) : p.parse cfg text = Guarded.parse cfg text :=
  Option.get_of_eq_some _ (p.parseData_eq cfg text)

theorem Program.parse_eq {rows : List String} (p : Program rows)
    (cfg : NativeConfig) (text : String) :
    Guarded.parse cfg text = match p.run text with
      | .error refusal => .error refusal
      | .ok () => Parse.run cfg text := by
  rw [p.run_eq]
  exact Guarded.parse_guarded cfg text

end RegexRel.SourceMatch.Trust.NestingScan

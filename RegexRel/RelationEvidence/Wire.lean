module

public import RegexRel.RelationEvidence.Publication

/-! Version 1 byte stream. The reader recognizes the trusted header and
one expected local row at a time. The record limit is trusted and decreases
before every step. Neither an unchecked length nor a claimed parent can
direct any allocation or lookup. The terminal encoding consumes the rest
of the file. All tokens are nonnegative decimal integers followed by a
space. All variable-length fields have an explicit element count. -/

@[expose] public section
namespace RegexRel.RelationEvidence.Wire

open RustSearchMachine (ProductQuery Query)
open RustSearchDriver (Report)
open RustSearchFound (RelationTag)
open Schema (Header)
open RegexAbsenceCertificate (Prepared)

abbrev Bytes := List UInt8

def text (s : String) : Bytes := s.toUTF8.data.toList

def nat (n : Nat) : Bytes := text (toString n ++ " ")

def many {α : Type} (code : α → Bytes) (xs : List α) : Bytes :=
  nat xs.length ++ xs.flatMap code

def optional {α : Type} (code : α → Bytes) : Option α → Bytes
  | none => nat 0
  | some a => nat 1 ++ code a

def string (s : String) : Bytes := many (fun c => nat c.toNat) (text s)

def kind : ProductQuery → Bytes
  | .inclusion => nat 1
  | .overlap => nat 2
  | .equivalence => nat 3

def graph (g : RustNfaArena.Nfa) : Bytes :=
  nat g.start ++ nat g.accept ++ many (fun (st : RustNfaArena.State) =>
    many nat st.epsilon ++ many (fun (t : RustNfaArena.Transition) =>
      nat t.target ++ many (fun (r : Interval) => nat r.lo ++ nat r.hi) t.label.val) st.transitions)
    g.states

def header (h : Header) : Bytes :=
  let request := match h.request with
    | .empty s => nat 0 ++ string s
    | .pair k l r => kind k ++ string l ++ string r
  let graphs := match h.graphs with
    | .unary g => nat 0 ++ graph g
    | .product k l r => kind k ++ graph l ++ graph r
  nat h.version ++ request ++ nat h.grammar.revision ++
    nat (if h.grammar.alphabet = .ascii then 0 else 1) ++
    nat h.grammar.dotMatchesNewline.toNat ++ nat h.grammar.maxRepeat ++
    nat h.grammar.wordMax ++ graphs ++ string h.pins.source ++ string h.pins.libraryMir ++
    string h.pins.cliMir ++ nat h.cap ++ nat h.deadline

def direction : RelationTag → Bytes
  | .accepted => nat 0
  | .leftOnly => nat 1
  | .rightOnly => nat 2
  | .overlap => nat 3

def word (s : List Scalar) := many (fun (c : Scalar) => nat c.val) s

def phase : Phase → Bytes
  | .pop => nat 0
  | .scan parent rest => nat 1 ++ nat parent ++ word rest
  | .found w tag => nat 2 ++ word w ++ optional direction tag
  | .exhausted => nat 3
  | .lateHead id => nat 4 ++ nat id
  | .lateEdge parent rest => nat 5 ++ nat parent ++ word rest
  | .refusal parent rest => nat 6 ++ nat parent ++ word rest

def key (k : KeyData) := many (many nat) k

def row (r : Row) : Bytes :=
  phase r.phase ++ nat r.generated ++ nat r.index ++ optional nat r.elapsed ++
    many nat r.queue ++ many (fun (node : KeyData × Option (Nat × Scalar)) =>
      key node.1 ++ optional (fun (edge : Nat × Scalar) => nat edge.1 ++ nat edge.2.val) node.2)
      r.nodes ++ many key r.visited

def encode (h : Header) (rows : List Row) : Bytes := header h ++ rows.flatMap row

def measured (h : Header) (rows : List Row) := (encode h rows).length

def remove (start input : Bytes) : Option Bytes :=
  if input.take start.length = start then some (input.drop start.length) else none

theorem remove_iff {start input tail : Bytes} :
    remove start input = some tail ↔ input = start ++ tail := by
  constructor
  · unfold remove
    split
    · rename_i equal
      intro ok
      have eq := Option.some.inj ok
      exact (List.take_append_drop start.length input).symm.trans
        (congrArg₂ List.append equal eq)
    · intro h; cases h
  · rintro rfl
    simp [remove]

variable {q : Query}

def scan (i : Input q) : Nat → Cursor q → Bytes → Option (Report q)
  | 0, _, _ => none
  | budget + 1, current, input => do
    let later ← remove (row (recordStep i current)) input
    match ← next i current with
    | .inl result =>
      if 0 < budget ∧ later = row (terminal i result) then some result else none
    | .inr after => scan i budget after later

theorem scan_sound {i : Input q} {budget : Nat} {current : Cursor q}
    {input : Bytes} {result : Report q} (ok : scan i budget current input = some result) :
    ∃ rows, verify i rows current = some result ∧
      input = rows.flatMap row ∧ rows.length ≤ budget := by
  induction budget generalizing current input with
  | zero => cases ok
  | succ n ih =>
    rw [scan] at ok
    obtain ⟨later, splitBytes, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨step, advanced, ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [remove_iff] at splitBytes
    cases step with
    | inl stop =>
      change (if 0 < n ∧ later = row (terminal i stop) then some stop else none) = some result at ok
      split at ok
      · rename_i ends
        cases ok
        refine ⟨[recordStep i current, terminal i result], ?_, ?_, ?_⟩
        · simp [verify, advanced]
        · simp [splitBytes, ends.2]
        · exact Nat.succ_le_succ ends.1
      · cases ok
    | inr after =>
      obtain ⟨rows, proved, encoded, fits⟩ := ih (current := after) (input := later) ok
      refine ⟨recordStep i current :: rows, ?_, ?_, Nat.succ_le_succ fits⟩
      · simp [verify, advanced, proved]
      · simp [splitBytes, encoded]

theorem scan_complete {i : Input q} {budget : Nat} {current : Cursor q}
    {rows : List Row} {result : Report q} (verified : verify i rows current = some result)
    (fits : rows.length ≤ budget) : scan i budget current (rows.flatMap row) = some result := by
  induction rows generalizing budget current with
  | nil => cases verified
  | cons r rest ih =>
    cases budget with
    | zero => simp at fits
    | succ n =>
      have tailFits : rest.length ≤ n := Nat.le_of_succ_le_succ fits
      rw [verify] at verified
      split at verified
      · rename_i equal
        subst r
        have read : remove (row (recordStep i current))
            ((recordStep i current :: rest).flatMap row) = some (rest.flatMap row) :=
          remove_iff.mpr (by simp)
        rw [scan, read]
        cases h : next i current with
        | none => simp [h] at verified
        | some step =>
          cases step with
          | inl stop =>
            simp [h] at verified
            obtain ⟨rfl, rfl⟩ := verified
            have pos : 0 < n := tailFits
            simp [pos]
          | inr after =>
            simp [h] at verified
            simp [ih verified tailFits]
      · cases verified

def checkBytes (ctx : Context) (i : Input q) (input : Bytes) : Option (Report q) := do
  if input.length ≤ ctx.limits.bytes ∧ 0 < i.cap then
    let rest ← remove (header (expected ctx i).header) input
    let current ← first i
    scan i ctx.limits.records current rest
  else none

theorem check_bytes_iff {ctx : Context} {i : Input q} {input : Bytes} {result : Report q} :
    checkBytes ctx i input = some result ↔
      input.length ≤ ctx.limits.bytes ∧ ∃ rows, rows.length ≤ ctx.limits.records ∧
        input = encode (expected ctx i).header rows ∧ check i rows = some result := by
  constructor
  · unfold checkBytes
    split
    · rename_i limits
      intro ok
      obtain ⟨rest, headerRead, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨current, started, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rows, valid, encoded, bounded⟩ := scan_sound ok
      refine ⟨limits.1, rows, bounded, ?_, ?_⟩
      · simp [remove_iff.mp headerRead, encoded, encode]
      · simp [check, limits.2, started, valid]
    · intro ok; cases ok
  · rintro ⟨limit, rows, bounded, rfl, checked⟩
    have positive := (check_sound checked).1
    simp only [check, positive, ↓reduceIte] at checked
    obtain ⟨current, started, verified⟩ := Option.bind_eq_some_iff.mp checked
    have read : remove (header (expected ctx i).header) (encode (expected ctx i).header rows) =
        some (rows.flatMap row) := remove_iff.mpr rfl
    simp [checkBytes, limit, positive, read, started, scan_complete verified bounded]

theorem unique_bytes {ctx : Context} {i : Input q} {left right : Bytes} {a b : Report q}
    (one : checkBytes ctx i left = some a) (two : checkBytes ctx i right = some b) :
    left = right ∧ a = b := by
  obtain ⟨_, x, _, rfl, checked⟩ := check_bytes_iff.mp one
  obtain ⟨_, y, _, rfl, also⟩ := check_bytes_iff.mp two
  have eq := Option.some.inj ((check_sound checked).2.2.symm.trans (check_sound also).2.2)
  subst y
  exact ⟨rfl, Option.some.inj (checked.symm.trans also)⟩

/-- Measure the original byte array before converting its contents. -/
def readFile (ctx : Context) (i : Input q) (file : ByteArray) : Option (Report q) :=
  if file.size ≤ ctx.limits.bytes then checkBytes ctx i file.data.toList else none

theorem file_exact {ctx : Context} {i : Input q} {file : ByteArray} {result : Report q} :
    readFile ctx i file = some result ↔
      file.size ≤ ctx.limits.bytes ∧ ∃ rows, rows.length ≤ ctx.limits.records ∧
        file.data.toList = encode (expected ctx i).header rows ∧ check i rows = some result := by
  have length : file.data.toList.length = file.size := by rw [Array.length_toList]; rfl
  by_cases fits : file.size ≤ ctx.limits.bytes <;>
    simp [readFile, fits, check_bytes_iff, length]

/-- A real byte transcript that passes the local verifier determines both
the decision and the full report of the admitted prepared worker. -/
theorem file_refines {ctx : Context} {i : Input q} {file : ByteArray} {result : Report q}
    {mir : String} {image : SourceRelation.Checked.Image}
    (pin : SourceRelation.Checked.decode mir = some image)
    (accepted : readFile ctx i file = some result) :
    SourceRelation.Checked.execute image i.profile i.cap i.deadline i.clock = some result ∧
    (RustSearchResources.Definitive result ↔ RelationModel.Fit i.profile i.cap i.deadline i.clock) := by
  obtain ⟨_, rows, _, _, checked⟩ := file_exact.mp accepted
  exact ⟨worker_agreement pin checked, decisive_iff checked⟩

theorem file_complete {ctx : Context} {i : Input q} {rows : List Row} {result : Report q}
    (accepted : check i rows = some result)
    (bounded : rows.length ≤ ctx.limits.records)
    (size : measured (expected ctx i).header rows ≤ ctx.limits.bytes) :
    readFile ctx i ⟨(encode (expected ctx i).header rows).toArray⟩ = some result := by
  refine file_exact.mpr ⟨?_, rows, bounded, ?_, accepted⟩
  · simpa [measured, ByteArray.size] using size
  · simp

/-- Boundedness refers to the actual encoded bytes, independent of any
external length declaration. A timed, checked process consumes exactly
the same rows when the envelope uses this encoding. -/
theorem file_iff_observed {ctx : Context} {b : Prepared} {cap deadline : Nat}
    {events : List SourceRelation.Checked.Clock.Event} {seen : SourceRelation.Checked.Observed.Run b}
    {file : ByteArray} {mir : String} {image : SourceRelation.Checked.Image}
    (pin : SourceRelation.Checked.decode mir = some image)
    (observed : SourceRelation.Checked.Observed.inspect image b cap deadline events = some seen) :
    let i := inputFor b cap deadline seen.timed.trace.clock
    readFile ctx i file = some seen.timed.worker ↔
      file.size ≤ ctx.limits.bytes ∧ seen.rows.length ≤ ctx.limits.records ∧
      file.data.toList = encode (expected ctx i).header seen.rows := by
  obtain ⟨_, _, _, _, _, checked⟩ := SourceRelation.Checked.Observed.inspect_exact pin observed
  dsimp only
  constructor
  · intro accepts
    obtain ⟨limit, rows, fit, encoded, ok⟩ := file_exact.mp accepts
    have eq := Option.some.inj ((check_sound ok).2.2.symm.trans (check_sound checked).2.2)
    subst rows
    exact ⟨limit, fit, encoded⟩
  · rintro ⟨limit, fit, encoded⟩
    exact file_exact.mpr ⟨limit, seen.rows, fit, encoded, checked⟩

end RegexRel.RelationEvidence.Wire

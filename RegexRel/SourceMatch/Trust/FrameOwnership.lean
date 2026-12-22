module

public import RegexRel.SourceMatch.Trust.RecursiveFrames

/-! Call identities, exit inventory and ordered drops on the flat family.
The outer cursor is a separate owner, even when its numerical register
coincides with a register in one of the child routines. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.FrameOwnership

open ParserReleases (Routine)
open VectorFrames (history children concatEvent altEvent)
open RepeatFrames (plainEvents badEvents)

def key (e : ParserFrames.Event) : Routine × Nat := (e.routine,e.pos)

def childSite (e : ParserFrames.Event) : Prop :=
  (e.routine = .atom ∧ e.pc = 69 ∧ e.drops = []) ∨
  (e.routine = .repeat ∧ ((e.pc = 8 ∨ e.pc = 9) ∧ e.drops = [] ∨
    e.pc = 23 ∧ e.drops = [(60,2)]))

def sites (e : ParserFrames.Event) : Prop :=
  childSite e ∨
  (e.routine = .concat ∧ (e.pc = 14 ∨ e.pc = 28 ∨ e.pc = 30)) ∨
  (e.routine = .alternate ∧ (e.pc = 7 ∨ e.pc = 31))

def calls (i : Nat) (es : List ParserFrames.Event) : Prop :=
  (es.map key).Nodup ∧ ∀ e ∈ es, i ≤ e.pos ∧ childSite e

private theorem step (i : Nat) (es : List ParserFrames.Event) (h : calls (i+1) es)
    (look : Option Char) : calls i (plainEvents i look ++ es) := by
  have absent (r : Routine) : (r,i) ∉ es.map key := by
    intro seen
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp seen
    have prior := (h.2 e mem).1
    have same : e.pos = i := congrArg Prod.snd eq
    omega
  refine ⟨?_,?_⟩
  · simp [plainEvents,key,List.nodup_cons,absent,h.1]
  · intro e mem
    simp only [plainEvents,List.cons_append,List.nil_append,List.mem_cons] at mem
    rcases mem with rfl|rfl|tail
    · exact ⟨Nat.le_refl _,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · cases look <;> simp [childSite]
    · exact ⟨Nat.le_of_succ_le (h.2 e tail).1,(h.2 e tail).2⟩

theorem children_calls (text : String) (i : Nat) (cs : List Char) (bad : Bool) :
    calls i (children text i cs bad) := by
  induction cs generalizing i with
  | nil => simp [children,calls]
  | cons c rest ih =>
    rw [children]
    split
    · simp [calls,badEvents,childSite,key]
    · exact step i _ (ih (i+1)) _

theorem inventory (text : String) (i : Nat) (cs : List Char) (bad : Bool) (live : cs ≠ []) :
    ((history text i cs bad).map key).Nodup ∧ ∀ e ∈ history text i cs bad, sites e := by
  obtain ⟨prior,valid⟩ := children_calls text i cs bad
  have cat : (concatEvent i cs.length bad).routine = .concat ∧ sites (concatEvent i cs.length bad) := by
    cases cs with
    | nil => contradiction
    | cons c rest => cases rest <;> cases bad <;> simp [concatEvent,sites]
  have alt : (altEvent i bad).routine = .alternate ∧ sites (altEvent i bad) := by
    cases bad <;> simp [altEvent,sites]
  unfold history
  constructor
  · rw [List.map_append,List.nodup_append]
    refine ⟨prior,?_,?_⟩
    · simp [key,cat.1,alt.1]
    · intro a ma b mb eq
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp ma
      obtain ⟨d,mem',rfl⟩ := List.mem_map.mp mb
      have same : e.routine = d.routine := congrArg Prod.fst eq
      have small := (valid e mem).2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem'
      rcases mem' with rfl|rfl
      · rw [cat.1] at same
        simp [childSite,same] at small
      · rw [alt.1] at same
        simp [childSite,same] at small
  · intro e mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with prev|rfl|rfl
    · exact Or.inl (valid e prev).2
    · exact cat.2
    · exact alt.2

/-- The complete release sequence for the deeply nested error is independent
of the prefix length. A successful child transfers its tree, so there is no
earlier release of a base in this sequence. -/
theorem child_drops (text : String) (i : Nat) (cs : List Char) (bad : Bool) :
    (children text i cs bad).flatMap ParserFrames.Event.drops =
      if bad = true ∧ cs ≠ [] then [(60,2)] else [] := by
  induction cs generalizing i with
  | nil => simp [children]
  | cons c rest ih =>
    rw [children]
    split
    · rename_i last
      simp [badEvents,last.1]
    · rename_i prior
      rw [List.flatMap_append,ih]
      cases bad <;> simp_all [plainEvents]

def releases (r : RecursiveFrames.Receipt) : List (Nat × Nat) :=
  r.nested.flatMap ParserFrames.Event.drops ++ r.outer.drops

theorem cleanup {mir : String} {p : ParserReleases.Program} (checked : ParserReleases.decode mir = some p)
    (im : ParserFrames.Image mir) (hint : HintOwnership.Certificate mir)
    (cfg : MatchRelG3RawNfa.NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (cs : List Char) (bad : Bool) (eq : text.toList = cs ++ VectorFrames.suffix bad)
    (live : cs ≠ []) (low : RecursiveFrames.Lower cs) :
    ∃ r, RecursiveFrames.entry p im hint cfg text = some r ∧
      (r.nested.map key).Nodup ∧ (∀ e ∈ r.nested, sites e) ∧
      releases r = (if bad then [(60,2),(15,4),(8,6),(23,3)]
        else if cs.length = 1 then [(35,4),(39,4),(20,3)] else [(39,4),(20,3)]) := by
  have inv := inventory text 0 cs bad live
  cases bad with
  | true =>
    refine ⟨_,RecursiveFrames.failure checked im hint cfg text width cs eq live low,inv.1,inv.2,?_⟩
    simp [releases,history,List.flatMap_append,child_drops,live,concatEvent,altEvent]
  | false =>
    have chars : text.toList = cs := by simpa [VectorFrames.suffix] using eq
    refine ⟨_,RecursiveFrames.success checked im hint cfg text width cs chars live low,inv.1,inv.2,?_⟩
    simp only [releases,history,List.flatMap_append,child_drops]
    cases cs with
    | nil => contradiction
    | cons c rest => cases rest <;> simp [concatEvent,altEvent]

end RegexRel.SourceMatch.Trust.FrameOwnership

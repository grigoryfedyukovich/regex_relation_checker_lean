module

public import RegexRel.SourceMatch.Trust.NativeJointWorker14

/-! Choose both fresh sites from the observed frontier. For an actual
tracked label the represented capacity bounds its clone, including the
empty case. The worker reads the installed transition at the chosen site. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointPipeline14

open NativeVecPayStore14 (State withArena)
open NativeJointCursor14 (Active)
open NativeJointLabel14 (Label)
open NativeJointTransition14 (Result Observed)
open NativeJointEdge14 (Installed Linked materialize edge)
open NativeJointRetire14 (finishEmpty)
open NativeSuffix14 (header data nextIndex endAddress Space)
open NativeRepeatReturn14 (Expr)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open RustNfaClosure (Worklist)
open NativeJointScoped14 (replace)
open NativeUseAdvance14 (consumed expected At)

def dest (s : State) := nextIndex s.arena.limit
def site (o : Result) := header (nextIndex o.parts.arena.limit)

theorem room {s : State} {xs : List Expr} {x : Expr} {rows : List Interval}
    (v : NativeVecPayStore14.Valid s xs) (label : Label s.arena x rows)
    (small : s.arena.limit + 128 < 2^63) :
    Space s.arena.limit (dest s) rows.length ∧
      ∀ o : Result, o.parts.arena.limit = endAddress (dest s) rows.length →
        NativeJointMove14.Space o.parts.arena.limit (site o) := by
  obtain ⟨r,words,reg,loaded⟩ := v.census.heap.live x.place label.resident
  have bound := (v.census.fence.bounds x.place label.resident r reg).2
  have size : words.length ≤ r.capacity := (NativeSet14.read_spec loaded).2.2.1.1
  have val := label.value
  rw [NativeDomainOwners14.State.read_words] at val
  simp only [NativeNormalize14.read,reg,Option.bind_some,loaded,Option.map_some,
    Option.some.injEq] at val
  have n : words.length = rows.length := by rw [← val,List.length_map]
  constructor
  · apply Space.atNext
    · unfold data header nextIndex; omega
    · unfold endAddress data header nextIndex; omega
    · omega
  · intro o eq
    refine ⟨NativeSuffix14.nextIndex_above _,?_,?_,?_⟩
    · unfold site header nextIndex
      omega
    · unfold site header
      omega
    · unfold dest endAddress data header nextIndex at eq
      unfold site header nextIndex
      omega

inductive Outcome where
  | skipped (parts : State)
  | inserted (atSlot : Nat) (z : Installed)

def build (s : State) (i b src dst : Nat) : Option Outcome := do
  let o ← NativeJointTransition14.run s i (dest s) b src dst []
  if o.branch == 4 then return .skipped (← finishEmpty s o)
  else return .inserted (site o) (← materialize s o (site o))

structure Pipeline (s : State) (xs : List Expr) (c : Cursor Policy) (loans gen)
    (x : Expr) (rows : List Interval) (i b src dst : Nat) : Prop where
  empty : rows = [] → ∃ final, build s i b src dst = some (.skipped final) ∧
    Active final xs c loans gen ∧ Label final.arena x [] ∧ final.arena.kept = s.arena.kept
  edgeReady : rows ≠ [] → ∃ o z, ∃ (norm : RustIntervals.Normalized rows),
    build s i b src dst = some (.inserted (site o) z) ∧
    Observed s xs c loans gen x rows b src dst [] o ∧
    Linked s xs c loans gen x rows norm dst (site o) o z

theorem builds {s : State} {xs : List Expr} {c : Cursor Policy} {loans gen}
    {x : Expr} {rows : List Interval} {i b src dst : Nat}
    (h : Active s xs c loans gen) (idx : xs[i]? = some x) (label : Label s.arena x rows)
    (small : s.arena.limit + 512 < 2^63) (width : dst < 2^64) :
    Pipeline s xs c loans gen x rows i b src dst := by
  obtain ⟨space,tail⟩ := room h.shared.storage label (by omega)
  obtain ⟨o,ran,frontier,observed⟩ := NativeJointTransition14.execute b src dst [] h idx label space
  constructor
  · intro empty
    subst rows
    obtain ⟨final,done,active,original,keys,_⟩ := NativeJointRetire14.empty h observed
    exact ⟨final,by simp [build,ran,observed.switch,done],active,original,keys⟩
  · intro nonempty
    obtain ⟨z,done,link⟩ := NativeJointEdge14.installed h observed nonempty (tail o frontier) width
    have branch : o.branch = 2 := by
      rw [observed.switch]
      cases rows with
      | nil => contradiction
      | cons => rfl
    exact ⟨o,z,_,by simp [build,ran,branch,done],observed,link⟩

theorem visit {image : List String} (cert : AdvanceCertificate image)
    {s xs c loans gen x rows i b src dst} {base cap : Nat}
    (built : Pipeline s xs c loans gen x rows i b src dst) (nonempty : rows ≠ [])
    (room : base+37 ≤ cap) (slots : Nat) (letter : Scalar) (work : Worklist) :
    ∃ addr z t, ∃ (norm : RustIntervals.Normalized rows),
      build s i b src dst = some (.inserted addr z) ∧
      NativeJointWorker14.run cert.plan base cap slots addr z letter work =
        (expected slots letter (edge rows norm dst) work).map (fun next =>
          ⟨consumed base (NativeJointWorker14.frame base letter addr) addr,t,
            if RustIntervals.test rows letter then 16 else 12,next⟩) ∧
      Active (withArena z.parts (replace z.parts.arena t)) xs c loans gen ∧
      Label (replace z.parts.arena t) x rows ∧
      At t z.parts.arena.kept addr z.slot (edge rows norm dst) := by
  obtain ⟨o,z,norm,done,_,link⟩ := built.edgeReady nonempty
  obtain ⟨t,actual,_,active,original,atEdge⟩ :=
    NativeJointWorker14.reached cert link room slots letter work
  exact ⟨site o,z,t,norm,done,actual,active,original,atEdge⟩

end RegexRel.SourceMatch.Trust.NativeJointPipeline14

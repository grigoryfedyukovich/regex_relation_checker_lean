module

public import RegexRel.SourceMatch.Trust.NativeParserResume14
public import RegexRel.SourceMatch.Trust.NativeCensus14
public import RegexRel.SourceMatch.Trust.NativeDotDispatch14
public import RegexRel.SourceMatch.Trust.NativeClassNext14

/-! Initialize the typed views of the two callee workspaces. Neither
view contains a copy of the receiver. The receiver and class start
are read from the retained activation. Each scratch address used at
entry is genuinely vacant in that activation before projection. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserStore14

open NativeFrame14 (Stack Cell)
open NativeParserFrame14 (atomFrame classFrame classRoom atom_fits class_fits)
open NativeParserStack14 (Store atomIn classIn atom_loc class_loc)
open NativeLoan14 (Place)
open MirBorrow14 (Ref)
open ParserSites (Fault)

structure Arena where
  u : NativeDomainOwners14.State
  kept : List Place
  limit : Nat

def Arena.Valid (a : Arena) : Prop :=
  NativeCensus14.Valid a.u.bytes a.u.owners a.kept a.limit

def initial (limit : Nat) : Arena :=
  ⟨⟨NativeSuffix14.blank,NativeLoan14.empty⟩,[],limit⟩

theorem initial_valid (limit : Nat) : (initial limit).Valid :=
  NativeCensus14.empty limit

abbrev Physical := Store Ref Fault

/-- A nonvacant slot of the enclosing activation has no scratch payload.
The full value lives in the enclosing stack, outside this projection. -/
def scratchView (s : Physical) : Stack α := fun q =>
  match s q with
  | .vacant => .vacant
  | _ => .moved

theorem projection (s : Physical) (addr : Nat) :
    (scratchView s addr : Cell α) = .vacant ↔ s addr = .vacant := by
  cases h : s addr <;> simp [scratchView,h]

def dot (a : Arena) (b cap : Nat) (s : Physical) : NativeAtomDot14.Caller :=
  ⟨cap,atomFrame b,scratchView s,a.u,a.kept,a.limit⟩

def cls (a : Arena) (b cap : Nat) (s : Physical) : NativeClassReplay14.Caller :=
  ⟨cap,classFrame b,scratchView s,scratchView s,a.u,a.kept,a.limit⟩

variable {b cap : Nat} {a : Arena} (s : Physical) (r : Ref) (lo : Nat)

theorem dot_locals (b : Nat) (j : Nat)
    (mem : j ∈ 2 :: 11 :: NativeDotExpr14.targets) :
    atomIn b s r ((atomFrame b).base+j) = .vacant := by
  simp only [NativeDotExpr14.targets,List.mem_cons,List.not_mem_nil,or_false] at mem
  apply atom_loc <;> omega

theorem dot_ready (room : classRoom b cap) (valid : a.Valid) :
    NativeAtomDot14.ValidCaller (dot a b cap (atomIn b s r)) := by
  refine ⟨atom_fits room,by change 92 ≤ 94; decide,?_,valid.heap,valid.fence⟩
  intro j mem
  change ((scratchView (atomIn b s r) ((atomFrame b).base+j) : Cell NativeDotExpr14.Value)).value = none
  rw [(projection _ _).mpr (dot_locals s r b j mem)]
  rfl

theorem branch_locals (b : Nat) (k : NativeClassUpdate14.Kind) (j : Nat)
    (mem : j ∈ [k.itemOwner,k.site.dst,k.site.left,k.site.right]) :
    classIn b s r lo ((classFrame b).base+j) = .vacant := by
  cases k <;> simp [NativeClassUpdate14.Kind.itemOwner,NativeClassUpdate14.Kind.site] at mem <;>
    apply class_loc <;> omega

theorem class_ready (room : classRoom b cap) (valid : a.Valid) :
    NativeClassReplay14.Ready (cls a b cap (classIn b s r lo)) ∧
    NativeClassTail14.vacant (cls a b cap (classIn b s r lo)) := by
  have atSlot {j : Nat} (hi : j < 100) (one : j ≠ 1) (two : j ≠ 2) :
      (scratchView (classIn b s r lo) ((classFrame b).base+j) : Cell NativeSetCall14.Value) = .vacant :=
    (projection _ _).mpr (class_loc hi one two)
  refine ⟨⟨⟨class_fits room,by change 95 ≤ 100; decide,atSlot (j := 9) (by decide) (by decide) (by decide),
    ?_⟩,?_,valid.heap,valid.fence⟩,?_⟩
  · intro k j mem
    exact (projection _ _).mpr (branch_locals s r lo b k j mem)
  · constructor
    · exact (projection _ _).mpr (class_loc (j := 53) (by decide) (by decide) (by decide))
    · exact (projection _ _).mpr (class_loc (j := 34) (by decide) (by decide) (by decide))
  · intro j mem
    simp only [NativeClassStepFrame14.locals,List.mem_cons,List.not_mem_nil,or_false] at mem
    change ((scratchView (classIn b s r lo) ((classFrame b).base+j) : Cell NativeSetCall14.Value)).value = none
    rw [atSlot (by omega) (by omega) (by omega)]
    rfl

end RegexRel.SourceMatch.Trust.NativeParserStore14

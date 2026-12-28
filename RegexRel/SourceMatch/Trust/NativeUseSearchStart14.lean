module

public import RegexRel.SourceMatch.Trust.NativeUseEpsilon14
public import RegexRel.SourceMatch.Trust.NativeUseSearchQueue14
public import RegexRel.RustSearchMachine

/-! Read each NFA's native start field and use it as the sole seed of
    the epsilon closure. Product search executes the left then right
    closure over their respective native state vectors. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchStart14

open NativeDomainOwners14 (State)
open NativeUseEpsilon14 (View Rows)
open NativeUseSearchQueue14 (WordAt)
open RustNfaArena (Nfa)
open RustSearchMachine (Key Profile Query Side)

def startAddress (view : View) : Nat := view.graph.stateHeader+24

structure SideAt (s : State) (view : View) (g : Nfa) : Prop where
  start : WordAt s.bytes (startAddress view) g.start
  epsilon : Rows s view g

def side (s : State) (v : View) (slots : Nat) : Option (List Nat) := do
  let seed ← NativeReceiverBytesLayout14.readWord s.bytes (startAddress v)
  NativeUseEpsilon14.close s v slots [seed]

theorem side_exact {s : State} {v : View} {g : Nfa} (known : SideAt s v g) (slots : Nat) :
    side s v slots = RustNfaStep.startSubset g slots := by
  simp [side,known.start.loaded,NativeUseEpsilon14.close_exact known.epsilon,RustNfaStep.startSubset]

def Views : Query → Type
  | .single _ => View
  | .product _ _ _ => View × View

def At (s : State) : (query : Query) → Views query → Prop
  | .single g, v => SideAt s v g
  | .product _ left right, (a,b) => SideAt s a left ∧ SideAt s b right

def run (s : State) : (query : Query) → Profile query → Views query → Option (Key query)
  | .single _, profile, v => side s v profile.capacity
  | .product _ _ _, (a,b), (first,second) => do
    let left ← side s first a.capacity
    let right ← side s second b.capacity
    return (left,right)

theorem run_exact {s : State} {query : Query} {views : Views query} (profile : Profile query)
    (known : At s query views) : run s query profile views = RustSearchMachine.start query profile := by
  cases query with
  | single _ => exact side_exact known profile.capacity
  | product _ left right =>
    obtain ⟨a,b⟩ := profile
    obtain ⟨first,second⟩ := views
    simp [run,RustSearchMachine.start,side_exact known.1,side_exact known.2]

theorem run_semantic {s : State} {query : Query} {views : Views query} (profile : Profile query)
    (known : At s query views) :
    ∃ key, run s query profile views = some key ∧ RustSearchMachine.Valid query key ∧
      RustSearchMachine.meaning query key = RustSearchMachine.semanticStart query profile := by
  obtain ⟨key,computed,valid,meaning⟩ := RustSearchMachine.start_correct query profile
  exact ⟨key,(run_exact profile known).trans computed,valid,meaning⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchStart14

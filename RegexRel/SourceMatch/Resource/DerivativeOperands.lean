module

public import RegexRel.SourceMatch.Resource.ResidualIterator

/-! The derivative caller allocates an operand block before entering its
recursive child. An alternation-map callback retains a full exact-size
output block, whereas each binary constructor retains its two-slot box.
The constructor receives the block by move. It remains live during
flattening and is released before deduplication or the final concat
dispatch. Backing allocations and control frames have separate limits. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.DerivativeOperands

open RustResidualAlgebra (Reg)
open RustResidualFrontier (derive nullable)
open Deep (words payload)
open ResidualLayout (inputBytes)
open MatchRelD1MirResidualLayouts (regStride)
open MatchRelD2MirDerivative (callKeys)
open ResidualWorkspace (FrameBelow)
open ResidualIterator.DerivativeAlt (flatCuts flatLimit liveBytes Allowed ceiling)

/-- One suspended callback on the normal miss path. The cap counts
reserved owners, including slots that have yet to be initialized. -/
inductive Call : Reg → Reg → Nat → Bool → Prop where
  | concatHead (head : Reg) (rest : List Reg) :
      Call (.concat (head :: rest)) head 2 false
  | concatTail {head : Reg} (rest : List Reg) (empty : nullable head = true) :
      Call (.concat (head :: rest)) (Reg.mkConcat rest) 2 false
  | alt {parts : List Reg} {part : Reg} (member : part ∈ parts) :
      Call (.alt parts) part parts.length true
  | star (part : Reg) : Call (.star part) part 2 false

theorem call_member {parent child : Reg} {slots : Nat} {mapped : Bool}
    (step : Call parent child slots mapped) : child ∈ callKeys parent := by
  cases step with
  | concatHead => simp [callKeys]
  | concatTail rest empty => simp [callKeys,empty]
  | alt h => exact h
  | star k => simp [callKeys]

def callSchedule : Reg → List (Reg × Nat × Bool)
  | .concat (head :: rest) =>
    (head,2,false) :: if nullable head then [(Reg.mkConcat rest,2,false)] else []
  | .alt parts => parts.map fun part => (part,parts.length,true)
  | .star part => [(part,2,false)]
  | _ => []

theorem call_schedule_iff {parent child : Reg} {slots : Nat} {mapped : Bool} :
    (child,slots,mapped) ∈ callSchedule parent ↔ Call parent child slots mapped := by
  constructor
  · intro h
    cases parent with
    | null | eps | atom => simp [callSchedule] at h
    | alt parts =>
      obtain ⟨part,mem,equal⟩ := List.mem_map.mp h
      cases equal
      exact .alt mem
    | star part =>
      simp only [callSchedule,List.mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact .star _
    | concat parts =>
      cases parts with
      | nil => simp [callSchedule] at h
      | cons head rest =>
        simp only [callSchedule,List.mem_cons] at h
        rcases h with equal | tail
        · cases equal
          exact .concatHead _ _
        · by_cases active : nullable head = true
          · simp only [active,ite_true,List.mem_singleton] at tail
            cases tail
            exact .concatTail rest active
          · simp [active] at tail
  · intro h
    cases h with
    | concatHead => exact List.mem_cons_self
    | concatTail rest empty => simp [callSchedule,empty]
    | alt member => exact List.mem_map.mpr ⟨_,member,rfl⟩
    | star => exact List.mem_cons_self

theorem call_scheduled {parent child : Reg} (member : child ∈ callKeys parent) :
    ∃ slots mapped, Call parent child slots mapped := by
  cases parent with
  | null | eps | atom => simp [callKeys] at member
  | star part =>
    simp only [callKeys,List.mem_singleton] at member
    subst child
    exact ⟨2,false,.star part⟩
  | alt parts => exact ⟨parts.length,true,.alt member⟩
  | concat parts =>
    cases parts with
    | nil => simp [callKeys] at member
    | cons head rest =>
      by_cases h : nullable head = true
      · simp only [callKeys,h,ite_true,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl
        · exact ⟨2,false,.concatHead _ _⟩
        · exact ⟨2,false,.concatTail rest h⟩
      · simp [callKeys,h] at member
        subst child
        exact ⟨2,false,.concatHead _ _⟩

theorem list_weight (parts : List Reg) : parts.length ≤ payload parts := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    have positive := ResidentScratch.positive p
    rw [Deep.payload_cons,List.length_cons]
    omega

/-- The other members pay for their own pending map-output slots even
when the active child is much larger than the rest of the list. -/
theorem member_weight {parts : List Reg} {part : Reg} (member : part ∈ parts) :
    words part + (parts.length - 1) ≤ payload parts := by
  induction parts with
  | nil => simp at member
  | cons first rest ih =>
    rw [Deep.payload_cons,List.length_cons]
    rcases List.mem_cons.mp member with rfl | tail
    · have h := list_weight rest
      omega
    · have pos := ResidentScratch.positive first
      have len := List.length_pos_of_mem tail
      have paid := ih tail
      omega

theorem call_charge {parent child : Reg} {slots : Nat} {mapped : Bool}
    (step : Call parent child slots mapped) :
    words child < words parent ∧ slots ≤ 2 * (words parent - words child) := by
  have smaller := (ResidentScratch.child_width parent).2 child (call_member step)
  refine ⟨smaller,?_⟩
  cases step with
  | alt member =>
    have paid := member_weight member
    rw [(Deep.branch_words _).2] at smaller ⊢
    omega
  | concatHead | concatTail | star => omega

structure Rates where
  resolverFrame : Nat
  mapperFrames : Nat
  constructorFrames : Nat
  iteratorFrames : Nat
  deriving DecidableEq, Repr

/-- Suspended frames from the outer cache miss to a selected recursive
call. The stack can terminate at a private memo hit. The per-site
constructor checks below apply only when that frame takes a miss arm. -/
inductive Path (root : Reg) : Reg → Nat → Nat → Nat → Prop where
  | first : Path root root 0 1 0
  | next {parent child : Reg} {slots depth adapters cap : Nat} {mapped : Bool}
      (prior : Path root parent slots depth adapters)
      (call : Call parent child cap mapped) :
      Path root child (slots+cap) (depth+1) (adapters+if mapped then 1 else 0)

theorem path_frame {root current : Reg} {slots depth adapters : Nat}
    (path : Path root current slots depth adapters) : FrameBelow root current := by
  induction path with
  | first => exact .first
  | next _ call ih => exact .child ih (call_member call)

theorem scheduled {root current : Reg} (frame : FrameBelow root current) :
    ∃ slots depth adapters, Path root current slots depth adapters := by
  induction frame with
  | first => exact ⟨0,1,0,.first⟩
  | child _ child ih =>
    obtain ⟨slots,depth,adapters,path⟩ := ih
    obtain ⟨cap,mapped,call⟩ := call_scheduled child
    exact ⟨_,_,_,.next path call⟩

theorem path_charge {root current : Reg} {slots depth adapters : Nat}
    (path : Path root current slots depth adapters) :
    slots + 2 * words current ≤ 2 * words root ∧
    depth + words current ≤ words root + 1 ∧ adapters < depth := by
  induction path with
  | first => omega
  | next prior call ih =>
    obtain ⟨strict,paid⟩ := call_charge call
    split <;> omega

def ancestorBytes (key : Nat) := inputBytes (2*key)

def controlBytes (r : Rates) (depth adapters : Nat) :=
  r.resolverFrame * depth + r.mapperFrames * adapters

def stackBytes (r : Rates) (key : Nat) :=
  controlBytes r key key + r.constructorFrames + r.iteratorFrames

theorem path_paid (r : Rates) {key : Nat} {root current : Reg} {slots depth adapters : Nat}
    (rootSize : words root ≤ key) (path : Path root current slots depth adapters) :
    inputBytes slots ≤ ancestorBytes key ∧
    controlBytes r depth adapters + r.constructorFrames + r.iteratorFrames ≤ stackBytes r key := by
  obtain ⟨space,rounds,mapCount⟩ := path_charge path
  have existsNode := ResidentScratch.positive current
  have depthRoom : depth ≤ key := by omega
  have adaptersRoom : adapters ≤ key := by omega
  have spaceRoom : slots ≤ 2*key := by omega
  exact ⟨Nat.mul_le_mul_left _ spaceRoom,
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ depthRoom) (Nat.mul_le_mul_left _ adaptersRoom)) _) _⟩

/-- A null operand ends concat immediately. The retained prefix of
batches records only the actual growth attempts before that return. -/
def concatBatches : List Reg → List (List Reg)
  | [] | .null :: _ => []
  | .eps :: rest => [] :: concatBatches rest
  | .concat inner :: rest => inner :: concatBatches rest
  | part :: rest => [part] :: concatBatches rest

theorem concat_batches_exact {parts flat : List Reg}
    (normal : Reg.flattenConcat parts = some flat) : (concatBatches parts).flatten = flat := by
  induction parts generalizing flat with
  | nil => cases normal; rfl
  | cons x xs ih =>
    cases x <;> simp only [Reg.flattenConcat] at normal
    · cases normal
    · exact ih normal
    all_goals
      obtain ⟨tail,succeeds,rfl⟩ := Option.map_eq_some_iff.mp normal
      simp [concatBatches,ih succeeds]

theorem concat_prefix_weight (parts : List Reg) : payload (concatBatches parts).flatten ≤ payload parts := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    cases part <;> simp only [concatBatches,List.flatten_cons,Deep.payload_append,Deep.payload_cons]
    · exact Nat.zero_le _
    · simpa only [show payload [] = 0 from rfl,Nat.zero_add] using
        ih.trans (Nat.le_add_left (payload rest) (words .eps))
    · simpa only [Deep.payload_cons,show payload [] = 0 from rfl,Nat.add_zero] using
        Nat.add_le_add_left ih (words (.atom _))
    · rw [(Deep.branch_words _).1]
      omega
    · simpa only [Deep.payload_cons,show payload [] = 0 from rfl,Nat.add_zero] using
        Nat.add_le_add_left ih (words (.alt _))
    · simpa only [Deep.payload_cons,show payload [] = 0 from rfl,Nat.add_zero] using
        Nat.add_le_add_left ih (words (.star _))

inductive Cut where
  | concatEntry (parts : List Reg)
  | concatFlatten (parts : List Reg) (old next : Nat)
  | altEntry (parts : List Reg)
  | altWork (parts : List Reg) (cut : ResidualIterator.DerivativeAlt.Cut)
  deriving Repr

def localBytes (c : Cut) : Nat :=
  match c with
  | .concatEntry parts | .altEntry parts => inputBytes parts.length
  | .concatFlatten parts old next =>
    inputBytes parts.length + inputBytes next + if old = next then 0 else inputBytes old
  | .altWork parts cut =>
    liveBytes parts (Reg.canonicalAlt parts).length cut +
      match cut with
      | .flatten .. => inputBytes parts.length
      | _ => 0

def concatWindows (c : Scalar) : Reg → List (List Reg)
  | .concat (head :: rest) => [rest,[derive c head,Reg.mkConcat rest]]
  | .star inner => [[derive c inner,.star inner]]
  | _ => []

theorem concat_windows_sub {c : Scalar} {key : Reg} {parts : List Reg}
    (h : parts ∈ concatWindows c key) : parts ∈ ResidentScratch.windows c key := by
  cases key with
  | null | eps | atom | star => exact h
  | alt => simp [concatWindows] at h
  | concat parts' =>
    cases parts' with
    | nil => exact h
    | cons head rest =>
      simp only [concatWindows,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp [ResidentScratch.windows]

/-- The shared operand lists used by constructor execution. A suffix and
head branch are constructed in sequence while the nullable alternative
adds a distinct constructor with its own two-slot block. -/
def Sites (c : Scalar) (key : Reg) : Cut → Prop
  | .concatEntry parts => parts ∈ concatWindows c key
  | .concatFlatten parts old next =>
    parts ∈ concatWindows c key ∧ (old,next) ∈ flatCuts 0 0 (concatBatches parts)
  | .altEntry parts => parts ∈ ResidualWorkspace.altWindows c key
  | .altWork parts cut => parts ∈ ResidualWorkspace.altWindows c key ∧ Allowed parts cut

/-- The vector capacities at each live cut. A retired flatten allocation
is listed only when the append relocates the live buffer. -/
def vectors : Cut → List Nat
  | .concatEntry parts | .altEntry parts => [parts.length]
  | .concatFlatten parts old next | .altWork parts (.flatten old next) =>
    parts.length :: next :: if old = next then [] else [old]
  | .altWork parts .dedup => [ResidualIterator.DerivativeAlt.flatCapacity parts]
  | .altWork parts .collect | .altWork parts .sort =>
    [ResidualDrain.collectCapacity (Reg.canonicalAlt parts).length]
  | .altWork parts .result =>
    [ResidualIterator.DerivativeAlt.retainedCapacity (Reg.canonicalAlt parts).length]

theorem vector_charged {cut : Cut} {cap : Nat} (member : cap ∈ vectors cut) :
    inputBytes cap ≤ localBytes cut := by
  cases cut with
  | concatEntry parts | altEntry parts =>
    simp only [vectors,List.mem_singleton] at member
    subst cap
    rfl
  | concatFlatten parts old next =>
    by_cases same : old = next <;>
      simp only [vectors,localBytes,same,ite_true,ite_false,List.mem_cons,
        List.not_mem_nil,or_false,Nat.add_zero] at member ⊢
    all_goals rcases member with rfl | rfl | rfl <;> omega
  | altWork parts cut =>
    cases cut with
    | flatten old next =>
      by_cases same : old = next <;>
        simp only [vectors,localBytes,liveBytes,same,ite_true,ite_false,List.mem_cons,
          List.not_mem_nil,or_false,Nat.add_zero] at member ⊢
      all_goals rcases member with rfl | rfl | rfl <;> omega
    | dedup | collect | sort | result =>
      simp only [vectors,List.mem_singleton] at member
      subst cap
      simp only [localBytes,liveBytes,Nat.add_zero]
      omega

def localCeiling (n : Nat) := inputBytes n + ceiling n

def heapBytes (key width : Nat) := ancestorBytes key + localCeiling width

theorem ceiling_flat (n : Nat) : 2 * inputBytes (flatLimit n) ≤ ceiling n := by
  exact le_max_left _ _

theorem local_paid {key : Reg} {c : Scalar} {n : Nat}
    (width : ∀ parts ∈ ResidentScratch.windows c key, payload parts ≤ n)
    {cut : Cut} (site : Sites c key cut) : localBytes cut ≤ localCeiling n := by
  have mono {a b : Nat} (h : a ≤ b) : inputBytes a ≤ inputBytes b :=
    Nat.mul_le_mul_left _ h
  have operands (parts : List Reg) (h : parts ∈ ResidentScratch.windows c key) :
      inputBytes parts.length ≤ inputBytes n := mono ((list_weight _).trans (width _ h))
  cases cut with
  | concatEntry parts =>
    exact (operands _ (concat_windows_sub site)).trans (Nat.le_add_right ..)
  | altEntry parts =>
    exact (operands _ (ResidualWorkspace.alt_windows_sub site)).trans (Nat.le_add_right ..)
  | concatFlatten parts old next =>
    obtain ⟨member,growth⟩ := site
    have window := concat_windows_sub member
    have cap : (concatBatches parts).flatten.length ≤ n :=
      (list_weight _).trans ((concat_prefix_weight parts).trans (width _ window))
    have limits : flatLimit ((concatBatches parts).flatten.length) ≤ flatLimit n := by
      unfold flatLimit
      omega
    obtain ⟨allCuts,_⟩ := ResidualIterator.DerivativeAlt.flat_trace (concatBatches parts)
      (Nat.zero_le 0) (Nat.zero_le _)
    obtain ⟨oldCap,newCap⟩ := allCuts _ growth
    simp only [Nat.zero_add] at oldCap newCap
    have oldBytes := mono (oldCap.trans limits)
    have newBytes := mono (newCap.trans limits)
    have input := operands _ window
    have oldAfter := ceiling_flat n
    simp only [localBytes,localCeiling]
    split <;> omega
  | altWork parts cut =>
    obtain ⟨member,allowed⟩ := site
    have window := ResidualWorkspace.alt_windows_sub member
    have raw := (list_weight _).trans ((Deep.flatten_alt parts).trans (width _ window))
    have survivors := (list_weight _).trans ((Deep.canonical_alt parts).trans (width _ window))
    have cost := ResidualIterator.DerivativeAlt.live_bound raw survivors cut allowed
    have input := operands _ window
    cases cut <;> simp only [localBytes,localCeiling,Nat.add_zero] <;> omega

theorem window_paid {b : ResidentScratch.Budget} {root current : Reg} {c : Scalar}
    {slots depth adapters : Nat} (small : words root ≤ b.key) (normal : root.Normal)
    (path : Path root current slots depth adapters) (r : Rates)
    {cut : Cut} (site : Sites c current cut) :
    inputBytes slots + localBytes cut ≤ heapBytes b.key (ResidualWorkspace.derivativeWidth b) ∧
    controlBytes r depth adapters + r.constructorFrames + r.iteratorFrames ≤ stackBytes r b.key := by
  have bounds := path_paid r small path
  obtain ⟨valid,size⟩ := ResidualWorkspace.frame_below normal (path_frame path)
  have limit := size.trans small
  have width := Nat.mul_le_mul (Nat.mul_le_mul_left 5 limit) limit
  exact ⟨Nat.add_le_add bounds.1 (local_paid
    (fun parts h => ((ResidentScratch.derivation_width c current valid).2 parts h).trans width) site),bounds.2⟩

end RegexRel.SourceMatch.Resource.DerivativeOperands

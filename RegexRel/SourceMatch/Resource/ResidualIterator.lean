module

public import RegexRel.SourceMatch.Resource.ResidualDrainRoutes

/-! An operation trace for the normal HashSet IntoIter -> Vec
collection. The Vec fallback pulls once, reads the lower size hint,
reserves max(4, lower + 1) slots for a nonempty 8-byte element type,
then extends from the same iterator. The exact hint is the count of
remaining owners. A checked trace has a single initial reservation,
no grow during extension, and an iterator drop before the sort. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualIterator

open MatchRelD1MirResidualLayouts (regStride)
open ResidualLifetime.DagVisitor (Buffers)
open ResidualDrain (collectCapacity memoBytes)
open ResidualLayout (inputBytes visitorResident VisitorLayout)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm Plan)
open MatchRelD3MemoWalk (TermKey)
open ResidentScratch (Budget grouped)
open RouteStorage (visitPlan)

inductive Event where
  | pull (hasOwner : Bool) (capacity : Nat)
  | lowerHint (remaining : Nat)
  | reserve (capacity : Nat)
  | write (slot capacity : Nat)
  | dropIterator (capacity : Nat)
  deriving DecidableEq, Repr

def Event.bytes (b : Buffers) : Event → Nat
  | .pull _ cap | .reserve cap | .write _ cap => visitorResident b + inputBytes cap
  | .lowerHint _ => visitorResident b
  | .dropIterator cap => memoBytes b + inputBytes cap

def Event.capacity : Event → Nat
  | .pull _ cap | .reserve cap | .write _ cap | .dropIterator cap => cap
  | .lowerHint _ => 0

def Event.writeSlot : Event → Option (Nat × Nat)
  | .write slot cap => some (slot,cap)
  | _ => none

def Event.reserved : Event → Option Nat
  | .reserve cap => some cap
  | _ => none

def tailEvents (capacity cursor : Nat) : Nat → List Event
  | 0 => [.pull false capacity,.dropIterator capacity]
  | count+1 => .pull true capacity :: .write cursor capacity :: tailEvents capacity (cursor+1) count

def extend {A : Type} (capacity cursor : Nat) (writtenRev : List A) :
    List A → Option (List A × List Event)
  | [] => some (writtenRev.reverse, tailEvents capacity cursor 0)
  | owner :: pending =>
    if cursor < capacity then do
      let (output,trace) ← extend capacity (cursor+1) (owner :: writtenRev) pending
      pure (output,.pull true capacity :: .write cursor capacity :: trace)
    else none

def lowerHint {A : Type} (pending : List A) := pending.length

def request (lower : Nat) := max 4 (min (2^64-1) (lower+1))

structure Result (A : Type) where
  entries : List A
  capacity : Nat
  trace : List Event

def collect {A : Type} : List A → Option (Result A)
  | [] => some ⟨[],0,[.pull false 0,.dropIterator 0]⟩
  | owner :: pending => do
    let lower := lowerHint pending
    let initial := request lower
    let (output,trace) ← extend initial 1 [owner] pending
    pure ⟨output,initial,.pull true 0 :: .lowerHint lower :: .reserve initial :: .write 0 initial :: trace⟩

theorem extend_exact {A : Type} (pending writtenRev : List A) (capacity cursor : Nat)
    (room : cursor + pending.length ≤ capacity) :
    extend capacity cursor writtenRev pending =
      some (writtenRev.reverse ++ pending,tailEvents capacity cursor pending.length) := by
  induction pending generalizing cursor writtenRev with
  | nil => simp [extend]
  | cons owner pending ih =>
    simp only [List.length_cons] at room
    rw [extend,ite_eq_left (by omega),ih (owner :: writtenRev) (cursor+1) (by omega)]
    simp [tailEvents,List.reverse_cons,List.append_assoc]

def operations (n : Nat) : List Event :=
  match n with
  | 0 => [.pull false 0,.dropIterator 0]
  | k+1 =>
    let cap := collectCapacity (k+1)
    .pull true 0 :: .lowerHint k :: .reserve cap :: .write 0 cap :: tailEvents cap 1 k

private theorem tail_shape (capacity cursor size : Nat) :
    ((tailEvents capacity cursor size).filterMap Event.reserved = []) ∧
    ((tailEvents capacity cursor size).filterMap (fun e => e.writeSlot.map Prod.fst) =
      List.range' cursor size) ∧
    (tailEvents capacity cursor size).getLast? = some (.dropIterator capacity) := by
  induction size generalizing cursor with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨reserve,writes,drop⟩ := ih (cursor+1)
    exact ⟨reserve,congrArg (List.cons cursor) writes,
      by simp only [tailEvents,List.getLast?_cons,drop,Option.getD_some]⟩

theorem trace_shape (n : Nat) :
    ((operations n).filterMap Event.reserved = if n = 0 then [] else [collectCapacity n]) ∧
    ((operations n).filterMap (fun e => e.writeSlot.map Prod.fst) = List.range' 0 n) ∧
    (operations n).getLast? = some (.dropIterator (collectCapacity n)) := by
  cases n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n =>
    obtain ⟨reserve,writes,drop⟩ := tail_shape (collectCapacity (n+1)) 1 n
    exact ⟨congrArg (List.cons (collectCapacity (n+1))) reserve,
      congrArg (List.cons 0) writes,by simp only [operations,List.getLast?_cons,drop,Option.getD_some]⟩

theorem collect_exact {A : Type} (entries : List A) (width : entries.length < 2^63) :
    collect entries = some ⟨entries,collectCapacity entries.length,operations entries.length⟩ := by
  cases entries with
  | nil => rfl
  | cons owner pending =>
    have requestExact : request (lowerHint pending) = collectCapacity (owner :: pending).length := by
      unfold request lowerHint collectCapacity
      rw [List.length_cons,ite_eq_right (by omega),Nat.min_eq_right (by simp only [List.length_cons] at width; omega)]
    rw [collect]
    dsimp only
    rw [requestExact,extend_exact _ _ _ _ (by
      simpa only [List.length_cons,Nat.add_comm] using
        ResidualDrain.capacity_fits (owner :: pending).length)]
    simp [operations,lowerHint]

theorem tail_room {size cursor capacity : Nat} (room : cursor + size ≤ capacity)
    {event : Event} (part : event ∈ tailEvents capacity cursor size) :
    event.capacity = capacity ∧ ∀ i cap, event.writeSlot = some (i,cap) → i < cap := by
  induction size generalizing cursor with
  | zero =>
    simp only [tailEvents,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl <;> simp [Event.capacity,Event.writeSlot]
  | succ n ih =>
    simp only [tailEvents,List.mem_cons] at part
    rcases part with rfl | rfl | rest
    · simp [Event.capacity,Event.writeSlot]
    · simp only [Event.capacity,Event.writeSlot,Option.some.injEq,Prod.mk.injEq,true_and]
      intro i cap he
      omega
    · exact ih (by omega) rest

theorem operation_room {n : Nat} {event : Event} (part : event ∈ operations n) :
    event.capacity ≤ collectCapacity n ∧ ∀ i cap, event.writeSlot = some (i,cap) → i < cap := by
  cases n with
  | zero =>
    simp only [operations,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl <;> simp [Event.capacity,Event.writeSlot,collectCapacity]
  | succ n =>
    simp only [operations,List.mem_cons] at part
    rcases part with rfl | rfl | rfl | rfl | rest
    · simp [Event.capacity,Event.writeSlot]
    · simp [Event.capacity,Event.writeSlot]
    · simp [Event.capacity,Event.writeSlot]
    · have nonempty := ResidualDrain.capacity_fits (n+1)
      simp only [Event.capacity,Event.writeSlot,Option.some.injEq,Prod.mk.injEq,true_and,le_refl]
      intro i cap he
      omega
    · have restRoom : 1+n ≤ collectCapacity (n+1) := by
        rw [Nat.add_comm]
        exact ResidualDrain.capacity_fits _
      obtain ⟨same,fits⟩ := tail_room restRoom rest
      exact ⟨same.le,fits⟩

theorem event_charged (b : Buffers) {n : Nat} {event : Event} (part : event ∈ operations n) :
    event.bytes b ≤ ResidualDrain.liveBytes b n (collectCapacity n) .collecting := by
  have bytes := Nat.mul_le_mul_left regStride (operation_room part).1
  cases event <;> simp only [Event.capacity,Event.bytes,inputBytes,ResidualDrain.liveBytes] at bytes ⊢
  all_goals simp only [memoBytes,visitorResident] at *
  all_goals omega

/-- The consuming iterator is still live when collection reaches its
full allocation. That cut attains the allocation bound on this trace. -/
theorem collector_peak_attained (b : Buffers) (n : Nat) :
    ∃ e ∈ operations n, e.bytes b = ResidualDrain.liveBytes b n (collectCapacity n) .collecting := by
  cases n with
  | zero => exact ⟨.pull false 0,List.mem_cons_self, rfl⟩
  | succ n =>
    exact ⟨.reserve (collectCapacity (n+1)),
      by simp only [operations,List.mem_cons]; tauto,rfl⟩

def captureOrdered (lines : List String) : List String → Bool
  | [] => true
  | needle :: needles =>
    match lines.dropWhile (fun line => !(line.contains needle)) with
    | [] => false
    | _ :: rest => captureOrdered rest needles

def captureBody (lines : List String) (title : String) : Option (List String) :=
  match lines.dropWhile (· != title) with
  | [] => none
  | _ :: rest => some (rest.takeWhile (· != "}"))

/-- The selected instructions include each wrapper from the typed
collector to its fallback and extend loop, along with the remaining
count read and update. -/
def captureChecks : List (String × List String) :=
  let setIter := "std::collections::hash::set::IntoIter<regexrel::residual::Reg>"
  let vec := "alloc::vec::Vec<regexrel::residual::Reg>"
  let fromIter := "<" ++ vec ++ " as core::iter::traits::collect::FromIterator<regexrel::residual::Reg>>::from_iter::<" ++ setIter ++ ">"
  let specialize := "<" ++ vec ++ " as alloc::vec::spec_from_iter::SpecFromIter<regexrel::residual::Reg, " ++ setIter ++ ">>::from_iter"
  let fallback := "<" ++ vec ++ " as alloc::vec::spec_from_iter_nested::SpecFromIterNested<regexrel::residual::Reg, " ++ setIter ++ ">>::from_iter"
  let extendCall := "<" ++ vec ++ " as alloc::vec::spec_extend::SpecExtend<regexrel::residual::Reg, " ++ setIter ++ ">>::spec_extend"
  let extendLoop := "<" ++ vec ++ ">::extend_desugared::<" ++ setIter ++ ">"
  [
    ("; <regexrel::antimirov::RawForm>::flatten", [
      "HashSet<regexrel::residual::Reg> as core::iter::traits::collect::IntoIterator>::into_iter",
      "Iterator>::collect::<alloc::vec::Vec<regexrel::residual::Reg>>",
      "<[regexrel::residual::Reg]>::sort_by::<regexrel::residual::reg_ord>",
      "drop_glue::<std::collections::hash::set::HashSet<(usize, regexrel::residual::Reg)>>",
      "drop_glue::<std::collections::hash::set::HashSet<usize>>"]),
    ("; <" ++ setIter ++ " as core::iter::traits::iterator::Iterator>::collect::<" ++ vec ++ ">",
      [fromIter]),
    ("; " ++ fromIter, [specialize]),
    ("; " ++ specialize, [fallback]),
    ("; " ++ extendCall, [extendLoop]),
    ("; " ++ fallback, [
      "Iterator>::next",
      "br i1 %5, label %bb3, label %bb12",
      "Iterator>::size_hint",
      "store i64 0, ptr %_0, align 8",
      "drop_glue::<std::collections::hash::set::IntoIter<regexrel::residual::Reg>>",
      "@llvm.uadd.sat.i64(i64 %lower, i64 1)",
      "@llvm.umax.i64(i64 4, i64 %v2)",
      "i64 %initial_capacity, i64 8, i64 8",
      "store ptr %src, ptr %_26, align 8",
      "store i64 1, ptr %14, align 8",
      extendCall]),
    ("; <std::collections::hash::set::IntoIter<regexrel::residual::Reg> as core::iter::traits::iterator::Iterator>::size_hint", [
      "getelementptr inbounds i8, ptr %self, i64 24",
      "getelementptr inbounds i8, ptr %0, i64 32",
      "%_2 = load i64, ptr %1, align 8",
      "%_4 = load i64, ptr %3, align 8",
      "store i64 %_2, ptr %_0, align 8",
      "store i64 %_4, ptr %5, align 8"]),
    ("; <hashbrown::raw::RawIntoIter<(regexrel::residual::Reg, ())> as core::iter::traits::iterator::Iterator>::next", [
      "getelementptr inbounds i8, ptr %self, i64 24",
      "getelementptr inbounds i8, ptr %0, i64 32",
      "%2 = icmp eq i64 %_9, 0",
      "br i1 %2, label %bb3, label %bb4",
      "store ptr null, ptr %nxt, align 8",
      "RawIterRange<(regexrel::residual::Reg, ())>>::next_impl::<false>",
      "%9 = sub i64 %8, 1",
      "store i64 %9, ptr %5, align 8"]),
    ("; " ++ extendLoop, [
      "Iterator>::next",
      "br i1 %5, label %bb3, label %bb9",
      "drop_glue::<std::collections::hash::set::IntoIter<regexrel::residual::Reg>>",
      "%_8 = icmp eq i64 %len, %8",
      "br i1 %_8, label %bb4, label %bb7",
      "%dst = getelementptr inbounds nuw ptr, ptr %_23, i64 %len",
      "store ptr %src, ptr %dst, align 8",
      "%new_len = add i64 %len, 1",
      "<alloc::vec::Vec<regexrel::residual::Reg>>::reserve",
      "store i64 %new_len, ptr %11, align 8",
      "br label %bb1"])
  ]

def libraryShape (llvm : String) : Bool :=
  let rows := Artifact.rows llvm
  captureChecks.all fun (title,pieces) =>
    match captureBody rows title with
    | none => false
    | some body => captureOrdered body pieces

/-- Keep the original instructions in the inspected bodies, so that
targeted negative controls do not rewrite unrelated generated code. -/
def libraryExcerpt (llvm : String) : String :=
  let rows := Artifact.rows llvm
  Artifact.join (captureChecks.flatMap fun (title,_) =>
    match captureBody rows title with
    | none => []
    | some body => title :: body ++ ["}"])

def Recorded (l : ResidualBudget.Rates) (b : Budget) (hash : TermKey → UInt64)
    (key : NormalForm) (c : Scalar) (table : Residual.Tables NormalForm TermKey Plan)
    (entries : List Reg) {before : Nat}
    (finish : ResidualBudget.Completion l b hash key c table entries before) (heap : Nat) : Prop :=
  ∃ buffers n peak, VisitorLayout MatchRelD3MirDag.empty ResidualLifetime.DagVisitor.zero
    (visitPlan (grouped hash c key table.memo)) buffers n peak ∧
    collect entries = some ⟨entries,collectCapacity entries.length,operations entries.length⟩ ∧
    ∀ e ∈ operations entries.length,
      ResidualDrain.fixed l hash key c table finish.output + e.bytes buffers ≤ heap ∧
      ∀ i cap, e.writeSlot = some (i,cap) →
        regStride*i % MatchRelD1MirResidualLayouts.regStrideAlign = 0 ∧
        regStride*i + regStride ≤ inputBytes cap ∧ regStride*i + regStride < 2^63

theorem recorded {l : ResidualBudget.Rates} {b : Budget} {hash : TermKey → UInt64}
    {key : NormalForm} {c : Scalar} {table : Residual.Tables NormalForm TermKey Plan}
    {entries : List Reg} {before heap : Nat}
    {finish : ResidualBudget.Completion l b hash key c table entries before}
    (bounded : ResidualDrain.Fits l b hash key c table entries finish heap) :
    Recorded l b hash key c table entries finish heap := by
  obtain ⟨buffers,n,peak,walk,_,cuts⟩ := bounded
  obtain ⟨paid,signed,_,_⟩ :=
    cuts (collectCapacity entries.length) (ResidualDrain.capacity_fits _) le_rfl
  have len := Nat.mul_le_mul_left regStride (ResidualDrain.capacity_fits entries.length)
  have width : entries.length < 2^63 := by
    unfold inputBytes at signed
    rw [show regStride = 8 from rfl] at len signed
    omega
  refine ⟨buffers,n,peak,walk,collect_exact _ width,?_⟩
  intro event member
  refine ⟨(Nat.add_le_add_left (event_charged buffers member) _).trans (paid .collecting),?_⟩
  intro i cap writes
  have capEq : event.capacity = cap := by
    cases event <;> simp_all [Event.writeSlot,Event.capacity]
  have capRoom := capEq ▸ (operation_room member).1
  exact ResidualLayout.input_slots ((Nat.mul_le_mul_left regStride capRoom).trans_lt signed)
    i ((operation_room member).2 i cap writes)

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode orient send)
open MatchConfig (Job)
open RegexConfig (Selection)
open MatchRelD1MirInit (antimirovInitial)
open MatchRelD3MirRawConstruct (inspectedMemo)
open ResidualCheck (Iterations)
open Residual (Certificate Tables)

def CheckedCall (r : ResidualCheck.Rates) (b : Budget) (p : ResidualLayout.Price) (heap : Nat)
    (hash : TermKey → UInt64) (key : NormalForm) (c : Scalar) (table : Tables NormalForm TermKey Plan) : Prop :=
  ResidualLayout.PartialBlocks r b p hash key c table ∧
  ∀ entries, entries.Perm (ResidualBudget.collected (grouped hash c key table.memo)) →
    ∃ finish : ResidualBudget.Completion r.finish b hash key c table entries p.worker.worker,
      Recorded r.finish b hash key c table entries finish heap

def Certified (r : ResidualCheck.Rates) (p : ResidualLayout.Price) (heap : Nat) (j : Job)
    (clock : Public.Time) (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let dir := mode sel.orientation
  let sent := send dir j.subject
  let expr := orient dir receipt.analysis.tree.expr
  let req := native.request j.pattern j.subject
  let cfg := Anti.config req
  let first := antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
  let b := ResidentScratch.antimirov first sent cfg.cap
  let h := Builtin.hashes.partials
  ∃ result,
    Certificate .antimirov Residual.form Residual.edge (Residual.formRule h)
      first sent cfg clock.worker (MatchRelD1MirCallKeyBudget.partialRouteCharge first sent) result ∧
    MatchOrient.receive dir (Anti.raw clock.worker expr sent req) = receipt.analysis.raw ∧
    ResidualLayout.CollectionCuts .antimirov Residual.form Residual.edge h cfg.cap
      (Residual.tables result.live result.memo) b.rows ∧
    Iterations .antimirov Residual.form Residual.edge (inspectedMemo h)
      (Residual.formRule h) cfg.cap first sent result (CheckedCall r b p heap h)

theorem certified {r : ResidualCheck.Rates} {p : ResidualLayout.Price} {heap : Nat} {j : Job}
    {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (drain : ResidualDrainRoutes.Certified r p heap j clock native sel receipt) :
    Certified r p heap j clock native sel receipt := by
  obtain ⟨result,cert,answer,cuts,iterations⟩ := drain
  refine ⟨result,cert,answer,cuts,?_⟩
  intro n charged
  obtain ⟨s,memo,c,move,history,index,scalar,step,suffix,call⟩ := iterations n charged
  refine ⟨s,memo,c,move,history,index,scalar,step,suffix,?_⟩
  intro absent
  obtain ⟨key,next,atKey,resolved,blocks,finished⟩ := call absent
  refine ⟨key,next,atKey,resolved,blocks,?_⟩
  intro entries order
  obtain ⟨finish,bounded⟩ := finished entries order
  exact ⟨finish,recorded bounded⟩

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}

/-- After the public process guard, every actual Antimirov resolver miss
has the concrete normal collection trace and checked element offsets. -/
theorem process {r : ResidualRoutes.Rates} {heap stack : Nat}
    (pin : ProcessPin.load files = some image)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (admission : ResidualDrainRoutes.precheck r native request.options.selection request.pattern request.subject
      request.options.json header.size heap stack = true)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    ∃ p tree receipt,
      ResidualDrainRoutes.estimate r native request.options.selection request.pattern request.subject
        request.options.json header.size = .ok (some p) ∧
      prepare native request.pattern request.subject = .ok tree ∧
      (ResidualDrainRoutes.Plan.memory p).total ≤ heap ∧
      (ResidualDrainRoutes.Plan.memory p).total < 2^63 ∧ p.stack ≤ stack ∧ p.stack < 2^63 ∧
      ResidualDrain.pinnedSchedule files.builtin.publicFiles.nfa.mir = true ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      RouteStorage.Phases r.phases files request fs native header clock ns tree p.base receipt ∧
      Certified r.residual ⟨p.workspace,0⟩ (ResidualDrainRoutes.Plan.memory p).working
        (request.job fs (planFor tree).states (planFor tree).edges) clock native request.options.selection receipt := by
  obtain ⟨p,tree,receipt,price,ready,heapRoom,heapSigned,stackRoom,stackSigned,mir,pub,phases,drain⟩ :=
    ResidualDrainRoutes.process pin ordinary startup admission time rendered
  exact ⟨p,tree,receipt,price,ready,heapRoom,heapSigned,stackRoom,stackSigned,mir,pub,phases,certified drain⟩


namespace DerivativeAlt

open SourceRelation.Checked.NativeTarget (grow usable bucketLimit)
open ResidualLayout (tableBytes)
open Deep (words payload)
open ResidentScratch (Budget)
open ResidualWorkspace (FrameBelow altWindows derivativeWidth heapBytes)
open MatchRelD2Steps (MemoKey)
open MatchRelD2MirDerivative (recursiveMemoWithConstructs)

def pinnedSchedule (mir : ByteArray) :=
  PublicPin.checkImage mir [BuiltinPin.pin70558]

theorem schedule_bound {files : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : ProcessPin.load files = some p) :
    pinnedSchedule files.builtin.publicFiles.nfa.mir = true := by
  obtain ⟨source,utf8,details⟩ := BuiltinPin.library_bound (ProcessPin.builtin_bound pin)
  exact PublicPin.image_iff.mpr ⟨source,utf8,by
    intro b member
    simp only [List.mem_singleton] at member
    subst b
    apply details
    apply List.mem_append.mpr
    exact Or.inr (List.mem_of_getElem? (i := 83) rfl)⟩

/-- Each operand is ignored, moved as one owner, or extended from the
child slice as one bulk request, matching the three normal MIR arms. -/
def batch : Reg → List Reg
  | .null => []
  | .alt xs => xs
  | x => [x]

theorem batches_exact (parts : List Reg) :
    (parts.map batch).flatten = Reg.flattenAlt parts := by
  induction parts with
  | nil => rfl
  | cons part parts ih => cases part <;> simp [batch,Reg.flattenAlt,ih]

def flatLimit (n : Nat) := max 4 (2*n)

theorem grow_limit {used old next : Nat} (prior : old ≤ flatLimit used) (more : used ≤ next) :
    grow old next 4 ≤ flatLimit next := by
  unfold grow flatLimit at *
  split <;> omega

/-- The list of reserve cuts gives the final old/new capacity of each
push or extension request. Unchanged capacities have no retired block. -/
def flatCuts (used slots : Nat) : List (List Reg) → List (Nat × Nat)
  | [] => []
  | xs :: rest =>
    let next := used + xs.length
    let capacity := grow slots next 4
    (slots,capacity) :: flatCuts next capacity rest

def flatCapacity (parts : List Reg) :=
  let cuts := flatCuts 0 0 (parts.map batch)
  cuts.getLast?.map Prod.snd |>.getD 0

theorem flat_trace {used slots : Nat} (batches : List (List Reg))
    (room : used ≤ slots) (bounded : slots ≤ flatLimit used) :
    (∀ cut ∈ flatCuts used slots batches,
      cut.1 ≤ flatLimit (used + batches.flatten.length) ∧
      cut.2 ≤ flatLimit (used + batches.flatten.length)) ∧
    let last := ((flatCuts used slots batches).getLast?.map Prod.snd).getD slots
    used + batches.flatten.length ≤ last ∧ last ≤ flatLimit (used+batches.flatten.length) := by
  induction batches generalizing used slots with
  | nil => simp [flatCuts,room,bounded]
  | cons xs rest ih =>
    let next := used + xs.length
    let grown := grow slots next 4
    have limit := grow_limit bounded (Nat.le_add_right used xs.length)
    have filled : next ≤ grown := by unfold grown grow; split <;> omega
    have finalWidth : used + (xs :: rest).flatten.length = next + rest.flatten.length := by
      simp [next,Nat.add_assoc]
    rw [finalWidth]
    obtain ⟨cuts,endFit⟩ := ih filled limit
    dsimp only at endFit
    refine ⟨?_,?_⟩
    · intro cut member
      change cut ∈ (slots,grown) :: flatCuts next grown rest at member
      rcases List.mem_cons.mp member with rfl | later
      · have base : flatLimit used ≤ flatLimit (next + rest.flatten.length) := by
          unfold flatLimit next
          omega
        have recent : flatLimit next ≤ flatLimit (next + rest.flatten.length) := by
          unfold flatLimit
          omega
        exact ⟨bounded.trans base,limit.trans recent⟩
      · exact cuts _ later
    · change next + rest.flatten.length ≤
          (((slots,grown) :: flatCuts next grown rest).getLast?.map Prod.snd).getD slots ∧
        (((slots,grown) :: flatCuts next grown rest).getLast?.map Prod.snd).getD slots ≤
          flatLimit (next + rest.flatten.length)
      cases h : (flatCuts next grown rest).getLast? <;>
        simpa [List.getLast?_cons,h] using endFit

theorem flat_storage (parts : List Reg) :
    let n := (Reg.flattenAlt parts).length
    n ≤ flatCapacity parts ∧ flatCapacity parts ≤ flatLimit n ∧
    ∀ cut ∈ flatCuts 0 0 (parts.map batch), cut.1 ≤ flatLimit n ∧ cut.2 ≤ flatLimit n := by
  obtain ⟨cuts,last⟩ := flat_trace (parts.map batch) (Nat.zero_le 0) (Nat.zero_le _)
  dsimp only at last
  simp only [Nat.zero_add,batches_exact] at cuts last
  exact ⟨last.1,last.2,cuts⟩

def rawTable (parts : List Reg) := ResidualLifetime.bucketSlots (Reg.flattenAlt parts).length

theorem dedup_insert_fits (parts : List Reg) {read unique : Nat}
    (attempt : read < (Reg.flattenAlt parts).length) (seenSoFar : unique ≤ read) :
    unique+1 ≤ usable (rawTable parts) := by
  have room : (Reg.flattenAlt parts).length ≤ usable (rawTable parts) :=
    ResidualLifetime.bucket_occupied _
  omega

/-- The producer's Vec is dropped before moving the set into its
consuming iterator. After the sort, a singleton pop and an empty result
release the collected Vec, while a larger result transfers it. -/
inductive Cut where
  | flatten (old next : Nat)
  | dedup
  | collect
  | sort
  | result
  deriving DecidableEq, Repr

def retainedCapacity (survivors : Nat) :=
  if survivors ≤ 1 then 0 else collectCapacity survivors

def releaseCapacity (survivors : Nat) :=
  if survivors ≤ 1 then collectCapacity survivors else 0

def finish (xs : List Reg) : Reg × Nat × Nat :=
  let capacity := collectCapacity xs.length
  match xs with
  | [] => (.null,capacity,0)
  | [x] => (x,capacity,0)
  | a :: b :: rest => (.alt (a :: b :: rest),0,capacity)

theorem finish_exact (parts : List Reg) :
    finish (Reg.canonicalAlt parts) =
      (Reg.mkAlt parts,releaseCapacity (Reg.canonicalAlt parts).length,
        retainedCapacity (Reg.canonicalAlt parts).length) := by
  unfold Reg.mkAlt
  generalize Reg.canonicalAlt parts = values
  cases values with
  | nil => rfl
  | cons a tail => cases tail <;> rfl

def liveBytes (parts : List Reg) (ownerCount : Nat) : Cut → Nat
  | .flatten old next => inputBytes next + if old = next then 0 else inputBytes old
  | .dedup => inputBytes (flatCapacity parts) + tableBytes regStride (rawTable parts)
  | .collect => tableBytes regStride (rawTable parts) + inputBytes (collectCapacity ownerCount)
  | .sort => inputBytes (collectCapacity ownerCount) + heapBytes ownerCount
  | .result => inputBytes (retainedCapacity ownerCount)

def Allowed (parts : List Reg) : Cut → Prop
  | .flatten old next => (old,next) ∈ flatCuts 0 0 (parts.map batch)
  | _ => True

def ceiling (n : Nat) :=
  max (2 * inputBytes (flatLimit n))
    (max (inputBytes (flatLimit n) + tableBytes regStride (bucketLimit n))
      (max (tableBytes regStride (bucketLimit n) + inputBytes (collectCapacity n))
        (inputBytes (collectCapacity n) + heapBytes n)))

theorem live_bound {parts : List Reg} {owners n : Nat}
    (raw : (Reg.flattenAlt parts).length ≤ n) (ownerCount : owners ≤ n)
    (cut : Cut) (allowed : Allowed parts cut) : liveBytes parts owners cut ≤ ceiling n := by
  have capBound : flatLimit (Reg.flattenAlt parts).length ≤ flatLimit n := by
    unfold flatLimit
    omega
  have tableBound : tableBytes regStride (rawTable parts) ≤ tableBytes regStride (bucketLimit n) := by
    apply ResidualLayout.table_mono
    exact ((ResidualLifetime.bucket_history _).lift raw).fits
  have ownerBound : collectCapacity owners ≤ collectCapacity n := by
    unfold collectCapacity
    split <;> split <;> omega
  have vector := Nat.mul_le_mul_left regStride ownerBound
  have scratch := ResidualWorkspace.heap_mono ownerCount
  unfold ceiling
  cases cut with
  | flatten old next =>
    obtain ⟨oldFit,nextFit⟩ := (flat_storage parts).2.2 _ allowed
    dsimp only at oldFit nextFit
    have oldSize := Nat.mul_le_mul_left regStride (oldFit.trans capBound)
    have newSize := Nat.mul_le_mul_left regStride (nextFit.trans capBound)
    apply le_trans _ (le_max_left _ _)
    simp only [liveBytes,inputBytes]
    split <;> omega
  | dedup =>
    exact (Nat.add_le_add
      (Nat.mul_le_mul_left regStride ((flat_storage parts).2.1.trans capBound)) tableBound).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  | collect =>
    exact (Nat.add_le_add tableBound vector).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  | sort =>
    exact (Nat.add_le_add vector scratch).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  | result =>
    have retained : retainedCapacity owners ≤ collectCapacity owners := by
      unfold retainedCapacity
      split <;> omega
    exact ((Nat.mul_le_mul_left regStride retained).trans vector).trans
      ((Nat.le_add_right ..).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

private theorem flat_length (xs : List Reg) : xs.length ≤ payload xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have pos := ResidentScratch.positive x
    rw [List.length_cons,Deep.payload_cons]
    omega

theorem raw_width {b : Budget} {key current : Reg} {c : Scalar} {parts : List Reg}
    (small : words key ≤ b.key) (normal : key.Normal) (frame : FrameBelow key current)
    (site : parts ∈ altWindows c current) :
    (Reg.flattenAlt parts).length ≤ derivativeWidth b := by
  obtain ⟨valid,smaller⟩ := ResidualWorkspace.frame_below normal frame
  have partsFit := (ResidentScratch.derivation_width c current valid).2 parts
    (ResidualWorkspace.alt_windows_sub site)
  have width := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (smaller.trans small)) (smaller.trans small)
  exact (flat_length _).trans ((Deep.flatten_alt parts).trans (partsFit.trans width))

/-- Both width bounds concern the same source constructor operands:
the raw count determines the set reservation while the deduplicated
count determines the Vec reservation and its sort scratch. -/
theorem finished_site {b : Budget} {key current : Reg} {c : Scalar} {parts owners : List Reg}
    {state : RustOwnedEagerFallback.State Reg}
    (small : words key ≤ b.key) (normal : key.Normal) (frame : FrameBelow key current)
    (site : parts ∈ altWindows c current) (order : owners.Perm (Reg.canonicalAlt parts))
    (shape : ResidualLayout.SortRegions owners state)
    (sorted : ResidualBudget.readResult owners.length state = some (Reg.canonicalAlt parts)) :
    let n := derivativeWidth b
    collect owners = some ⟨owners,collectCapacity owners.length,operations owners.length⟩ ∧
    (ResidualBudget.readResult owners.length state).map finish =
      some (Reg.mkAlt parts,releaseCapacity owners.length,retainedCapacity owners.length) ∧
    (∀ cut, Allowed parts cut → liveBytes parts owners.length cut ≤ ceiling n) ∧
    ∀ read unique, read < (Reg.flattenAlt parts).length → unique ≤ read →
      unique+1 ≤ usable (rawTable parts) := by
  have count := (ResidualWorkspace.derivative_window small normal frame site order).1
  have width := raw_width small normal frame site
  have signed := shape.inputSigned
  unfold inputBytes at signed
  rw [show regStride = 8 from rfl] at signed
  refine ⟨collect_exact _ (by omega),?_,fun cut allowed => live_bound width count cut allowed,
    fun _ _ => dedup_insert_fits parts⟩
  rw [sorted,Option.map_some,finish_exact,order.length_eq]


def FinishedCalls (r : ResidualCheck.Rates) (p : ResidualLayout.Price) (b : Budget)
    (hash : MemoKey → UInt64) (key : Reg) (c : Scalar) (t : Tables Reg MemoKey Reg) : Prop :=
  ResidualLayout.DerivativeBlocks r p hash key c t ∧
  ∀ current, FrameBelow key current → ∀ parts ∈ altWindows c current,
    ∀ owners, owners.Perm (Reg.canonicalAlt parts) →
    ∃ state, ResidualBudget.sortOwned owners = some state ∧
      ResidualBudget.readResult owners.length state = some (Reg.canonicalAlt parts) ∧
      ResidualLayout.SortRegions owners state ∧
      collect owners = some ⟨owners,collectCapacity owners.length,operations owners.length⟩ ∧
      (ResidualBudget.readResult owners.length state).map finish =
        some (Reg.mkAlt parts,releaseCapacity owners.length,retainedCapacity owners.length) ∧
      (∀ cut, Allowed parts cut → liveBytes parts owners.length cut ≤ ceiling (derivativeWidth b)) ∧
      ∀ read unique, read < (Reg.flattenAlt parts).length → unique ≤ read →
        unique+1 ≤ usable (rawTable parts)

def Certified (r : ResidualCheck.Rates) (p : ResidualLayout.Price) (j : Job)
    (clock : Public.Time) (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let dir := mode sel.orientation
  let sent := send dir j.subject
  let expr := orient dir receipt.analysis.tree.expr
  let key := Reg.fromExpr expr
  let req := native.request j.pattern j.subject
  let cfg := Anti.config req
  let b := ResidentScratch.derivative key sent cfg.cap
  let h := Builtin.hashes.derivative
  ∃ result,
    Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule h)
      key sent cfg clock.worker (MatchRelD1MirCallKeyBudget.derivativeRouteCharge key sent) result ∧
    MatchOrient.receive dir (Brzo.answer clock.worker expr sent req) = receipt.analysis.raw ∧
    ResidualLayout.CollectionCuts .brzozowski Residual.reg Residual.edge h cfg.cap
      (Residual.tables result.live result.memo) b.rows ∧
    Iterations .brzozowski Residual.reg Residual.edge (recursiveMemoWithConstructs h)
      (Residual.derivativeRule h) cfg.cap key sent result (FinishedCalls r p b h)

theorem certified {r : ResidualCheck.Rates} {p : ResidualLayout.Price} {j : Job}
    {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (route : MatchOrient.worker sel.backend = .derivative)
    (layout : ResidualLayout.Certified r p j clock native sel receipt) :
    Certified r p j clock native sel receipt := by
  unfold ResidualLayout.Certified at layout
  dsimp only at layout
  rw [route] at layout
  obtain ⟨result,cert,answer,cuts,iterations⟩ := layout
  refine ⟨result,cert,answer,cuts,?_⟩
  intro n charged
  obtain ⟨s,memo,c,move,history,index,scalar,step,suffix,call⟩ := iterations n charged
  refine ⟨s,memo,c,move,history,index,scalar,step,suffix,?_⟩
  intro absent
  obtain ⟨key,next,atKey,resolved,blocks⟩ := call absent
  refine ⟨key,next,atKey,resolved,blocks,?_⟩
  intro current frame parts site owners order
  obtain ⟨state,ran,sorted,shape,_⟩ := blocks.2 current frame parts site owners order
  refine ⟨state,ran,sorted,shape,?_⟩
  have present := List.mem_of_getElem? atKey
  have normal := cert.last.keys key ((ResidentScratch.writes_keep suffix).1.subset present)
  exact finished_site (ideal_key_bound _ Deep.words _ _ (ResidentScratch.state_reachable cert suffix present))
    normal frame site order shape sorted

/-- The strengthened trace is attached to actual outer-cache misses
of the pinned derivative worker on the original request and receipt. -/
theorem checked {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
    {j : Job} {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (detail : Builtin.Detail files ext j clock native sel receipt)
    (domain : Public.Domain j.rs clock native j.pattern j.subject)
    (route : MatchOrient.worker sel.backend = .derivative)
    {r : ResidualCheck.Rates} {heap stack : Nat}
    (admission : ResidualLayout.precheck r native sel j.pattern j.subject heap stack = true) :
    ∃ p, ResidualLayout.estimate r native sel j.pattern j.subject = .ok (some p) ∧
      Certified r p j clock native sel receipt := by
  obtain ⟨p,estimated,_,_,_,_,layout⟩ := ResidualLayout.checked detail domain admission
  exact ⟨p,estimated,certified route layout⟩


def widthFor (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (tree : RustParserRecursive.Parsed) :=
  let dir := mode sel.orientation
  let key := Reg.fromExpr (orient dir tree.expr)
  let sent := send dir subject
  let cfg := Anti.config (native.request pattern subject)
  derivativeWidth (ResidentScratch.derivative key sent cfg.cap)

structure Price where
  layout : ResidualLayout.Price
  producer : Nat
  deriving DecidableEq, Repr

def Price.heap (p : Price) := p.layout.heap + p.producer

def Price.accepts (p : Price) (heap stack : Nat) :=
  decide (p.heap ≤ heap ∧ p.heap < 2^63) && p.layout.accepts heap stack

def estimate (r : ResidualCheck.Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) : Except Refusal (Option Price) :=
  if MatchOrient.worker sel.backend = .derivative then
    (prepare native pattern subject).map fun tree =>
      (ResidualLayout.priced r native sel pattern subject tree).map fun layout =>
        ⟨layout,ceiling (widthFor native sel pattern subject tree)⟩
  else .ok none

def precheck (r : ResidualCheck.Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (heap stack : Nat) : Bool :=
  match estimate r native sel pattern subject with
  | .ok (some p) => p.accepts heap stack
  | _ => false

set_option maxHeartbeats 600000 in
theorem price_bound {r : ResidualCheck.Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {heap stack : Nat}
    (allowed : precheck r native sel pattern subject heap stack = true) :
    ∃ p tree, estimate r native sel pattern subject = .ok (some p) ∧
      MatchOrient.worker sel.backend = .derivative ∧ prepare native pattern subject = .ok tree ∧
      ResidualLayout.estimate r native sel pattern subject = .ok (some p.layout) ∧
      p.producer = ceiling (widthFor native sel pattern subject tree) ∧
      p.heap ≤ heap ∧ p.heap < 2^63 ∧
      ResidualLayout.precheck r native sel pattern subject heap stack = true := by
  by_cases route : MatchOrient.worker sel.backend = .derivative
  · simp only [precheck,estimate,route,ite_true] at allowed
    cases ready : prepare native pattern subject with
    | error => simp [ready,Except.map] at allowed
    | ok tree =>
      cases found : ResidualLayout.priced r native sel pattern subject tree with
      | none => simp [ready,Except.map,found] at allowed
      | some layout =>
        let p : Price := ⟨layout,ceiling (widthFor native sel pattern subject tree)⟩
        have yes : p.accepts heap stack = true := by
          simpa only [ready,Except.map,found,Option.map_some,p] using allowed
        simp only [Price.accepts,Bool.and_eq_true,decide_eq_true_eq] at yes
        obtain ⟨⟨room,signed⟩,old⟩ := yes
        have base : ResidualLayout.estimate r native sel pattern subject = .ok (some layout) := by
          simp only [ResidualLayout.estimate,ready,Except.map,found]
        refine ⟨p,tree,?_,route,rfl,base,rfl,room,signed,?_⟩
        · simp only [estimate,route,ite_true,ready,Except.map,found,Option.map_some,p]
        · simpa only [ResidualLayout.precheck,base] using old
  · simp [precheck,estimate,route] at allowed

/-- The extra producer ceiling is computed from the input before
execution. The receipt then gives the actual derivative miss cuts
whose temporary allocations are covered by this ceiling. -/
theorem admitted {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
    {j : Job} {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (detail : Builtin.Detail files ext j clock native sel receipt)
    (domain : Public.Domain j.rs clock native j.pattern j.subject)
    {r : ResidualCheck.Rates} {heap stack : Nat}
    (allowed : precheck r native sel j.pattern j.subject heap stack = true) :
    ∃ p, estimate r native sel j.pattern j.subject = .ok (some p) ∧
      p.producer = ceiling (widthFor native sel j.pattern j.subject receipt.analysis.tree) ∧
      p.heap ≤ heap ∧ p.heap < 2^63 ∧
      Certified r p.layout j clock native sel receipt := by
  obtain ⟨p,tree,estimated,route,prepared,base,producer,room,signed,previous⟩ := price_bound allowed
  obtain ⟨old,priced,cert⟩ := checked detail domain route previous
  have sameLayout := Option.some.inj (Except.ok.inj (priced.symm.trans base))
  subst old
  have sameTree := Except.ok.inj (detail.ideal.1.symm.trans (prepare_ok.mp prepared).2.1)
  subst tree
  exact ⟨p,estimated,producer,room,signed,cert⟩

end DerivativeAlt

end RegexRel.SourceMatch.Resource.ResidualIterator

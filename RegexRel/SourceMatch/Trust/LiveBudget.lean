module
public import RegexRel.SourceMatch.Trust.CostProjection

/-! Online preflight for all payload cuts in the flat fragment. The
    currently occupied vector and the proposed operation survive a stop.
    Admission releases the ordinary continuation exactly once. No layer,
    completed parse or list of costs is an input to this execution. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveBudget

open SourceMatch.Resource.FrontendLifetime.Grammar (Meter Pending indexBytes)
open NestedParserStorage (denial exceeds ceiling)
open LiteralCosts (finish cuts pushes)
open VectorFrames (suffix)
open RecursiveFrames (Lower)
open MatchRelG3RawNfa (NativeConfig)

inductive Site where
  | cursor | atom | repeat | grow | endConcat | unwindConcat
  | seedMove | popBranch | endAlt | returnTree
  deriving BEq, Repr

structure Request where
  site : Site
  pending : Pending
  bytes : Nat

structure Output (α : Type) where
  paid : List Nat
  result : Except Request α

def Output.record (x : Nat) (o : Output α) : Output α :=
  ⟨x :: o.paid, o.result⟩

def charge (room : Nat) (site : Site) (v : Pending) (x : Nat)
    (next : Unit → Output α) : Output α :=
  if exceeds room x then ⟨[],.error ⟨site,v,x⟩⟩ else (next ()).record x

/-- The base includes index bytes and any earlier resident payload. On the ordinary
path the continuation receives the exact payload transferred to the caller. -/
def scan (room base : Nat) (bad : Unit → Output α) :
    List Char → Pending → (Pending → Output α) → Output α
  | [], v, next =>
    charge room .endConcat v (base + (48 + ((v.live - v.retained) + v.retained))) fun _ =>
      next v
  | _ :: rest, v, next =>
    charge room .atom v (base + (48 + v.live)) fun _ =>
    charge room .repeat v (base + (48 + v.live)) fun _ =>
    if rest.head? = some '{' then bad ()
    else
      charge room .grow v (base + (48 + v.pushPeak 0)) fun _ =>
      scan room base bad rest (v.push 0) fun w =>
        charge room .unwindConcat w (base + (48 + w.retained)) fun _ => next w

def run (room held : Nat) (text : String) (next : Nat → Output α) : Output α :=
  let base := held + indexBytes text
  charge room .cursor .empty (held + ParserLimits.peak text) fun _ =>
  scan room base (fun _ => next 0) text.toList .empty fun v =>
    charge room .seedMove v (base + (48 + v.retained)) fun _ =>
    charge room .popBranch v (base + (48 + v.retained)) fun _ =>
    charge room .endAlt v (base + v.retained) fun _ =>
    charge room .returnTree v (base + v.retained) fun _ =>
    next v.retained

abbrev View (α : Type) := List Nat × Except Nat α

def view (o : Output α) : View α :=
  (o.paid,o.result.mapError (·.bytes))

def step (room x : Nat) (out : View α) : View α :=
  if exceeds room x then ([],.error x) else (x :: out.1,out.2)

def follow (room : Nat) (xs : List Nat) (tail : View α) : View α :=
  xs.foldr (step room) tail

theorem observe (room : Nat) (site : Site) (v : Pending) (x : Nat) (next : Unit → Output α) :
    view (charge room site v x next) = step room x (view (next ())) := by
  unfold charge step
  split <;> rfl

theorem followed (room : Nat) (xs ys : List Nat) (tail : View α) :
    follow room (xs ++ ys) tail = follow room xs (follow room ys tail) := by
  simp [follow]

private theorem noBrace {cs : List Char} (low : Lower cs) (bad : Bool)
    (ok : bad = true → cs ≠ []) : (cs ++ suffix bad).head? ≠ some '{' := by
  cases cs with
  | nil => cases bad <;> simp_all [suffix]
  | cons x xs =>
    have h := low x (by simp)
    intro seen
    have equal : x = '{' := Option.some.inj seen
    subst x
    exact (by decide : '{' ∉ "abcdefghijklmnopqrstuvwxyz".toList) h

def charges (base : Nat) (v : Pending) (n : Nat) (bad : Bool) :=
  (cuts v n bad).map fun x => base + (48 + x)

theorem scan_exact (room base : Nat) (fail : Unit → Output α)
    (cs : List Char) (bad : Bool) (v : Pending) (next : Pending → Output α)
    (low : Lower cs) (ok : bad = true → cs ≠ []) :
    view (scan room base fail (cs ++ suffix bad) v next) =
    follow room (charges base v (pushes cs bad) bad)
      (if bad then view (fail ()) else view (next (finish v (pushes cs bad)))) := by
  induction cs generalizing v next with
  | nil =>
    have good : bad = false := by cases bad <;> simp_all
    subst bad
    change view (scan room base fail [] v next) = _
    rw [scan,observe]
    rfl
  | cons c cs ih =>
    have rest : Lower cs := fun x hx => low x (List.mem_cons_of_mem c hx)
    rw [List.cons_append,scan,observe,observe]
    by_cases last : bad = true ∧ cs = []
    · obtain ⟨rfl,rfl⟩ := last
      rfl
    · have remains : bad = true → cs ≠ [] := fun a b => last ⟨a,b⟩
      have inc : pushes (c :: cs) bad = pushes cs bad + 1 := by
        unfold pushes
        cases bad <;> simp
        have := List.length_pos_iff.mpr (remains rfl)
        omega
      simp only [ite_eq_right (noBrace rest bad remains),observe,ih _ _ rest remains,inc,
        charges,cuts,List.map_cons,List.map_append,finish]
      cases bad <;> simp only [Bool.false_eq_true,ite_true,ite_false,List.map_nil,
        List.map_cons,List.append_nil,follow,List.foldr_cons,List.foldr_append,
        List.foldr_nil]


theorem run_exact (room held : Nat) (text : String) (next : Nat → Output α)
    (cs : List Char) (bad : Bool) (eq : text.toList = cs ++ suffix bad)
    (live : cs ≠ []) (low : Lower cs) :
    view (run room held text next) =
      follow room ((CostProjection.trail text (pushes cs bad) bad).map (held + ·))
        (view (next (if bad then 0 else CostProjection.retained (pushes cs bad)))) := by
  rw [run,observe,eq,scan_exact _ _ _ _ _ _ _ low (fun _ => live)]
  cases bad <;> simp only [CostProjection.trail, CostProjection.retained, charges,
    List.map_cons, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc,
    Bool.false_eq_true, ite_false, ite_true, List.map_nil, List.append_nil, observe,
    follow,List.foldr_cons,List.foldr_append,List.foldr_nil]

/-- The first excessive charge suppresses the entire remaining computation. -/
theorem accepted (room : Nat) (xs : List Nat) (tail : View α)
    (paid : ∀ n ∈ xs, n ≤ room ∧ n < ceiling) :
    follow room xs tail = (xs ++ tail.1,tail.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change step room x (follow room xs tail) = _
    rw [ih (fun n h => paid n (List.mem_cons_of_mem _ h)),step,
      NestedParserStorage.exceeds_false.mpr (paid x (by simp))]
    rfl

theorem refused (room : Nat) (before after : List Nat) (x : Nat) (tail : View α)
    (paid : ∀ n ∈ before, n ≤ room ∧ n < ceiling)
    (bad : room < x ∨ ceiling ≤ x) :
    follow room (before ++ x :: after) tail = (before,.error x) := by
  rw [followed,accepted _ _ _ paid]
  simp [follow,step,exceeds,bad]

theorem projection {files : PublicPin.Files} (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (w : text.utf8ByteSize < 2^64)
    (fam : RecursiveFrames.Family text) (room held : Nat) (next : Nat → Output α) :
    let m := NestedParserStorage.measure c cfg text w
    view (run room held text next) =
      follow room (m.hold held).cuts (view (next m.retained)) := by
  obtain ⟨cs,bad,eq,live,low⟩ := fam
  obtain ⟨costs,retained⟩ := CostProjection.measured c cfg text w cs bad eq live low
  dsimp only [Meter.hold]
  rw [costs,retained]
  exact run_exact room held text next cs bad eq live low

/-- Compare the complete paid prefix and the first refusal with the old
    meter only after execution. This holds for any continuation. -/
theorem first_stop {files : PublicPin.Files} (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (w : text.utf8ByteSize < 2^64)
    (fam : RecursiveFrames.Family text) (room held : Nat) {x : Nat}
    (stop : denial room ((NestedParserStorage.measure c cfg text w).hold held).cuts = some x) :
    ∃ before after, ((NestedParserStorage.measure c cfg text w).hold held).cuts =
        before ++ x :: after ∧
      (∀ n ∈ before, n ≤ room ∧ n < ceiling) ∧ (room < x ∨ ceiling ≤ x) ∧
      ∀ (next : Nat → Output α), view (run room held text next) = (before,.error x) := by
  obtain ⟨before,after,eq,paid,short⟩ := NestedParserStorage.first_denial.mp stop
  refine ⟨before,after,eq,paid,short,fun next => ?_⟩
  rw [projection c cfg text w fam,eq,refused _ _ _ _ _ paid short]

theorem paid {files : PublicPin.Files} (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (w : text.utf8ByteSize < 2^64)
    (fam : RecursiveFrames.Family text) (room held : Nat)
    (fit : denial room ((NestedParserStorage.measure c cfg text w).hold held).cuts = none)
    (next : Nat → Output α) :
    let m := NestedParserStorage.measure c cfg text w
    view (run room held text next) =
      ((m.hold held).cuts ++ (next m.retained).paid,(view (next m.retained)).2) := by
  rw [projection c cfg text w fam,accepted _ _ _ (NestedParserStorage.admitted.mp fit)]
  rfl

end RegexRel.SourceMatch.Trust.LiveBudget

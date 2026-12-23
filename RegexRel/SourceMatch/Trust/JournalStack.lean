module
public import RegexRel.SourceMatch.Trust.Journal
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Journal

open ParserClassTimeline (Cut)

def suspend (frame : Context) (r : Receipt α) : Receipt α :=
  ⟨r.admitted,r.output.mapError (fun h => {h with path := h.path ++ [frame]})⟩

theorem suspend_erases (frame : Context) (r : Receipt α) :
    (suspend frame r).erase = r.erase := by rcases r with ⟨_,_|_⟩ <;> rfl

theorem suspend_stopped (r : Receipt α) {paid : List Cut} {f : Halt}
    (stop : r = ⟨paid,.error f⟩) (parents : List Context) (k : α → Receipt β) :
    (parents.foldl (fun acc frame => suspend frame acc) r).bind k =
      ⟨paid,.error {f with path := f.path ++ parents}⟩ := by
  subst r
  induction parents generalizing f with
  | nil => simp [Receipt.bind]
  | cons p rest ih =>
    rw [List.foldl_cons]
    change (rest.foldl _ (Receipt.mk paid (.error {f with path := f.path ++ [p]}))).bind k = _
    rw [ih]
    simp [List.append_assoc]

theorem split_first (fails : Cut → Bool) (ops : List Cut) (d : Cut)
    (found : ops.find? fails = some d) :
    ∃ after, ops = ops.takeWhile (fun x => !fails x) ++ d :: after ∧
      fails d = true ∧ ∀ x ∈ ops.takeWhile (fun x => !fails x), fails x = false := by
  obtain ⟨bad,paid,after,shape,ok⟩ := List.find?_eq_some_iff_append.mp found
  have head : ops.takeWhile (fun x => !fails x) = paid := by
    rw [shape]
    clear shape found
    induction paid with
    | nil => simp [bad]
    | cons x xs ih =>
      have hx := ok x List.mem_cons_self
      have rest := fun y hy => ok y (List.mem_cons_of_mem _ hy)
      simp [hx,ih rest]
  rw [head]
  exact ⟨after,shape,bad,fun x hx => by simpa using ok x hx⟩

theorem no_later_call (fails : Cut → Bool) (stack : List Context) (ops : List Cut) (op : Cut)
    (found : ops.find? fails = some op) (k : Unit → Receipt α) (f : α → Receipt β) :
    (walk fails stack ops k).bind f =
      ⟨ops.takeWhile (fun x => !fails x),.error ⟨op,context op :: stack⟩⟩ := by
  rw [stopped _ _ _ _ found]
  rfl
end RegexRel.SourceMatch.Trust.Journal

module
public import RegexRel.SourceMatch.Trust.SiteGrammar

/-! The journal keeps the cause of interruption and its path of
reservation requests. A rejected operation is never added to the paid
prefix. Its continuation is unavailable even after binding a later stage. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Journal
open ParserClassTimeline (Cut)
open ParserAllocation (Site)

inductive Context where
  | cursor
  | alternate
  | concat
  | repeat
  | member (atScalar : Nat)
  | publish (atScalar : Nat)
  deriving DecidableEq, Repr

def context : Cut → Context
  | .parser ⟨.cursorCollect,_⟩ => .cursor
  | .parser ⟨.alternateSeed,_⟩ | .parser ⟨.alternatePush,_⟩ => .alternate
  | .parser ⟨.concatPush,_⟩ => .concat
  | .parser ⟨.repeatBox,_⟩ => .repeat
  | .union i .. | .unusableOperand i => .member i
  | .close i _ => .publish i

structure Halt where
  cut : Cut
  path : List Context
  deriving DecidableEq, Repr

structure Receipt (α : Type) where
  admitted : List Cut
  output : Except Halt α

def Receipt.pure (value : α) : Receipt α := ⟨[],.ok value⟩

def Receipt.prepend (paid : List Cut) (r : Receipt α) : Receipt α :=
  ⟨paid ++ r.admitted,r.output⟩

def Receipt.bind (r : Receipt α) (k : α → Receipt β) : Receipt β :=
  match r.output with
  | .error f => ⟨r.admitted,.error f⟩
  | .ok x => (k x).prepend r.admitted

def Receipt.erase (r : Receipt α) : ClassLiveReceipt.Receipt α :=
  ⟨r.admitted,r.output.mapError Halt.cut⟩

theorem Receipt.erase_pure (x : α) : (pure x).erase = ClassLiveReceipt.Receipt.pure x := rfl

theorem Receipt.erase_prepend (xs : List Cut) (r : Receipt α) :
    (r.prepend xs).erase = r.erase.prepend xs := rfl

theorem Receipt.erase_bind (r : Receipt α) (k : α → Receipt β) :
    (r.bind k).erase = r.erase.bind (fun x => (k x).erase) := by
  rcases r with ⟨paid,f|x⟩ <;> rfl

theorem Receipt.accepted (r : Receipt α) (paid : List Cut) (x : α)
    (success : r.erase = ⟨paid,.ok x⟩) : r = ⟨paid,.ok x⟩ := by
  rcases r with ⟨xs,f|y⟩
  · cases success
  · change ClassLiveReceipt.Receipt.mk xs (.ok y) = ⟨paid,.ok x⟩ at success
    cases success
    rfl

theorem Receipt.declined (r : Receipt α) (paid : List Cut) (op : Cut)
    (stop : r.erase = ⟨paid,.error op⟩) :
    ∃ f, r = ⟨paid,.error f⟩ ∧ f.cut = op := by
  rcases r with ⟨xs,f|y⟩
  · change ClassLiveReceipt.Receipt.mk xs (.error f.cut : Except Cut α) = ⟨paid,.error op⟩ at stop
    cases stop
    exact ⟨f,rfl,rfl⟩
  · cases stop

def issue (fails : Cut → Bool) (stack : List Context) (op : Cut)
    (k : Unit → Receipt α) : Receipt α :=
  if fails op then ⟨[],.error ⟨op,context op :: stack⟩⟩ else (k ()).prepend [op]

def walk (fails : Cut → Bool) (stack : List Context) : List Cut → (Unit → Receipt α) → Receipt α
  | [], k => k ()
  | op :: ops, k => issue fails stack op (fun _ => walk fails stack ops k)

theorem erase_walk (fails : Cut → Bool) (stack : List Context) (ops : List Cut)
    (k : Unit → Receipt α) :
    (walk fails stack ops k).erase = ClassLiveReceipt.follow fails ops (k ()).erase := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [walk,ClassLiveReceipt.follow,issue,ClassLiveReceipt.issue]
    split
    · rfl
    · exact congrArg (ClassLiveReceipt.Receipt.prepend [op]) ih

theorem admitted (fails : Cut → Bool) (stack : List Context) (ops : List Cut)
    (ok : ops.find? fails = none) (k : Unit → Receipt α) :
    walk fails stack ops k = (k ()).prepend ops := by
  induction ops with
  | nil => simp [walk,Receipt.prepend]
  | cons h t ih =>
    cases flag : fails h with
    | true => simp [List.find?,flag] at ok
    | false =>
      have ht : t.find? fails = none := by simpa [List.find?,flag] using ok
      simp [walk,issue,flag,ih ht,Receipt.prepend]

theorem stopped (fails : Cut → Bool) (stack : List Context) (ops : List Cut)
    (op : Cut) (found : ops.find? fails = some op) (k : Unit → Receipt α) :
    walk fails stack ops k =
      ⟨ops.takeWhile (fun x => !fails x),.error ⟨op,context op :: stack⟩⟩ := by
  induction ops with
  | nil => contradiction
  | cons h t ih =>
    cases flag : fails h with
    | true =>
      have same : h = op := by simpa [List.find?,flag] using found
      subst h
      simp [walk,issue,flag,List.takeWhile]
    | false =>
      have ht : t.find? fails = some op := by simpa [List.find?,flag] using found
      simp [walk,issue,flag,ih ht,List.takeWhile,Receipt.prepend]
end RegexRel.SourceMatch.Trust.Journal

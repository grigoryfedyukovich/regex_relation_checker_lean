module

public import RegexRel.SourceMatch.Trust.NativeClassSpace14

/-! Iterated native updates and their typed journal. The prefix before the
first denial can be executed by itself, with the same heap, registry,
frame and exact identity count as at the boundary of the denied step. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassJournal14

open NativeClassStep14 (Valid advance)
open NativeClassSpace14 (bound ordered)
open NativeFrame14 (Region)
open NativeLoan14 (Place)
open MirPaid14 (Meter Exec)
open MirPaidClassUnion14 (State)
open ParserClassTimeline (Cut)

abbrev Op := NativeClassStep14.Member

def run (m : Meter) (cursor cap : Nat) (f : Region) (kept : List Place) :
    List Op → NativeClassStep14.Machine → Exec NativeClassStep14.Machine
  | [],w => MirPaid14.pure w
  | x::xs,w => MirPaid14.bind (advance m cursor cap f w x kept) (run m cursor cap f kept xs)

def typed (m : Meter) (cursor : Nat) (code : ClassCompilation.Program) :
    Nat → List Op → State → Exec State
  | _,[],v => MirPaid14.pure v
  | owner,x::xs,v =>
    MirPaid14.bind (MirPaidClassUnion14.step m code cursor (owner+16) v x.item x.incoming)
      (typed m cursor code (owner+19) xs)

def issued : List Op → Nat
  | [] => 0
  | x::xs => x.issued + issued xs

structure Prefix (m : Meter) (cursor cap : Nat) (f : Region) (kept : List Place)
    (code : ClassCompilation.Program) (owner : Nat)
    (w : NativeClassStep14.Machine) (v : State) (xs : List Op) (paid : List Cut) (w' : NativeClassStep14.Machine) (v' : State) : Prop where
  actual : run m cursor cap f kept xs w = ⟨paid,.ok (some w')⟩
  model : typed m cursor code owner xs v = ⟨paid,.ok (some v')⟩
  valid : Valid cap f kept w' v'
  future : NativeHistory14.Future w.heap.owners w'.heap.owners
  count : w'.heap.owners.nextId = w.heap.owners.nextId + issued xs
  events : paid.length = xs.length

def Agrees (m : Meter) (cursor cap : Nat) (f : Region) (kept : List Place)
    (code : ClassCompilation.Program) (owner : Nat)
    (w : NativeClassStep14.Machine) (v : State) (xs : List Op) : Prop :=
  (∃ paid w' v', Prefix m cursor cap f kept code owner w v xs paid w' v') ∨
    ∃ pre x rest paid w' v',
      xs = pre ++ x :: rest ∧ Prefix m cursor cap f kept code owner w v pre paid w' v' ∧
      m.bytes < x.cost v' ∧
      let halt : Journal.Halt := ⟨x.event cursor v', .member cursor :: m.parents⟩
      advance m cursor cap f w' x kept = ⟨[],.error halt⟩ ∧
      run m cursor cap f kept xs w = ⟨paid,.error halt⟩ ∧
      typed m cursor code owner xs v = ⟨paid,.error halt⟩

variable {cap cursor owner : Nat} {f : Region} {kept : List Place}
  {w w' w'' : NativeClassStep14.Machine} {v v' v'' : State} {m : Meter} {code : ClassCompilation.Program}
  {x : Op} {xs : List Op} {paid : List Cut}

theorem empty (good : Valid cap f kept w v) :
    Prefix m cursor cap f kept code owner w v [] [] w v :=
  ⟨rfl,rfl,good,NativeHistory14.Future.refl _,rfl,rfl⟩

theorem prepend
    (native : advance m cursor cap f w x kept = ⟨[x.event cursor v],.ok (some w')⟩)
    (model : MirPaidClassUnion14.step m code cursor (owner+16) v x.item x.incoming =
      ⟨[x.event cursor v],.ok (some v')⟩)
    (future : NativeHistory14.Future w.heap.owners w'.heap.owners)
    (count : w'.heap.owners.nextId = w.heap.owners.nextId + x.issued)
    (pre : Prefix m cursor cap f kept code (owner+19) w' v' xs paid w'' v'') :
    Prefix m cursor cap f kept code owner w v (x::xs) (x.event cursor v :: paid) w'' v'' := by
  refine ⟨?_,?_,pre.valid,future.trans pre.future,?_,by simp [pre.events]⟩
  · rw [run,native]
    change (run m cursor cap f kept xs w').prepend [x.event cursor v] = _
    rw [pre.actual]
    rfl
  · rw [typed,model]
    change (typed m cursor code (owner+19) xs v').prepend [x.event cursor v] = _
    rw [pre.model]
    rfl
  · rw [pre.count,count,issued,Nat.add_assoc]

theorem agree (im : NativeClassRange14.Image raw manifest) (m : Meter) (cursor owner : Nat)
    (good : Valid cap f kept w v) (order : ordered xs)
    (space : bound w.limit v.words.length xs < 2^63) :
    Agrees m cursor cap f kept im.code.program owner w v xs := by
  induction xs generalizing w v owner with
  | nil => exact .inl ⟨[],w,v,empty good⟩
  | cons x xs ih =>
    have room := NativeClassSpace14.room (old := v) m space
    have orderedX := order x (by simp)
    by_cases fits : x.cost v ≤ m.bytes
    · obtain ⟨next,t,native,step,model,valid,limit,future,count⟩ :=
        NativeClassStep14.succeeds im cursor (owner+16) good orderedX room fits
      have length := NativeClassSpace14.length (code := im.code) (old := v) (x := x) room.size step
      have tailSpace := NativeClassSpace14.rest (old := v)
        (next := MirPaidClassUnion14.after x.item v x.incoming t) space length
      rw [← limit] at tailSpace
      rcases ih (owner+19) valid (fun y h => order y (List.mem_cons_of_mem _ h)) tailSpace with
        ⟨paid,fin,val,pre⟩ | ⟨pre,y,rest,paid,fin,val,decomp,h,short,denied,stopped,halted⟩
      · exact .inl ⟨_,_,_,prepend native model future count pre⟩
      · refine .inr ⟨x::pre,y,rest,x.event cursor v :: paid,fin,val,by rw [decomp]; rfl,
          prepend native model future count h,short,denied,?_,?_⟩
        · rw [run,native]
          change (run m cursor cap f kept xs next).prepend [x.event cursor v] = _
          rw [stopped]
          rfl
        · rw [typed,model]
          simp only [MirPaid14.bind,Journal.Receipt.bind,halted,Journal.Receipt.prepend,List.singleton_append]
    · have short := Nat.lt_of_not_ge fits
      obtain ⟨denied,halted⟩ := NativeClassStep14.denied im cursor (owner+16) good orderedX room short
      refine .inr ⟨[],x,xs,[],w,v,rfl,empty good,short,denied,?_,?_⟩
      · rw [run,denied]; rfl
      · rw [typed,halted]; rfl

theorem exact_history (h : Agrees m cursor cap f kept code owner w v xs) :
    (run m cursor cap f kept xs w).admitted = (typed m cursor code owner xs v).admitted ∧
    (∀ stop, (run m cursor cap f kept xs w).output = .error stop ↔
      (typed m cursor code owner xs v).output = .error stop) ∧
    (run m cursor cap f kept xs w).output ≠ .ok none := by
  rcases h with ⟨_,_,_,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,stop,halt⟩
  · simp [done.actual,done.model]
  · simp [stop,halt]

end RegexRel.SourceMatch.Trust.NativeClassJournal14

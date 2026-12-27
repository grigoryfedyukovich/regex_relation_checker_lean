module

public import RegexRel.SourceMatch.Trust.NativeTransfer14
public import RegexRel.SourceMatch.Trust.NativeCapture14
public import RegexRel.SourceMatch.Trust.NativePipeline14
public import RegexRel.SourceMatch.Trust.MirUnionAdmission14
public import RegexRel.SourceMatch.Trust.MirIntersectAdmission14
public import RegexRel.SourceMatch.Trust.MirSubtractAdmission14

/-! Direct binary CharSet calls in the pinned library. The line renderer
and executor use the same operand records. Destination storage is resolved
from the return local. Inputs are obtained from the caller's stack and
then from live shared loans, independently of the result. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSetCall14
open NativeFrame14 (Region Stack fetch setCell)
open NativeLoan14 (Pointer Place)
open NativeNormalize14 (Memory)
open NativeBinary14 (Op)
open MirIntervalBytes14 (Heap)
open NativeTransfer14 (receiver destination agrees)
open NativeDomain14 (values)
open Fix04.Emission

structure Site where
  line : Nat
  op : Op
  dst : Nat
  left : Nat
  moveLeft : Bool
  right : Nat
  next : Nat
  deriving DecidableEq, Repr

def sites : List Site := [
  ⟨190,.intersect,10,11,true,12,8⟩,
  ⟨29918,.subtract,6,7,true,8,6⟩,
  ⟨30689,.subtract,0,6,true,1,4⟩,
  ⟨30724,.intersect,0,1,false,3,4⟩,
  ⟨31282,.subtract,67,68,true,1,53⟩,
  ⟨42195,.union,3,4,true,5,1⟩,
  ⟨42678,.union,3,4,true,5,1⟩,
  ⟨57783,.union,88,89,true,90,66⟩,
  ⟨57802,.union,92,93,true,94,70⟩]

def Site.render (s : Site) : String :=
  let method := match s.op with
    | .union => "union" | .intersect => "intersect" | .subtract => "subtract"
  let act := if s.moveLeft then "move" else "copy"
  s!"        _{s.dst} = CharSet::{method}({act} _{s.left}, copy _{s.right}) -> [return: bb{s.next}, unwind unreachable];"

def checked (rows : List String) : Bool :=
  sites.all fun s => rows[s.line-1]? == some s.render

structure Input (bytes : ByteArray) (manifest : String) where
  raw : NativeCapture14.Input bytes manifest
  calls : checked (raw.capture.image.splitOn "\n") = true
  image : NativeAdmission14.Image (raw.capture.image.splitOn "\n")
  decoded : NativeAdmission14.load (raw.capture.image.splitOn "\n") = some image
  union : MirUnionAdmission14.Image (raw.capture.image.splitOn "\n")
  intersect : MirIntersectAdmission14.Image (raw.capture.image.splitOn "\n")
  subtract : MirSubtractAdmission14.Image (raw.capture.image.splitOn "\n")
  constants : NativeConstants14.Image (raw.capture.image.splitOn "\n")
  lookup : NativeMember14.Image (raw.capture.image.splitOn "\n")

def load (bytes : ByteArray) (manifest : String) : Option (Input bytes manifest) := do
  let raw ← NativeCapture14.loadAll bytes manifest
  let rows := raw.capture.image.splitOn "\n"
  if calls : checked rows = true then
    let u ← MirUnionAdmission14.load rows
    let i ← MirIntersectAdmission14.load rows
    let s ← MirSubtractAdmission14.load rows
    let c ← NativeConstants14.load rows
    let l ← NativeMember14.load rows
    match h : NativeAdmission14.load rows with
    | none => none
    | some image => return ⟨raw,calls,image,h,u,i,s,c,l⟩
  else none

theorem bad_bytes {bytes : ByteArray} (manifest : String)
    (bad : bytes.size ≠ (identity .library).1 ∨ PublicPin.Digest.sha256 bytes ≠ (identity .library).2) :
    load bytes manifest = none := by simp [load,NativeCapture14.wrong_bytes manifest bad]

theorem Input.site (input : Input bytes manifest) {s : Site} (member : s ∈ sites) :
    PublicPin.Digest.sha256 bytes = (identity .library).2 ∧
    Function.Injective input.raw.capture.spans.lookup ∧
    (input.raw.capture.image.splitOn "\n")[s.line-1]? = some s.render := by
  exact ⟨input.raw.capture.digest,input.raw.capture.bound.1,
    eq_of_beq (List.all_eq_true.mp input.calls s member)⟩

inductive Value where
  | shared (pointer : Pointer)
  | owned (place : Place)
  deriving DecidableEq, Repr

def copyable : Value → Bool
  | .shared _ => true
  | .owned _ => false

abbrev Reservation := Nat → Option Place

def operand (s : Site) : MirFrame14.Operand :=
  if s.moveLeft then .move s.left else .copy s.left

def call (s : Site) (capacity : Nat) (frame : Region) (stack : Stack Value)
    (reservations : Reservation) (mem : Heap) (m : Memory) : Option (Heap × Stack Value × Nat) := do
  if s ∈ sites ∧ frame.within capacity then
    let (.shared l,mid) ← fetch capacity frame copyable stack (operand s) | none
    let (.shared r,rest) ← fetch capacity frame copyable mid (.copy s.right) | none
    let dst ← reservations (frame.base+s.dst)
    let out ← NativeTransfer14.run s.op mem m l r dst
    let final ← NativeFrame14.init capacity frame rest s.dst (.owned dst)
    return (out,final,s.next)
  else none

def moved (s : Site) (frame : Region) (stack : Stack Value) :=
  if s.moveLeft then setCell stack (frame.base+s.left) .moved else stack

theorem indices {s : Site} (member : s ∈ sites) :
    s.left ≠ s.right ∧ s.left ≠ s.dst ∧ s.right ≠ s.dst := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h <;> subst s <;> decide

theorem operands {s cap f stack mid l}
    (got : fetch cap f copyable stack (operand s) = some (.shared l,mid)) :
    stack (f.base+s.left) = .initialized (.shared l) ∧ mid = moved s f stack := by
  unfold operand at got
  split at got
  · rename_i yes
    obtain ⟨_,read,after⟩ := NativeFrame14.fetch_move_storage got
    exact ⟨read,by simp [moved,yes,after]⟩
  · rename_i no
    obtain ⟨_,read,_,after⟩ := NativeFrame14.fetch_copy_storage got
    exact ⟨read,by simp [moved,no,after]⟩

theorem storage {s cap f stack slots mem m out final next}
    (ran : call s cap f stack slots mem m = some (out,final,next)) :
    s ∈ sites ∧ f.within cap ∧ next = s.next ∧
    ∃ l r dst, stack (f.base+s.left) = .initialized (.shared l) ∧
      stack (f.base+s.right) = .initialized (.shared r) ∧
      slots (f.base+s.dst) = some dst ∧ (stack (f.base+s.dst)).value = none ∧
      final = setCell (moved s f stack) (f.base+s.dst) (.initialized (.owned dst)) ∧
      NativeTransfer14.run s.op mem m l r dst = some out := by
  unfold call at ran
  split at ran
  · rename_i good
    obtain ⟨⟨v,mid⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    cases v with
    | owned => contradiction
    | shared l =>
      obtain ⟨left,rfl⟩ := operands first
      obtain ⟨⟨w,t⟩,second,body⟩ := Option.bind_eq_some_iff.mp rest
      cases w with
      | owned => contradiction
      | shared r =>
        obtain ⟨_,right,_,rfl⟩ := NativeFrame14.fetch_copy_storage second
        obtain ⟨dst,loc,cont⟩ := Option.bind_eq_some_iff.mp body
        obtain ⟨h,execute,ret⟩ := Option.bind_eq_some_iff.mp cont
        obtain ⟨z,store,eq⟩ := Option.bind_eq_some_iff.mp ret
        cases eq
        obtain ⟨_,vacant,after⟩ := NativeFrame14.init_storage store
        have dif := indices good.1
        have keep (k : Nat) (ne : k ≠ s.left) : moved s f stack (f.base+k) = stack (f.base+k) := by
          unfold moved
          split <;> simp [setCell,ne]
        rw [keep _ (Ne.symm dif.1)] at right
        rw [keep _ (Ne.symm dif.2.1)] at vacant
        exact ⟨good.1,good.2,rfl,l,r,dst,left,right,loc,vacant,after,execute⟩
  · contradiction

theorem Input.correspondence (input : Input bytes manifest) {s cap f stack slots mem m out final next}
    (ran : call s cap f stack slots mem m = some (out,final,next)) :
    let rows := input.raw.capture.image.splitOn "\n"
    PublicPin.Digest.sha256 bytes = (identity .library).2 ∧
    rows[s.line-1]? = some s.render ∧ next = s.next ∧
    ∃ l r dst a b d xs ys zs,
      stack (f.base+s.left) = .initialized (.shared l) ∧
      stack (f.base+s.right) = .initialized (.shared r) ∧
      final (f.base+s.dst) = .initialized (.owned dst) ∧
      receiver m l = some a ∧ receiver m r = some b ∧ destination m dst = some d ∧
      values mem a = some xs ∧ values mem b = some ys ∧
      values out a = some xs ∧ values out b = some ys ∧ values out d = some zs ∧
      agrees input.image.program s.op xs ys zs := by
  obtain ⟨member,_,pc,l,r,dst,left,right,_,_,written,exec⟩ := storage ran
  obtain ⟨sha,_,line⟩ := input.site member
  obtain ⟨a,b,d,xs,ys,zs,proof⟩ := NativeTransfer14.execution input.image.program exec
  exact ⟨sha,line,pc,l,r,dst,a,b,d,xs,ys,zs,left,right,by simp [written,setCell],proof⟩

/-- Sufficient initial conditions. No execution, return or destination
payload is supplied. The size bound uses the mathematical result length. -/
theorem succeeds {s : Site} {cap : Nat} {f : Region} {stack : Stack Value}
    {slots : Reservation} {mem : Heap} {m : Memory} {l r dst a b d xs ys}
    (member : s ∈ sites) (fits : f.within cap)
    (locals : s.left < f.slots ∧ s.right < f.slots ∧ s.dst < f.slots)
    (left : stack (f.base+s.left) = .initialized (.shared l))
    (right : stack (f.base+s.right) = .initialized (.shared r))
    (vacant : (stack (f.base+s.dst)).value = none)
    (slot : slots (f.base+s.dst) = some dst)
    (lp : receiver m l = some a) (rp : receiver m r = some b)
    (dp : destination m dst = some d)
    (distinct : NativeDomain14.apart a b ∨ (a.region = b.region ∧ a.place = b.place))
    (sep : NativeDomain14.apart a d ∧ NativeDomain14.apart b d)
    (lhs : NativeDomain14.fetch mem a = some xs) (rhs : NativeDomain14.fetch mem b = some ys)
    (space : NativeSet14.Ready mem d.region d.place
      (NativeBinary14.projected s.op (xs.map MirNormalization14.project) (ys.map MirNormalization14.project)).length) :
    ∃ out final, call s cap f stack slots mem m = some (out,final,s.next) := by
  obtain ⟨out,_,computed,_,_⟩ := NativeBinary14.exists_output sep lhs rhs space
  have exec : NativeTransfer14.run s.op mem m l r dst = some out := by
    simp [NativeTransfer14.run,lp,rp,dp,NativeDomain14.binary,distinct,computed]
  have fl := NativeFrame14.locate_of_within fits locals.1
  have fr := NativeFrame14.locate_of_within fits locals.2.1
  have fd := NativeFrame14.locate_of_within fits locals.2.2
  have first : fetch cap f copyable stack (operand s) = some (.shared l,moved s f stack) := by
    unfold operand moved
    split <;> simp [fetch,fl,left,NativeFrame14.Cell.value,copyable]
  have dif := indices member
  have keep (k : Nat) (ne : k ≠ s.left) : moved s f stack (f.base+k) = stack (f.base+k) := by
    unfold moved
    split <;> simp [setCell,ne]
  have second : fetch cap f copyable (moved s f stack) (.copy s.right) =
      some (.shared r,moved s f stack) := by
    simp [fetch,fr,keep _ (Ne.symm dif.1),right,NativeFrame14.Cell.value,copyable]
  refine ⟨out,setCell (moved s f stack) (f.base+s.dst) (.initialized (.owned dst)),?_⟩
  simp [call,member,fits,first,second,slot,exec,NativeFrame14.init,fd,keep _ (Ne.symm dif.2.1),vacant]

end RegexRel.SourceMatch.Trust.NativeSetCall14

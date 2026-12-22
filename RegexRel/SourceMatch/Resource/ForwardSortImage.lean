module

public import RegexRel.SourceMatch.Resource.ForwardSortFrames
public import RegexRel.SourceMatch.Resource.ForwardCollectorImage
public import Std.Data.HashMap

/-! Read the fixed stack objects and normal direct calls in the captured
borrowed-label sort. A small foreign-leaf list names the separately linked
helpers. Their costs and the implementation cost of LLVM intrinsics belong
to the external library charge. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortImage

open ForwardCollectorImage (Function normalCode ordered select)
open ForwardSortFrames

def u32Target (llvm : String) : Bool :=
  let header := ((llvm.take 400).toString.splitOn "\n").take 5
  header.contains "target triple = \"x86_64-unknown-linux-gnu\"" &&
  header.contains "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\""

def byteSize (ty : String) : Option Nat := do
  if ty.startsWith "[" then
    let [left, "i8]"] := ty.splitOn " x " | none
    (left.drop 1).toString.toNat?
  else
    guard (ty.startsWith "i")
    let bits ← (ty.drop 1).toString.toNat?
    guard ([1, 8, 16, 32, 64, 128].contains bits)
    return (bits + 7) / 8

def allocation (line : String) : Option Nat := do
  let [_, rhs] := line.splitOn " = alloca " | none
  let [ty, amount] := rhs.splitOn ", align " | none
  let alignment ← amount.toNat?
  guard ([1, 2, 4, 8, 16].contains alignment)
  byteSize ty

def allocations (f : Function) : Option Nat :=
  ((normalCode f).filter (·.contains "alloca ")).mapM allocation |>.map List.sum

def isCall (line : String) : Bool :=
  ["call ", "invoke ", "callbr "].any (fun token =>
    line.startsWith token || line.contains (" " ++ token))

def directCall (line : String) : Option String := do
  guard (!line.contains " asm " && !line.contains "invoke " && !line.contains "callbr ")
  let _ :: called :: _ := line.splitOn "@" | none
  let target := (called.takeWhile (· != '(')).toString
  guard (!target.isEmpty && target.toList.all (fun c => c.isAlphanum || c == '_' || c == '.'))
  let before := ((line.splitOn "@").headD "").splitOn "call " |>.getLastD ""
  guard (!before.contains "%" && !before.contains "(")
  return target

def callNames (f : Function) : Option (List String) :=
  ((normalCode f).filter isCall).mapM directCall

def panicEdge (name : String) : Bool :=
  ["9panicking14panic_nounwind", "9panicking18panic_bounds_check",
   "9panicking18panic_nounwind_fmt", "9panicking5panic", "9panicking9panic_fmt",
   "5index16slice_index_fail", "9int_log1030panic_for_nonpositive_argument",
   "9smallsort22panic_on_ord_violation"].any (fun suffix => name.endsWith suffix)

def intrinsic (name : String) : Bool :=
  ["llvm.ctlz.i64", "llvm.umin.i64", "llvm.memcpy.p0.p0.i64", "llvm.memmove.p0.p0.i64",
    "llvm.umul.with.overflow.i64", "llvm.trap"].contains name

def foreignLeaf (name : String) : Bool :=
  ["3ptr10swap_chunkKj1_ECs89NzWmKT3oZ_9toml_edit",
   "3ptr10swap_chunkKj2_ECs89NzWmKT3oZ_9toml_edit",
   "3ptr10swap_chunkKj4_ECs89NzWmKT3oZ_9toml_edit",
   "26swap_nonoverlapping_chunksKj8_ECs89NzWmKT3oZ_9toml_edit",
   "9const_ptrPu13is_aligned_toCsbVantopilg3_9hashbrown"].any (fun suffix => name.endsWith suffix)

def function (definition : String) : Option Function := do
  let _ :: tail :: _ :=
    ((definition.takeWhile (· != '\n')).toString.splitOn " @") | none
  return ⟨(tail.takeWhile (· != '(')).toString, (definition.splitOn "\n}").headD ""⟩

def codeIndex (definitions : List String) : Std.HashMap String Function :=
  definitions.foldl (fun table definition =>
    match function definition with
    | some f => table.insert f.name f
    | none => table) ∅

def readFrame (table : Std.HashMap String Function)
    (controlled : List (String × List String)) (name : String) : Option Frame := do
  let some f := table[name]? | if foreignLeaf name then some ⟨0, []⟩ else none
  let objects ← allocations f
  let calls ← callNames f
  guard (calls.all fun callee =>
    match controlled.find? (fun item => item.1 == callee) with
    | some (_, callers) => callers.contains name
    | none => callee != name)
  return ⟨objects, (calls.filter (fun n => !panicEdge n && !intrinsic n)).eraseDups⟩

def textCode (f : Function) : String := String.intercalate "\n" (normalCode f)

def entryControl (sort insert large : Function) : Bool :=
  let txt := textCode sort
  txt.contains
    "%b.i = icmp ult i64 %self.1, 2\nbr i1 %b.i, label %bb6.i, label %bb7.i\nbb7.i:\n%b1.i = icmp ule i64 %self.1, 20\nbr i1 %b1.i, label %bb9.i, label %bb10.i" &&
    txt.contains ("bb10.i:\ncall void " ++ large.call ++
      "ptr align 4 %self.0, i64 %self.1, ptr %_4)") &&
    txt.contains ("bb9.i:\ncall void " ++ insert.call ++
      "ptr align 4 %self.0, i64 %self.1, i64 1, ptr %_4)") &&
    ((callNames sort).map (· == [large.name, insert.name])).getD false

def quickControl (large quick choose split : Function) : Bool :=
  let src := textCode large
  let body := textCode quick
  src.contains "%self = or i64 %v.1, 1\nstore i64 %self, ptr %_15, align 8" &&
  src.contains ("%x = load i64, ptr %_15, align 8\n%17 = call i64 @llvm.ctlz.i64(i64 %x, i1 true)\n" ++
    "%_19 = trunc i64 %17 to i32\n%log = sub i32 63, %_19\n%limit = mul i32 2, %log\ncall void " ++
      quick.call ++ "ptr align 4 %v.0, i64 %v.1, ptr align 4 null, i32 %limit, ptr %is_less)") &&
  body.contains ("bb5:\n%_10 = load i32, ptr %limit, align 4\n%7 = icmp eq i32 %_10, 0\n" ++
    "br i1 %7, label %bb6, label %bb7") &&
  body.contains ("bb7:\n%14 = load i32, ptr %limit, align 4\n%15 = sub i32 %14, 1\n" ++
    "store i32 %15, ptr %limit, align 4\n%_13.0 = load ptr, ptr %v, align 8\n" ++
    "%16 = getelementptr inbounds i8, ptr %v, i64 8\n%_13.1 = load i64, ptr %16, align 8\n" ++
    "%pivot_pos = call i64 " ++ choose.call ++ "ptr align 4 %_13.0, i64 %_13.1, ptr %is_less)") &&
  body.contains ("bb20:\n%pivot = getelementptr inbounds nuw i32, ptr %pivot.0, i64 0\n" ++
    "%_41 = load i32, ptr %limit, align 4\n%44 = load ptr, ptr %ancestor_pivot, align 8\n" ++
    "call void " ++ quick.call ++
    "ptr align 4 %left.0, i64 %left.1, ptr align 4 %44, i32 %_41, ptr %is_less)") &&
  ordered body ["%num_lt1 = call i64", "%_29 = icmp ult i64 %num_lt1, %_31.1",
    split.call ++ "ptr sret([32 x i8]) align 8 %_34, ptr align 4 %24, i64 %26, i64 %num_lt1",
    "%left.1 = load i64, ptr %27, align 8",
    split.call ++ "ptr sret([32 x i8]) align 8 %_36, ptr align 4 %right.0, i64 %right.1, i64 1",
    "bb24:", "%new_len = sub nuw i64 %_43, %index", "store i64 %new_len, ptr %43, align 8"] &&
  ((normalCode quick).filter (fun line => line.startsWith "store i32" && line.contains "ptr %limit")) ==
    ["store i32 %3, ptr %limit, align 4", "store i32 %15, ptr %limit, align 4"] &&
  ((callNames large).map (fun calls => (calls.filter (· == quick.name)).length == 1)).getD false &&
  ((callNames quick).map (fun calls =>
    (calls.filter (· == quick.name)).length == 1 &&
    (calls.filter (· == choose.name)).length == 1)).getD false

def pivotControl (choose pivot : Function) : Bool :=
  let body := textCode pivot
  ordered (textCode choose) ["%len_div_8 = udiv i64 %v.1, 8", "%_12 = icmp ult i64 %v.1, 64\nbr i1 %_12, label %bb3, label %bb5",
    "bb5:", "%self = call ptr " ++ pivot.call ++ "ptr %v.0, ptr %b, ptr %c, i64 %len_div_8, ptr %is_less)"] &&
  body.contains ("%_7 = mul i64 %n, 8\n%_6 = icmp uge i64 %_7, 64\n" ++
    "br i1 %_6, label %bb1, label %bb5\nbb5:\nbr label %bb6\nbb1:\n%n8 = udiv i64 %n, 8") &&
  let nested := (normalCode pivot).filter (·.contains pivot.call)
  nested.length == 3 && nested.all (·.contains "i64 %n8, ptr %is_less)") &&
  ((callNames choose).map (fun calls => (calls.filter (· == pivot.name)).length == 1)).getD false

def representativeRoute (single product rep boundaries sort : Function) : Bool :=
  single.calls rep && product.calls rep && rep.calls boundaries &&
  (normalCode boundaries).contains "%_25.0 = add i32 %_24, 1" &&
  ordered boundaries.body ["store i32 55296", "store i32 57344",
    "8DerefMut9deref_mut", sort.call ++ "ptr align 4 %_27.0, i64 %_27.1)",
    "3VecmE5dedup"]

structure Plan where
  entryBytes : Nat
  insertion : Cost
  large : Cost
  unaryPrefix : Nat
  productPrefix : Nat
  deriving Repr, DecidableEq

def Plan.sortBytes (p : Plan) (words : Nat) : Nat :=
  p.entryBytes + if words < 2 then 0 else
    if words ≤ 20 then p.insertion.eval words else p.large.eval words

def Plan.ceilingBytes (p : Plan) (words : Nat) : Nat :=
  p.entryBytes + if words < 2 then 0 else
    if words ≤ 20 then p.insertion.eval words
    else max (p.insertion.eval 20) (p.large.eval words)

theorem Plan.ceiling {p : Plan} {words bound : Nat} (h : words ≤ bound) :
    p.sortBytes words ≤ p.ceilingBytes bound := by
  unfold Plan.sortBytes Plan.ceilingBytes
  apply Nat.add_le_add_left
  split
  next => exact Nat.zero_le _
  next =>
    split
    next small =>
      rw [ite_eq_right (by omega : ¬ bound < 2)]
      split
      next => exact p.insertion.mono h
      next => exact (p.insertion.mono small).trans (Nat.le_max_left ..)
    next large =>
      rw [ite_eq_right (by omega : ¬ bound < 2), ite_eq_right (by omega : ¬ bound ≤ 20)]
      exact (p.large.mono h).trans (Nat.le_max_right ..)

def getPlan (img : Image) : Option Plan := do
  let entry ← img.functions img.entry
  let small ← img.cost 32 img.insertion
  let large ← img.cost 32 img.large
  return ⟨entry.bytes, small, large, img.unaryPrefix, img.productPrefix⟩

def image (mir llvm : String) : Option Image := do
  guard (u32Target llvm)
  let defs := (llvm.splitOn "\ndefine ").drop 1
  let single ← select defs ["8analysis13search_single("]
  let product ← select defs ["8analysis14search_product("]
  let rep ← select defs ["7charset20representative_charsRNtB2_"]
  let boundaries ← select defs ["7charset19alphabet_boundariesRNtB2_"]
  let sort ← select defs ["5sliceSm13sort_unstable"]
  let insert ← select defs ["25insertion_sort_shift_leftmNv"]
  let large ← select defs ["8unstable7ipnsortmNv"]
  let quick ← select defs ["void @_RINv", "9quicksort9quicksortmNv"]
  let choose ← select defs ["12choose_pivotmNv"]
  let pivot ← select defs ["11median3_recmNv"]
  let split ← select defs ["5sliceSm12split_at_mut"]
  let compare ← select defs ["_RNvYNvYm", "3cmp10PartialOrd2lt", "8call_mut"]
  guard (representativeRoute single product rep boundaries sort && entryControl sort insert large &&
    quickControl large quick choose split && pivotControl choose pivot &&
    (normalCode compare).contains "%_0.i = icmp ult i32 %_3.i, %_4.i")
  guard (ForwardCollectorImage.workerLifetimes mir &&
    ForwardCollectorImage.workerMir mir "\nfn alphabet_boundaries(" [
      "_18 = Vec::<u32>::push", "AddWithOverflow(copy _24, const 1_u32)", "_21 = Vec::<u32>::push",
      "core::slice::<impl [u32]>::sort_unstable(copy _27)", "Vec::<u32>::dedup(move _30)"])
  let index := codeIndex defs
  let common := (← allocations rep) + (← allocations boundaries)
  let unary := (← allocations single) + common
  let binary := (← allocations product) + common
  let controlled := [(sort.name, []), (large.name, [sort.name]),
    (quick.name, [large.name, quick.name]), (choose.name, [quick.name]), (pivot.name, [choose.name, pivot.name])]
  return ⟨readFrame index controlled, sort.name, insert.name, large.name, quick.name, pivot.name, unary, binary⟩

def decode (mir llvm : String) : Option Plan := do
  let captured ← image mir llvm
  getPlan captured

inductive SliceStack (img : Image) (words : Nat) : Nat → Prop where
  | entry {frame} (loaded : img.functions img.entry = some frame) : SliceStack img words frame.bytes
  | small {frame used} (loaded : img.functions img.entry = some frame) (lo : 2 ≤ words)
      (hi : words ≤ 20) (nested : Stack img words img.insertion used) :
      SliceStack img words (frame.bytes + used)
  | large {frame used} (loaded : img.functions img.entry = some frame)
      (wide : 20 < words) (nested : Stack img words img.large used) :
      SliceStack img words (frame.bytes + used)

theorem sort_bound {img : Image} {p : Plan} (paid : getPlan img = some p)
    {words used : Nat} (cut : SliceStack img words used) : used ≤ p.sortBytes words := by
  obtain ⟨entry, found, next⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨small, parsedSmall, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨large, parsedLarge, next⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj next
  cases cut with
  | entry loaded =>
    cases Option.some.inj (found.symm.trans loaded)
    exact Nat.le_add_right ..
  | small loaded lo hi nested =>
    cases Option.some.inj (found.symm.trans loaded)
    simpa only [Plan.sortBytes, ite_eq_right (Nat.not_lt.mpr lo), ite_eq_left hi] using
      Nat.add_le_add_left (img.cost_sound parsedSmall nested) entry.bytes
  | large loaded wide nested =>
    cases Option.some.inj (found.symm.trans loaded)
    simpa only [Plan.sortBytes, ite_eq_right (by omega : ¬ words < 2), ite_eq_right (Nat.not_le.mpr wide)] using
      Nat.add_le_add_left (img.cost_sound parsedLarge nested) entry.bytes

theorem decoded_bound {mir llvm : String} {img : Image} {p : Plan}
    (selected : image mir llvm = some img) (plan : decode mir llvm = some p)
    {words used : Nat} (cut : SliceStack img words used) :
    used ≤ p.sortBytes words := by
  have result : getPlan img = some p := by simpa [decode, selected] using plan
  exact sort_bound result cut

end RegexRel.SourceMatch.Resource.ForwardSortImage

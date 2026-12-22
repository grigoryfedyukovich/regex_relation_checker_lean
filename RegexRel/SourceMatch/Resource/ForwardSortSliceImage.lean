module

public import RegexRel.SourceMatch.Resource.ForwardSortDepth

/-! Additional checks for the word counts on normal paths through the
quicksort loop and the two slice splits. The matched bodies omit the
fixed allocation declarations, whose sizes are read by the frame decoder.
Call sites retain the selected callee and its operands. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortSliceImage

open ForwardCollectorImage (Function normalCode select)
open ForwardSortFrames (Image)
open ForwardSortImage (Plan)

def quickBody : String :=
  r#"start:
store ptr %0, ptr %v, align 8
%4 = getelementptr inbounds i8, ptr %v, i64 8
store i64 %1, ptr %4, align 8
store ptr %2, ptr %ancestor_pivot, align 8
store i32 %3, ptr %limit, align 4
br label %bb1
bb1:
%_7.0 = load ptr, ptr %v, align 8
%5 = getelementptr inbounds i8, ptr %v, i64 8
%_7.1 = load i64, ptr %5, align 8
store i64 32, ptr %_0.i3, align 8
%6 = load i64, ptr %_0.i3, align 8
%_5 = icmp ule i64 %_7.1, %6
br i1 %_5, label %bb3, label %bb5
bb5:
%_10 = load i32, ptr %limit, align 4
%7 = icmp eq i32 %_10, 0
br i1 %7, label %bb6, label %bb7
bb3:
%8 = load ptr, ptr %v, align 8
%9 = getelementptr inbounds i8, ptr %v, i64 8
%10 = load i64, ptr %9, align 8
call void @network(ptr align 4 %8, i64 %10, ptr %is_less) #23
br label %bb22
bb6:
%11 = load ptr, ptr %v, align 8
%12 = getelementptr inbounds i8, ptr %v, i64 8
%13 = load i64, ptr %12, align 8
call void @heap(ptr align 4 %11, i64 %13, ptr %is_less) #23
br label %bb22
bb7:
%14 = load i32, ptr %limit, align 4
%15 = sub i32 %14, 1
store i32 %15, ptr %limit, align 4
%_13.0 = load ptr, ptr %v, align 8
%16 = getelementptr inbounds i8, ptr %v, i64 8
%_13.1 = load i64, ptr %16, align 8
%pivot_pos = call i64 @choose(ptr align 4 %_13.0, i64 %_13.1, ptr %is_less) #23
%17 = load ptr, ptr %ancestor_pivot, align 8
%18 = ptrtoint ptr %17 to i64
%19 = icmp eq i64 %18, 0
%_14 = select i1 %19, i64 0, i64 1
%20 = trunc nuw i64 %_14 to i1
br i1 %20, label %bb10, label %bb16
bb22:
ret void
bb10:
%p = load ptr, ptr %ancestor_pivot, align 8
%_19.0 = load ptr, ptr %v, align 8
%21 = getelementptr inbounds i8, ptr %v, i64 8
%_19.1 = load i64, ptr %21, align 8
%_21 = icmp ult i64 %pivot_pos, %_19.1
br i1 %_21, label %bb11, label %panic
bb16:
%_28.0 = load ptr, ptr %v, align 8
%22 = getelementptr inbounds i8, ptr %v, i64 8
%_28.1 = load i64, ptr %22, align 8
%num_lt1 = call i64 @ordinaryPartition(ptr align 4 %_28.0, i64 %_28.1, i64 %pivot_pos, ptr %is_less) #23
%_31.0 = load ptr, ptr %v, align 8
%23 = getelementptr inbounds i8, ptr %v, i64 8
%_31.1 = load i64, ptr %23, align 8
%_29 = icmp ult i64 %num_lt1, %_31.1
%24 = load ptr, ptr %v, align 8
%25 = getelementptr inbounds i8, ptr %v, i64 8
%26 = load i64, ptr %25, align 8
call void @split(ptr sret([32 x i8]) align 8 %_34, ptr align 4 %24, i64 %26, i64 %num_lt1, ptr align 8 @site) #23
%left.0 = load ptr, ptr %_34, align 8
%27 = getelementptr inbounds i8, ptr %_34, i64 8
%left.1 = load i64, ptr %27, align 8
%28 = getelementptr inbounds i8, ptr %_34, i64 16
%right.0 = load ptr, ptr %28, align 8
%29 = getelementptr inbounds i8, ptr %28, i64 8
%right.1 = load i64, ptr %29, align 8
call void @split(ptr sret([32 x i8]) align 8 %_36, ptr align 4 %right.0, i64 %right.1, i64 1, ptr align 8 @site) #23
%pivot.0 = load ptr, ptr %_36, align 8
%30 = getelementptr inbounds i8, ptr %_36, i64 8
%pivot.1 = load i64, ptr %30, align 8
%31 = getelementptr inbounds i8, ptr %_36, i64 16
%32 = load ptr, ptr %31, align 8
%33 = getelementptr inbounds i8, ptr %31, i64 8
%34 = load i64, ptr %33, align 8
store ptr %32, ptr %v, align 8
%35 = getelementptr inbounds i8, ptr %v, i64 8
store i64 %34, ptr %35, align 8
%_39 = icmp ult i64 0, %pivot.1
br i1 %_39, label %bb20, label %panic2
bb11:
%36 = load ptr, ptr %v, align 8
%37 = getelementptr inbounds i8, ptr %v, i64 8
%38 = load i64, ptr %37, align 8
%_18 = getelementptr inbounds nuw i32, ptr %36, i64 %pivot_pos
%_16 = call zeroext i1 @compare(ptr %is_less, ptr align 4 %p, ptr align 4 %_18) #23
br i1 %_16, label %bb13, label %bb14
panic:
call void @boundsPanic(i64 %pivot_pos, i64 %_19.1, ptr align 8 @site) #25
unreachable
bb14:
%_23.0 = load ptr, ptr %v, align 8
%39 = getelementptr inbounds i8, ptr %v, i64 8
%_23.1 = load i64, ptr %39, align 8
store ptr %is_less, ptr %_25, align 8
%num_lt = call i64 @equalPartition(ptr align 4 %_23.0, i64 %_23.1, i64 %pivot_pos, ptr align 8 %_25) #23
%index = add i64 %num_lt, 1
%40 = load ptr, ptr %v, align 8
%41 = getelementptr inbounds i8, ptr %v, i64 8
%_43 = load i64, ptr %41, align 8
%_42 = icmp ugt i64 %index, %_43
br i1 %_42, label %bb23, label %bb24
bb13:
br label %bb16
bb24:
%new_len = sub nuw i64 %_43, %index
%ptr.0 = load ptr, ptr %v, align 8
%42 = getelementptr inbounds i8, ptr %v, i64 8
%ptr.1 = load i64, ptr %42, align 8
%_49 = getelementptr inbounds nuw i32, ptr %ptr.0, i64 %index
store ptr %_49, ptr %v, align 8
%43 = getelementptr inbounds i8, ptr %v, i64 8
store i64 %new_len, ptr %43, align 8
store ptr null, ptr %ancestor_pivot, align 8
br label %bb1
bb23:
call void @slicePanic(i64 %index, i64 %_43, i64 %_43, ptr align 8 @site) #25
unreachable
bb20:
%pivot = getelementptr inbounds nuw i32, ptr %pivot.0, i64 0
%_41 = load i32, ptr %limit, align 4
%44 = load ptr, ptr %ancestor_pivot, align 8
call void @quick(ptr align 4 %left.0, i64 %left.1, ptr align 4 %44, i32 %_41, ptr %is_less) #23
store ptr %pivot, ptr %ancestor_pivot, align 8
br label %bb1
panic2:
call void @boundsPanic(i64 0, i64 %pivot.1, ptr align 8 @site) #25
unreachable
bb25:
unreachable"#

def splitBody : String :=
  r#"start:
%_6 = icmp ule i64 %mid, %self.1
br i1 %_6, label %bb1, label %bb3
bb3:
call void @fmtPanic(ptr @site, ptr inttoptr (i64 19 to ptr), ptr align 8 %0) #25
unreachable
bb1:
call void @unchecked(ptr sret([32 x i8]) align 8 %_8, ptr align 4 %self.0, i64 %self.1, i64 %mid, ptr align 8 @site) #23
call void @llvm.memcpy.p0.p0.i64(ptr align 8 %_3, ptr align 8 %_8, i64 32, i1 false)
call void @llvm.memcpy.p0.p0.i64(ptr align 8 %pair, ptr align 8 %_3, i64 32, i1 false)
ret void"#

def uncheckedBody : String :=
  r#"start:
br label %bb1
bb1:
call void @midCheck(i64 %mid, i64 %self.1, ptr align 8 %0) #23
br label %bb2
bb2:
br label %bb3
bb3:
call void @partsCheck(ptr %self.0, i64 4, i64 4, i64 %mid, ptr align 8 %0) #23
br label %bb5
bb5:
%data = getelementptr inbounds nuw i32, ptr %self.0, i64 %mid
%len = sub nuw i64 %self.1, %mid
br label %bb6
bb6:
call void @partsCheck(ptr %data, i64 4, i64 4, i64 %len, ptr align 8 %0) #23
br label %bb8
bb8:
store ptr %self.0, ptr %_0, align 8
%1 = getelementptr inbounds i8, ptr %_0, i64 8
store i64 %mid, ptr %1, align 8
%2 = getelementptr inbounds i8, ptr %_0, i64 16
store ptr %data, ptr %2, align 8
%3 = getelementptr inbounds i8, ptr %2, i64 8
store i64 %len, ptr %3, align 8
ret void"#

def chooseFlow : String :=
  r#"start:
br i1 %_4, label %bb1, label %bb2
bb2:
br i1 %_12, label %bb3, label %bb5
bb1:
unreachable
bb5:
br label %bb16
bb3:
br i1 %_9.i, label %bb3.i, label %bb8.i
bb8.i:
br label %inline.exit
bb3.i:
br i1 %_12.i, label %bb5.i, label %bb6.i
bb6.i:
br label %bb7.i
bb5.i:
br label %bb7.i
bb7.i:
br label %inline.exit
inline.exit:
br label %bb9
bb16:
br label %bb18
bb18:
br label %bb19
bb19:
br label %bb20
bb20:
br label %bb7
bb21:
unreachable
bb7:
br label %bb22
bb9:
br label %bb11
bb11:
br label %bb12
bb12:
br label %bb13
bb13:
br label %bb7
bb14:
unreachable
bb22:
br label %bb23
bb23:
ret i64 %9"#

def pivotFlow : String :=
  r#"start:
br i1 %_6, label %bb1, label %bb5
bb5:
br label %bb6
bb1:
br label %bb6
bb6:
br i1 %_9.i, label %bb3.i, label %bb8.i
bb8.i:
br label %inline.exit
bb3.i:
br i1 %_12.i, label %bb5.i, label %bb6.i
bb6.i:
br label %bb7.i
bb5.i:
br label %bb7.i
bb7.i:
br label %inline.exit
inline.exit:
ret ptr %9"#

def stripSite (line : String) : String :=
  match line.splitOn "@alloc_" with
  | [left, right] =>
    let hex := right.takeWhile (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
    if hex.utf8ByteSize == 32 then left ++ "@site" ++ (right.drop 32).toString else line
  | _ => line

def body (f : Function) (roles : List (String × List String)) : String :=
  String.intercalate "\n" ((normalCode f).filter (!·.contains " = alloca ") |>.map fun line =>
    let clean := stripSite line
    match ForwardSortImage.directCall clean with
    | none => clean
    | some name =>
      match roles.find? (fun role => role.2.all (fun part => name.contains part)) with
      | none => clean
      | some role => clean.replace ("@" ++ name ++ "(") ("@" ++ role.1 ++ "("))

def inlineLabel (line : String) : String :=
  match line.splitOn "_RINv" with
  | [left, right] =>
    let symbol := right.takeWhile (fun c => c.isAlphanum || c == '_')
    if (right.drop symbol.utf8ByteSize).toString.startsWith ".exit"
    then left ++ "inline" ++ (right.drop symbol.utf8ByteSize).toString else line
  | _ => line

def flow (f : Function) : String :=
  String.intercalate "\n" ((normalCode f).filter (fun line =>
    line.endsWith ":" || line.startsWith "br " || line.startsWith "switch " ||
      line.startsWith "ret " || line == "unreachable") |>.map inlineLabel)

def splitRoles : List (String × List String) :=
  [("unchecked", ["5sliceSm22split_at_mut_unchecked"]),
   ("fmtPanic", ["9panicking9panic_fmt"]),
   ("midCheck", ["22split_at_mut_unchecked18precondition_check"]),
   ("partsCheck", ["18from_raw_parts_mut18precondition_check"])]

def check (llvm : String) (img : Image) : Bool := (do
  let defs := (llvm.splitOn "\ndefine ").drop 1
  let quick ← select defs ["void @_RINv", "9quicksort9quicksortmNv"]
  let choose ← select defs ["12choose_pivotmNv"]
  let pivot ← select defs ["11median3_recmNv"]
  let split ← select defs ["5sliceSm12split_at_mut"]
  let unchecked ← select defs ["5sliceSm22split_at_mut_unchecked"]
  let roles := [
    ("network", ["18small_sort_networkmNv"]), ("heap", ["8heapsort8heapsortmNv"]),
    ("choose", [choose.name]), ("quick", [quick.name]), ("split", [split.name]),
    ("ordinaryPartition", ["9partitionmNvY"]), ("equalPartition", ["9partitionmNCIN"]),
    ("compare", ["3cmp10PartialOrd2lt", "8call_mut"]),
    ("boundsPanic", ["9panicking18panic_bounds_check"]), ("slicePanic", ["5index16slice_index_fail"])]
  return quick.name == img.quick && choose.calls pivot && pivot.name == img.pivot &&
    split.calls unchecked && body quick roles == quickBody && body split splitRoles == splitBody &&
    body unchecked splitRoles == uncheckedBody && flow choose == chooseFlow && flow pivot == pivotFlow
  ).getD false

def image (mir llvm : String) : Option Image := do
  let img ← ForwardSortImage.image mir llvm
  guard (check llvm img)
  return img

def decode (mir llvm : String) : Option Plan := do
  let img ← image mir llvm
  ForwardSortImage.getPlan img

theorem decoded_bound {mir llvm : String} {img : Image} {plan : Plan}
    (selected : image mir llvm = some img) (decoded : decode mir llvm = some plan)
    {words used : Nat} (cut : ForwardSortDepth.SliceCut img words used) :
    used ≤ ForwardSortDepth.sortBytes plan words :=
  ForwardSortDepth.sort_bound (by simpa [decode, selected] using decoded) cut

end RegexRel.SourceMatch.Resource.ForwardSortSliceImage

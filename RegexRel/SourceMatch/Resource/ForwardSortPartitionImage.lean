module

public import RegexRel.SourceMatch.Resource.ForwardSortSliceImage

/-! Check the u32 ipnsort run test and the ordinary and equal cyclic
partition bodies. Fixed allocation objects remain priced by the frame
image. The functional model uses the successful checked accesses. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortPartitionImage

open ForwardCollectorImage (select)
open ForwardSortFrames (Image)
open ForwardSortSliceImage (body inlineLabel)

def largeCode : String :=
  r#"start:
%_4.i = icmp ult i64 %v.1, 2
br i1 %_4.i, label %bb1.i, label %bb2.i
bb2.i:
store i64 2, ptr %run_len.i, align 8
call void @unchecked(i64 1, i64 %v.1, ptr align 8 @site) #23
%_30.i = icmp ult i64 1, %v.1
%_28.i = getelementptr inbounds nuw i32, ptr %v.0, i64 1
call void @unchecked(i64 0, i64 %v.1, ptr align 8 @site) #23
%_33.i = icmp ult i64 0, %v.1
%strictly_descending.i = call zeroext i1 @cmp(ptr %is_less, ptr align 4 %_28.i, ptr align 4 %v.0) #23
br i1 %strictly_descending.i, label %bb4.i, label %bb11.i
bb1.i:
store i64 %v.1, ptr %_0.i, align 8
%0 = getelementptr inbounds i8, ptr %_0.i, i64 8
store i8 0, ptr %0, align 8
br label %inline.exit
bb11.i:
%_20.i = load i64, ptr %run_len.i, align 8
%_19.i = icmp ult i64 %_20.i, %v.1
br i1 %_19.i, label %bb12.i, label %bb16.i
bb4.i:
%_11.i = load i64, ptr %run_len.i, align 8
%_10.i = icmp ult i64 %_11.i, %v.1
br i1 %_10.i, label %bb5.i, label %bb9.i
bb16.i:
br label %bb17.i
bb12.i:
%index.i = load i64, ptr %run_len.i, align 8
call void @unchecked(i64 %index.i, i64 %v.1, ptr align 8 @site) #23
%_42.i = icmp ult i64 %index.i, %v.1
%_40.i = getelementptr inbounds nuw i32, ptr %v.0, i64 %index.i
%_27.i = load i64, ptr %run_len.i, align 8
%index1.i = sub i64 %_27.i, 1
call void @unchecked(i64 %index1.i, i64 %v.1, ptr align 8 @site) #23
%_45.i = icmp ult i64 %index1.i, %v.1
%_43.i = getelementptr inbounds nuw i32, ptr %v.0, i64 %index1.i
%_21.i = call zeroext i1 @cmp(ptr %is_less, ptr align 4 %_40.i, ptr align 4 %_43.i) #23
br i1 %_21.i, label %bb14.i, label %bb15.i
bb17.i:
br label %bb18.i
bb15.i:
%1 = load i64, ptr %run_len.i, align 8
%2 = add i64 %1, 1
store i64 %2, ptr %run_len.i, align 8
br label %bb11.i
bb14.i:
br label %bb17.i
bb18.i:
%3 = load i64, ptr %run_len.i, align 8
store i64 %3, ptr %_0.i, align 8
%4 = getelementptr inbounds i8, ptr %_0.i, i64 8
%5 = zext i1 %strictly_descending.i to i8
store i8 %5, ptr %4, align 8
br label %inline.exit
bb9.i:
br label %bb10.i
bb5.i:
%index2.i = load i64, ptr %run_len.i, align 8
call void @unchecked(i64 %index2.i, i64 %v.1, ptr align 8 @site) #23
%_36.i = icmp ult i64 %index2.i, %v.1
%_34.i = getelementptr inbounds nuw i32, ptr %v.0, i64 %index2.i
%_18.i = load i64, ptr %run_len.i, align 8
%index3.i = sub i64 %_18.i, 1
call void @unchecked(i64 %index3.i, i64 %v.1, ptr align 8 @site) #23
%_39.i = icmp ult i64 %index3.i, %v.1
%_37.i = getelementptr inbounds nuw i32, ptr %v.0, i64 %index3.i
%_12.i = call zeroext i1 @cmp(ptr %is_less, ptr align 4 %_34.i, ptr align 4 %_37.i) #23
br i1 %_12.i, label %bb7.i, label %bb8.i
bb10.i:
br label %bb18.i
bb8.i:
br label %bb10.i
bb7.i:
%6 = load i64, ptr %run_len.i, align 8
%7 = add i64 %6, 1
store i64 %7, ptr %run_len.i, align 8
br label %bb4.i
inline.exit:
%8 = load i64, ptr %_0.i, align 8
%9 = getelementptr inbounds i8, ptr %_0.i, i64 8
%10 = load i8, ptr %9, align 8
%11 = trunc nuw i8 %10 to i1
%12 = insertvalue { i64, i1 } poison, i64 %8, 0
%13 = insertvalue { i64, i1 } %12, i1 %11, 1
%_6.0 = extractvalue { i64, i1 } %13, 0
%_6.1 = extractvalue { i64, i1 } %13, 1
%_8 = icmp ule i64 %_6.0, %v.1
%_9 = icmp eq i64 %_6.0, %v.1
br i1 %_9, label %bb2, label %bb5
bb5:
%self = or i64 %v.1, 1
store i64 %self, ptr %_15, align 8
%14 = load i64, ptr %_15, align 8
%15 = icmp eq i64 %14, 0
%_16 = select i1 %15, i64 0, i64 1
%16 = trunc nuw i64 %_16 to i1
br i1 %16, label %bb10, label %bb9
bb2:
br i1 %_6.1, label %bb3, label %bb4
bb10:
%x = load i64, ptr %_15, align 8
%17 = call i64 @llvm.ctlz.i64(i64 %x, i1 true)
%_19 = trunc i64 %17 to i32
%log = sub i32 63, %_19
%limit = mul i32 2, %log
call void @quick(ptr align 4 %v.0, i64 %v.1, ptr align 4 null, i32 %limit, ptr %is_less) #23
br label %bb7
bb9:
call void @zeroPanic(ptr align 8 @site) #25
unreachable
bb7:
ret void
bb8:
unreachable
bb4:
br label %bb7
bb3:
call void @reverse(ptr align 4 %v.0, i64 %v.1) #23
br label %bb4"#

def ordinaryCode : String :=
  r#"start:
%0 = icmp eq i64 %v.1, 0
br i1 %0, label %bb1, label %bb2
bb1:
store i64 0, ptr %num_lt, align 8
br label %bb12
bb2:
%_5 = icmp uge i64 %pivot, %v.1
br i1 %_5, label %bb3, label %bb4
bb12:
%1 = load i64, ptr %num_lt, align 8
ret i64 %1
bb4:
call void @swap(ptr align 4 %v.0, i64 %v.1, i64 0, i64 %pivot, ptr align 8 @site) #23
call void @split(ptr sret([32 x i8]) align 8 %_10, ptr align 4 %v.0, i64 %v.1, i64 1, ptr align 8 @site) #23
%pivot.0 = load ptr, ptr %_10, align 8
%2 = getelementptr inbounds i8, ptr %_10, i64 8
%pivot.1 = load i64, ptr %2, align 8
%3 = getelementptr inbounds i8, ptr %_10, i64 16
%v_without_pivot.0 = load ptr, ptr %3, align 8
%4 = getelementptr inbounds i8, ptr %3, i64 8
%v_without_pivot.1 = load i64, ptr %4, align 8
%_13 = icmp ult i64 0, %pivot.1
br i1 %_13, label %bb7, label %panic
bb3:
call void @llvm.trap()
unreachable
bb7:
%pivot1 = getelementptr inbounds nuw i32, ptr %pivot.0, i64 0
%5 = call i64 @cyclicOrdinary(ptr align 4 %v_without_pivot.0, i64 %v_without_pivot.1, ptr align 4 %pivot1, ptr %is_less) #23
store i64 %5, ptr %num_lt, align 8
%6 = load i64, ptr %num_lt, align 8
%_15 = icmp uge i64 %6, %v.1
br i1 %_15, label %bb9, label %bb10
panic:
call void @boundsPanic(i64 0, i64 %pivot.1, ptr align 8 @site) #25
unreachable
bb10:
%7 = load i64, ptr %num_lt, align 8
call void @swap(ptr align 4 %v.0, i64 %v.1, i64 0, i64 %7, ptr align 8 @site) #23
br label %bb12
bb9:
call void @llvm.trap()
unreachable"#

def cyclicOrdinaryCode : String :=
  r#"start:
store ptr %v.0, ptr %v_base, align 8
%1 = icmp eq i64 %v.1, 0
br i1 %1, label %bb1, label %bb2
bb1:
store i64 0, ptr %_0, align 8
br label %bb19
bb2:
store ptr %is_less, ptr %loop_body, align 8
%2 = getelementptr inbounds i8, ptr %loop_body, i64 8
store ptr %pivot, ptr %2, align 8
%3 = getelementptr inbounds i8, ptr %loop_body, i64 16
store ptr %v_base, ptr %3, align 8
%value = load i32, ptr %v.0, align 4
store i32 %value, ptr %gap_value, align 4
%4 = load ptr, ptr %v_base, align 8
%_12 = getelementptr inbounds nuw i32, ptr %4, i64 1
%_13.0 = load ptr, ptr %v_base, align 8
%5 = getelementptr inbounds i8, ptr %state, i64 16
store ptr %_12, ptr %5, align 8
%6 = getelementptr inbounds i8, ptr %state, i64 24
store i64 0, ptr %6, align 8
store ptr %_13.0, ptr %state, align 8
%7 = getelementptr inbounds i8, ptr %state, i64 8
store ptr %gap_value, ptr %7, align 8
%count = sub i64 %v.1, 1
%8 = load ptr, ptr %v_base, align 8
%unroll_end = getelementptr inbounds nuw i32, ptr %8, i64 %count
br label %bb3
bb19:
%9 = load i64, ptr %_0, align 8
ret i64 %9
bb3:
%10 = getelementptr inbounds i8, ptr %state, i64 16
%_20 = load ptr, ptr %10, align 8
%_19 = icmp ult ptr %_20, %unroll_end
br i1 %_19, label %bb4, label %bb11
bb11:
%11 = load ptr, ptr %v_base, align 8
%end = getelementptr inbounds nuw i32, ptr %11, i64 %v.1
br label %bb12
bb4:
br label %bb5
bb12:
%12 = getelementptr inbounds i8, ptr %state, i64 16
%_36 = load ptr, ptr %12, align 8
%is_done = icmp eq ptr %_36, %end
br i1 %is_done, label %bb13, label %bb14
bb14:
%13 = getelementptr inbounds i8, ptr %state, i64 16
%14 = load ptr, ptr %13, align 8
store ptr %14, ptr %_37, align 8
br label %bb15
bb13:
%15 = getelementptr inbounds i8, ptr %state, i64 8
%16 = load ptr, ptr %15, align 8
store ptr %16, ptr %_37, align 8
br label %bb15
bb15:
%17 = getelementptr inbounds i8, ptr %state, i64 16
%18 = load ptr, ptr %_37, align 8
store ptr %18, ptr %17, align 8
call void @offerOrdinary(ptr align 8 %loop_body, ptr align 8 %state) #23
br label %bb16
bb16:
br i1 %is_done, label %bb17, label %bb18
bb18:
br label %bb12
bb17:
%t = load ptr, ptr %state, align 8
%19 = getelementptr inbounds i8, ptr %state, i64 8
%t1 = load ptr, ptr %19, align 8
%20 = getelementptr inbounds i8, ptr %state, i64 24
%21 = load i64, ptr %20, align 8
store i64 %21, ptr %_0, align 8
br label %bb19
bb5:
call void @offerOrdinary(ptr align 8 %loop_body, ptr align 8 %state) #23
br label %bb6
bb8:
call void @offerOrdinary(ptr align 8 %loop_body, ptr align 8 %state) #23
br label %bb9
bb9:
br label %bb10
bb10:
br label %bb3
bb6:
call void @offerOrdinary(ptr align 8 %loop_body, ptr align 8 %state) #23
br label %bb7
bb7:
br label %bb10
bb21:
call void @dropGap(ptr align 8 %state) #24
%22 = load ptr, ptr %0, align 8
%23 = getelementptr inbounds i8, ptr %0, i64 8
%24 = load i32, ptr %23, align 8
%25 = insertvalue { ptr, i32 } poison, ptr %22, 0
%26 = insertvalue { ptr, i32 } %25, i32 %24, 1
resume { ptr, i32 } %26"#

def offerOrdinaryCode : String :=
  r#"start:
%_18 = load ptr, ptr %_1, align 8
%0 = getelementptr inbounds i8, ptr %state, i64 16
%_19 = load ptr, ptr %0, align 8
%1 = getelementptr inbounds i8, ptr %_1, i64 8
%_20 = load ptr, ptr %1, align 8
%right_is_lt = call zeroext i1 @cmp(ptr %_18, ptr align 4 %_19, ptr align 4 %_20) #23
%2 = getelementptr inbounds i8, ptr %_1, i64 16
%_21 = load ptr, ptr %2, align 8
%self = load ptr, ptr %_21, align 8
%3 = getelementptr inbounds i8, ptr %state, i64 24
%count = load i64, ptr %3, align 8
%left = getelementptr inbounds nuw i32, ptr %self, i64 %count
%dst = load ptr, ptr %state, align 8
br label %bb3
bb3:
br label %bb5
bb5:
store i8 0, ptr %_25, align 1
br label %bb6
bb6:
%4 = load i8, ptr %_25, align 1
%5 = trunc nuw i8 %4 to i1
call void @copyCheck(ptr %left, ptr %dst, i64 4, i1 zeroext %5, ptr align 8 @site) #23
br label %bb8
bb8:
call void @llvm.memmove.p0.p0.i64(ptr align 4 %dst, ptr align 4 %left, i64 4, i1 false)
%6 = getelementptr inbounds i8, ptr %state, i64 16
%_13 = load ptr, ptr %6, align 8
br label %bb9
bb9:
call void @separateCheck(ptr %_13, ptr %left, i64 4, i64 4, i64 1, ptr align 8 @site) #23
br label %bb11
bb11:
call void @llvm.memcpy.p0.p0.i64(ptr align 4 %left, ptr align 4 %_13, i64 4, i1 false)
%7 = getelementptr inbounds i8, ptr %state, i64 16
%_14 = load ptr, ptr %7, align 8
store ptr %_14, ptr %state, align 8
%_15 = zext i1 %right_is_lt to i64
%8 = getelementptr inbounds i8, ptr %state, i64 24
%9 = getelementptr inbounds i8, ptr %state, i64 24
%10 = load i64, ptr %9, align 8
%11 = add i64 %10, %_15
store i64 %11, ptr %8, align 8
%12 = getelementptr inbounds i8, ptr %state, i64 16
%self1 = load ptr, ptr %12, align 8
%_16 = getelementptr inbounds nuw i32, ptr %self1, i64 1
%13 = getelementptr inbounds i8, ptr %state, i64 16
store ptr %_16, ptr %13, align 8
ret void
bb4:
unreachable"#

def equalCompareCode : String :=
  r#"start:
%_6 = load ptr, ptr %_1, align 8
%_4 = call zeroext i1 @cmp(ptr %_6, ptr align 4 %b, ptr align 4 %a) #23
%_0 = xor i1 %_4, true
ret i1 %_0"#

def swapCode : String :=
  r#"start:
br label %bb1
bb1:
call void @swapCheck(i64 %self.1, i64 %a, i64 %b, ptr align 8 %0) #23
br label %bb3
bb3:
%_8 = getelementptr inbounds nuw i32, ptr %self.0, i64 %a
%_9 = getelementptr inbounds nuw i32, ptr %self.0, i64 %b
call void @separateCheck(ptr %_8, ptr %tmp.i, i64 4, i64 4, i64 1, ptr align 8 @site) #23
call void @llvm.memcpy.p0.p0.i64(ptr align 4 %tmp.i, ptr align 4 %_8, i64 4, i1 false)
store i8 0, ptr %_18.i, align 1
%1 = load i8, ptr %_18.i, align 1
%2 = trunc nuw i8 %1 to i1
call void @copyCheck(ptr %_9, ptr %_8, i64 4, i1 zeroext %2, ptr align 8 @site) #23
call void @llvm.memmove.p0.p0.i64(ptr align 4 %_8, ptr align 4 %_9, i64 4, i1 false)
call void @separateCheck(ptr %tmp.i, ptr %_9, i64 4, i64 4, i64 1, ptr align 8 @site) #23
call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_9, ptr align 4 %tmp.i, i64 4, i1 false)
ret void"#

def equalCode : String :=
  (ordinaryCode.replace "@cyclicOrdinary(" "@cyclicEqual(").replace "ptr %is_less)" "ptr align 8 %is_less)"

def cyclicEqualCode : String :=
  cyclicOrdinaryCode.replace "@offerOrdinary(" "@offerEqual("

def offerEqualCode : String :=
  (offerOrdinaryCode.replace "@cmp(" "@equalCompare(").replace "ptr %_18," "ptr align 8 %_18,"

def compareCode : String :=
  r#"start:
store ptr %0, ptr %_2, align 8
%2 = getelementptr inbounds i8, ptr %_2, i64 8
store ptr %1, ptr %2, align 8
%3 = load ptr, ptr %_2, align 8
%4 = getelementptr inbounds i8, ptr %_2, i64 8
%5 = load ptr, ptr %4, align 8
%_3.i = load i32, ptr %3, align 4
%_4.i = load i32, ptr %5, align 4
%_0.i = icmp ult i32 %_3.i, %_4.i
ret i1 %_0.i"#

def check (llvm : String) (img : Image) : Bool := (do
  let defs := (llvm.splitOn "\ndefine ").drop 1
  let large ← select defs ["void @_RINv", "7ipnsortmNvY"]
  let quick ← select defs ["void @_RINv", "9quicksort9quicksortmNvY"]
  let ordinary ← select defs ["i64 @_RINv", "9partitionmNvY"]
  let equal ← select defs ["i64 @_RINv", "9partitionmNCIN"]
  let cyclicOrdinary ← select defs ["i64 @_RINv", "34partition_lomuto_branchless_cyclicmNvY"]
  let cyclicEqual ← select defs ["i64 @_RINv", "34partition_lomuto_branchless_cyclicmNCIN"]
  let offerOrdinary ← select defs ["void @_RNCINv", "34partition_lomuto_branchless_cyclicmNvY"]
  let offerEqual ← select defs ["void @_RNCINv", "34partition_lomuto_branchless_cyclicmNCIN"]
  let equalCompare ← select defs ["i1 @_RNCINv", "9quicksort9quicksortmNvY"]
  let swap ← select defs ["void @_RNv", "5sliceSm14swap_unchecked"]
  let cmp ← select defs ["i1 @_RNvYNvYm", "3cmp10PartialOrd2lt", "8call_mut"]
  let roles := [
    ("large", [large.name]),
    ("ordinary", [ordinary.name]),
    ("equal", [equal.name]),
    ("cyclicOrdinary", [cyclicOrdinary.name]),
    ("cyclicEqual", [cyclicEqual.name]),
    ("offerOrdinary", [offerOrdinary.name]),
    ("offerEqual", [offerEqual.name]),
    ("equalCompare", [equalCompare.name]),
    ("swap", [swap.name]),
    ("cmp", [cmp.name]),
    ("copyCheck", ["3ptr4copy18precondition_check"]),
    ("separateCheck", ["3ptr19copy_nonoverlapping18precondition_check"]),
    ("dropGap", ["3ptr9drop_glue", "11GapGuardRawm"]),
    ("zeroPanic", ["9int_log1030panic_for_nonpositive_argument"]),
    ("boundsPanic", ["9panicking18panic_bounds_check"]),
    ("unchecked", ["13get_unchecked18precondition_check"]),
    ("reverse", ["5sliceSm7reverse"]),
    ("split", ["5sliceSm12split_at_mut"]),
    ("quick", [quick.name]),
    ("doSwap", ["3ptr19swap_nonoverlapping"]),
    ("swapCheck", ["14swap_unchecked18precondition_check"])]
  return large.name == img.large && quick.name == img.quick &&
    quick.calls ordinary && quick.calls equal && quick.calls cmp && body cmp roles == compareCode &&
    String.intercalate "\n" (((body large roles).splitOn "\n").map inlineLabel) == largeCode &&
    body ordinary roles == ordinaryCode && body equal roles == equalCode &&
    body cyclicOrdinary roles == cyclicOrdinaryCode && body cyclicEqual roles == cyclicEqualCode &&
    body offerOrdinary roles == offerOrdinaryCode && body offerEqual roles == offerEqualCode &&
    body equalCompare roles == equalCompareCode && body swap roles == swapCode
  ).getD false

def image (mir llvm : String) : Option Image := do
  let img ← ForwardSortSliceImage.image mir llvm
  guard (check llvm img)
  return img

theorem slice_image {mir llvm : String} {img : Image}
    (loaded : image mir llvm = some img) :
    ForwardSortSliceImage.image mir llvm = some img ∧ check llvm img = true := by
  unfold image at loaded
  obtain ⟨base, decoded, next⟩ := Option.bind_eq_some_iff.mp loaded
  by_cases checks : check llvm base = true
  · have eq : base = img := by simpa [guard, checks] using next
    subst base
    exact ⟨decoded, checks⟩
  · simp [guard, checks] at next

end RegexRel.SourceMatch.Resource.ForwardSortPartitionImage

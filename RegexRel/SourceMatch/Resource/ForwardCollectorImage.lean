module

public import RegexRel.SourceMatch.Resource.ForwardInPlaceCollect

/-! Selection of the borrowed-label collector in the pinned MIR and LLVM
capture. Each tested LLVM call edge uses the symbol of its selected body.
This profile describes the normal return path of those bodies. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardCollectorImage

open SourceRelation SourceRelation.Checked
open ForwardInPlaceCollect ForwardRepresentativeStorage
open RustSearchDriver (DriverTrace Report)
open RustSearchInit (State)
open RustSearchExpand (representatives)
open WalkBudget (bill)

structure Function where
  name : String
  body : String

def select (definitions : List String) (markers : List String) : Option Function := do
  let [definition] := definitions.filter fun d =>
    let header := (d.takeWhile (· != '\n')).toString
    markers.all (fun fragment => header.contains fragment) | none
  let _ :: name :: _ := (definition.takeWhile (· != '\n')).toString.splitOn " @" | none
  return ⟨(name.takeWhile (· != '(')).toString, (definition.splitOn "\n}").headD ""⟩

def Function.call (f : Function) : String := "@" ++ f.name ++ "("

def Function.calls (f g : Function) : Bool :=
  ((f.body.splitOn "\n").drop 1).any fun line =>
    (line.startsWith "  " && line.contains "call ") && line.contains g.call

def ordered (text : String) : List String → Bool
  | [] => true
  | needle :: rest =>
    match text.splitOn needle with
    | _ :: tail@(_ :: _) => ordered (String.intercalate needle tail) rest
    | _ => false

def normalCode (f : Function) : List String :=
  (((f.body.splitOn "\n").drop 1).map fun line =>
    ((line.splitOn ";").headD "").trimAscii.toString).filter (!·.isEmpty)

def noReallocation (f : Function) : Bool :=
  normalCode f == [
    "start:", "%_0 = alloca [1 x i8], align 1", "br label %bb2",
    "bb2:", "br label %bb3",
    "bb3:", "store i8 0, ptr %_0, align 1", "br label %bb8",
    "bb8:", "%0 = load i8, ptr %_0, align 1", "%1 = trunc nuw i8 %0 to i1", "ret i1 %1",
    "bb1:", "unreachable", "bb4:", "unreachable", "bb5:", "unreachable", "bb6:", "unreachable",
    "bb7:", "unreachable"]

def handoff (f collect forget realloc : Function) : Bool :=
  ordered f.body [
    "%src_buf = load ptr, ptr %inner, align 8",
    "%2 = getelementptr inbounds i8, ptr %inner, i64 16",
    "%src_cap = load i64, ptr %2, align 8",
    "%self = load ptr, ptr %inner, align 8",
    "store ptr %self, ptr %dst_buf, align 8",
    "%4 = getelementptr inbounds i8, ptr %inner, i64 16",
    "%self1 = load i64, ptr %4, align 8",
    "%_12 = mul nuw i64 %self1, 4", "%dst_cap = udiv i64 %_12, 4",
    "%self2 = load ptr, ptr %dst_buf, align 8",
    "%len = call i64 " ++ collect.call ++ "ptr align 8 %iterator, ptr %self2, ptr %_10)",
    "%_35 = load ptr, ptr %dst_buf, align 8",
    "store ptr %_35, ptr %dst_guard, align 8",
    "store i64 %src_cap, ptr %6, align 8",
    "call void " ++ forget.call ++ "ptr align 8 %src)",
    "%_37 = call zeroext i1 " ++ realloc.call ++ "i64 %src_cap, i64 %dst_cap)",
    "br i1 %_37, label %bb9, label %bb12",
    "\nbb12:", "br label %bb29",
    "\nbb29:", "br label %bb30",
    "\nbb30:", "%ptr5 = load ptr, ptr %dst_buf, align 8",
    "\nbb33:", "store i64 %dst_cap, ptr %capacity, align 8",
    "\nbb31:", "store i64 %_83.0, ptr %_0, align 8",
    "store ptr %ptr5, ptr %20, align 8", "store i64 %len, ptr %21, align 8", "ret void"]

def clearSource (f : Function) : Bool :=
  ordered f.body [
    "%1 = getelementptr inbounds i8, ptr %self, i64 16", "store i64 0, ptr %1, align 8",
    "store i64 0, ptr %_5, align 8", "store ptr inttoptr (i64 4 to ptr), ptr %2, align 8",
    "store ptr %_11, ptr %self, align 8", "RawVecmEE", "(ptr align 8 %_5)",
    "%4 = getelementptr inbounds i8, ptr %self, i64 8", "store ptr %_6, ptr %4, align 8",
    "%5 = getelementptr inbounds i8, ptr %self, i64 24", "store ptr %self1, ptr %5, align 8"]

def reader (f visit : Function) : Bool :=
  ordered f.body [
    "%_44 = icmp eq ptr %_46, %_24", "br i1 %_21, label %bb11, label %bb17",
    "%tmp = load i32, ptr %self1, align 4",
    "%_49 = getelementptr inbounds nuw i32, ptr %self2, i64 1", "store ptr %_49, ptr %7, align 8",
    "store i32 %tmp, ptr %10, align 8", visit.call, "br label %bb10"]

def writer (f : Function) : Bool :=
  ordered f.body [
    "%_4 = load ptr, ptr %3, align 8", "store i32 %item, ptr %_4, align 4",
    "%_5 = getelementptr inbounds nuw i32, ptr %_6, i64 1", "store ptr %_5, ptr %5, align 8",
    "%8 = insertvalue { ptr, ptr } %7, ptr %_0.1, 1", "ret { ptr, ptr } %8"]

def workerMir (mir : String) (header : String) (lines : List String) : Bool :=
  match mir.splitOn header with
  | [_, rest] => ordered ((rest.splitOn "\n}\n").headD "") lines
  | _ => false

/-- Both paths keep the reference and character allocations alive through
the next dispatch. Exhaustion and early return drop the character
iterator and then the reference vector. -/
def workerLifetimes (mir : String) : Bool :=
  workerMir mir "\nfn analysis::search_single(" [
    "_58 = <FlatMap", "Iterator>::collect::<Vec<&CharSet>>(move _59)",
    "_64 = representative_chars::<&CharSet>(copy _65)",
    "_67 = <Vec<char> as IntoIterator>::into_iter(copy _64)",
    "_69 = <std::vec::IntoIter<char> as Iterator>::next(copy _70)",
    "switchInt(move _71) -> [0: bb43, 1: bb42, otherwise: bb41]",
    "bb43: {\n        drop(_68) -> [return: bb64",
    "bb64: {\n        drop(_58) -> [return: bb10",
    "bb70: {\n        drop(_68) -> [return: bb71",
    "bb71: {\n        drop(_58) -> [return: bb72"] &&
  workerMir mir "\nfn analysis::search_product(" [
    "_68 = <std::iter::Chain", "Iterator>::collect::<Vec<&CharSet>>(move _69)",
    "_80 = representative_chars::<&CharSet>(copy _81)",
    "_83 = <Vec<char> as IntoIterator>::into_iter(copy _80)",
    "_85 = <std::vec::IntoIter<char> as Iterator>::next(copy _86)",
    "switchInt(move _87) -> [0: bb52, 1: bb51, otherwise: bb50]",
    "bb52: {\n        drop(_84) -> [return: bb76",
    "bb76: {\n        drop(_68) -> [return: bb11",
    "bb82: {\n        drop(_84) -> [return: bb83",
    "bb83: {\n        drop(_68) -> [return: bb84"]

def llvmProfile (llvm : String) : Option Unit := do
  let defs := (llvm.splitOn "\ndefine ").drop 1
  let borrowed (names : List String) := select defs ("representative_charsRNt" :: names)
  let unary ← select defs ["8analysis13search_single"]
  let product ← select defs ["8analysis14search_product"]
  let rep ← borrowed ["internal void @_RINvNt", "7charset20representative_charsRNtB2"]
  let outer ← borrowed ["Iterator7collectINt", "3Vecc", "@_RINvY"]
  let fromIter ← borrowed ["@_RINvXsf_", "12FromIteratorcE9from_iter"]
  let spec ← borrowed ["12SpecFromIterc", "16in_place_collect"]
  let collect ← borrowed ["18from_iter_in_place"]
  let fold ← borrowed ["16collect_in_place", "18SpecInPlaceCollect"]
  let filter ← borrowed ["@_RINvXs1_", "6filterINt", "Iterator8try_fold", "write_in_place_with_dropc"]
  let filterMap ← borrowed ["@_RINvXs0_", "10filter_mapINt", "Iterator8try_fold", "write_in_place_with_dropc"]
  let read ← borrowed ["@_RINvXs4_", "into_iterINt", "Iterator8try_fold", "write_in_place_with_dropc"]
  let convert ← borrowed ["@_RNCINv", "19filter_map_try_fold", "write_in_place_with_dropc"]
  let predicate ← borrowed ["@_RNCINvNtNtNtCsiNekjdl96nZ_4core4iter8adapters6filter15filter_try_foldc", "write_in_place_with_dropc"]
  let accept ← borrowed ["internal zeroext i1 @_RNCINvNt", "representative_charsRNtB4_"]
  let write ← select defs ["16in_place_collect24write_in_place_with_dropcE0C"]
  let forget ← select defs ["8IntoItermE32forget_allocation_drop_remaining"]
  let realloc ← select defs ["13needs_reallocmc"]
  let into ← select defs ["3VecmENtNtNtNt", "12IntoIterator9into_iter"]
  guard (unary.calls rep && product.calls rep &&
    ordered rep.body [into.call, "ptr sret([32 x i8]) align 8 %_4, ptr align 8 %_5",
      "Iterator10filter_map", "Iterator6filter", outer.call] &&
    ordered into.body ["%0 = getelementptr inbounds i8, ptr %me, i64 8",
      "%_23 = load ptr, ptr %0, align 8", "%count = load i64, ptr %1, align 8",
      "%_16 = getelementptr inbounds nuw i32, ptr %_23, i64 %count",
      "%self1 = load i64, ptr %me, align 8", "store ptr %_23, ptr %_0, align 8",
      "store i64 %2, ptr %3, align 8", "store ptr %_23, ptr %4, align 8",
      "store ptr %5, ptr %6, align 8"] &&
    outer.calls fromIter && fromIter.calls spec && spec.calls collect &&
    handoff collect fold forget realloc && clearSource forget && noReallocation realloc &&
    fold.calls filter && filter.calls filterMap && filterMap.calls read &&
    reader read convert && ordered convert.body ["8call_mut", "%6 = icmp eq i32 %5, -1",
      "br i1 %7, label %bb4, label %bb3", predicate.call] &&
    ordered predicate.body [accept.call, "br i1 %_4, label %bb2, label %bb4", write.call] &&
    writer write)

inductive Program where
  | borrowedSameLayout
  deriving DecidableEq, Repr

def decode (mir llvm : String) : Option Program :=
  if (Trust.Outgoing.decode mir).isSome && workerLifetimes mir then
    (llvmProfile llvm).map (fun _ => .borrowedSameLayout)
  else none

def Program.collect (_ : Program) (sets : SearchStorage.Sets) : List Nat := compacted sets

theorem decoded_profile {mir llvm : String} {p : Program} (h : decode mir llvm = some p) :
    workerLifetimes mir = true ∧ llvmProfile llvm = some () ∧ p = .borrowedSameLayout := by
  cases p
  unfold decode at h
  split at h
  · rename_i good
    have live : workerLifetimes mir = true := by
      cases lifetimes : workerLifetimes mir <;> simp_all
    cases evidence : llvmProfile llvm with
    | none => simp [evidence] at h
    | some witness => cases witness; exact ⟨live, rfl, rfl⟩
  · simp at h

open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open RouteEnvelope (env)
open RelationEvidence

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {early : Bool} {a : Limit} {l : Launch} {p : Price} {lim : Schema.Limits}
  {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}

def Walked (path : Program) (pg : CheckedReceipts.Program pin) (a : Limit) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  let f := (JoinedBlocks.limit pin a l).fees
  ∃ trace : Clock.Trace, ∃ report : Report p.graphs.query, ∃ start : State p.graphs.query,
    ∃ walk : DriverTrace p.graphs.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat trace.clock start 0 report,
      pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧ pk.clock = trace ∧
      ∃ xs, Sites walk xs ∧ ∀ st ∈ xs,
        Trust.Outgoing.letters pg.guarded.image.pipeline.labels p.graphs.query st.node.key =
          some (representatives st.labels) ∧
        path.collect st.labels = (representatives st.labels).map Subtype.val ∧
        (∀ i, i ≤ (RustNfaRepresentatives.sortedBoundaries st.labels).length →
          (compact st.labels i).Matches (keep st.labels) (RustNfaRepresentatives.sortedBoundaries st.labels) i) ∧
        (RustNfaRepresentatives.sortedBoundaries st.labels).length ≤
          ReserveTrace.slots 2 (NativeStorage.endpoints st.labels) ∧
        ∃ rows, groups p.graphs.query st.node.key = some rows ∧ rows.flatten = st.labels ∧
          ∀ w, w ≤ ctx.cfg.cap.toNat → ∀ base b, b ∈ [backing st.labels base,
            (backing st.labels base).guard, (backing st.labels base).guard.publish] →
            bill f (liveCells p.input st.active.store st.labels w (b.cut (refs (rows.map List.length)))) ≤
              SearchBlocks.reserve f p.input p.graphs.query ctx.cfg.cap.toNat ∧
            ∀ n ∈ [8 * refs (rows.map List.length), 4 * ReserveTrace.slots 2 (NativeStorage.endpoints st.labels)],
              0 < n → n ≤ OutputStorage.charged f n ∧ OutputStorage.charged f n < 2^63

theorem walked (path : Program) (h : ForwardRepresentativeStorage.Walked pg a l p pk)
    (ok : JoinedBlocks.permits pin early a l p = true) :
    Walked path pg a l p pk := by
  obtain ⟨trace, report, start, walk, reply, clock, xs, sites, paid⟩ := h
  have rooms := JoinedBlocks.rooms ok
  have width : JoinedBlocks.worker pin a l p < 2^63 := by
    have after := rooms.after
    have width := rooms.heapWidth
    omega
  refine ⟨trace, report, start, walk, reply, clock, xs, sites, ?_⟩
  intro st seen
  obtain ⟨letters, exactLetters, rows, grouped, labels, each⟩ := receipt_collect (paid st seen)
  refine ⟨letters, exactLetters, fun _ within => Cursor.run_matches _ _ within, collector_words _,
    rows, grouped, labels, fun w within base b stage => ?_⟩
  have h := each w within base b stage
  exact ⟨h, fun _ block positive => signed_overlap stage rooms.aligned width h block positive⟩

theorem verify_sound {io : Emit.Service} {file : ByteArray} {claim : Delivery.Seen}
    {llvm : String} {path : Program} (image : decode pin.mir llvm = some path)
    (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : JoinedBlocks.verify pg early a lim l p io raw file claim = true) :
    workerLifetimes pin.mir = true ∧ llvmProfile llvm = some () ∧
    ∃ pk, Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      ForwardRowRoute.Covered (pg := pg) pin early a l p lim pk ∧
      ForwardHintTrace.Walked pg a l p pk ∧ Walked path pg a l p pk := by
  obtain ⟨life, capture, _⟩ := decoded_profile image
  obtain ⟨pk, ran, bytes, delivered, rows, storage⟩ :=
    ForwardRepresentativeStorage.verify_sound price ok
  exact ⟨life, capture, pk, ran, bytes, delivered, rows,
    ForwardHintTrace.walked storage (JoinedBlocks.verify_iff.mp ok).1,
    walked path storage (JoinedBlocks.verify_iff.mp ok).1⟩

end RegexRel.SourceMatch.Resource.ForwardCollectorImage

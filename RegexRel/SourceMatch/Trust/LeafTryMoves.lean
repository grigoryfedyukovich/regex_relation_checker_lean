module

public import RegexRel.SourceMatch.Trust.LeafDotFrames
public import RegexRel.SourceMatch.Trust.LeafResidualInline

/-! Pair each ordinary Try branch with its inlined Result/ControlFlow
wiring. The producer reads the Ok or Err payload from the discriminated
input register. The consumer reads that same ControlFlow and chooses the
paired residual or moves the success payload. Unit has no payload local. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafTryMoves

open LeafDotFrames (fields)
open MatchRelA4Unsupported (FrontendError)
open LeafResidualCalls (Site)
open LeafResidualInline (readBody)
open PublicPin (Body Block)

structure Switch where
  pc : Nat
  input : Nat
  zero : Nat
  one : Nat
  dead : Nat
  deriving DecidableEq, Repr

def readSwitch (pc : Nat) (block : Block) : Option Switch := do
  let last ← block.statements.getLast?
  let [tag,input] ← fields last "_§ = discriminant(_§);" | none
  let [used,success,failure,dead] ← fields block.terminator
    "switchInt(move _§) -> [0: bb§, 1: bb§, otherwise: bb§];" | none
  guard (tag == used)
  return ⟨pc,input,success,failure,dead⟩

def switches (blocks : List Block) : List Switch :=
  blocks.zipIdx.filterMap fun (b,pc) => readSwitch pc b

def nativeType : String → String
  | "Expr" => "ast::Expr"
  | "ClassAtom" => "parser::ClassAtom"
  | type => type

def flowType (site : Site) : String :=
  if site.inType == "()" then "ControlFlow::<Result<!, FrontendError>>"
  else "ControlFlow::<Result<!, FrontendError>, " ++ site.inType ++ ">"

inductive Access where
  | copied | moved
  deriving DecidableEq, Repr

def Access.spelling : Access → String
  | .copied => "copy"
  | .moved => "move"

def mode (type : String) : Access :=
  if type == "Expr" || type == "ClassAtom" then .moved else .copied

def takePayload (site : Site) (control : Nat) (block : Block) : Option (Option Nat) := do
  if site.inType == "()" then
    guard (!block.statements.any fun line =>
      LeafResidualCalls.containsPhrase " as Continue).0: ".toList line.toList)
    return none
  let first ← block.statements.head?
  let shape := "_§ = " ++ (mode site.inType).spelling ++ " ((_§ as Continue).0: " ++ nativeType site.inType ++ ");"
  let [destination,source] ← fields first shape | none
  guard (source == control)
  return some destination

structure Producer where
  pc : Nat
  next : Nat
  input : Option Nat
  temporary : Option Nat
  deriving DecidableEq, Repr

def producer (site : Site) (control pc : Nat) (block : Block) : Option Producer := do
  let [next] ← fields block.terminator "goto -> bb§;" | none
  let label := flowType site
  if site.inType == "()" then
    guard (block.statements == [s!"_{control} = {label}::Continue(const ());"])
    return ⟨pc,next,none,none⟩
  let [project,store] := block.statements | none
  let [value,source] ← fields project
    ("_§ = move ((_§ as Ok).0: " ++ nativeType site.inType ++ ");") | none
  guard (store == s!"_{control} = {label}::Continue(copy _{value});")
  return ⟨pc,next,some source,some value⟩

def checkBreak (site : Site) (control source next : Nat) (block : Block) : Option Unit := do
  let [project,wrap,flow] := block.statements | none
  let [payload,input] ← fields project "_§ = move ((_§ as Err).0: parser::FrontendError);" | none
  let [temporary,value] ← fields wrap "_§ = Result::<!, FrontendError>::Err(copy _§);" | none
  guard (input == source && value == payload)
  guard (flow == s!"_{control} = {flowType site}::Break(move _{temporary});" &&
    block.terminator == s!"goto -> bb{next};")

structure Pair where
  body : Nat
  ordinary : Site
  residual : LeafResidualInline.Code
  source : Switch
  producer : Producer
  consumer : Switch
  ordinaryDestination : Option Nat
  inlineDestination : Option Nat
  deriving DecidableEq, Repr

def checkPair (body : Nat) (site : Site) (residual : LeafResidualInline.Code)
    (ordinary inlined : List Block) : Option Pair := do
  let _ ← site.check ordinary
  let originalTo ← takePayload site site.control (← ordinary[site.success]?)
  guard (residual.check inlined)
  let candidates := switches inlined
  let [consumer] := candidates.filter (fun b => b.input == residual.control && b.one == residual.block) | none
  let [emitted] := inlined.zipIdx.filterMap fun (block,pc) => producer site residual.control pc block | none
  guard (emitted.next == consumer.pc)
  let [source] := candidates.filter (fun b => b.zero == emitted.pc) | none
  guard (emitted.input.all (· == source.input))
  guard ((← inlined[source.dead]?).terminator == "unreachable;" &&
    (← inlined[consumer.dead]?).terminator == "unreachable;")
  let _ ← checkBreak site residual.control source.input consumer.pc (← inlined[source.one]?)
  let inlineTo ← takePayload site residual.control (← inlined[consumer.zero]?)
  return ⟨body,site,residual,source,emitted,consumer,originalTo,inlineTo⟩

def checkBody (normal stdInline : List String) (body : Body) (sites : List Site)
    (codes : List LeafResidualInline.Code) : Option (List Pair) := do
  let ordinary ← RecursiveCleanup.readBody normal body
  let (_,inlined) ← readBody stdInline body
  guard (sites.length == codes.length)
  (sites.zip codes).mapM fun (site,code) => checkPair body.first site code ordinary inlined

abbrev Key := Nat × Site × LeafResidualInline.Code

def Pair.key (pair : Pair) : Key :=
  (pair.body,pair.ordinary,pair.residual)

def expected : List Key :=
  (LeafResidualCalls.inventory.zip LeafResidualInline.catalogue).flatMap fun ((body,sites),codes) =>
    (sites.zip codes).map fun (site,code) => (body.first,site,code)

def Pair.wired (p : Pair) : Bool :=
  (p.producer.next == p.consumer.pc) &&
    (p.consumer.input == p.residual.control) &&
    (p.consumer.one == p.residual.block) &&
    (p.source.zero == p.producer.pc) &&
    (p.ordinaryDestination.isSome == (p.ordinary.inType != "()")) &&
    (p.inlineDestination.isSome == p.ordinaryDestination.isSome)

def candidate (normal stdInline : List String) : Option (List Pair) := do
  let result ← (LeafResidualCalls.inventory.zip LeafResidualInline.catalogue).mapM fun ((body,sites),codes) =>
    checkBody normal stdInline body sites codes
  guard (decide (result.flatten.map Pair.key = expected) && result.flatten.all Pair.wired)
  return result.flatten

structure Certificate (ordinary stdInline : String) where
  residual : LeafResidualInline.Certificate ordinary stdInline
  pairs : List Pair
  checked : candidate (Artifact.rows ordinary) (Artifact.rows stdInline) = some pairs

def certify (ordinary stdInline : String) : Option (Certificate ordinary stdInline) := do
  let residual ← LeafResidualInline.certify ordinary stdInline
  match checked : candidate (Artifact.rows ordinary) (Artifact.rows stdInline) with
  | none => none
  | some pairs => some ⟨residual,pairs,checked⟩

theorem Certificate.coverage {ordinary stdInline : String} (cert : Certificate ordinary stdInline) :
    cert.pairs.map Pair.key = expected ∧ ∀ p ∈ cert.pairs, p.wired = true := by
  have observed := cert.checked
  unfold candidate at observed
  obtain ⟨groups,_,next⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨_,guarded,same⟩ := Option.bind_eq_some_iff.mp next
  rw [← Option.some.inj same]
  have checks : decide (groups.flatten.map Pair.key = expected) && groups.flatten.all Pair.wired = true := by
    simpa [guard] using guarded
  simp only [Bool.and_eq_true] at checks
  obtain ⟨keys,each⟩ := checks
  exact ⟨of_decide_eq_true keys,List.all_eq_true.mp each⟩

theorem Certificate.pair_at {ordinary stdInline : String} (cert : Certificate ordinary stdInline)
    (key : Key) (listed : key ∈ expected) :
    ∃ p ∈ cert.pairs, p.key = key ∧ p.wired = true := by
  obtain ⟨keys,all⟩ := cert.coverage
  rw [← keys] at listed
  obtain ⟨p,mem,exactKey⟩ := List.mem_map.mp listed
  exact ⟨p,mem,exactKey,all p mem⟩

theorem site_count : expected.length = 21 := by decide

theorem Certificate.count {ordinary stdInline : String} (cert : Certificate ordinary stdInline) :
    cert.pairs.length = 21 := by
  rw [← List.length_map (f := Pair.key), cert.coverage.1, site_count]

def releaseKey (key : Key) : Nat × Nat × Nat × Nat :=
  (key.1,key.2.1.failure,key.2.1.residual,key.2.1.continuation)

theorem ordinary_releases :
    LeafResidualCalls.releaseSites.all (fun site => (expected.map releaseKey).contains site) = true := by
  decide

theorem Certificate.release {ordinary stdInline : String} (cert : Certificate ordinary stdInline)
    (site : Nat × Nat × Nat × Nat) (selected : site ∈ LeafResidualCalls.releaseSites) :
    ∃ p ∈ cert.pairs, releaseKey p.key = site ∧ p.wired = true := by
  have present := List.contains_iff_mem.mp (List.all_eq_true.mp ordinary_releases site selected)
  obtain ⟨key,mem,same⟩ := List.mem_map.mp present
  obtain ⟨p,member,exactKey,wired⟩ := cert.pair_at key mem
  exact ⟨p,member,(congrArg releaseKey exactKey).trans same,wired⟩

/-- The successful path reads the value from the original result, installs it
on the selected Continue arm, and returns the next consumer block carrying
that value. The caller supplies the payload typed by the admitted site. -/
def Pair.step {Value : Type} (p : Pair) (original : Except FrontendError Value) :
    Option (Nat × Except FrontendError Value) := do
  guard p.wired
  let frame := [(p.residual.control,original)]
  let control ← frame.lookup p.consumer.input
  match control with
  | .ok value => return (p.consumer.zero,.ok value)
  | .error error => return (p.consumer.one,.error error)

theorem Pair.step_exact {Value : Type} (p : Pair) (verified : p.wired = true)
    (original : Except FrontendError Value) :
    p.step original =
      some (match original with
        | .ok value => (p.consumer.zero,.ok value)
        | .error error => (p.consumer.one,.error error)) := by
  have connected : p.consumer.input = p.residual.control := by
    simp only [Pair.wired, Bool.and_eq_true, beq_iff_eq] at verified
    tauto
  simp [Pair.step, guard, verified, connected, List.lookup, Bind.bind, Option.bind]
  cases original <;> rfl

theorem Pair.move_exact {Value : Type} (p : Pair) (verified : p.wired = true) (value : Value) :
    p.step (.ok value) = some (p.consumer.zero,.ok value) :=
  p.step_exact verified (.ok value)

theorem Pair.break_exact {Value : Type} (p : Pair) (verified : p.wired = true) (error : FrontendError) :
    p.step (.error error : Except FrontendError Value) = some (p.consumer.one,.error error) :=
  p.step_exact verified (.error error)

end RegexRel.SourceMatch.Trust.LeafTryMoves

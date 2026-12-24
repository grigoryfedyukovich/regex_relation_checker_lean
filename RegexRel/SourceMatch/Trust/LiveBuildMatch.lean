module

public import RegexRel.SourceMatch.Trust.LiveBuildSize
public import RegexRel.SourceMatch.Trust.Journal
public import RegexRel.SourceMatch.Trust.NestedRoot

/-! The caller hands over the reached parser receipt. Parse denials and
frontend errors leave construction suspended. Successful parse metadata
travels with the very fragment constructed by the journaled path. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveBuild

open CompilerRefusal (Policy)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)

structure Built where
  tree : Parsed
  fragment : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)

def Built.graph (built : Built) : RustNfaArena.Nfa := built.fragment.graph

abbrev MatchReceipt (α : Type) :=
  Receipt Event (Except FrontendError α × List (Nat × Nat) × List RecursiveCleanup.Event)

def consumeUsing (next : List ParserClassTimeline.Cut → Parsed → Receipt Event α)
    (parser : Journal.Receipt (Option NestedFrames.Receipt)) : MatchReceipt α :=
  let parsePaidCuts := parser.admitted
  match parser.output with
  | .error halt => ⟨parsePaidCuts.map .parse,.error (.denied (.parse halt.cut))⟩
  | .ok none => ⟨parsePaidCuts.map .parse,.error .invalidDomain⟩
  | .ok (some r) =>
    let parsed := r.visible
    match parsed.result.output with
    | .error fault => ⟨parsePaidCuts.map .parse,.ok (.error fault,parsed.result.drops,parsed.events)⟩
    | .ok tree =>
      (next parsePaidCuts tree).map fun built => (.ok built,parsed.result.drops,parsed.events)

def consume (policy : Parsed → Policy) (parser : Journal.Receipt (Option NestedFrames.Receipt)) :
    MatchReceipt Built :=
  consumeUsing (fun cuts tree => (continueBuild (policy tree) cuts tree).map (Built.mk tree)) parser

def consumeSized {rows : List String} (size : SizeCheck.Program rows) (cap : Nat) (policy : Parsed → Policy)
    (parser : Journal.Receipt (Option NestedFrames.Receipt)) : MatchReceipt (Nat × Built) :=
  consumeUsing (fun cuts tree =>
    (continueSized size cap (policy tree) cuts tree).map fun (n, fragment) => (n,⟨tree,fragment⟩)) parser

theorem consume_parse_denial (policy : Parsed → Policy) (paid : List ParserClassTimeline.Cut)
    (halt : Journal.Halt) :
    consume policy ⟨paid,.error halt⟩ = ⟨paid.map .parse,.error (.denied (.parse halt.cut))⟩ := rfl

theorem parse_first_denial (limits : ParserAllocation.Site → Nat) (bytes : Nat) (p : Policy)
    {parserReference paid : List ParserClassTimeline.Cut} {halt : Journal.Halt}
    (first : FirstDenial (ParserClassTimeline.denied limits bytes) parserReference paid halt.cut)
    (later : List Event) :
    FirstDenial (Event.denied limits bytes p) (parserReference.map .parse ++ later)
      (paid.map .parse) (.parse halt.cut) := by
  obtain ⟨⟨rest,ordered⟩,admitted,denied⟩ := first
  refine ⟨⟨rest.map .parse ++ later,by simp [ordered,List.append_assoc]⟩,?_,denied⟩
  intro c found
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp found
  exact admitted q mem

theorem consume_diagnostic (policy : Parsed → Policy) (paid : List ParserClassTimeline.Cut)
    (r : NestedFrames.Receipt) {fault : FrontendError} (parsed : r.visible.result.output = .error fault) :
    consume policy ⟨paid,.ok (some r)⟩ =
      ⟨paid.map .parse,.ok (.error fault,r.visible.result.drops,r.visible.events)⟩ := by
  simp [consume,consumeUsing,parsed]

theorem consume_tree (policy : Parsed → Policy) (paid : List ParserClassTimeline.Cut)
    (r : NestedFrames.Receipt) {tree : Parsed} (parsed : r.visible.result.output = .ok tree) :
    consume policy ⟨paid,.ok (some r)⟩ =
      (continueBuild (policy tree) paid tree).map (fun fragment =>
        (.ok ⟨tree,fragment⟩,r.visible.result.drops,r.visible.events)) := by
  simp [consume,consumeUsing,parsed,Receipt.map_map]

theorem consume_sized_tree {rows : List String} (size : SizeCheck.Program rows) (cap : Nat)
    (policy : Parsed → Policy) (paid : List ParserClassTimeline.Cut)
    (r : NestedFrames.Receipt) {tree : Parsed} (parsed : r.visible.result.output = .ok tree) :
    consumeSized size cap policy ⟨paid,.ok (some r)⟩ =
      (continueSized size cap (policy tree) paid tree).map (fun (n, fragment) =>
        (.ok (n,⟨tree,fragment⟩),r.visible.result.drops,r.visible.events)) := by
  simp [consumeSized,consumeUsing,parsed,Receipt.map_map]

end RegexRel.SourceMatch.Trust.LiveBuild

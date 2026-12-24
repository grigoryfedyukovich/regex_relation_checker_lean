module

public import RegexRel.SourceMatch.Trust.ReachCatalog

/-!
# Forward library Match call closure

Each edge comes from the checked MIR blocks, starting with the public
`analyze_match` entry. The inventory is checked at every block of each
listed body. Recursive calls stay within the same inventory. The closure
includes library callbacks, promoted values, report failures, replay and
the Fix 04 nesting, size and budget guards.

Rust trait resolution, compiler drop glue, and the correspondence between
printed MIR and execution use E1 and E2. E3 names the explicit external
operations. This graph covers the default forward library entry and all
branches in its bodies, including aborting terminators. CLI entry, other
backend vtables and relation commands have separate graphs.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Reach

open RegexRel.SourceMatch.PublicPin (Body Bound Image checkImage image_iff)
open MatchRelA1MirDecode (Lookup)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

inductive Target where
  | body (first : Nat)
  | operation (name : String)
  | unresolved (reference : String)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def root : Nat := 14890

def matchRoute : List Nat := routeGroups.flatten

def image : List Body := Fix04.PublicPin.pinBodies ++ supplements

/-- Lookup of a body by its first line in the compiler image. -/
def bodyAt (im : List Body) (first : Nat) : Option Body :=
  im.find? (·.first == first)

def interpreted : List Target := matchRoute.map .body

def library : List Target := libraryNames.map .operation

/-- Find the first argument delimiter outside generic types, including
function-item signatures inside generic arguments. -/
def nameBeforeArgs (depth : Nat) (arrow : Bool) (acc : List Char) :
    List Char → Option String
  | [] => none
  | c :: cs =>
    if c == '(' && depth == 0 then some (String.ofList acc.reverse)
    else
      let next := if c == '<' then depth + 1 else if c == '>' && !arrow then depth - 1 else depth
      nameBeforeArgs next (c == '-') (c :: acc) cs

def splitChars (sep : List Char) (input : List Char) : List (List Char) :=
  go input.length input []
where
  go : Nat → List Char → List Char → List (List Char)
    | 0, _, acc | _, [], acc => [acc.reverse]
    | n + 1, c :: cs, acc =>
      if sep.isPrefixOf (c :: cs) then acc.reverse :: go n ((c :: cs).drop sep.length) []
      else go n cs (c :: acc)

def hasText (line token : String) : Bool :=
  token.toList.isInfixOf_internal line.toList

def assignments (term : String) : Option String := do
  if ['_'].isPrefixOf term.toList && (hasText term ") -> [" || hasText term ") -> unwind ") then
    let lhs :: rhs :: _ := splitChars " = ".toList term.toList | none
    let id := lhs.drop 1
    if !id.isEmpty && id.all Char.isDigit then nameBeforeArgs 0 false [] rhs
    else none
  else none

def direct (name : String) : List Target :=
  let callback := (hooks.lookup name).getD []
  match aliases.lookup name with
  | some refs => (refs ++ callback).map .body
  | none => .operation name :: callback.map .body

def reference (name : String) : List Target :=
  match aliases.lookup name with
  | some refs => refs.map .body
  | none => [.unresolved name]

def closureRefs (line : String) : List Target :=
  ((splitChars "{closure@".toList line.toList).drop 1).flatMap fun rest =>
    reference ("{closure@" ++ String.ofList (rest.takeWhile (· != '}')) ++ "}")

def promotedRefs (line : String) : List Target :=
  ((splitChars "const ".toList line.toList).drop 1).flatMap fun rest =>
    let key := String.ofList (rest.takeWhile fun c => !c.isWhitespace && c != ';' &&
      c != ',' && c != ')')
    if hasText key "::promoted[" then reference key else []

def functionRefs (name : String) : List Target :=
  if hasText name "fn(" then
    ((splitChars " {".toList name.toList).drop 1).flatMap fun rest =>
      let key := rest.takeWhile (· != '}')
      if key.all (fun c => c.isAlphanum || c == '_' || c == ':') then
        reference (String.ofList key)
      else []
  else []

def control (line : String) : Bool :=
  ["return;", "unreachable;", "resume;", "abort;"].contains line ||
    ["switchInt(", "assert(", "goto -> ", "drop("].any (fun p => p.toList.isPrefixOf line.toList)

def bodyCallees (b : Body) : List Target :=
  b.blocks.flatMap fun block =>
    let term := block.terminator
    let calls := match assignments term with
      | some name => direct name ++ functionRefs name
      | none => if control term then [] else [.unresolved term]
    calls ++ (block.statements ++ [term]).flatMap fun line => closureRefs line ++ promotedRefs line

def callees (im : List Body) (route : List Nat) : List Target :=
  route.flatMap fun first => (bodyAt im first).toList.flatMap bodyCallees

def allowed : Target → Bool
  | .body first => matchRoute.contains first
  | .operation name => libraryNames.contains name
  | .unresolved _ => false

def checkGroup (im : List Body) (group : List Nat) : Bool :=
  group.all (fun first => (bodyAt im first).isSome) && (callees im group).all allowed

theorem root_in_route : root ∈ matchRoute := by decide +kernel

/-- The wrapper, parser guard, size recursion, remaining budget and refusal report. -/
theorem guard_bodies_in_route :
    [75947, 79011, 79298, 78330, 78344, 78789, 76436, 76501].all
      matchRoute.contains = true := by decide +kernel

-- Separate kernel declarations bound peak memory during clean builds
-- and replay. Each group is selected from the same closed inventory.
private theorem checked0 : checkGroup image (routeGroups[0]'(by decide)) = true := by
  decide +kernel

private theorem checked1 : checkGroup image (routeGroups[1]'(by decide)) = true := by
  decide +kernel

private theorem checked2 : checkGroup image (routeGroups[2]'(by decide)) = true := by
  decide +kernel

private theorem checked3 : checkGroup image (routeGroups[3]'(by decide)) = true := by
  decide +kernel

private theorem checked4 : checkGroup image (routeGroups[4]'(by decide)) = true := by
  decide +kernel

private theorem checked5 : checkGroup image (routeGroups[5]'(by decide)) = true := by
  decide +kernel

private theorem checked6 : checkGroup image (routeGroups[6]'(by decide)) = true := by
  decide +kernel

private theorem checked7 : checkGroup image (routeGroups[7]'(by decide)) = true := by
  decide +kernel

theorem check_groups : routeGroups.all (checkGroup image) = true := by
  simp only [routeGroups, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7⟩

theorem allowed_iff (target : Target) :
    allowed target = true ↔ target ∈ interpreted ∨ target ∈ library := by
  cases target <;> simp [allowed, interpreted, library]

theorem reach_closed :
    ∀ callee ∈ callees image matchRoute, callee ∈ interpreted ∨ callee ∈ library := by
  intro callee mem
  obtain ⟨first, inside, call⟩ := List.mem_flatMap.mp mem
  obtain ⟨group, selected, firstInside⟩ := List.mem_flatten.mp inside
  have ok := List.all_eq_true.mp check_groups group selected
  simp only [checkGroup, Bool.and_eq_true] at ok
  have checked := ok.2
  exact (allowed_iff callee).mp (List.all_eq_true.mp checked callee
    (List.mem_flatMap.mpr ⟨first, firstInside, call⟩))

theorem body_exists {first : Nat} (inside : first ∈ matchRoute) :
    ∃ b, bodyAt image first = some b := by
  obtain ⟨group, selected, firstInside⟩ := List.mem_flatten.mp inside
  have ok := List.all_eq_true.mp check_groups group selected
  simp only [checkGroup, Bool.and_eq_true] at ok
  exact Option.isSome_iff_exists.mp (List.all_eq_true.mp ok.1 first firstInside)

/-- Reachability in the projected compiler image, retaining all branches of
each body and the fixed library callback and vtable resolutions. -/
inductive Reached : Nat → Prop where
  | entry : Reached root
  | call {first next b} :
      Reached first → bodyAt image first = some b → .body next ∈ bodyCallees b → Reached next

theorem reached_in_route {first} (reached : Reached first) : first ∈ matchRoute := by
  induction reached with
  | entry => exact root_in_route
  | @call first next b _ bAt edge prior =>
    have seen : .body next ∈ callees image matchRoute :=
      List.mem_flatMap.mpr ⟨first, prior, by simpa [bAt] using edge⟩
    rcases reach_closed _ seen with project | external
    · obtain ⟨id, mem, same⟩ := List.mem_map.mp project
      cases same
      exact mem
    · obtain ⟨_, _, bad⟩ := List.mem_map.mp external
      contradiction

structure Certificate (files : PublicPin.Files) where
  lookup : Lookup
  loaded : Fix04.PublicPin.load files = some lookup
  additional : checkImage files.nfa.mir supplements = true

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  match loaded : Fix04.PublicPin.load files with
  | none => none
  | some lookup =>
    if additional : checkImage files.nfa.mir supplements = true then
      some ⟨lookup, loaded, additional⟩
    else none

theorem Certificate.image_bound {files} (c : Certificate files) :
    Image files.nfa.mir image := by
  obtain ⟨s, capture, prior⟩ := (Fix04.PublicPin.images c.loaded).1
  have extra : Image s.toUTF8 supplements := capture ▸ image_iff.mp c.additional
  refine ⟨s, capture, fun b mem => ?_⟩
  rcases List.mem_append.mp mem with old | new
  · exact prior b old
  · exact extra.read new

theorem Certificate.body_bound {files} (c : Certificate files) {first}
    (inside : first ∈ matchRoute) :
    ∃ text b, files.nfa.mir = text.toUTF8 ∧ bodyAt image first = some b ∧
      Bound b (Artifact.rows text) := by
  obtain ⟨b, lookup⟩ := body_exists inside
  obtain ⟨text, capture, bound⟩ := c.image_bound
  exact ⟨text, b, capture, lookup, bound b (List.mem_of_find?_eq_some lookup)⟩

theorem Certificate.reached_body {files} (c : Certificate files) {first}
    (reached : Reached first) :
    ∃ text b, files.nfa.mir = text.toUTF8 ∧ bodyAt image first = some b ∧
      Bound b (Artifact.rows text) :=
  c.body_bound (reached_in_route reached)

theorem Certificate.call_covered {files} (c : Certificate files) {first b target}
    (reached : Reached first) (lookup : bodyAt image first = some b)
    (edge : target ∈ bodyCallees b) :
    (∃ next text callee, target = .body next ∧ files.nfa.mir = text.toUTF8 ∧
      bodyAt image next = some callee ∧ Bound callee (Artifact.rows text)) ∨
      target ∈ library := by
  have seen : target ∈ callees image matchRoute :=
    List.mem_flatMap.mpr ⟨first, reached_in_route reached, by simpa [lookup] using edge⟩
  rcases reach_closed target seen with project | external
  · obtain ⟨next, inside, rfl⟩ := List.mem_map.mp project
    obtain ⟨text, callee, bytes, lookup, bound⟩ := c.body_bound inside
    exact .inl ⟨next, text, callee, rfl, bytes, lookup, bound⟩
  · exact .inr external

end RegexRel.SourceMatch.Trust.Reach

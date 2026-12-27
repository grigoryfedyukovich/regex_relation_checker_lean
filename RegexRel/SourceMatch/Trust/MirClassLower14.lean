module

public import RegexRel.SourceMatch.Trust.MirClassEncode14
public import RegexRel.SourceMatch.Trust.MirClassFoldBound14

/-! Lower reached class items into typed words without reconstructing
the result of a shorthand call from its logical projection. The actual
constructor/complement word vector is handed to the typed class fold.
The class trace determines the ordinary interval/class value and
discharges both boundedness and normalization obligations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassLower14

open MirNormalization14 (WordInterval project)
open MirBorrow14 (fresh borrow)
open MatchRelB2MirEndpoint (Address)
open MatchRelB2MirShorthand (standard)
open RegexSourceLanguage (ClassItem Policy)
open RustCharsetAlphabet (Encodable encodeClass)

def shorthandWords (a : Address) (owner : Nat) (mode : Alphabet) (ch : Char) :
    Option (Option (List WordInterval)) := do
  match standard.select ch with
  | none => return none
  | some (kind,negate) =>
    let items ← MirShorthandDispatch14.construct a owner kind
    if negate then
      let (r,cell) ← borrow (fresh (owner+8) items) .shared
      let result ← MirAlphabet14.complement cell r mode
      return some result.value
    else return some items

theorem shorthand_project (a : Address) (owner : Nat) (mode : Alphabet) (ch : Char) :
    (shorthandWords a owner mode ch).map (Option.map (List.map project)) =
      MirShorthandDispatch14.run a owner mode ch := by
  unfold shorthandWords MirShorthandDispatch14.run
  cases picked : standard.select ch with
  | none => rfl
  | some pair =>
    obtain ⟨kind,negate⟩ := pair
    cases chosen : MirShorthandDispatch14.construct a owner kind with
    | none => simp [chosen,Bind.bind,Option.bind]
    | some xs =>
      cases negate
      · simp [chosen,Bind.bind,Option.bind]
      · cases loan : borrow (fresh (owner+8) xs) .shared with
        | none => simp [chosen,loan,Bind.bind,Option.bind]
        | some pair =>
          obtain ⟨r,cell⟩ := pair
          cases returned : MirAlphabet14.complement cell r mode <;>
            simp [chosen,loan,returned,Bind.bind,Option.bind]

theorem shorthand_total (a : Address) (owner : Nat) (p : Policy) (ch : Char) :
    ∃ out, shorthandWords a owner p.alphabet ch = some out := by
  have heq := MirShorthandDispatch14.run_exact a owner p ch
  rw [← shorthand_project a owner p.alphabet ch,ShorthandRoute.run_policy_exact p a true] at heq
  cases h : shorthandWords a owner p.alphabet ch with
  | none => simp [h] at heq
  | some out => exact ⟨out,rfl⟩

def lower (a : Address) (owner : Nat) (p : Policy) (entry : ClassItem × CharClass) :
    Option (ClassItem × List WordInterval) := do
  let values ← match entry.1 with
    | .unit (.escaped ch) => do
      let choice ← shorthandWords a owner p.alphabet ch
      match choice with
      | some result => pure result
      | none => MirClassEncode14.encode a p.alphabet owner entry.2
    | _ => MirClassEncode14.encode a p.alphabet owner entry.2
  return (entry.1,values)

def view (entry : ClassItem × List WordInterval) : ClassItem × List Interval :=
  (entry.1,entry.2.map project)

theorem legacy_meaning {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (a : Address) (p : Policy) (first : Bool) (item : ClassItem) (value : CharClass)
    (meaning : item.meaning p first = .ok value) :
    ClassSetBridge13.lower sets code a p (item,value) = .ok (item,encodeClass p.alphabet value) := by
  rw [ClassSetBridge13.lower_exact,CharsetMatch.lower_exact,ClassMatch.lower_exact,ClassCompilation.lower,
    ShorthandRoute.lower_checked_exact,MatchRelB2MirEndpoint.item_ranges_exact a p first item value meaning]
  rfl

theorem lower_meaning {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (a : Address) (owner : Nat) (p : Policy) (first : Bool) (item : ClassItem) (value : CharClass)
    (meaning : item.meaning p first = .ok value) (fits : Encodable value) :
    ∃ out, lower a owner p (item,value) = some out ∧ view out = (item,encodeClass p.alphabet value) := by
  obtain ⟨xs,encoded,projected⟩ := MirClassEncode14.encode_exact a p.alphabet owner value fits
  have prior := legacy_meaning sets code a p first item value meaning
  cases item with
  | range lo hi =>
    exact ⟨(.range lo hi,xs),by simp [lower,encoded,Bind.bind,Option.bind_some],by simp [view,projected]⟩
  | unit token =>
    cases token with
    | raw ch =>
      exact ⟨(.unit (.raw ch),xs),by simp [lower,encoded,Bind.bind,Option.bind_some],by simp [view,projected]⟩
    | escaped ch =>
      obtain ⟨choice,ran⟩ := shorthand_total a owner p ch
      cases choice with
      | none =>
        exact ⟨(.unit (.escaped ch),xs),by simp [lower,ran,encoded,Bind.bind,Option.bind_some],
          by simp [view,projected]⟩
      | some values =>
        have projectedWords := shorthand_project a owner p.alphabet ch
        rw [ran,Option.map_some,Option.map_some] at projectedWords
        -- The accepted legacy item uses this actual returned shorthand set.
        have legacy : EscapeValue13.linkedShorthand sets code p.alphabet (some a.value) ch =
            some (.ok (some (values.map project))) := by
          rw [EscapeValue13.linked_shorthand_exact,CharsetMatch.shorthand_exact,sets.norm.classes.sh.expected,
            ← MirShorthandDispatch14.run_exact a owner p ch,← projectedWords]
          rfl
        have eq : values.map project = encodeClass p.alphabet value := by
          simpa [ClassSetBridge13.lower,legacy,Except.map,Option.map] using prior
        exact ⟨(.unit (.escaped ch),values),by simp [lower,ran,Bind.bind,Option.bind_some],by simp [view,eq]⟩

def lowerAll (a : Address) (p : Policy) : Nat → List (ClassItem × CharClass) → Option MirClassFold14.Items
  | _,[] => some []
  | owner,entry::rest => do
    let one ← lower a owner p entry
    let more ← lowerAll a p (owner+16) rest
    return one::more

theorem trace_lower {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (a : Address) (owner : Nat) {p : Policy} {input : String} {seen : Bool} {start stop : Nat}
    {entries : List (ClassItem × CharClass)} (trace : RustParserClass.Trace p input seen start entries stop) :
    ∃ lowered, lowerAll a p owner entries = some lowered ∧
      MirClassFold14.projectItems lowered = entries.map (fun e => (e.1,encodeClass p.alphabet e.2)) ∧
      (∀ item ∈ lowered, MirClassFoldBound14.Ready item.2) ∧
      entries.mapM (ClassSetBridge13.lower sets code a p) = .ok (MirClassFold14.projectItems lowered) := by
  induction trace generalizing owner with
  | close => exact ⟨[],rfl,rfl,by simp,rfl⟩
  | @add seen cursor next stop item value entry rest read opened parsed meaning track ih =>
    have fits := RustParserClass.trace_fits (RustParserClass.Trace.add read opened parsed meaning track)
      (item,value) (by simp)
    obtain ⟨one,ran,projection⟩ := lower_meaning sets code a owner p (!seen) item value meaning fits
    obtain ⟨more,ranMore,projectMore,readyMore,legacyMore⟩ := ih (owner+16)
    refine ⟨one::more,?_,?_,?_,?_⟩
    · rw [lowerAll,ran]
      change (lowerAll a p (owner+16) rest).bind _ = _
      rw [ranMore]
      rfl
    · change view one :: MirClassFold14.projectItems more = _
      rw [projection,projectMore]
      rfl
    · intro x member
      rcases List.mem_cons.mp member with same | later
      · subst x
        have projected := congrArg Prod.snd projection
        change one.2.map project = encodeClass p.alphabet value at projected
        obtain ⟨bounded,normalized,_⟩ := RustCharsetAlphabet.encode_class_correct p.alphabet value fits
        rw [MirClassFoldBound14.Ready,projected]
        exact ⟨bounded,normalized⟩
      · exact readyMore x later
    · rw [List.mapM_cons,legacy_meaning sets code a p (!seen) item value meaning,legacyMore]
      change Except.ok ((item,encodeClass p.alphabet value)::MirClassFold14.projectItems more) = _
      rw [← projection]
      rfl

end RegexRel.SourceMatch.Trust.MirClassLower14

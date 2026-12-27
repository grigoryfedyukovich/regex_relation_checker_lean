module

public import RegexRel.SourceMatch.Trust.TypedCharsetRegions14
public import RegexRel.SourceMatch.Trust.ShorthandRoute

/-! Compose the actual typed constructors and complement with the six
captured escape arms. Logical layout admission follows from the existing
checked Address certificate; no extra layout side premise is imposed on
the caller. The route proof retains the actual captured plan result. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirShorthandDispatch14

open MatchRelB2MirEndpoint (Address)
open MatchRelB2MirShorthand (Plan ClassCall standard)
open MatchRelA3Charset (intervalBox)
open MirNormalization14 (WordInterval Vector project)
open RustCharsetPrimitives (digits word space)

def address (a : Address) : MirBox14.Usize := ⟨a.value.toNat,a.value.toNat_lt⟩
def layout (size : Nat) : MirBox14.Layout := ⟨4,size⟩

theorem address_guard (a : Address) (owner size : Nat) :
    MirBox14.admissible (layout size) (MirBox14.pointer (MirBox14.fresh owner (address a))) = true := by
  have align := congrArg UInt64.toNat a.aligned
  have align' : a.value.toNat &&& 3 = 0 := by simpa [intervalBox] using align
  have live : a.value.toNat ≠ 0 := by
    intro eq
    apply a.live
    exact UInt64.toNat_inj.mp (by simpa using eq)
  rw [MirBox14.pointer_guards_exact]
  exact ⟨by change 0 < 4; decide,align',Or.inl live⟩

def construct (a : Address) (owner : Nat) : ClassCall → Option (List WordInterval)
  | .digits => (MirShorthand14.asciiDigits (layout 8) owner (address a)).map (·.normalizer.loop.value)
  | .word => (MirShorthand14.asciiWord (layout 32) owner (address a)).map (·.normalizer.loop.value)
  | .space => (MirShorthand14.asciiSpace (layout 16) owner (address a)).map (·.normalizer.loop.value)

def logical : ClassCall → List Interval
  | .digits => digits
  | .word => word
  | .space => space

theorem construct_exact (a : Address) (owner : Nat) (kind : ClassCall) :
    (construct a owner kind).map (List.map project) = some (logical kind) := by
  cases kind
  · simpa [construct,logical,Option.map_map,Function.comp_def] using MirShorthand14.digits_exact (layout 8) owner (address a) (address_guard a owner 8)
  · simpa [construct,logical,Option.map_map,Function.comp_def] using MirShorthand14.word_exact (layout 32) owner (address a) (address_guard a owner 32)
  · simpa [construct,logical,Option.map_map,Function.comp_def] using MirShorthand14.space_exact (layout 16) owner (address a) (address_guard a owner 16)

theorem legacy_construct (a : Address) (kind : ClassCall) :
    kind.construct (some a.value) = .ok (logical kind) := by
  cases kind
  · exact MatchRelA3Charset.pinned_digits_exact a.value a.aligned a.live
  · exact MatchRelA3Charset.pinned_word_exact a.value a.aligned a.live
  · exact MatchRelA3Charset.pinned_space_exact a.value a.aligned a.live

/-- Return the typed set, or no set on the genuine non-shorthand branch.
    Negated arms read the actual constructed word intervals. -/
def run (a : Address) (owner : Nat) (mode : Alphabet) (c : Char) : Option (Option (List Interval)) := do
  match standard.select c with
  | none => return none
  | some (kind,negate) =>
    let items ← construct a owner kind
    if negate then
      let (r,cell) ← MirBorrow14.borrow (MirBorrow14.fresh (owner+8) items) .shared
      let result ← MirAlphabet14.complement cell r mode
      return some (result.value.map project)
    else return some (items.map project)

theorem run_exact (a : Address) (owner : Nat) (policy : RegexSourceLanguage.Policy) (c : Char) :
    (run a owner policy.alphabet c).map Except.ok = ShorthandRoute.run ShorthandRoute.canonical policy.alphabet (some a.value) c := by
  rw [ShorthandRoute.run_exact policy,MatchRelB2MirShorthandCaptured.captured_operands]
  unfold run Plan.run
  cases picked : standard.select c with
  | none => rfl
  | some pair =>
    obtain ⟨kind,negate⟩ := pair
    have exactConstruct := construct_exact a owner kind
    cases chosen : construct a owner kind with
    | none => simp [chosen] at exactConstruct
    | some items =>
      have projection : items.map project = logical kind := Option.some.inj (by simpa [chosen] using exactConstruct)
      dsimp only
      rw [legacy_construct a kind]
      cases negate
      · simp [chosen,projection,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · let root := MirBorrow14.fresh (owner+8) items
        obtain ⟨result,ran,_,_,projected⟩ := MirAlphabet14.complement_exact
          (MirBorrow14.push root .shared) (MirBorrow14.handle root .shared) policy.alphabet items
          (MirAlphabet14.read_fresh _ _)
        simp only [chosen,Bind.bind,Option.bind_some,if_true,MirBorrow14.borrow_fresh,Except.mapError,Except.bind]
        rw [ran,MatchRelA3Charset.captured_complement_exact]
        simp [projected,projection,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map]


end RegexRel.SourceMatch.Trust.MirShorthandDispatch14

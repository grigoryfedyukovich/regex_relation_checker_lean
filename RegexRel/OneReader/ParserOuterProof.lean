import RegexRel.OneReader.ParserOuterWorld

namespace RegexRel.OneReader.ParserOuter

set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem fail_returns {img : Array String} {guardFuel : Nat} {inner : InnerCall} {text : String} {cfg err mapped : Val}
    {dropped : Option Val}
    (guard : GroupDepth.runChecked img guardFuel text = some (.node "Err" [err]))
    (hint : mapDefault img (.node "Err" [err]) = some (.node "Err" [mapped],dropped)) :
    Returns (parseWorld img guardFuel inner) parseCode 0 (frame text cfg)
      (fun s => s 0 = .node "Err" [mapped]) := by
  let w := parseWorld img guardFuel inner
  let s := frame text cfg
  let a := s.set 5 (.node "Err" [err])
  let b := (afterDefault a dropped).set 4 (.node "Err" [mapped])
  let c := b.set 3 (.node "Break" [.node "Err" [mapped]])
  let d := c.set 6 (.nat 1)
  let e := (d.set 7 (.node "Err" [mapped])).set 0 (.node "Err" [mapped])
  have h0 : advance w parse0 s = some (1,a) := by
    simp [w,s,a,frame,parse0,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,guard,Store.set]
  have h1 : advance w parse1 a = some (2,b) := by
    simp [w,a,b,parse1,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,defaultConstant,defaultFn,hint,Store.set]
  have h2 : advance w parse2 b = some (3,c) := by
    simp [w,b,c,parse2,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,branch,Store.set]
  have h3 : advance w parse3 c = some (6,d) := by
    simp [w,c,d,parse3,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,parseWorld,tags,truth,Store.set]
  have h6 : advance w parse6 d = some (8,e) := by
    simp [w,c,d,e,parse6,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,parseWorld,parseCall,Store.set]
  have last : Returns w parseCode 8 e (fun s => s 0 = .node "Err" [mapped]) :=
    Returns.done (c := parse8) rfl rfl rfl (by simp [e,Store.set])
  exact Returns.back (c := parse0) rfl (by decide) h0
    (Returns.back (c := parse1) rfl (by decide) h1
    (Returns.back (c := parse2) rfl (by decide) h2
    (Returns.back (c := parse3) rfl (by decide) h3
    (Returns.back (c := parse6) rfl (by decide) h6 last))))

theorem success_returns {img : Array String} {guardFuel : Nat} {inner : InnerCall} {text : String}
    {cfg result mapped : Val} {dropped : Option Val}
    (guard : GroupDepth.runChecked img guardFuel text = some GroupDepth.okValue)
    (recursive : inner text cfg = some result)
    (hint : mapDefault img result = some (mapped,dropped)) :
    Returns (parseWorld img guardFuel inner) parseCode 0 (frame text cfg) (fun s => s 0 = mapped) := by
  let w := parseWorld img guardFuel inner
  let s := frame text cfg
  let a := s.set 5 GroupDepth.okValue
  let b := a.set 4 GroupDepth.okValue
  let c := b.set 3 (.node "Continue" [.node "()" []])
  let d := c.set 6 (.nat 0)
  let e := d.set 8 result
  let f := (afterDefault e dropped).set 0 mapped
  have h0 : advance w parse0 s = some (1,a) := by
    simp [w,s,a,frame,parse0,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,guard,Store.set]
  have h1 : advance w parse1 a = some (2,b) := by
    simp [w,a,b,parse1,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,defaultConstant,defaultFn,mapDefault,afterDefault,GroupDepth.okValue,Store.set]
  have h2 : advance w parse2 b = some (3,c) := by
    simp [w,b,c,parse2,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,branch,GroupDepth.okValue,Store.set]
  have h3 : advance w parse3 c = some (5,d) := by
    simp [w,c,d,parse3,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,parseWorld,tags,truth,Store.set]
  have h5 : advance w parse5 d = some (7,e) := by
    simp [w,s,a,b,c,d,e,frame,parse5,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,recursive,Store.set]
  have h7 : advance w parse7 e = some (8,f) := by
    simp [w,e,f,parse7,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,parseWorld,parseCall,defaultConstant,defaultFn,hint,Store.set]
  have last : Returns w parseCode 8 f (fun s => s 0 = mapped) :=
    Returns.done (c := parse8) rfl rfl rfl (by simp [f,Store.set])
  exact Returns.back (c := parse0) rfl (by decide) h0
    (Returns.back (c := parse1) rfl (by decide) h1
    (Returns.back (c := parse2) rfl (by decide) h2
    (Returns.back (c := parse3) rfl (by decide) h3
    (Returns.back (c := parse5) rfl (by decide) h5
    (Returns.back (c := parse7) rfl (by decide) h7 last)))))

theorem map_guard_error {img : Array String}
    (hint : FrontendErrors.defaultHintCheck img = true) (off : Nat) :
    mapDefault img (GroupDepth.errorValue off) = some (GroupDepth.errorValue off,some .released) := by
  have h := FrontendErrors.default_present hint (.node "Unsupported" []) (GroupDepth.message 128)
    off (off+1) "reduce nested grouping"
  simp only [GroupDepth.errorValue,mapDefault,h,Option.map_some]

/-- A guard refusal is proved without any hypothesis about parse_inner. -/
theorem guard_refusal {img : Array String} (ok : parseGate img = true)
    (text : String) (cfg : Val) (inner : InnerCall)
    (width : GroupDepth.bytes text.toList < 2^64) (off : Nat)
    (rejected : GroupDepth.scan GroupDepth.initial 0 text.toList = GroupDepth.errorValue off) :
    ∃ guardFuel, ∀ extra, ∃ blocks, ∀ k,
      runParse img (guardFuel+extra) (blocks+k) inner text cfg = some (GroupDepth.errorValue off) := by
  have gates := ok
  simp only [parseGate,Bool.and_eq_true] at gates
  obtain ⟨g,h⟩ := gates
  obtain ⟨_,gd⟩ := g
  obtain ⟨f,runGuard⟩ := GroupDepth.checked_exact gd text width
  refine ⟨f,fun extra => ?_⟩
  have guard := runGuard extra
  rw [rejected] at guard
  obtain ⟨n,t,res,runProof⟩ := fail_returns (inner := inner) (cfg := cfg)
    guard (map_guard_error h off)
  refine ⟨n,fun k => ?_⟩
  simp [runParse,ok,runProof k,res,GroupDepth.errorValue]

/-- The successful guard takes exactly the first-party parse_inner call and
applies the compiled default-hint transformer. Its actual result is the
explicit linking obligation, not an assumed public parse success. -/
theorem guard_pass {img : Array String} (ok : parseGate img = true)
    (text : String) (cfg : Val) (inner : InnerCall)
    (width : GroupDepth.bytes text.toList < 2^64)
    (accepted : GroupDepth.scan GroupDepth.initial 0 text.toList = GroupDepth.okValue)
    (result mapped : Val) (dropped : Option Val)
    (recursive : inner text cfg = some result)
    (hint : mapDefault img result = some (mapped,dropped)) :
    ∃ guardFuel, ∀ extra, ∃ blocks, ∀ k,
      runParse img (guardFuel+extra) (blocks+k) inner text cfg = some mapped := by
  have gates := ok
  simp only [parseGate,Bool.and_eq_true] at gates
  obtain ⟨g,_⟩ := gates
  obtain ⟨_,gd⟩ := g
  obtain ⟨f,runGuard⟩ := GroupDepth.checked_exact gd text width
  refine ⟨f,fun extra => ?_⟩
  have guard := runGuard extra
  rw [accepted] at guard
  obtain ⟨n,t,res,runProof⟩ := success_returns guard recursive hint
  refine ⟨n,fun k => ?_⟩
  simp [runParse,ok,runProof k,res,GroupDepth.errorValue]

theorem scanner_shape (st : GroupDepth.ScanState) (off : Nat) (cs : List Char) :
    GroupDepth.scan st off cs = GroupDepth.okValue ∨ ∃ n, GroupDepth.scan st off cs = GroupDepth.errorValue n := by
  induction cs generalizing st off with
  | nil => exact Or.inl rfl
  | cons ch rest ih =>
    rw [GroupDepth.scan]
    split
    · exact Or.inr ⟨off,rfl⟩
    · exact ih _ _

def expectedParse (img : Array String) (inner : InnerCall) (text : String) (cfg : Val) : Option Val :=
  match GroupDepth.scan GroupDepth.initial 0 text.toList with
  | .node "Ok" [_] => (inner text cfg).bind fun r => (mapDefault img r).map Prod.fst
  | err@(.node "Err" [_]) => some err
  | _ => none

/-- Whole compiled outer body: its success and error branch are both
proved, with the first-party parse_inner call explicitly supplied.
This is not yet an independent full-parser model link. -/
theorem parse_exact {img : Array String} (ok : parseGate img = true)
    (text : String) (cfg : Val) (inner : InnerCall)
    (width : GroupDepth.bytes text.toList < 2^64) (answer : Val)
    (expected : expectedParse img inner text cfg = some answer) :
    ∃ guardFuel, ∀ extra, ∃ blocks, ∀ k,
      runParse img (guardFuel+extra) (blocks+k) inner text cfg = some answer := by
  rcases scanner_shape GroupDepth.initial 0 text.toList with accepted | ⟨off,rejected⟩
  · cases h : inner text cfg with
    | none => simp [expectedParse,accepted,GroupDepth.okValue,h] at expected
    | some result =>
      cases hm : mapDefault img result with
      | none => simp [expectedParse,accepted,GroupDepth.okValue,h,hm] at expected
      | some m =>
        rcases m with ⟨mapped,dropped⟩
        have eq : mapped = answer := by
          simpa [expectedParse,accepted,GroupDepth.okValue,h,hm] using expected
        subst answer
        exact guard_pass ok text cfg inner width accepted result mapped dropped h hm
  · have eq : GroupDepth.errorValue off = answer := by
      simpa [expectedParse,rejected,GroupDepth.errorValue] using expected
    subst answer
    exact guard_refusal ok text cfg inner width off rejected

end RegexRel.OneReader.ParserOuter

module
public import RegexRel.SourceMatch.Trust.RecursiveFrames

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiteralCosts
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter Pending)
open RustParserRecursive (Parsed Sequence nextChar stopsConcat)
open VectorFrames (seqAnswer Admitted suffix)
open RegexSourceLanguage (Policy ordinary acceptsChar)
open RustAstAdapter (Expr)
open SourceMatch.Resource.FrontendLifetime

def finish : Pending → Nat → Pending
  | v, 0 => v
  | v, n+1 => finish (v.push 0) n

def cuts : Pending → Nat → Bool → List Nat
  | v, 0, bad => if bad then [v.live, v.live]
    else [(v.live - v.retained) + v.retained]
  | v, n+1, bad => v.live :: v.live :: v.pushPeak 0 ::
      (cuts (v.push 0) n bad ++ if bad then [] else [(finish (v.push 0) n).retained])

def pushes (cs : List Char) (bad : Bool) := if bad then cs.length - 1 else cs.length

def summary (text : String) (v : Pending) (i : Nat) (cs : List Char) (bad : Bool) : Meter Sequence :=
  ⟨(seqAnswer text i cs bad).map (fun x => (x,(finish v (pushes cs bad)).retained)),
    cuts v (pushes cs bad) bad⟩


private theorem ordinary_excludes (c : Char) (plain : ordinary c = true)
    {x : Char} (h : x ∈ ['(', ')', '[', '.', '\\', '^', '$', '*', '+', '?', '{', '|']) : c ≠ x := by
  intro same
  subst c
  exact MatchRelB2MirFullParser.ordinary_nonmember _ plain h

private theorem literal_step (p : Policy) (text : String) (i : Nat) (c : Char)
    (read : nextChar text i = some c) (plain : ordinary c = true)
    (accept : acceptsChar p c = true) (alt : Nat → ParserSites.Result Parsed) :
    ParserSites.atomStep p text alt i = .ok (RepeatFrames.literal text i c) := by
  have noOpen := ordinary_excludes c plain (x := '(') (by simp)
  have leaf : ParserSites.leafAt p text i c = .ok (RepeatFrames.literal text i c) := by
    rw [← MatchRelB2MirFullParser.ordinary_leaf p text i c plain,
      MatchRelB2MirFullParser.literalNode,MatchRelB2MirLiteralRefine.captured_policy_literal,ite_eq_left accept]
    rfl
  rw [ParserSites.atomStep,read]
  split <;> simp_all

private theorem literal_meter {mir : String} (im : ClassAllocation.Image mir) (p : Policy)
    (text : String) (s : ClassRoute.Ready) (i n : Nat) (c : Char)
    (read : nextChar text i = some c) (plain : ordinary c = true)
    (accept : acceptsChar p c = true) :
    (NestedParserStorage.layer im p text s (n+1)).atom i =
      Meter.charge (.ok (RepeatFrames.literal text i c)) 0 := by
  have noBracket := ordinary_excludes c plain (x := '[') (by simp)
  have noOpen := ordinary_excludes c plain (x := '(') (by simp)
  rw [NestedParserStorage.layer]
  unfold NestedParserStorage.atom Grammar.atom
  simp only [read,Option.some.injEq,noBracket,noOpen,false_and,ite_false]
  rw [literal_step p text i c read plain accept]
  rfl

private theorem has_atom (text : String) (i : Nat) (c : Char)
    (read : nextChar text i = some c) (plain : ordinary c = true) : stopsConcat text i = false := by
  have noClose := ordinary_excludes c plain (x := ')') (by simp)
  have noBar := ordinary_excludes c plain (x := '|') (by simp)
  rw [stopsConcat,read]
  split <;> simp_all

private theorem repeats_plain (p : Policy) (text : String) (body : Expr) (i : Nat)
    (look : ∀ c, nextChar text i = some c → ordinary c = true) :
    ParserSites.repeatAt p text body i = .ok (body,i) := by
  unfold ParserSites.repeatAt ParserSites.quant
  cases read : nextChar text i with
  | none => rfl
  | some c =>
    have plain := look c read
    have noStar := ordinary_excludes c plain (x := '*') (by simp)
    have noPlus := ordinary_excludes c plain (x := '+') (by simp)
    have noQuery := ordinary_excludes c plain (x := '?') (by simp)
    have noBrace := ordinary_excludes c plain (x := '{') (by simp)
    split <;> simp_all
    rfl

private theorem number_two (p : Policy) (text : String) (i : Nat)
    (tail : text.toList.drop (i+1) = ['{','2']) (fits : 2 ≤ p.wordMax) :
    ParserSites.number p text (i+2) = .ok (some 2,i+3) := by
  have rest : text.toList.drop (i+1+1) = ['2'] := by
    rw [← List.drop_drop,tail]
    rfl
  have value : Repetition.arithmetic Repetition.decimal p.wordMax 0 2 = some 2 := by
    simp [Repetition.arithmetic,fits]
  have scan : Repetition.scan Repetition.decimal p.wordMax (i+2) 0
      (text.toList.drop (i+2)) = .ok (i+3,2) := by
    rw [rest]
    simp only [Repetition.scan,show RustParserNumber.digit '2' = some 2 from rfl,value]
    rfl
  rw [← MatchRelB2MirCountRefine.number_exact, ← Repetition.number_exact,Repetition.number,
     show Repetition.decimal.initial = 0 from rfl,scan]
  simp

private theorem repeats_bad (p : Policy) (text : String) (body : Expr) (i : Nat)
    (tail : text.toList.drop (i+1) = ['{','2']) (fits : 2 ≤ p.wordMax) :
    ParserSites.repeatAt p text body (i+1) = .error (RepeatFrames.malformed text i) := by
  have eof : nextChar text (i+3) = none := by
    rw [nextChar,(RustParserStream.end_of_input _ _).mpr (RepeatFrames.tail_length _ _ tail).le]
    rfl
  have braces := ParserSites.after_lower p text (i+1) (i+3) 2 (number_two p text i tail fits) eof
  rw [ParserSites.repeatAt,ParserSites.quant,RepeatFrames.open_brace text i tail]
  change ((ParserSites.braces p text (i+1)).map some >>= _) = _
  rw [braces]
  rfl

theorem concat_cost {mir : String} (im : ClassAllocation.Image mir) (p : Policy)
    (text : String) (s : ClassRoute.Ready) (fuel i : Nat) (v : Pending) (cs : List Char) (bad : Bool)
    (src : text.toList.drop i = cs ++ suffix bad) (live : bad = true → cs ≠ [])
    (ok : Admitted p cs) (fits : 2 ≤ p.wordMax) (depth : cs.length + 2 ≤ fuel) :
    (NestedParserStorage.layer im p text s fuel).concat v i = summary text v i cs bad := by
  induction cs generalizing fuel i v with
  | nil =>
    have mode : bad = false := by cases bad <;> simp_all
    subst bad
    have eof : nextChar text i = none := by rw [VectorFrames.head_drop,src]; rfl
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by simp at depth; omega⟩
    change Grammar.concat p text (NestedParserStorage.layer im p text s n) v i = _
    unfold Grammar.concat
    have stop : stopsConcat text i = true := by rw [stopsConcat,eof]
    rw [ite_eq_left stop]
    simp [Meter.hold,Meter.done,summary,seqAnswer,VectorFrames.pieces,pushes,finish,cuts,Except.map]
  | cons c cs ih =>
    obtain ⟨plain,accept⟩ := ok c (by simp)
    have tailOk : Admitted p cs := fun x hx => ok x (List.mem_cons_of_mem c hx)
    have read : nextChar text i = some c := by rw [VectorFrames.head_drop,src]; rfl
    have tail := VectorFrames.drop_step text i c (cs ++ suffix bad) src
    obtain ⟨n, rfl⟩ : ∃ n, fuel = (n+1)+1 := ⟨fuel-2,by simp at depth; omega⟩
    change Grammar.concat p text (NestedParserStorage.layer im p text s (n+1)) v i = _
    rw [Grammar.concat, ite_eq_right (by rw [has_atom text i c read plain]; decide),
      literal_meter im p text s i n c read plain accept]
    by_cases last : bad = true ∧ cs = []
    · obtain ⟨rfl,rfl⟩ := last
      have badRepeat := repeats_bad p text (RepeatFrames.literal text i c).expr i tail fits
      simp only [Meter.after,Meter.hold,Meter.charge,Except.map,Bind.bind,Except.bind,
        List.map_cons,List.map_nil,Nat.add_zero,List.singleton_append,List.append_nil,
        show (RepeatFrames.literal text i c).next = i+1 from rfl,badRepeat]
      simp [summary,seqAnswer,pushes,cuts,Except.map]
    · have keep : bad = true → cs ≠ [] := fun b e => last ⟨b,e⟩
      have look := VectorFrames.admitted_lookahead text (i+1) p cs bad tail keep tailOk
      have repeated := repeats_plain p text (RepeatFrames.literal text i c).expr (i+1) look
      have progress := ih (n+1) (i+1) (v.push 0) tail keep tailOk (by simp at depth; omega)
      have pushesStep : pushes (c :: cs) bad = pushes cs bad+1 := by
        cases bad with
        | false => rfl
        | true =>
          have pos := List.length_pos_iff.mpr (keep rfl)
          simp only [pushes,ite_true,List.length_cons]
          omega
      simp only [Meter.after,Meter.hold,Meter.charge,Except.map,Bind.bind,Except.bind,
        List.map_cons,List.map_nil,Nat.add_zero,List.singleton_append,
        show (RepeatFrames.literal text i c).next = i+1 from rfl,repeated,
        show Grammar.repeatBox (i+1) (i+1) = 0 by simp [Grammar.repeatBox]]
      rw [progress]
      have add : i + 1 + cs.length = i + (cs.length + 1) := by omega
      cases bad <;> simp [Meter.observe,Meter.done,summary,seqAnswer,VectorFrames.pieces,
        pushesStep,cuts,finish,add,Except.map]

end RegexRel.SourceMatch.Trust.LiteralCosts

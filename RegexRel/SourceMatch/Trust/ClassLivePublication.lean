module

public import RegexRel.SourceMatch.Trust.ClassLivePublicationLoop
public import RegexRel.SourceMatch.Trust.ClassLiveSiteCuts

/-! Closing reservations enclose the domain and output loops. The set loop
uses the decoded publication action and offers each interval to its push
guard before visiting the next interval. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLivePublication

open ClassLivePublicationLoop (Push Done overlap subtract write pushes)
open MatchRelA3Charset (IntersectProgram)
open ClassPublicationTimeline (Stage domainSlots pushSlots)
open ClassUnionStorage (Buffer pushCapacity ready)

abbrev Reserve (α : Type) := Stage → Nat → (Unit → α) → α

def action (p : ClassCompilation.Program) (invert : Bool) : Option MatchRelA3Charset.ClassAction := do
  let target ← Parser.branchTarget p.finishTest (if invert then "otherwise" else "0")
  let (_, op) ← p.publish.find? (·.1 == target)
  guard op.live
  return op.action

def rows (im : CharsetMatch.Image mir) (invert : Bool) (acc domain : List Interval)
    (push : Push α) (done : Done α) (bad : Unit → α) : α :=
  let p := im.norm.classes.program
  let sh := im.norm.classes.sh.program
  match action p invert with
  | none => bad ()
  | some .complement =>
    let (left,right) := if sh.universeRight then (acc,domain) else (domain,acc)
    subtract im.ops.program.subtract push done (fun _ => bad ()) right left 0 []
  | some .clip =>
    let (left,right) := if p.clipSwapped then (domain,acc) else (acc,domain)
    if left.length < 2^64 ∧ right.length < 2^64 then
      overlap im.ops.program.intersect push done left right 0 []
    else bad ()

def alphabetRows (alphabet : Alphabet) : List Interval :=
  MatchRelA3Charset.pinnedNormalize.run (MatchRelA3Charset.pinnedAlphabet.intervals alphabet)

theorem domain_rows (im : CharsetMatch.Image mir) (alphabet : Alphabet) :
    ClassMatch.domain im.norm.program im.norm.classes.sh.program alphabet = some (alphabetRows alphabet) := by
  rw [ClassMatch.domain_exact,im.norm.classes.sh.expected,ShorthandRoute.universe_exact]
  rfl

theorem domain_fits (alphabet : Alphabet) : (alphabetRows alphabet).length < 2^64 := by
  have shape := MatchRelA3Charset.pinned_normalizer_represents
    (MatchRelA3Charset.pinnedAlphabet.intervals alphabet)
    (by rw [MatchRelA3Charset.pinned_alphabet_exact]; exact RustCharsetAlphabet.alphabet_bounded alphabet)
  exact (MatchRelA3Charset.normalized_interval_count _ shape.1 shape.2.1).trans_lt (by decide)

private theorem normalized_fits (raw : List Interval) (shape : ready raw) : raw.length < 2^64 :=
  (MatchRelA3Charset.normalized_interval_count raw shape.1 shape.2).trans_lt (by decide)

theorem rows_exact (im : CharsetMatch.Image mir) (alphabet : Alphabet) (invert : Bool)
    (raw : List Interval) (shape : ready raw) :
    ∃ out, CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program
        im.norm.classes.sh.program alphabet invert raw = some (.ok out) ∧
      ∀ {α : Type} (push : Push α) (done : Done α) (bad : Unit → α),
        rows im invert raw (alphabetRows alphabet) push done bad = write push done out 0 [] := by
  cases invert with
  | false =>
    let out := im.ops.program.intersect.walk raw (alphabetRows alphabet)
    have fits : raw.length < 2^64 ∧ (alphabetRows alphabet).length < 2^64 :=
      ⟨normalized_fits raw shape,domain_fits alphabet⟩
    refine ⟨out,?_,?_⟩
    · unfold CharsetMatch.publish
      rw [im.norm.classes.expected]
      change (ClassMatch.domain im.norm.program im.norm.classes.sh.program alphabet).map
          (SetPrimitive.intersect im.ops.program raw) = some (.ok out)
      rw [domain_rows]
      simp only [Option.map_some,SetPrimitive.intersect,IntersectProgram.execute,ite_eq_left fits]
      rfl
    · intro α push done bad
      unfold rows
      rw [im.norm.classes.expected]
      change (if raw.length < 2^64 ∧ (alphabetRows alphabet).length < 2^64 then
          overlap im.ops.program.intersect push done raw (alphabetRows alphabet) 0 []
        else bad ()) = _
      rw [ite_eq_left fits,ClassLivePublicationLoop.overlap_exact]
  | true =>
    let domain := alphabetRows alphabet
    obtain ⟨out,calculated,loop⟩ := ClassLivePublicationLoop.subtract_exact im.ops domain raw
    refine ⟨out,?_,?_⟩
    · unfold CharsetMatch.publish
      rw [im.norm.classes.expected]
      change CharsetMatch.complement im.ops.program im.norm.program im.norm.classes.sh.program alphabet raw = _
      unfold CharsetMatch.complement
      rw [domain_rows]
      have order : im.norm.classes.sh.program.universeRight = false := by rw [im.norm.classes.sh.expected]; rfl
      simp only [order,Bool.false_eq_true,ite_false,Bind.bind,Option.bind_some,Pure.pure,
        SetPrimitive.subtract]
      exact congrArg some calculated
    · intro α push done bad
      unfold rows
      rw [im.norm.classes.expected]
      have order : im.norm.classes.sh.program.universeRight = false := by rw [im.norm.classes.sh.expected]; rfl
      change (let (left,right) := if im.norm.classes.sh.program.universeRight then (raw,domain) else (domain,raw)
        subtract im.ops.program.subtract push done (fun _ => bad ()) right left 0 []) = _
      simp only [order,Bool.false_eq_true,ite_false]
      exact loop push done (fun _ => bad ()) 0 []

def endRowsWithCapacity (reserve : Reserve α) (raw count : Nat) (next : Nat → α) : α :=
  let out := pushCapacity count
  reserve .releaseDomain (raw+out) fun _ =>
  reserve .moveToExpr (raw+out) fun _ =>
  reserve .releaseAccumulator out fun _ => next out

def endRows (reserve : Reserve α) (raw count : Nat) (next : Unit → α) : α :=
  endRowsWithCapacity reserve raw count fun _ => next ()

def writePhase (reserve : Reserve α) (raw domain : Nat) : Push α :=
  fun j _ next => reserve (.push j) (raw+domain+pushSlots j) next

def domainPhase (reserve : Reserve α) (raw domain : Nat) (next : Unit → α) : α :=
  reserve .copyDomain (raw+domain) fun _ =>
  reserve .sortDomain (raw+domain) fun _ =>
  reserve .reserveDomain (raw+2*domain) next

def finishReversed (im : CharsetMatch.Image mir) (alphabet : Alphabet) (invert : Bool) (raw : Buffer)
    (reserve : Reserve α) (next : Nat → List Interval → α) (bad : Unit → α) : α :=
  let slots := domainSlots alphabet
  domainPhase reserve raw.capacity slots fun _ =>
    match ClassMatch.domain im.norm.program im.norm.classes.sh.program alphabet with
    | none => bad ()
    | some domain =>
      reserve .releaseInput (raw.capacity+slots) fun _ =>
      rows im invert raw.rows domain (writePhase reserve raw.capacity slots)
        (fun count accumulated => endRowsWithCapacity reserve raw.capacity count (fun cap => next cap accumulated)) bad

def finish (im : CharsetMatch.Image mir) (alphabet : Alphabet) (invert : Bool) (raw : Buffer)
    (reserve : Reserve α) (next : List Interval → α) (bad : Unit → α) : α :=
  finishReversed im alphabet invert raw reserve (fun _ rows => next rows.reverse) bad

def byCount (reserve : Reserve α) (alphabet : Alphabet) (raw count : Nat) (next : Unit → α) : α :=
  let slots := domainSlots alphabet
  domainPhase reserve raw slots fun _ =>
  reserve .releaseInput (raw+slots) fun _ =>
    pushes (fun j => reserve (.push j) (raw+slots+pushSlots j)) (fun _ => endRows reserve raw count next) 0 count

theorem finish_reversed_exact (im : CharsetMatch.Image mir) (alphabet : Alphabet) (invert : Bool)
    (raw : Buffer) {out : List Interval} (shape : ready raw.rows)
    (computed : CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program
      im.norm.classes.sh.program alphabet invert raw.rows = some (.ok out))
    (reserve : Reserve α) (next : Nat → List Interval → α) (bad : Unit → α) :
    finishReversed im alphabet invert raw reserve next bad =
      byCount reserve alphabet raw.capacity out.length (fun _ => next (pushCapacity out.length) out.reverse) := by
  obtain ⟨selected,known,stream⟩ := rows_exact im alphabet invert raw.rows shape
  rw [computed] at known
  cases Except.ok.inj (Option.some.inj known)
  unfold finishReversed byCount
  dsimp only
  apply congrArg (domainPhase reserve raw.capacity (domainSlots alphabet))
  funext _
  rw [domain_rows]
  apply congrArg (reserve .releaseInput (raw.capacity + domainSlots alphabet))
  funext _
  rw [stream]
  unfold writePhase
  rw [ClassLivePublicationLoop.write_count]
  simp only [Nat.zero_add,List.append_nil,endRows,endRowsWithCapacity]

theorem finish_exact (im : CharsetMatch.Image mir) (alphabet : Alphabet) (invert : Bool)
    (raw : Buffer) {out : List Interval} (shape : ready raw.rows)
    (computed : CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program
      im.norm.classes.sh.program alphabet invert raw.rows = some (.ok out))
    (reserve : Reserve α) (next : List Interval → α) (bad : Unit → α) :
    finish im alphabet invert raw reserve next bad =
      byCount reserve alphabet raw.capacity out.length (fun _ => next out) := by
  unfold finish
  rw [finish_reversed_exact im alphabet invert raw shape computed]
  simp only [List.reverse_reverse]

end RegexRel.SourceMatch.Trust.ClassLivePublication

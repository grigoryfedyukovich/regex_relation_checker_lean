import RegexRel.OneReader.NumberWorld

/-! The normal loop begins at bb2 and terminates at bb16. Its proof
follows the remaining characters of the original input. -/
namespace RegexRel.OneReader.Decimal
open RustParserStream RustParserNumber
set_option maxRecDepth 9000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

@[local simp] private theorem atSame (s : Store) (i : Nat) (v : Val) : s.set i v i = v := by simp [Store.set]
@[local simp] private theorem atOther (s : Store) {i j : Nat} (v : Val) (h : j ≠ i) :
    s.set i v j = s j := by simp [Store.set,h]

def successful (a : Nat) (found : Bool) : Val :=
  okVal (optionVal (if found then some a else none))

def readResult (input : String) (lo pos a : Nat) (found : Bool) : Val × Nat :=
  match scan maximum a (input.toList.drop pos) with
  | .ok (n,b) => (successful b (found || n != 0), pos+n)
  | .error n => (errVal (overflowValue lo (currentOffset input (pos+n+1))),pos+n)

def resultAt (input : String) (cfg : Val) (v : Val × Nat) (t : Store) : Prop :=
  t 0 = v.1 ∧ t 40 = (Cursor.parser input v.2 cfg).encoded

def loopInvariant (input : String) (cfg : Val) (lo pos a : Nat) (found : Bool) (s : Store) : Prop :=
  s 1 = .ref 40 [] ∧ s 2 = .nat lo ∧ s 4 = .nat a ∧ s 5 = .bool found ∧
    s 40 = (Cursor.parser input pos cfg).encoded

def goal (img : Array String) (input : String) (cfg : Val) (lo pos a : Nat)
    (found : Bool) (s : Store) : Prop :=
  Returns (world img) numberCode 2 s (resultAt input cfg (readResult input lo pos a found))

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,tags,world,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem exit {img : Array String} (input : String) (cfg : Val) (pos a : Nat) (found : Bool) (s : Store)
    (v : s 4 = .nat a) (flag : s 5 = .bool found) (held : s 40 = (Cursor.parser input pos cfg).encoded) :
    Returns (world img) numberCode 14 s (resultAt input cfg (successful a found,pos)) := by
  go [v,flag]
  go [v,flag]
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,successful,held,okVal]

theorem refuse {img : Array String} (input : String) (cfg : Val) (pos : Nat) (e : Val) (s : Store)
    (residual : s 14 = .node "Break" [errVal e]) (held : s 40 = (Cursor.parser input pos cfg).encoded) :
    Returns (world img) numberCode 13 s (resultAt input cfg (errVal e,pos)) := by
  go [residual,errVal]
  refine Returns.done rfl rfl rfl ?_
  simp [resultAt,held,errVal]


/-- Whole digit loop, including the first overflowing digit. The cursor is
carried in the live parser owner, and only a successfully checked append
can reach the bump call. -/
theorem loop {img : Array String} (ok : check img = true) (input : String) (cfg : Val)
    (lo pos a : Nat) (found : Bool) (s : Store)
    (inv : loopInvariant input cfg lo pos a found s)
    (len : (charIndices input).length < bound) (fits : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    goal img input cfg lo pos a found s := by
  obtain ⟨self,start,acc,flag,held⟩ := inv
  unfold goal
  have pk (t : Store) (h : t 40 = (Cursor.parser input pos cfg).encoded) := peekService_exact ok input pos cfg t h len fits
  go [self,held,pk]
  cases read : peek input pos with
  | none =>
    have outside := (RustParserStream.end_of_input input pos).mp read
    have rest := List.drop_eq_nil_of_le outside
    simp only [read,Cursor.result] -- at the returned state, before the discriminant
    go [self,held]
    have model : readResult input lo pos a found = (successful a found,pos) := by
      simp [readResult,rest,scan]
    rw [model]
    apply exit <;> simp [acc,flag,held]
  | some e =>
    have advanced := RustParserStream.bump_success input pos e read
    obtain ⟨bumpEq,inside,offset,nextOffset,_⟩ := advanced
    have wordRead : input.toList[pos]? = some e.character := by
      rw [RustParserStream.peek_exact] at read
      obtain ⟨c,cd,eq⟩ := Option.map_eq_some_iff.mp read
      have charEq : c = e.character := congrArg RustParserStream.Entry.character eq
      simpa [charEq] using cd
    have rest : input.toList.drop pos = e.character :: input.toList.drop (pos+1) := by
      rw [List.drop_eq_getElem?_toList_append,wordRead]
      rfl
    have ofit : e.offset + e.character.utf8Size < bound := by
      rw [← nextOffset]
      exact (offset_bounded input (pos+1)).trans_lt bytes
    have lenExact : (charIndices input).length = input.toList.length := by
      unfold charIndices
      generalize input.toList = cs
      generalize 0 = base
      induction cs generalizing base with
      | nil => rfl
      | cons c cs ih => simp [charIndicesFrom,ih]
    have posFit : pos+1 < bound := by omega
    simp only [read,Cursor.result]
    go [Cursor.entry]
    go [Cursor.entry]
    cases d : RustParserNumber.digit e.character with
    | none =>
      simp only [d,optionVal]
      go []
      have model : readResult input lo pos a found = (successful a found,pos) := by
        simp [readResult,rest,scan,d]
      rw [model]
      apply exit <;> simp [acc,flag,held]
    | some v =>
      simp only [d,optionVal]
      go []
      go [acc]
      have stepped (t : Store) (h : t 11 = .nat v) :=
        andThen_exact ok t a v h (digitFits d)
      go [stepped,acc]
      cases step : checkedStep maximum a v with
      | none =>
        simp only [step,optionVal]
        have ov (t : Store) (hlo : t 2 = .nat lo)
            (hoff : t 9 = .nat e.offset) (hch : t 10 = .char e.character) :=
          closure_exact ok t lo e.offset e.character hlo hoff hch ofit
        go [start,ov,Cursor.entry]
        go [errVal]
        go []
        have model : readResult input lo pos a found =
            (errVal (overflowValue lo (e.offset+e.character.utf8Size)),pos) := by
          simp [readResult,rest,scan,d,step,nextOffset]
        rw [model]
        apply refuse <;> simp [errVal,held]
      | some next =>
        simp only [step,optionVal]
        go [okVal]
        go [okVal]
        go []
        have bp (t : Store) (h : t 40 = (Cursor.parser input pos cfg).encoded) :
            bumpService img t = some (Cursor.result (some e),
              t.set 40 (Cursor.parser input (pos+1) cfg).encoded) := by
          simpa [bumpEq] using bumpService_exact ok input pos cfg t h len fits
        go [self,held,bp]
        have model : readResult input lo pos a found = readResult input lo (pos+1) next true := by
          unfold readResult
          rw [rest,scan,d]
          simp only [step]
          cases h : scan maximum next (input.toList.drop (pos+1)) with
          | error n => simp [h,Nat.add_assoc,Nat.add_comm 1 n]
          | ok pair =>
            obtain ⟨n,value⟩ := pair
            simp [h, Nat.add_assoc,Nat.add_comm 1 n]
        rw [model]
        apply loop ok input cfg lo (pos+1) next true _ ?_ len posFit bytes
        simp [loopInvariant,self,start]
termination_by input.toList.length - pos
decreasing_by omega

end RegexRel.OneReader.Decimal

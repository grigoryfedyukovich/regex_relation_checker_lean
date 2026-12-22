module

public import RegexRel.SourceRelation.Checked.TomlFailure

/-! Rule-based characterization of the bounded TOML failure recognizer.
Byte decoding, physical rows, structural order and visitor order all
appear as premises of the recognition theorem. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TomlFailure

open MatchRelG3CliEndpoint (wordMax)
open RegexConfig (Value)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

private theorem splitPrefix (test : Char → Bool) (chars : List Char) :
    chars.takeWhile test ++ chars.drop (chars.takeWhile test).length = chars := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    by_cases h : test c <;> simp [h,ih,List.drop_succ_cons]

/-- The recorded offsets are obtained from the physical line's bare key
and horizontal whitespace around the actual assignment separator. -/
theorem slot_partition {raw : String} {p : Slot} (found : slot raw = some p) :
    ∃ lead key beforeEquals beforeValue : List Char,
      raw.toList = lead ++ key ++ beforeEquals ++ ['='] ++ beforeValue ++ p.valueSuffix ∧
      lead.all hspace = true ∧ key.all bareChar = true ∧ key.isEmpty = false ∧
      beforeEquals.all hspace = true ∧ beforeValue.all hspace = true ∧
      p.key = String.ofList key ∧ p.keyOffset = lead.length ∧
      p.valueOffset = lead.length + key.length + beforeEquals.length + 1 + beforeValue.length := by
  let lead := raw.toList.takeWhile hspace
  let start := raw.toList.drop lead.length
  let key := start.takeWhile bareChar
  let remaining := start.drop key.length
  let beforeEquals := remaining.takeWhile hspace
  change ((guard (!key.isEmpty) : Option Unit) >>= fun _ =>
    match remaining.drop beforeEquals.length with
    | '=' :: rhs => some ⟨String.ofList key,lead.length,
        lead.length + key.length + beforeEquals.length + 1 + (rhs.takeWhile hspace).length,
        rhs.drop (rhs.takeWhile hspace).length⟩
    | _ => none) = some p at found
  by_cases empty : key.isEmpty = false
  · simp only [guard,empty,Bool.not_false,↓reduceIte,Bind.bind,Option.bind_some,pure] at found
    split at found
    next rhs equals =>
      obtain rfl := (Option.some.inj found).symm
      have first : raw.toList = lead ++ start := (splitPrefix hspace _).symm
      have second : start = key ++ remaining := (splitPrefix bareChar _).symm
      have third : remaining = beforeEquals ++ ('=' :: rhs) := by
        calc
          remaining = beforeEquals ++ remaining.drop beforeEquals.length := (splitPrefix hspace _).symm
          _ = _ := by rw [equals]
      have fourth : rhs = rhs.takeWhile hspace ++ rhs.drop (rhs.takeWhile hspace).length :=
        (splitPrefix hspace _).symm
      refine ⟨lead,key,beforeEquals,rhs.takeWhile hspace,?_,List.all_takeWhile,List.all_takeWhile,
        empty,List.all_takeWhile,List.all_takeWhile,rfl,rfl,rfl⟩
      simp only [List.append_assoc,List.singleton_append]
      calc
        raw.toList = lead ++ (key ++ (beforeEquals ++ '=' :: rhs)) := by rw [first,second,third]
        _ = _ := congrArg (fun tail => lead ++ (key ++ (beforeEquals ++ '=' :: tail))) fourth
    next => contradiction
  · have nonempty : key.isEmpty = true := by cases h : key.isEmpty <;> simp_all
    simp [guard,nonempty] at found

inductive RowOf (raw : String) : Row → Prop where
  | idle : ConfigDocument.Row raw [] → RowOf raw .idle
  | assignment {p v} : ConfigDocument.Row raw [(p.key,v)] → slot raw = some p →
      RowOf raw (.assignment p (valueWidth p) v)
  | malformed {p} : ConfigDocument.clean raw = true → (∀ fields, ¬ ConfigDocument.Row raw fields) →
      slot raw = some p → missingOrAt p.valueSuffix = true → RowOf raw (.malformed p)

theorem readRow_iff {raw : String} {row : Row} :
    readRow raw = some row ↔ RowOf raw row := by
  constructor
  · intro ok
    have parsed := readRow_entries ok
    cases row with
    | idle => exact .idle ((ConfigDocument.readLine_iff ..).mp parsed)
    | assignment p width v =>
      change ConfigDocument.readLine raw = some [(p.key,v)] at parsed
      simp only [readRow,parsed] at ok
      obtain ⟨q,qslot,rest⟩ := Option.bind_eq_some_iff.mp ok
      by_cases same : q.key = p.key
      · simp [guard,same] at rest
        obtain ⟨rfl,rfl⟩ := rest
        exact .assignment ((ConfigDocument.readLine_iff ..).mp parsed) qslot
      · simp [guard,same] at rest
    | malformed p =>
      change ConfigDocument.readLine raw = none at parsed
      by_cases clean : ConfigDocument.clean raw = true
      · simp only [readRow,parsed,guard,clean,↓reduceIte,Bind.bind,Option.bind_some,pure] at ok
        obtain ⟨q,qslot,rest⟩ := Option.bind_eq_some_iff.mp ok
        by_cases bad : missingOrAt q.valueSuffix = true
        · simp [bad] at rest
          subst q
          refine .malformed clean (fun fields valid => ?_) qslot bad
          rw [((ConfigDocument.readLine_iff raw fields).mpr valid)] at parsed
          contradiction
        · simp [bad] at rest
      · simp [readRow,parsed,guard,clean] at ok
  · intro input
    cases input with
    | idle valid => simp [readRow,(ConfigDocument.readLine_iff ..).mpr valid,pure]
    | assignment valid location =>
      simp [readRow,(ConfigDocument.readLine_iff ..).mpr valid,location,Bind.bind,guard,pure]
    | malformed clean bad location missing =>
      have no : ConfigDocument.readLine raw = none := by
        cases h : ConfigDocument.readLine raw with
        | none => rfl
        | some fields => exact absurd ((ConfigDocument.readLine_iff ..).mp h) (bad fields)
      simp [readRow,no,clean,location,missing,guard,Bind.bind,pure]

inductive Document : List String → List Line → Prop where
  | empty : Document [] []
  | line {raw row rest lines} : RowOf raw row → Document rest lines →
      Document (raw :: rest) (⟨raw,row⟩ :: lines)

theorem readLines_iff {raw : List String} {lines : List Line} :
    readLines raw = some lines ↔ Document raw lines := by
  constructor
  · intro ok
    induction raw generalizing lines with
    | nil =>
      have same : lines = [] := by simpa [readLines,eq_comm] using ok
      subst lines
      exact .empty
    | cons first rest ih =>
      rw [readLines] at ok
      obtain ⟨row,read,after⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ls,tail,same⟩ := Option.bind_eq_some_iff.mp after
      change some (⟨first,row⟩ :: ls) = some lines at same
      obtain rfl := (Option.some.inj same).symm
      exact .line (readRow_iff.mp read) (ih tail)
  · intro h
    induction h with
    | empty => rfl
    | line first _ tail => simp [readLines,readRow_iff.mpr first,tail]

/-- The root parse stops at the first bad value or repeated key, in document order. -/
inductive RootParse : Nat → List String → List Line → Option Issue → Prop where
  | done {n seen} : RootParse n seen [] none
  | blank {n seen raw rest result} : RootParse (n + 1) seen rest result →
      RootParse n seen (⟨raw,.idle⟩ :: rest) result
  | value {n seen raw p rest} :
      RootParse n seen (⟨raw,.malformed p⟩ :: rest) (some (valueStart n raw p rest))
  | repeated {n seen raw p width v rest} : p.key ∈ seen →
      RootParse n seen (⟨raw,.assignment p width v⟩ :: rest) (some (duplicate n raw p))
  | newKey {n seen raw p width v rest result} : p.key ∉ seen →
      RootParse (n + 1) (p.key :: seen) rest result →
      RootParse n seen (⟨raw,.assignment p width v⟩ :: rest) result

theorem structural_iff {n seen lines result} :
    structural n seen lines = result ↔ RootParse n seen lines result := by
  constructor
  · rintro rfl
    induction lines generalizing n seen with
    | nil => exact .done
    | cons first rest ih =>
      obtain ⟨raw,row⟩ := first
      cases row with
      | idle => exact .blank ih
      | malformed p => exact .value
      | assignment p width v =>
        by_cases found : p.key ∈ seen
        · simpa [structural,found] using (RootParse.repeated (n := n)
            (raw := raw) (width := width) (v := v) (rest := rest) found)
        · simpa [structural,found] using (RootParse.newKey (n := n)
            (raw := raw) (width := width) (v := v) found ih)
  · intro h
    induction h with
    | done => rfl
    | blank _ ih => exact ih
    | value => rfl
    | repeated found => simp [structural,found]
    | newKey found _ ih => simp [structural,found,ih]

/-- A field diagnostic has a prefix of successful Serde-style stores. -/
inductive FieldStop : Nat → RegexConfig.Config → List Line → Issue → Prop where
  | blank {n cfg raw rest issue} : FieldStop (n + 1) cfg rest issue →
      FieldStop n cfg (⟨raw,.idle⟩ :: rest) issue
  | rejected {n cfg raw p width v rest e} : RegexConfig.fileField wordMax p.key v cfg = .error e →
      FieldStop n cfg (⟨raw,.assignment p width v⟩ :: rest) (fieldIssue n raw p width v e)
  | stored {n cfg raw p width v rest next issue} : RegexConfig.fileField wordMax p.key v cfg = .ok next →
      FieldStop (n + 1) next rest issue →
      FieldStop n cfg (⟨raw,.assignment p width v⟩ :: rest) issue

theorem visitor_iff {n cfg lines issue} :
    visitor n cfg lines = some issue ↔ FieldStop n cfg lines issue := by
  constructor
  · intro h
    induction lines generalizing n cfg with
    | nil => simp [visitor] at h
    | cons first rest ih =>
      obtain ⟨raw,row⟩ := first
      cases row with
      | idle => exact .blank (ih h)
      | malformed _ => simp [visitor] at h
      | assignment p width v =>
        cases store : RegexConfig.fileField wordMax p.key v cfg with
        | error e =>
          have same : fieldIssue n raw p width v e = issue := by simpa [visitor,store] using h
          subst issue
          exact .rejected store
        | ok next => exact .stored store (ih (by simpa [visitor,store] using h))
  · intro h
    induction h with
    | blank _ ih => exact ih
    | rejected failed => simp [visitor,failed]
    | stored ok _ ih => simp [visitor,ok,ih]

def Diagnosed (bytes : ByteArray) (issue : Issue) : Prop :=
  ∃ (contents : String) (lines : List Line), bytes = contents.toUTF8 ∧ (contents.splitOn "\n").length ≤ 256 ∧
    Document (contents.splitOn "\n") lines ∧
    (RootParse 1 [] lines (some issue) ∨
      RootParse 1 [] lines none ∧ FieldStop 1 RegexConfig.defaults lines issue)

theorem recognize_iff {bytes : ByteArray} {issue : Issue} :
    recognize bytes = some issue ↔ Diagnosed bytes issue := by
  constructor
  · intro found
    unfold recognize at found
    obtain ⟨contents,utf,decoded⟩ := Option.bind_eq_some_iff.mp found
    by_cases fits : (contents.splitOn "\n").length ≤ 256
    · simp only [textIssue,guard,fits,↓reduceIte,Bind.bind,Option.bind_some,pure] at decoded
      obtain ⟨lines,read,selected⟩ := Option.bind_eq_some_iff.mp decoded
      refine ⟨contents,lines,(MatchJSON.utf8_iff ..).mp utf,fits,readLines_iff.mp read,?_⟩
      cases root : structural 1 [] lines with
      | some reason =>
        have same : reason = issue := by simpa [selectIssue,root] using selected
        subst reason
        exact .inl (structural_iff.mp root)
      | none =>
        exact .inr ⟨structural_iff.mp root,visitor_iff.mp (by simpa [selectIssue,root] using selected)⟩
    · simp [textIssue,guard,fits] at decoded
  · rintro ⟨contents,lines,rfl,fits,read,selected⟩
    have utf := (MatchJSON.utf8_iff contents.toUTF8 contents).mpr rfl
    simp only [recognize,utf,textIssue,guard,fits,↓reduceIte,Bind.bind,Option.bind_some,pure,
      readLines_iff.mpr read,selectIssue]
    rcases selected with first | ⟨done,fail⟩
    · simp [structural_iff.mpr first]
    · simp [structural_iff.mpr done,visitor_iff.mpr fail]

theorem diagnostic_iff {path text : String} {bytes : ByteArray} :
    diagnostic path bytes = some text ↔
      ∃ issue, Diagnosed bytes issue ∧ frame path (render issue) = text := by
  simp [diagnostic,body,Option.map_map,Option.map_eq_some_iff,recognize_iff,Function.comp_def]

end RegexRel.SourceRelation.Checked.TomlFailure

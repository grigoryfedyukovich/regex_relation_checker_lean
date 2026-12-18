module

public import RegexRel.MatchText
public import RegexRel.MatchBytes

@[expose] public section

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

abbrev Rows := List Text

def joinRows : Rows → Text
  | [] => []
  | [x] => x
  | x::y::ys => x ++ ('\n' :: joinRows (y::ys))

def emit (xs : Rows) := xs.flatMap (fun x => x ++ ['\n'])

theorem sentinel (xs : Rows) : joinRows (xs ++ [[]]) = emit xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append]
    have h : ∀ ys : Rows, ys ≠ [] → joinRows (x :: ys) = x ++ ('\n' :: joinRows ys) := by
      rintro (_|⟨y,ys⟩) ne
      · contradiction
      · rfl
    rw [h _ (by simp),ih]
    simp [emit]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem emit_append (xs ys : Rows) : emit (xs ++ ys) = emit xs ++ emit ys := by
  simp [emit]

theorem push_row (xs : Rows) (x : Text) :
    emit (xs ++ [x]) = emit xs ++ (x ++ ['\n']) := by
  rw [emit_append]
  simp [emit]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem last_lf (xs : Rows) :
    (emit xs).getLast? = if xs = [] then none else some '\n' := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((a ++ ['\n']) ++ emit xs).getLast? = _
    rw [List.getLast?_append,ih]
    cases xs <;> simp

theorem emit_empty (xs : Rows) : emit xs = [] ↔ xs = [] := by
  constructor
  · intro h
    have e := last_lf xs
    rw [h] at e
    split at e
    · assumption
    · contradiction
  · rintro rfl
    rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem emit_length (xs : Rows) : (emit xs).length = xs.flatten.length + xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((a ++ ['\n']) ++ emit xs).length = _
    simp only [List.length_append,List.length_cons,List.length_nil,List.flatten_cons,ih]
    omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem utf_cat (a b : Text) : utf (a ++ b) = utf a ++ utf b := by
  simp only [utf,String.toByteArray_ofList,List.utf8Encode_append]

theorem line_push (a : Text) : utf (a ++ ['\n']) = (utf a).push 10 := by
  have e : utf ['\n'] = ([10] : List UInt8).toByteArray := by decide +kernel
  rw [utf_cat,e,ByteArray.append_toByteArray_singleton]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def writeRows (xs : Rows) (buf : ByteArray) :=
  xs.foldl (fun acc row => (acc ++ utf row).push 10) buf

theorem write_exact (xs : Rows) (buf : ByteArray) :
    writeRows xs buf = buf ++ utf (emit xs) := by
  induction xs generalizing buf with
  | nil =>
    have e : utf (emit []) = ByteArray.empty := by decide +kernel
    rw [e,ByteArray.append_empty]
    rfl
  | cons a xs ih =>
    change writeRows xs ((buf ++ utf a).push 10) = buf ++ utf ((a ++ ['\n']) ++ emit xs)
    rw [ih,utf_cat,line_push,← ByteArray.append_assoc,← ByteArray.append_toByteArray_singleton,
      ← ByteArray.append_toByteArray_singleton,ByteArray.append_assoc (a := buf) (b := utf a)]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def weight : Rows → Nat
  | [] => 0
  | x :: xs => (utf x).size + 1 + weight xs

theorem weight_exact (xs : Rows) : (utf (emit xs)).size = weight xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (utf ((x ++ ['\n']) ++ emit xs)).size = _
    rw [utf_cat,line_push,ByteArray.size_append,ByteArray.size_push,ih,weight]

theorem buffer_size (xs : Rows) (buf : ByteArray) :
    (writeRows xs buf).size = buf.size + weight xs := by
  rw [write_exact,ByteArray.size_append,weight_exact]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem weight_add (xs ys : Rows) : weight (xs ++ ys) = weight xs + weight ys := by
  rw [← weight_exact,emit_append,utf_cat,ByteArray.size_append,weight_exact,weight_exact]

theorem intermediate (xs ys : Rows) (buf : ByteArray) (cap : Nat)
    (h : (writeRows (xs ++ ys) buf).size ≤ cap) : (writeRows xs buf).size ≤ cap := by
  rw [buffer_size,weight_add] at h
  rw [buffer_size]
  omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem write_batches (xs ys : Rows) (buf : ByteArray) :
    writeRows (xs ++ ys) buf = writeRows ys (writeRows xs buf) := by
  rw [write_exact,emit_append,utf_cat,write_exact,write_exact,ByteArray.append_assoc]

theorem join_buffer (xs : Rows) :
    writeRows xs ByteArray.empty = utf (joinRows (xs ++ [[]])) := by
  rw [sentinel,write_exact,ByteArray.empty_append]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem decode_rows (xs : Rows) :
    readText (writeRows xs ByteArray.empty) = some (emit xs) := by
  rw [join_buffer,sentinel,text_iff,utf,String.toByteArray_ofList]

theorem utf_valid (xs : Rows) : (writeRows xs ByteArray.empty).IsValidUTF8 := by
  rw [join_buffer,utf,String.toByteArray_ofList]
  exact ByteArray.isValidUTF8_utf8Encode

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def embedded : Rows → Nat
  | [] => 0
  | x::xs => x.count '\n' + embedded xs

theorem breaks (xs : Rows) :
    (emit xs).count '\n' = xs.length + embedded xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x ++ ['\n']) ++ emit xs).count '\n' = _
    rw [List.count_append,List.count_append,ih,embedded,List.length_cons]
    have e : ['\n'].count '\n' = 1 := rfl
    omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def Framed (xs : Rows) := ∀ x ∈ xs, '\n' ∉ x

theorem framed_iff (xs : Rows) : embedded xs = 0 ↔ Framed xs := by
  induction xs with
  | nil => simp [embedded,Framed]
  | cons x xs ih =>
    rw [embedded,Nat.add_eq_zero_iff,ih,List.count_eq_zero]
    simp [Framed]

theorem break_count (xs : Rows) : (emit xs).count '\n' = xs.length ↔ Framed xs := by
  rw [breaks,← framed_iff]
  omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def firstRow : Text → Text × Text
  | [] => ([],[])
  | c::xs => if c = '\n' then ([],xs) else
      let p := firstRow xs
      (c::p.1,p.2)

theorem read_first (x t : Text) (h : '\n' ∉ x) :
    firstRow (x ++ ('\n'::t)) = (x,t) := by
  induction x with
  | nil => simp [firstRow]
  | cons c x ih =>
    have n : c ≠ '\n' := fun e => h (by simp [e])
    rw [List.cons_append,firstRow,ite_eq_right n,ih (fun m => h (List.mem_cons_of_mem _ m))]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem emit_inj {xs ys : Rows} (a : Framed xs) (b : Framed ys)
    (e : emit xs = emit ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact ((emit_empty ys).mp e.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (emit_empty _).mp e
    | cons y ys =>
      have z := congrArg firstRow e
      change firstRow ((x ++ ['\n']) ++ emit xs) = firstRow ((y ++ ['\n']) ++ emit ys) at z
      rw [List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append,
        read_first _ _ (a x (by simp)),read_first _ _ (b y (by simp))] at z
      have k := Prod.mk.inj z
      have z' := ih (fun v m => a v (by simp [m])) (fun v m => b v (by simp [m])) k.2
      rw [k.1,z']

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem split_collision (pre post : Rows) (a b : Text) :
    let x := pre ++ [a ++ ('\n'::b)] ++ post
    let y := pre ++ [a,b] ++ post
    x ≠ y ∧ writeRows x ByteArray.empty = writeRows y ByteArray.empty := by
  constructor
  · intro h
    have z := congrArg List.length h
    simp at z
  · simp only [write_exact,emit_append]
    simp [emit]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def escapeLoop (acc x : Text) := x.foldl (fun a c => a ++ atom c) acc

theorem escape_loop (acc x : Text) : escapeLoop acc x = acc ++ escape x := by
  induction x generalizing acc with
  | nil => simp [escapeLoop,escape]
  | cons c x ih =>
    change escapeLoop (acc ++ atom c) x = acc ++ escape (c::x)
    rw [ih,escape_cons,List.append_assoc]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def serialize (s : String) := escapeLoop [quote] s.toList ++ [quote]

theorem serializer (s : String) : serialize s = quoted s := by
  rw [serialize,escape_loop,List.append_assoc]
  rfl

theorem round_trip (s : String) (t : Text) :
    readQuoted (serialize s ++ t) = some (s,t) := by
  rw [serializer,quoted_inverse]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def witnessRow (s : String) := lit "matched input: " ++ serialize s

theorem witness_single (s : String) : '\n' ∉ witnessRow s := by
  rw [witnessRow,serializer,List.mem_append]
  exact fun h => h.elim (by decide +kernel) (no_linebreak s).1

theorem witness_size (s : String) :
    s.toList.length + 17 ≤ (witnessRow s).length ∧
      (witnessRow s).length ≤ 6 * s.toList.length + 17 := by
  rw [witnessRow,serializer,quoted]
  simp only [List.length_append,List.length_cons,List.length_nil]
  have p : (lit "matched input: ").length = 15 := rfl
  have := escaped_size s.toList
  omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem witness_inj (s t : String) (a b : Text) :
    witnessRow s ++ a = witnessRow t ++ b ↔ s = t ∧ a = b := by
  rw [witnessRow,witnessRow,serializer,serializer,List.append_assoc,List.append_assoc,
    List.append_cancel_left_eq,quoted_split]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def witnessRows (w : Option String) : Rows := w.toList.map witnessRow

theorem witness_framed (w : Option String) : Framed (witnessRows w) := by
  cases w <;> simp [Framed,witnessRows,witness_single]

theorem witness_present (w : Option String) :
    emit (witnessRows w) = [] ↔ w = none := by
  rw [emit_empty]
  cases w <;> simp [witnessRows]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def inputRows (s : Option String) : Rows :=
  s.toList.map (fun x => lit "input: " ++ lit x)

theorem input_breaks (s : String) : embedded (inputRows (some s)) = s.toList.count '\n' := by
  change (lit "input: " ++ lit s).count '\n' + 0 = _
  rw [List.count_append,show (lit "input: ").count '\n' = 0 from rfl,Nat.zero_add]
  rfl

theorem input_framed (s : String) :
    Framed (inputRows (some s)) ↔ '\n' ∉ s.toList := by
  rw [← framed_iff,input_breaks,List.count_eq_zero]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def locationRow (loc : Location) :=
  lit "location: bytes " ++ lit (toString loc.start) ++ lit ".." ++ lit (toString loc.stop)

theorem location_decimal (loc : Location) :
    locationRow loc = lit "location: bytes " ++ dec loc.start ++ lit ".." ++ dec loc.stop := by
  rw [locationRow,decimal_text,decimal_text]

theorem number_single (n : Nat) : '\n' ∉ dec n := by
  intro h
  have k := (digits n).2 _ h
  contradiction

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def errorRows : Option (Location × Option String) → Rows
  | none => []
  | some (loc,tip) => locationRow loc :: tip.toList.map (fun s => lit "hint: " ++ lit s)

theorem error_count (err : Option (Location × Option String)) :
    (errorRows err).length = match err with
      | none => 0
      | some (_,none) => 1
      | some (_,some _) => 2 := by
  cases err with
  | none => rfl
  | some k => obtain ⟨loc,opt⟩ := k; cases opt <;> rfl

theorem error_empty (err : Option (Location × Option String)) :
    errorRows err = [] ↔ err = none := by
  cases err <;> simp [errorRows]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

structure Diagnostic where
  message : Text
  input : Option String
  error : Option (Location × Option String)

def showDiagnostic (v : Status) := v == .unknown || v == .unsupported || v == .no

def diagnosticRows (v : Status) (d : Diagnostic) : Rows :=
  if showDiagnostic v then
    (lit "reason: " ++ d.message) :: (inputRows d.input ++ errorRows d.error)
  else []

theorem diagnostic_test (v : Status) : showDiagnostic v = true ↔ v ≠ .yes := by
  cases v <;> decide

theorem diagnostic_hidden (v : Status) (d : Diagnostic) :
    diagnosticRows v d = [] ↔ v = .yes := by
  cases v <;> simp [diagnosticRows,showDiagnostic]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem diagnostic_order (v : Status) (d : Diagnostic) (h : v ≠ .yes) :
    emit (diagnosticRows v d) =
      (lit "reason: " ++ d.message) ++
        ('\n' :: (emit (inputRows d.input) ++ emit (errorRows d.error))) := by
  rw [diagnosticRows,ite_eq_left ((diagnostic_test v).mpr h)]
  change ((_ ++ ['\n']) ++ emit (inputRows d.input ++ errorRows d.error)) = _
  rw [emit_append,List.append_assoc,List.singleton_append]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

structure CoreFields where
  verdict : Status
  witness : Option String
  diag : Diagnostic

def normalFields : Decision → CoreFields
  | .yes s => ⟨.yes,some s,⟨lit "input belongs to the language",none,none⟩⟩
  | .no s => ⟨.no,none,⟨lit "input does not belong to the language",some s,none⟩⟩
  | .unknown b => ⟨.unknown,none,⟨reason b,none,none⟩⟩

theorem normal_shape (x : Decision) :
    (normalFields x).verdict = statusOf x ∧
    ((normalFields x).witness.isSome = true ↔ statusOf x = .yes) ∧
    ((normalFields x).diag.input.isSome = true ↔ statusOf x = .no) ∧
    (normalFields x).diag.error = none := by
  cases x <;> simp [normalFields,statusOf]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def issueFields (e : Issue) : CoreFields :=
  ⟨.unsupported,none,⟨lit e.message,some "regex",some (e.loc,some (hint e.tip))⟩⟩

def fields : Reply → CoreFields
  | .normal x => normalFields x.pre.d
  | .declined e => issueFields e.issue

theorem fields_verdict (v : Reply) : (fields v).verdict = status v := by
  cases v with
  | normal x => exact (normal_shape x.pre.d).1
  | declined _ => rfl

theorem fields_error (v : Reply) :
    (fields v).diag.error.isSome = true ↔ status v = .unsupported := by
  cases v with
  | declined => exact iff_of_true rfl rfl
  | normal x =>
    rw [fields,(normal_shape x.pre.d).2.2.2,status]
    cases x.pre.d <;> simp [statusOf]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem witness_test (v : Reply) :
    (fields v).witness.isSome = true ↔ status v = .yes := by
  cases v with
  | normal x => exact (normal_shape x.pre.d).2.1
  | declined => exact iff_of_false (by intro h; contradiction) (by intro h; contradiction)

theorem exclusive (v : Reply) :
    witnessRows (fields v).witness = [] ↔
      diagnosticRows (fields v).verdict (fields v).diag ≠ [] := by
  rw [Ne,diagnostic_hidden,fields_verdict,← witness_test]
  cases (fields v).witness <;> simp [witnessRows]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def verdictRow : Status → Text
  | .yes => lit "YES"
  | .no => lit "NO"
  | .unknown => lit "UNKNOWN"
  | .unsupported => lit "UNSUPPORTED"

theorem verdict_single (s : Status) : '\n' ∉ verdictRow s := by cases s <;> decide +kernel

theorem verdict_distinct (s t : Status) : verdictRow s = verdictRow t ↔ s = t := by
  cases s <;> cases t <;> decide +kernel

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def coreRows (f : CoreFields) : Rows :=
  ([verdictRow f.verdict] ++ witnessRows f.witness) ++ diagnosticRows f.verdict f.diag

theorem header_read (f : CoreFields) (extra : Rows) :
    firstRow (emit (coreRows f ++ extra)) =
      (verdictRow f.verdict,emit ((witnessRows f.witness ++ diagnosticRows f.verdict f.diag) ++ extra)) := by
  rw [coreRows,List.append_assoc [verdictRow f.verdict]]
  change firstRow ((verdictRow f.verdict ++ ['\n']) ++ emit _) = _
  rw [List.append_assoc,List.singleton_append,read_first _ _ (verdict_single _)]
  rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem yes_rows (s : String) :
    coreRows (normalFields (.yes s)) = [lit "YES",witnessRow s] := by rfl

theorem yes_emit (s : String) :
    emit (coreRows (normalFields (.yes s))) = yesLead ++ (quoted s ++ ['\n']) := by
  rw [yes_rows,witnessRow,serializer]
  simp only [emit,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
    List.singleton_append]
  rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem no_rows (s : String) :
    coreRows (normalFields (.no s)) =
      [lit "NO",lit "reason: input does not belong to the language",lit "input: " ++ lit s] := by
  rfl

theorem no_emit (s : String) :
    emit (coreRows (normalFields (.no s))) = noLead ++ (lit s ++ ['\n']) := by
  rw [no_rows]
  simp only [emit,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
    List.singleton_append]
  rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem stop_emit (b : Bool) :
    emit (coreRows (normalFields (.unknown b))) = stopLead ++ (reason b ++ ['\n']) := by
  change emit [lit "UNKNOWN",lit "reason: " ++ reason b] = _
  simp only [emit,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
    List.singleton_append]
  rfl

theorem stop_unique (a b : Bool) :
    emit (coreRows (normalFields (.unknown a))) =
      emit (coreRows (normalFields (.unknown b))) ↔ a = b := by
  rw [stop_emit,stop_emit,List.append_cancel_left_eq]
  exact (reasons a b [] []).trans (and_iff_left rfl)

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem issue_rows (e : Issue) :
    coreRows (issueFields e) =
      [lit "UNSUPPORTED",lit "reason: " ++ lit e.message,lit "input: regex",
        locationRow e.loc,lit "hint: " ++ lit (hint e.tip)] := by rfl

theorem issue_emit (e : Issue) :
    emit (coreRows (issueFields e)) = rejectLead ++ ((lit e.message ++ issueTail e) ++ ['\n']) := by
  rw [issue_rows,location_decimal]
  simp only [issueTail,emit,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc,List.singleton_append]
  rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem core_emit (v : Reply) : emit (coreRows (fields v)) = body v ++ ['\n'] := by
  rw [body,List.append_assoc]
  cases v with
  | declined e => exact issue_emit e.issue
  | normal x =>
    rw [fields,MatchText.payload,status]
    cases x.pre.d with
    | yes s => exact yes_emit s
    | no s => exact no_emit s
    | unknown b => exact stop_emit b

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def rowCount : Status → Nat
  | .yes | .unknown => 2
  | .no => 3
  | .unsupported => 5

theorem core_count (v : Reply) : (coreRows (fields v)).length = rowCount (status v) := by
  cases v with
  | declined => rfl
  | normal x =>
    rw [fields,status]
    cases x.pre.d <;> rfl

theorem core_nonempty (v : Reply) : coreRows (fields v) ≠ [] := by
  intro h
  have k := core_count v
  rw [h] at k
  generalize status v = s at k
  cases s <;> contradiction

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem negative_breaks (s : String) :
    embedded (coreRows (normalFields (.no s))) = s.toList.count '\n' := by
  rw [no_rows,embedded,embedded]
  change 0 + (0 + embedded (inputRows (some s))) = _
  rw [input_breaks,Nat.zero_add,Nat.zero_add]

theorem negative_framed (s : String) :
    Framed (coreRows (normalFields (.no s))) ↔ '\n' ∉ s.toList := by
  rw [← framed_iff,negative_breaks,List.count_eq_zero]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem yes_breaks (s : String) : (emit (coreRows (normalFields (.yes s)))).count '\n' = 2 := by
  rw [yes_rows]
  have f : Framed [lit "YES",witnessRow s] := by
    simp only [Framed,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · decide +kernel
    · exact witness_single s
  exact (break_count _).mpr f

theorem stop_breaks (b : Bool) :
    (emit (coreRows (normalFields (.unknown b)))).count '\n' = 2 := by
  cases b <;> decide +kernel

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem location_single (loc : Location) : '\n' ∉ locationRow loc := by
  have a : '\n' ∉ lit "location: bytes " := by decide +kernel
  have b : '\n' ∉ lit ".." := by decide +kernel
  simp only [location_decimal,List.mem_append,a,b,number_single,or_self,not_false_eq_true]

theorem hint_single (tip : Tip) : '\n' ∉ lit (hint tip) := by cases tip <;> decide +kernel

theorem issue_framed (e : Issue) :
    Framed (coreRows (issueFields e)) ↔ '\n' ∉ lit e.message := by
  have a : '\n' ∉ lit "UNSUPPORTED" := by decide +kernel
  have b : '\n' ∉ lit "reason: " := by decide +kernel
  have c : '\n' ∉ lit "input: regex" := by decide +kernel
  have d : '\n' ∉ lit "hint: " := by decide +kernel
  simp [Framed,issue_rows,a,b,c,d,location_single,hint_single]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

structure StatsFields where
  left : Nat
  right : Option Nat
  visited : Nat
  cap : Nat
  generated : Nat
  timeout : Nat
  orientation : Option Text

def figures (s : StatsFields) : Figures :=
  ⟨⟨s.left,s.visited,s.generated⟩,s.cap,s.timeout⟩

def statistics : Reply → StatsFields
  | .normal x =>
    let c := x.pre.counters
    let m := x.pre.settings
    ⟨c.left,none,c.visited,m.cap,c.generated,m.timeout,none⟩
  | .declined e => ⟨0,none,0,e.config.cap,0,e.config.timeout,none⟩

theorem projection (v : Reply) :
    figures (statistics v) = (metrics v).1 ∧
    (statistics v).right = none ∧ (statistics v).orientation = none := by
  cases v <;> exact ⟨rfl,rfl,rfl⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def rightText (n : Option Nat) := (n.map (fun a => lit (toString a))).getD (lit "-")

theorem dash (n : Option Nat) : rightText n = lit "-" ↔ n = none := by
  cases n with
  | none => exact iff_of_true rfl rfl
  | some n =>
    refine iff_of_false ?_ (by simp)
    intro e
    change lit (toString n) = lit "-" at e
    rw [decimal_text] at e
    have k := (digits n).2 '-'
    rw [e] at k
    have := k (by decide +kernel)
    contradiction

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def stateRow (s : StatsFields) :=
  lit "states: left=" ++ lit (toString s.left) ++ lit ", right=" ++ rightText s.right ++
  lit ", product=" ++ lit (toString s.visited) ++ lit " / " ++ lit (toString s.cap) ++
  lit "; transitions=" ++ lit (toString s.generated) ++ lit "; timeout=" ++
  lit (toString s.timeout) ++ lit " ms"

theorem state_eq (s : StatsFields) (e : s.right = none) :
    stateRow s = states (figures s) := by
  simp only [stateRow,decimal_text,(dash s.right).mpr e,states,figures,List.append_assoc]
  rfl

theorem state_reply (v : Reply) : stateRow (statistics v) = states (metrics v).1 := by
  rw [state_eq _ (projection v).2.1,(projection v).1]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem read_stats (v : Reply) (rest : Text) :
    stateForm.read (stateRow (statistics v) ++ rest) = some ((metrics v).1,rest) := by
  rw [state_reply,states_inverse]

theorem stats_equal (v w : Reply) :
    stateRow (statistics v) = stateRow (statistics w) ↔ (metrics v).1 = (metrics w).1 := by
  rw [state_reply,state_reply]
  exact ⟨fun e => (states_unique (congrArg (fun x : Text => x ++ []) e)).1,congrArg states⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def statsRows (s : StatsFields) : Rows :=
  [stateRow s] ++ s.orientation.toList ++ [slot]

theorem no_orientation (s : StatsFields) : (statsRows s).length = 2 ↔ s.orientation = none := by
  cases h : s.orientation <;> simp [statsRows,h]

theorem stats_rows (v : Reply) : statsRows (statistics v) = [states (metrics v).1,slot] := by
  rw [statsRows,(projection v).2.2,state_reply]
  rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def enabled (f : Bool) (s : Status) := f || s == .unknown

def footer (f : Bool) (v : Reply) : Rows :=
  if enabled f (fields v).verdict then statsRows (statistics v) else []

theorem enabled_eq (f : Bool) (v : Reply) : enabled f (fields v).verdict = verbose f v := by
  rw [fields_verdict]
  rfl

theorem footer_present (f : Bool) (v : Reply) :
    footer f v ≠ [] ↔ f = true ∨ ∃ x b, v = .normal x ∧ x.pre.d = .unknown b := by
  rw [← forced,footer,enabled_eq,stats_rows]
  cases verbose f v <;> simp

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem footer_count (f : Bool) (v : Reply) :
    (footer f v).length = if verbose f v then 2 else 0 := by
  rw [footer,enabled_eq,stats_rows]
  split <;> rfl

theorem footer_framed (f : Bool) (v : Reply) : Framed (footer f v) := by
  rw [footer,enabled_eq,stats_rows]
  split
  · simp only [Framed,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact state_line _
    · exact no_lf
  · simp [Framed]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem emit_footer (f : Bool) (v : Reply) :
    emit (footer f v) =
      if verbose f v then states (metrics v).1 ++ ('\n' :: (slot ++ ['\n'])) else [] := by
  rw [footer,enabled_eq,stats_rows]
  split
  · simp [emit,List.append_assoc]
  · rfl

theorem footer_cost (f : Bool) (v : Reply) (h : verbose f v = true) :
    weight (footer f v) = (utf (states (metrics v).1)).size + (utf slot).size + 2 := by
  rw [footer,enabled_eq,h,stats_rows]
  simp only [↓reduceIte,weight]
  omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def rows (f : Bool) (v : Reply) := coreRows (fields v) ++ footer f v

def draft (f : Bool) (v : Reply) := rows f v ++ [[]]

theorem pushed (f : Bool) (v : Reply) :
    (draft f v).length = rowCount (status v) + (if verbose f v then 2 else 0) + 1 := by
  rw [draft,rows,List.length_append,List.length_append,core_count,footer_count]
  rfl

theorem bounds (f : Bool) (v : Reply) : 3 ≤ (draft f v).length ∧ (draft f v).length ≤ 8 := by
  rw [pushed]
  cases status v <;> cases verbose f v <;> decide

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem row_breaks (f : Bool) (v : Reply) :
    (emit (rows f v)).count '\n' =
      (rows f v).length + embedded (coreRows (fields v)) := by
  rw [rows,emit_append,List.count_append,breaks,(break_count ..).mpr (footer_framed f v),
    List.length_append]
  omega

theorem rows_framed (f : Bool) (v : Reply) :
    Framed (rows f v) ↔ Framed (coreRows (fields v)) := by
  rw [← break_count,row_breaks,← framed_iff]
  omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem row_text (f : Bool) (v : Reply) : emit (rows f v) = beforeTiming f v := by
  rw [rows,emit_append,core_emit,emit_footer,beforeTiming]
  cases h : verbose f v <;> simp [List.append_assoc]

theorem render_text (f : Bool) (v : Reply) :
    joinRows (draft f v) = beforeTiming f v := by
  rw [draft,sentinel,row_text]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def buffer (f : Bool) (v : Reply) := writeRows (rows f v) ByteArray.empty

theorem buffer_eq (f : Bool) (v : Reply) : buffer f v = utf (beforeTiming f v) := by
  rw [buffer,join_buffer,← draft,render_text]

theorem buffer_read (f : Bool) (v : Reply) :
    readText (buffer f v) = some (joinRows (draft f v)) := by
  rw [buffer,decode_rows,draft,sentinel]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem classify_before (f : Bool) (v : Reply) : classify (beforeTiming f v) = some (status v) := by
  rw [beforeTiming,body]
  split <;> simp only [List.append_assoc,classify_lead]

theorem buffer_verdict (f : Bool) (v : Reply) :
    verdictOf (buffer f v) = some (status v) := by
  rw [verdictOf,buffer_read,render_text,Option.bind_some,classify_before]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem separate {f g : Bool} {v w : Reply} (h : buffer f v = buffer g w) :
    status v = status w := by
  have e := congrArg verdictOf h
  rw [buffer_verdict,buffer_verdict] at e
  exact Option.some.inj e

theorem buffer_nonempty (f : Bool) (v : Reply) : buffer f v ≠ ByteArray.empty := by
  rw [buffer_eq,Ne,MatchCLI.utf_empty,← row_text,emit_empty,rows]
  exact fun h => core_nonempty v (List.append_eq_nil_iff.mp h).1

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem compact_buffer {f : Bool} {v : Reply} (h : verbose f v = false) :
    buffer f v = utf (body v ++ ['\n']) := by
  rw [buffer_eq,beforeTiming,h]
  rfl

theorem recover_compact {f g : Bool} {x y : Document}
    (a : verbose f (.normal x) = false) (b : verbose g (.normal y) = false) :
    buffer f (.normal x) = buffer g (.normal y) ↔ x.pre.d = y.pre.d := by
  constructor
  · intro h
    have s := separate h
    rw [compact_buffer a,compact_buffer b,utf_inj,List.append_cancel_right_eq] at h
    exact detail_inj s ((body_same_status s).mp h)
  · intro h
    rw [compact_buffer a,compact_buffer b]
    simp only [body,status,MatchText.payload,h]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem visible {f g : Bool} {v w : Reply} (a : verbose f v = true) (b : verbose g w = true) :
    buffer f v = buffer g w ↔ body v = body w ∧ (metrics v).1 = (metrics w).1 := by
  rw [buffer_eq,buffer_eq,utf_inj,beforeTiming,beforeTiming,a,b]
  simp only [↓reduceIte,List.append_cancel_right_eq]
  constructor
  · intro h
    obtain ⟨u,e⟩ := split_last (a := body v) (b := body w) (show Line (states (metrics v).1) from state_line _)
      (show Line (states (metrics w).1) from state_line _) (by
        apply List.append_cancel_right (bs := ['\n'])
        simpa [List.append_assoc] using h)
    exact ⟨u,(states_unique (congrArg (fun x : Text => x ++ []) e)).1⟩
  · rintro ⟨u,e⟩
    rw [u,e]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem sample_buffer (d e : Decision) (m n : Metrics) :
    buffer true (.normal (sample d m)) = buffer true (.normal (sample e n)) ↔
      d = e ∧ m.1 = n.1 := by
  have eq := visible (f := true) (g := true) (v := .normal (sample d m))
    (w := .normal (sample e n)) rfl rfl
  constructor
  · intro h
    have s := separate h
    obtain ⟨a,b⟩ := eq.mp h
    exact ⟨detail_inj s ((body_same_status s).mp a),b⟩
  · rintro ⟨rfl,b⟩
    exact eq.mpr ⟨rfl,b⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem same_flag (v : Reply) : buffer false v = buffer true v ↔ status v = .unknown := by
  by_cases h : status v = .unknown
  · simp only [buffer_eq,beforeTiming,verbose,h,beq_self_eq_true,Bool.or_true]
  · refine iff_of_false ?_ h
    intro e
    have a : verbose false v = false := by simp [verbose,h]
    have b : verbose true v = true := rfl
    rw [buffer_eq,buffer_eq,utf_inj,← row_text,← row_text] at e
    have k := congrArg (List.count '\n') e
    rw [row_breaks,row_breaks,rows,rows,List.length_append,List.length_append,footer_count,
      footer_count,a,b] at k
    simp at k

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem flag_visible {v w : Reply} {f g : Bool} (x : Framed (coreRows (fields v)))
    (y : Framed (coreRows (fields w))) (e : buffer f v = buffer g w) :
    verbose f v = verbose g w := by
  have s := separate e
  rw [buffer_eq,buffer_eq,utf_inj,← row_text,← row_text] at e
  have k := congrArg (List.count '\n') e
  rw [(break_count _).mpr ((rows_framed ..).mpr x),
    (break_count _).mpr ((rows_framed ..).mpr y),rows,rows,List.length_append,
    List.length_append,core_count,core_count,footer_count,footer_count,s] at k
  cases a : verbose f v <;> cases b : verbose g w <;> simp [a,b] at k ⊢

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def asInput (s : String) (x : Text) := String.ofList (lit s ++ ('\n' :: x))

theorem as_input (s : String) (x : Text) (m : Metrics) :
    body (.normal (sample (.no (asInput s x)) m)) =
      body (.normal (sample (.no s) m)) ++ ('\n' :: x) := by
  change noLead ++ lit (asInput s x) = (noLead ++ lit s) ++ ('\n' :: x)
  rw [asInput,List.append_assoc]
  simp only [lit,String.toList_ofList]

theorem larger_input (s : String) (x : Text) : asInput s x ≠ s := by
  intro h
  have e := congrArg String.toList h
  have q := congrArg List.length e
  simp [asInput,lit] at q

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem imitate_slot (s : String) (m : Metrics) :
    ∃ t : String, t ≠ s ∧
      buffer false (.normal (sample (.no t) m)) = buffer true (.normal (sample (.no s) m)) := by
  let extra := states m.1 ++ ('\n' :: slot)
  refine ⟨asInput s extra,larger_input s extra,?_⟩
  rw [compact_buffer (by rfl),as_input,buffer_eq,beforeTiming]
  have h : verbose true (.normal (sample (.no s) m)) = true := rfl
  rw [h]
  simp only [↓reduceIte,extra,List.append_assoc,List.cons_append,List.nil_append]
  rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem imitate_original (s : String) (m : Metrics) :
    ∃ t : String, t ≠ s ∧
      render false (.normal (sample (.no t) m)) = render true (.normal (sample (.no s) m)) := by
  obtain ⟨t,h,e⟩ := imitate_slot s m
  rw [buffer_eq,buffer_eq,utf_inj] at e
  exact ⟨t,h,congrArg (finishText m.2.1 m.2.2) e⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem imitate_guard (s : String) (m : Metrics) :
    ∃ t : String, t ≠ s ∧
      guarded false (.normal (sample (.no t) m)) = guarded true (.normal (sample (.no s) m)) := by
  let extra := states m.1 ++ ('\n' :: timing m.2.1 m.2.2)
  refine ⟨asInput s extra,larger_input s extra,?_⟩
  rw [guarded_spec,guarded_spec]
  change body (.normal (sample (.no (asInput s extra)) m)) ++ ['\n'] =
    withStats (body (.normal (sample (.no s) m))) m
  rw [as_input]
  simp [withStats,extra,block,List.append_assoc]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem no_flag_decoder (m : Metrics) (guard : Bool) (read : ByteArray → Bool) :
    ¬ ∀ (s : String) (f : Bool) (b : ByteArray),
      MatchBytes.output guard f (.normal (sample (.no s) m)) = some b → read b = f := by
  intro h
  cases guard with
  | false =>
    obtain ⟨t,_,e⟩ := imitate_original "q" m
    have a := h t false _ (MatchBytes.reference ..)
    have b := h "q" true _ (MatchBytes.reference ..)
    rw [bytes,e] at a
    rw [bytes,a] at b
    contradiction
  | true =>
    obtain ⟨t,_,e⟩ := imitate_guard "q" m
    have a := h t false _ (MatchBytes.repaired ..)
    have b := h "q" true _ (MatchBytes.repaired ..)
    rw [e,b] at a
    contradiction

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def checkedSum (limit : Nat) : Nat → List Nat → Option Nat
  | a, [] => if a < limit then some a else none
  | a, x::xs => if a+x < limit then checkedSum limit (a+x) xs else none

theorem checked_some (limit a : Nat) (xs : List Nat) (n : Nat) :
    checkedSum limit a xs = some n ↔ a + xs.sum = n ∧ n < limit := by
  induction xs generalizing a with
  | nil =>
    rw [checkedSum,List.sum_nil,Nat.add_zero]
    split <;> rename_i h <;> simp <;> omega
  | cons x xs ih =>
    rw [checkedSum,List.sum_cons,← Nat.add_assoc]
    split
    · exact ih _
    · exact iff_of_false (by simp) (by omega)

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem checked_none (limit a : Nat) (xs : List Nat) :
    checkedSum limit a xs = none ↔ limit ≤ a + xs.sum := by
  constructor
  · intro h
    by_cases b : a + xs.sum < limit
    · have e := (checked_some limit a xs _).mpr ⟨rfl,b⟩
      rw [h] at e
      contradiction
    · omega
  · intro h
    cases e : checkedSum limit a xs with
    | none => rfl
    | some n =>
      obtain ⟨k,b⟩ := (checked_some ..).mp e
      omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def durations (p : Phases) (renderMs : Nat) :=
  [p.parse,p.build,p.backend,p.extract,p.validate,renderMs]

theorem durations_sum (p : Phases) (r : Nat) : (durations p r).sum = MatchJSON.sum p r := by
  simp [durations,MatchJSON.sum,Nat.add_assoc]

theorem checked_total (p : Phases) (r : Nat) :
    checkedSum (2^128) 0 (durations p r) =
      if MatchJSON.sum p r < 2^128 then some (MatchJSON.sum p r) else none := by
  split
  · rw [checked_some,durations_sum,Nat.zero_add]
    exact ⟨rfl,by assumption⟩
  · rw [checked_none,durations_sum,Nat.zero_add]
    omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem safe_prefix {xs ys : List Nat} {limit n : Nat}
    (h : checkedSum limit 0 (xs ++ ys) = some n) :
    checkedSum limit 0 xs = some xs.sum ∧ xs.sum ≤ n := by
  rw [checked_some,List.sum_append,Nat.zero_add] at h
  rw [checked_some]
  omega

theorem field_bound {xs ys : List Nat} {limit n k : Nat}
    (h : checkedSum limit 0 (xs ++ k::ys) = some n) : k < limit := by
  rw [checked_some,List.sum_append,List.sum_cons] at h
  omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

structure Stamp where
  phases : Phases
  rendering : Nat
  total : Nat

def refresh (s : Stamp) (r : Nat) :=
  (checkedSum (2^128) 0 (durations s.phases r)).map
    (fun n => {s with rendering := r, total := n})

def fresh (p : Phases) (r : Nat) : Stamp := ⟨p,r,MatchJSON.sum p r⟩

theorem refresh_eq (s : Stamp) (r : Nat) :
    refresh s r = if MatchJSON.sum s.phases r < 2^128 then some (fresh s.phases r) else none := by
  rw [refresh,checked_total]
  split <;> rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem refresh_ok (s : Stamp) (r : Nat) (t : Stamp) :
    refresh s r = some t ↔ Fits128 s.phases r ∧ t = fresh s.phases r := by
  rw [refresh_eq,Fits128]
  split <;> rename_i h <;>
    simp only [h, true_and, false_and, Option.some.injEq, reduceCtorEq, eq_comm]

theorem stale (s t : Stamp) (r : Nat) (p : s.phases = t.phases) :
    refresh s r = refresh t r := by
  rw [refresh_eq,refresh_eq,p]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem repeat_refresh {s t : Stamp} {r : Nat} (h : refresh s r = some t) :
    refresh t t.rendering = some t ∧ ∀ k, refresh t k = refresh s k := by
  have eq := ((refresh_ok ..).mp h).2
  have p : t.phases = s.phases := by rw [eq]; rfl
  have r' : t.rendering = r := by rw [eq]; rfl
  exact ⟨by rw [r',stale _ _ _ p,h],fun k => stale _ _ k p⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem deadline (s : Stamp) (r : Nat) :
    (refresh s r).isSome = true ↔ r < 2^128 - MatchJSON.sum s.phases 0 := by
  rw [refresh_eq]
  split
  · rw [Option.isSome_some]
    exact iff_of_true rfl (by unfold MatchJSON.sum at *; omega)
  · exact iff_of_false (by decide) (by unfold MatchJSON.sum at *; omega)

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def refreshReply (v : Reply) (oldRender oldTotal : Nat) :=
  let m := metrics v
  refresh ⟨m.2.1,oldRender,oldTotal⟩ m.2.2

def finalStamp (v : Reply) := fresh (metrics v).2.1 (metrics v).2.2

theorem refresh_reply (v : Reply) (a b : Nat) :
    refreshReply v a b =
      if elapsed (.result v) < 2^128 then some (finalStamp v) else none := by
  simp only [refreshReply,refresh_eq,elapsed_metrics,finalStamp]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def formatTime (s : Stamp) :=
  let p := s.phases
  lit "timing: parse=" ++ lit (toString p.parse) ++ lit " ms, build=" ++ lit (toString p.build) ++
  lit " ms, backend=" ++ lit (toString p.backend) ++ lit " ms, extract=" ++ lit (toString p.extract) ++
  lit " ms, validate=" ++ lit (toString p.validate) ++ lit " ms, render=" ++ lit (toString s.rendering) ++
  lit " ms, total=" ++ lit (toString s.total) ++ lit " ms"

theorem format_time (p : Phases) (r : Nat) : formatTime (fresh p r) = timing p r := by
  simp only [formatTime,fresh,decimal_text,timing]

theorem parsed_time {s t : Stamp} {r : Nat} (h : refresh s r = some t) :
    parse timeForm (formatTime t) = some (s.phases,r) := by
  rw [((refresh_ok ..).mp h).2,format_time,timing_full]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem format_total (s : Stamp) :
    formatTime s = timing s.phases s.rendering ↔ s.total = MatchJSON.sum s.phases s.rendering := by
  simp only [formatTime,timing,decimal_text,List.append_cancel_right_eq,List.append_cancel_left_eq]
  exact dec_unique ..

theorem stale_display (s : Stamp) (h : s.total ≠ MatchJSON.sum s.phases s.rendering) :
    parse timeForm (formatTime s) ≠ some (s.phases,s.rendering) := by
  rw [Ne,timing_full,format_total]
  exact h

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

inductive Path where
  | bypass
  | miss
  | hit (offset : Nat)
  deriving DecidableEq, Repr

def needle := utf slot

def route (g f : Bool) (v : Reply) : Path :=
  if g && !enabled f (fields v).verdict then .bypass else
    match (MatchBytes.walk (buffer f v) needle (MatchBytes.candidates (buffer f v) needle)).1 with
    | none => .miss
    | some i => .hit i

theorem route_eq (g f : Bool) (v : Reply) :
    route g f v = if g && !verbose f v then .bypass else
      match MatchBytes.rfind (buffer f v) needle with
      | none => .miss
      | some i => .hit i := by
  rw [route,enabled_eq,MatchBytes.walk_scan,MatchBytes.rfind]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem bypass_iff (g f : Bool) (v : Reply) :
    route g f v = .bypass ↔ g = true ∧ f = false ∧ status v ≠ .unknown := by
  rw [route_eq]
  cases MatchBytes.rfind (buffer f v) needle <;> simp [verbose]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem route_hit (g f : Bool) (v : Reply) (i : Nat) :
    route g f v = .hit i ↔
      (g = false ∨ verbose f v = true) ∧ MatchBytes.rfind (buffer f v) needle = some i := by
  rw [route_eq]
  cases g <;> cases verbose f v <;> cases MatchBytes.rfind (buffer f v) needle <;> simp

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem route_miss (g f : Bool) (v : Reply) :
    route g f v = .miss ↔ (g = false ∨ verbose f v = true) ∧ Absent slot (emit (rows f v)) := by
  have e : MatchBytes.rfind (buffer f v) needle = none ↔ Absent slot (emit (rows f v)) := by
    rw [buffer_eq,needle,utf,utf,String.toByteArray_ofList,String.toByteArray_ofList,
      row_text,MatchBytes.utf_none _ _ slot_ne]
  rw [route_eq,← e]
  cases g <;> cases verbose f v <;> cases MatchBytes.rfind (buffer f v) needle <;> simp

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem stats_hit {f : Bool} {v : Reply} (h : verbose f v = true) (g : Bool) :
    route g f v = .hit (weight (coreRows (fields v) ++ [stateRow (statistics v)])) := by
  rw [route_hit]
  refine ⟨.inr h,?_⟩
  rw [← weight_exact,emit_append,core_emit,state_reply]
  rw [buffer_eq,beforeTiming,h,needle]
  simp only [↓reduceIte,emit,List.flatMap_cons,List.flatMap_nil,List.append_nil,utf,
    String.toByteArray_ofList]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    MatchBytes.footer_position (body v ++ ('\n' :: (states (metrics v).1 ++ ['\n'])))

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem endpoints {g f : Bool} {v : Reply} {i : Nat} (e : route g f v = .hit i) :
    i + needle.size ≤ (buffer f v).size ∧
    MatchBytes.safeRange (buffer f v) i (i + needle.size) = true := by
  have k := ((route_hit ..).mp e).2
  refine ⟨((MatchBytes.rfind_some ..).mp k).1.1,
    MatchBytes.search_safe (utf_valid _) ?_ k⟩
  rw [needle,utf,String.toByteArray_ofList]
  exact ByteArray.isValidUTF8_utf8Encode

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def applyPath (x : ByteArray) (s : Stamp) : Path → Option ByteArray
  | .miss | .bypass => some x
  | .hit i =>
    let y := utf (formatTime s)
    MatchBytes.bounded (x.size+y.size) x y i (i+needle.size)

theorem untouched (x : ByteArray) (s : Stamp) (p : Path) (h : ∀ i, p ≠ .hit i) :
    applyPath x s p = some x := by
  cases p with
  | bypass | miss => rfl
  | hit i => exact False.elim (h i rfl)

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem lookup_edit (x : ByteArray) (s : Stamp) :
    applyPath x s (match MatchBytes.rfind x needle with
      | none => .miss
      | some i => .hit i) =
    MatchBytes.executeEdit x needle (utf (formatTime s)) := by
  rw [MatchBytes.executeEdit,MatchBytes.machine,MatchBytes.run_cost,
    ite_eq_left (MatchBytes.walk_bound ..).1,← MatchBytes.rfind]
  cases MatchBytes.rfind x needle with
  | none =>
    simp only [applyPath,ite_eq_left (Nat.le_add_right ..)]
  | some i => rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def finalize (g f : Bool) (v : Reply) (s : Stamp) :=
  applyPath (buffer f v) s (route g f v)

theorem finalize_eq (g f : Bool) (v : Reply) :
    finalize g f v (finalStamp v) = MatchBytes.output g f v := by
  rw [finalize,route_eq,MatchBytes.output]
  simp only [buffer_eq]
  split
  · rfl
  · have e := lookup_edit (utf (beforeTiming f v)) (finalStamp v)
    rw [finalStamp,format_time] at e
    exact e

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def replacement (v : Reply) := utf (formatTime (finalStamp v))

theorem update_range {g f : Bool} {v : Reply} {i : Nat} {b : ByteArray}
    (h : route g f v = .hit i) (e : finalize g f v (finalStamp v) = some b) :
    MatchBytes.replaceRange (buffer f v) (replacement v) i (i+needle.size) = some b := by
  rw [finalize,h,applyPath] at e
  exact ((MatchBytes.bounded_iff ..).mp e).1

theorem update_frame {g f : Bool} {v : Reply} {i : Nat} {b : ByteArray}
    (h : route g f v = .hit i) (e : finalize g f v (finalStamp v) = some b) :
    b.extract 0 i = (buffer f v).extract 0 i ∧
    b.extract (i+(replacement v).size) b.size =
      (buffer f v).extract (i+needle.size) (buffer f v).size :=
  MatchBytes.frames (update_range h e)

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem replacement_ne (v : Reply) : replacement v ≠ needle := by
  rw [Ne,replacement,needle,utf_inj,finalStamp,format_time]
  exact timing_ne _ _

theorem did_edit {g f : Bool} {v : Reply} {b : ByteArray}
    (e : finalize g f v (finalStamp v) = some b) :
    b ≠ buffer f v ↔ ∃ i, route g f v = .hit i := by
  constructor
  · intro ne
    cases h : route g f v with
    | bypass | miss =>
      rw [finalize,h,applyPath] at e
      exact False.elim (ne (Option.some.inj e.symm))
    | hit i => exact ⟨i,rfl⟩
  · rintro ⟨i,h⟩ eq
    have k := (MatchBytes.unchanged (update_range h e)).mp eq
    have a := (MatchBytes.rfind_some ..).mp ((route_hit ..).mp h).2
    exact replacement_ne v (k.trans a.1.2)

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem final_size {g f : Bool} {v : Reply} {b : ByteArray}
    (e : finalize g f v (finalStamp v) = some b) :
    b.size = match route g f v with
      | .hit _ => weight (rows f v) - needle.size + (replacement v).size
      | _ => weight (rows f v) := by
  have z : (buffer f v).size = weight (rows f v) := by
    rw [buffer,buffer_size,ByteArray.size_empty,Nat.zero_add]
  cases h : route g f v with
  | miss | bypass =>
    rw [finalize,h,applyPath] at e
    exact (congrArg ByteArray.size (Option.some.inj e.symm)).trans z
  | hit i =>
    have a := MatchBytes.range_size (update_range h e)
    have c := (endpoints h).1
    change b.size = weight (rows f v) - needle.size + (replacement v).size
    omega

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem update_values {g f : Bool} {v : Reply} {i : Nat} {b : ByteArray}
    (h : route g f v = .hit i) (e : finalize g f v (finalStamp v) = some b) :
    (readText (b.extract i (i+(replacement v).size))).bind (parse timeForm) =
      some ((metrics v).2.1,(metrics v).2.2) := by
  have k := MatchBytes.inserted (update_range h e)
  rw [k.2,replacement,utf,String.toByteArray_ofList,(text_iff ..).mpr rfl,Option.bind_some,
    finalStamp,format_time,timing_full]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

structure Trace where
  entries : Rows
  initial : ByteArray
  stamp : Stamp
  action : Path
  result : ByteArray

def snapshot (g f : Bool) (v : Reply) (b : ByteArray) : Trace :=
  ⟨draft f v,buffer f v,finalStamp v,route g f v,b⟩

def traceRun (g f : Bool) (v : Reply) (oldRender oldTotal : Nat) : Option Trace := do
  let xs := draft f v
  let input := buffer f v
  let t ← refreshReply v oldRender oldTotal
  let action := route g f v
  let dst ← applyPath input t action
  return ⟨xs,input,t,action,dst⟩

theorem trace_run (g f : Bool) (v : Reply) (a b : Nat) :
    traceRun g f v a b =
      if elapsed (.result v) < 2^128 then
        (MatchBytes.output g f v).map (snapshot g f v)
      else none := by
  rw [traceRun,refresh_reply,← finalize_eq]
  split
  · cases h : applyPath (buffer f v) (finalStamp v) (route g f v) <;>
      simp only [Option.bind_eq_bind,Option.bind_some,finalize,h,Option.map_none,Option.map_some] <;> rfl
  · rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem trace_none (g f : Bool) (v : Reply) (a b : Nat) :
    traceRun g f v a b = none ↔ 2^128 ≤ elapsed (.result v) := by
  obtain ⟨y,h,_⟩ := MatchBytes.delivered g f v
  rw [trace_run,h]
  split <;> rename_i h <;> simp <;> omega

theorem trace_exists (g f : Bool) (v : Reply) (a b : Nat) :
    (∃ t, traceRun g f v a b = some t) ↔ FitsTime (.result v) := by
  rw [FitsTime]
  cases h : traceRun g f v a b with
  | none =>
    have := (trace_none ..).mp h
    exact iff_of_false (by simp) (by omega)
  | some t =>
    refine iff_of_true ⟨t,rfl⟩ ?_
    have k := trace_none g f v a b
    rw [h] at k
    exact Nat.lt_of_not_ge (fun e => by have := k.mpr e; contradiction)

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem old_independent (g f : Bool) (v : Reply) (a b c d : Nat) :
    traceRun g f v a b = traceRun g f v c d := by
  rw [trace_run,trace_run]

theorem trace_iff (g f : Bool) (v : Reply) (a b : Nat) (t : Trace) :
    traceRun g f v a b = some t ↔
      FitsTime (.result v) ∧ ∃ y, finalize g f v (finalStamp v) = some y ∧
        snapshot g f v y = t := by
  rw [trace_run,FitsTime,finalize_eq]
  split <;> rename_i h <;> simp only [h,Option.map_eq_some_iff,true_and,false_and,reduceCtorEq]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def SoundTrace (g f : Bool) (v : Reply) (t : Trace) :=
  t.entries = draft f v ∧ readText t.initial = some (joinRows t.entries) ∧
  parse timeForm (formatTime t.stamp) = some ((metrics v).2.1,(metrics v).2.2) ∧
  t.action = route g f v ∧
  (t.result ≠ t.initial ↔ ∃ i, t.action = .hit i) ∧
  t.result.IsValidUTF8 ∧ verdictOf t.result = some (status v)

theorem trace_sound {g f : Bool} {v : Reply} {a b : Nat} {t : Trace}
    (h : traceRun g f v a b = some t) : SoundTrace g f v t := by
  obtain ⟨_,y,e,rfl⟩ := (trace_iff ..).mp h
  obtain ⟨z,k,m,n⟩ := MatchBytes.delivered g f v
  rw [← finalize_eq,e] at k
  cases k
  refine ⟨rfl,buffer_read ..,?_,rfl,did_edit e,m,n⟩
  change parse timeForm (formatTime (finalStamp v)) = _
  rw [finalStamp,format_time,timing_full]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def EditWitness (t : Trace) (i : Nat) :=
  MatchBytes.Hit t.initial needle i ∧
  (∀ j, MatchBytes.Hit t.initial needle j → j ≤ i) ∧
  MatchBytes.safeRange t.initial i (i+needle.size) = true ∧
  let r := utf (formatTime t.stamp)
  t.result.extract 0 i = t.initial.extract 0 i ∧
  t.result.extract (i+r.size) t.result.size = t.initial.extract (i+needle.size) t.initial.size ∧
  (readText (t.result.extract i (i+r.size))).bind (parse timeForm) =
    some (t.stamp.phases,t.stamp.rendering)

theorem edit_witness {g f : Bool} {v : Reply} {a b i : Nat} {t : Trace}
    (h : traceRun g f v a b = some t) (k : t.action = .hit i) : EditWitness t i := by
  obtain ⟨_,y,e,rfl⟩ := (trace_iff ..).mp h
  change route g f v = .hit i at k
  have hit := (MatchBytes.rfind_some ..).mp ((route_hit ..).mp k).2
  have fr := update_frame k e
  exact ⟨hit.1,hit.2,(endpoints k).2,fr.1,fr.2,update_values k e⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def publish (ci : CI) (v : Reply) (t : Trace) : Process :=
  let k := if fails ci.rule (fields v).verdict then UInt8.ofNat ci.value else 0
  ⟨k,t.result,ByteArray.empty⟩

theorem published (ci : CI) (v : Reply) (t : Trace) :
    publish ci v t = report ci (status v) t.result := by
  rw [publish,fields_verdict]
  rfl

theorem policy_check (ci : CI) {g f : Bool} {v : Reply} {t : Trace} (h : SoundTrace g f v t) :
    observeText ci (publish ci v t) = some (.answer (status v)) ∧
    ((publish ci v t).code ≠ 0 ↔ fails ci.rule (status v) = true) := by
  rw [published]
  have e := h.2.2.2.2.2.2
  exact ⟨by simp only [observeText,report,↓reduceIte,e,Option.bind_eq_bind,Option.bind_some],
    exit_failure ci (status v)⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def runLines (g f : Bool) (ci : CI) : Outcome → Option Process
  | .invalid e => some (syntaxProcess e)
  | .result v => (traceRun g f v 0 0).map (publish ci v)

theorem run_lines (g f : Bool) (ci : CI) (o : Outcome) :
    runLines g f ci o = MatchBytes.runBytes g f ci o := by
  cases o with
  | invalid e =>
    rw [runLines,MatchBytes.runBytes,ite_eq_left (show elapsed (.invalid e) < 2 ^ 128 from allowed_syntax e)]
    rfl
  | result v =>
    rw [runLines,trace_run,MatchBytes.runBytes,MatchBytes.transmit]
    split
    · cases MatchBytes.output g f v with
      | none => rfl
      | some b =>
        rw [Option.map_some,Option.map_some,Option.map_some,published]
        rfl
    · rfl

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

def Explained (g f : Bool) (ci : CI) (o : Outcome) (y : Process) : Prop :=
  match o with
  | .invalid e => y = syntaxProcess e
  | .result v => ∃ t, traceRun g f v 0 0 = some t ∧ SoundTrace g f v t ∧
      (∀ i, t.action = .hit i → EditWitness t i) ∧ publish ci v t = y

theorem explained_iff (g f : Bool) (ci : CI) (o : Outcome) (y : Process) :
    runLines g f ci o = some y ↔ Explained g f ci o y := by
  cases o with
  | invalid e => rw [runLines,Explained,Option.some.injEq,eq_comm]
  | result v =>
    rw [runLines,Option.map_eq_some_iff,Explained]
    constructor
    · rintro ⟨t,h,e⟩
      exact ⟨t,h,trace_sound h,fun _ k => edit_witness h k,e⟩
    · rintro ⟨t,h,_,_,e⟩
      exact ⟨t,h,e⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem lines_domain (g f : Bool) (ci : CI) (o : Outcome) :
    (∃ y, Explained g f ci o y) ↔ FitsTime o := by
  cases o with
  | invalid e => exact iff_of_true ⟨_,rfl⟩ (allowed_syntax e)
  | result v =>
    rw [← trace_exists g f v 0 0]
    constructor
    · rintro ⟨y,t,h,_⟩
      exact ⟨t,h⟩
    · rintro ⟨t,h⟩
      exact ⟨_,t,h,trace_sound h,fun _ k => edit_witness h k,rfl⟩

theorem lines_unique {g f : Bool} {ci : CI} {o : Outcome} {x y : Process}
    (a : Explained g f ci o x) (b : Explained g f ci o y) : x = y :=
  Option.some.inj (((explained_iff ..).mpr a).symm.trans ((explained_iff ..).mpr b))

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

theorem explained_view {g f : Bool} {ci : CI} {o : Outcome} {y : Process}
    (h : Explained g f ci o y) :
    y.code = selected ci o ∧ y.err = (deliver ci o).err ∧ observeText ci y = some (view o) := by
  cases o with
  | invalid e =>
    rw [Explained] at h
    subst y
    exact ⟨rfl,rfl,view_inverse f ci (.invalid e)⟩
  | result v =>
    obtain ⟨t,_,s,_,rfl⟩ := h
    refine ⟨?_,?_,(policy_check ci s).1⟩ <;> rw [published] <;> rfl

theorem compare_explanations {ci : CI} {o : Outcome} {f : Bool} {x y : Process}
    (a : Explained false f ci o x) (b : Explained true f ci o y) :
    MatchBytes.sameObservation ci x y ∧ (x ≠ y ↔ MatchBytes.Risk f o) := by
  have ⟨c,d,e⟩ := explained_view a
  have ⟨u,v,w⟩ := explained_view b
  have ok := (lines_domain false f ci o).mp ⟨_,a⟩
  have k := MatchBytes.run_impact f ci o
  rw [← run_lines,← run_lines,(explained_iff ..).mpr a,(explained_iff ..).mpr b,
    eq_true ok,true_and,Ne,Option.some.injEq] at k
  exact ⟨⟨c.trans u.symm,d.trans v.symm,e.trans w.symm⟩,k⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

open RustNfaArena (Resources)
def executeLines (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (g f : Bool) :=
  (ParserSites.prepareAt engine rs dbg ns q m).bind (runLines g f ci)

theorem execution (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (g f : Bool) :
    executeLines engine rs dbg ns q m ci g f = MatchBytes.executeBytes engine rs dbg ns q m ci g f := by
  rw [executeLines,MatchBytes.executeBytes,
    show runLines g f ci = MatchBytes.runBytes g f ci from funext (run_lines g f ci)]

theorem execution_iff (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (g f : Bool) (y : Process) :
    executeLines engine rs dbg ns q m ci g f = some y ↔
      ∃ o, ParserSites.prepareAt engine rs dbg ns q m = some o ∧ Explained g f ci o y := by
  rw [executeLines,Option.bind_eq_some_iff]
  simp only [explained_iff]

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

open RustNfaArena (Resources)
def BoundLines (keys : List ParserSites.Key) (engine : Engine) (rs : Resources) (dbg : Bool)
    (ns : Nat → Nat) (q : Request) (m : Measured) (ci : CI) (g f : Bool) (y : Process) :=
  MatchBytes.BoundBytes keys q ci f y ∧
  ∃ o, ParserSites.prepareAt engine rs dbg ns q m = some o ∧
    (∀ o', ParserSites.prepareAt engine rs dbg ns q m = some o' → o' = o) ∧
    Explained g f ci o y ∧ FitsTime o ∧
    y.code = selected ci o ∧ y.err = (deliver ci o).err ∧ observeText ci y = some (view o)

theorem bound_lines (keys : List ParserSites.Key) (pin : keys = ParserSites.keys)
    (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (g f : Bool) (y : Process)
    (h : executeLines engine rs dbg ns q m ci g f = some y) :
    BoundLines keys engine rs dbg ns q m ci g f y := by
  obtain ⟨o,p,e⟩ := (execution_iff ..).mp h
  rw [execution] at h
  exact ⟨MatchBytes.bound_bytes keys pin _ _ _ _ _ _ _ _ _ _ h,o,p,
    fun _ k => Option.some.inj (k.symm.trans p),e,(lines_domain ..).mp ⟨y,e⟩,explained_view e⟩

end RegexRel.MatchLines

namespace RegexRel.MatchLines

open MatchJSON MatchText MatchCLI

open RustNfaArena (Resources)
open AnalysisFiles (extract pinned)
theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (keys : List ParserSites.Key) (pin : keys = ParserSites.keys)
    (dbg : Bool) (rs : Resources) (q : Request) (clock : Nat → Nat) (room : Admissible rs q) :
    executeLines (Outer.interpret text) = executeLines tableEngine ∧
    (∀ m ci g f y, executeLines tableEngine rs dbg clock q m ci g f = some y →
      BoundLines keys tableEngine rs dbg clock q m ci g f y) ∧
    (∀ m ci f,
      let run := executeLines tableEngine rs dbg clock q m ci
      run false f = executeText tableEngine rs dbg clock q m ci f ∧
      MatchBytes.Aligned ci (run false f) (run true f) ∧
      (run false f ≠ run true f ↔ ∃ v,
        ParserSites.prepareAt tableEngine rs dbg clock q m = some v ∧ FitsTime v ∧
          MatchBytes.Risk f v)) ∧
    (match ParserSites.parse q.policy q.pattern with
    | .error w => ParserSites.Refusal (extract cs ns a t) dbg rs clock q w ∧
        EarlyText rs dbg clock q w
    | .ok z => ParserSites.Acceptance cs ns a t text dbg rs q clock z ∧
        SuccessfulText text rs q dbg clock z) := by
  have h := MatchBytes.contract cs ns a t text ok image keys pin dbg rs q clock room
  refine ⟨congrArg executeLines (listing_engine text image),?_,?_,h.2.2.2⟩
  · intro m ci g f y run
    exact bound_lines keys pin _ _ _ _ _ _ _ _ _ _ run
  · intro m ci f
    dsimp only
    rw [execution,execution]
    exact h.2.2.1 m ci f

end RegexRel.MatchLines

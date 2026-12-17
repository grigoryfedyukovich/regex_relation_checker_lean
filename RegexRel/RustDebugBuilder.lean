module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Ordinary Rust Debug builders and sequential writes

The state machines follow the non-alternate branches of Rust 1.99.1's struct,
tuple and list builders. A stored error prevents later formatting callbacks,
while the field bookkeeping still advances. Errors retain writer state, so
this model does not assume that a failed `fmt::Write` operation is atomic.

The append writer is the successful String-like case. Its output equations
identify the source operations with independent record/tuple/list layouts.
The model does not cover pretty formatting, allocator failure, compiler code
or machine-width overflow of an arbitrarily long tuple's field counter.
-/

namespace RegexRel.RustDebugBuilder

abbrev Chars := List Char

inductive Outcome (σ : Type) where
  | ok (state : σ)
  | error (state : σ)
  deriving DecidableEq

def andThen {σ : Type} (result : Outcome σ) (next : σ → Outcome σ) : Outcome σ :=
  match result with
  | .ok state => next state
  | .error state => .error state

@[simp] theorem andThen_ok {σ : Type} (state : σ) (next : σ → Outcome σ) :
    andThen (.ok state) next = next state := rfl

@[simp] theorem andThen_error {σ : Type} (state : σ) (next : σ → Outcome σ) :
    andThen (.error state) next = .error state := rfl

theorem andThen_assoc {σ : Type} (result : Outcome σ)
    (first second : σ → Outcome σ) :
    andThen (andThen result first) second =
      andThen result (fun state => andThen (first state) second) := by
  cases result <;> rfl

abbrev Writer (σ : Type) := Chars → σ → Outcome σ

def writeChunks {σ : Type} (write : Writer σ) : List Chars → Outcome σ → Outcome σ
  | [], result => result
  | chunk :: rest, result => writeChunks write rest (andThen result (write chunk))

@[simp] theorem writeChunks_error {σ : Type} (write : Writer σ)
    (chunks : List Chars) (state : σ) :
    writeChunks write chunks (.error state) = .error state := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih => simpa only [writeChunks, andThen_error] using ih

theorem writeChunks_append {σ : Type} (write : Writer σ)
    (left right : List Chars) (result : Outcome σ) :
    writeChunks write (left ++ right) result =
      writeChunks write right (writeChunks write left result) := by
  induction left generalizing result with
  | nil => rfl
  | cons chunk rest ih => simp only [List.cons_append, writeChunks, ih]

def appendWriter (chunk before : Chars) : Outcome Chars := .ok (before ++ chunk)

theorem writeChunks_appendWriter (chunks : List Chars) (before : Chars) :
    writeChunks appendWriter chunks (.ok before) = .ok (before ++ chunks.flatten) := by
  induction chunks generalizing before with
  | nil => simp [writeChunks]
  | cons chunk rest ih =>
      simpa only [writeChunks, andThen_ok, appendWriter, List.flatten_cons,
        List.append_assoc] using ih (before ++ chunk)

structure StructState (σ : Type) where
  result : Outcome σ
  hasFields : Bool
  deriving DecidableEq

def structStart {σ : Type} (write : Writer σ) (name : Chars) (state : σ) : StructState σ :=
  ⟨write name state, false⟩

def structField {σ : Type} (write : Writer σ) (name : Chars)
    (value : σ → Outcome σ) (builder : StructState σ) : StructState σ :=
  ⟨andThen builder.result (fun state =>
      andThen (write (if builder.hasFields then [',', ' '] else [' ', '{', ' ']) state)
        (fun state => andThen (write name state)
          (fun state => andThen (write [':', ' '] state) value))), true⟩

def structFinish {σ : Type} (write : Writer σ) (builder : StructState σ) : Outcome σ :=
  if builder.hasFields then andThen builder.result (write [' ', '}']) else builder.result

@[simp] theorem structField_hasFields {σ : Type} (write : Writer σ) (name : Chars)
    (value : σ → Outcome σ) (builder : StructState σ) :
    (structField write name value builder).hasFields = true := rfl

theorem structField_error {σ : Type} (write : Writer σ) (name : Chars)
    (value : σ → Outcome σ) (state : σ) (hasFields : Bool) :
    structField write name value ⟨.error state, hasFields⟩ = ⟨.error state, true⟩ := rfl

theorem structFinish_error {σ : Type} (write : Writer σ) (state : σ) (hasFields : Bool) :
    structFinish write ⟨.error state, hasFields⟩ = .error state := by
  cases hasFields <;> rfl

@[simp] theorem structStart_append (name before : Chars) :
    structStart appendWriter name before = ⟨.ok (before ++ name), false⟩ := rfl

theorem structField_append (name value before : Chars) (hasFields : Bool)
    (format : Chars → Outcome Chars)
    (hformat : ∀ state, format state = .ok (state ++ value)) :
    structField appendWriter name format ⟨.ok before, hasFields⟩ =
      ⟨.ok (before ++ (if hasFields then [',', ' '] else [' ', '{', ' ']) ++
        name ++ [':', ' '] ++ value), true⟩ := by
  simp only [structField, andThen_ok, appendWriter, hformat]

theorem structFinish_append (before : Chars) (hasFields : Bool) :
    structFinish appendWriter ⟨.ok before, hasFields⟩ =
      .ok (before ++ if hasFields then [' ', '}'] else []) := by
  cases hasFields <;> simp [structFinish, appendWriter]

structure TupleState (σ : Type) where
  result : Outcome σ
  fields : Nat
  emptyName : Bool
  deriving DecidableEq

def tupleStart {σ : Type} (write : Writer σ) (name : Chars) (state : σ) : TupleState σ :=
  ⟨write name state, 0, name.isEmpty⟩

def tupleField {σ : Type} (write : Writer σ) (value : σ → Outcome σ)
    (builder : TupleState σ) : TupleState σ :=
  ⟨andThen builder.result (fun state =>
      andThen (write (if builder.fields = 0 then ['('] else [',', ' ']) state) value),
    builder.fields + 1, builder.emptyName⟩

def tupleFinish {σ : Type} (write : Writer σ) (builder : TupleState σ) : Outcome σ :=
  if builder.fields = 0 then builder.result
  else andThen builder.result (fun state =>
    andThen (if builder.fields = 1 ∧ builder.emptyName = true then write [','] state
      else .ok state) (write [')']))

@[simp] theorem tupleField_fields {σ : Type} (write : Writer σ)
    (value : σ → Outcome σ) (builder : TupleState σ) :
    (tupleField write value builder).fields = builder.fields + 1 := rfl

theorem tupleField_error {σ : Type} (write : Writer σ) (value : σ → Outcome σ)
    (state : σ) (fields : Nat) (emptyName : Bool) :
    tupleField write value ⟨.error state, fields, emptyName⟩ =
      ⟨.error state, fields + 1, emptyName⟩ := rfl

theorem tupleFinish_error {σ : Type} (write : Writer σ) (state : σ)
    (fields : Nat) (emptyName : Bool) :
    tupleFinish write ⟨.error state, fields, emptyName⟩ = .error state := by
  simp only [tupleFinish, andThen_error, ite_self]

@[simp] theorem tupleStart_append (name before : Chars) :
    tupleStart appendWriter name before = ⟨.ok (before ++ name), 0, name.isEmpty⟩ := rfl

theorem tupleField_append (value before : Chars) (fields : Nat) (emptyName : Bool)
    (format : Chars → Outcome Chars)
    (hformat : ∀ state, format state = .ok (state ++ value)) :
    tupleField appendWriter format ⟨.ok before, fields, emptyName⟩ =
      ⟨.ok (before ++ (if fields = 0 then ['('] else [',', ' ']) ++ value),
        fields + 1, emptyName⟩ := by
  simp only [tupleField, andThen_ok, appendWriter, hformat]

def tupleClosing (fields : Nat) (emptyName : Bool) : Chars :=
  if fields = 0 then []
  else (if fields = 1 ∧ emptyName = true then [','] else []) ++ [')']

theorem tupleFinish_append (before : Chars) (fields : Nat) (emptyName : Bool) :
    tupleFinish appendWriter ⟨.ok before, fields, emptyName⟩ =
      .ok (before ++ tupleClosing fields emptyName) := by
  by_cases hzero : fields = 0
  · simp [tupleFinish, tupleClosing, hzero]
  · by_cases hone : fields = 1 ∧ emptyName = true <;>
      simp [tupleFinish, tupleClosing, hzero, hone, appendWriter, List.append_assoc]

structure ListState (σ : Type) where
  result : Outcome σ
  hasFields : Bool
  deriving DecidableEq

def listStart {σ : Type} (write : Writer σ) (state : σ) : ListState σ :=
  ⟨write ['['] state, false⟩

def listEntry {σ : Type} (write : Writer σ) (value : σ → Outcome σ)
    (builder : ListState σ) : ListState σ :=
  ⟨andThen builder.result (fun state =>
      andThen (if builder.hasFields then write [',', ' '] state else .ok state) value), true⟩

def listFinish {σ : Type} (write : Writer σ) (builder : ListState σ) : Outcome σ :=
  andThen builder.result (write [']'])

@[simp] theorem listEntry_hasFields {σ : Type} (write : Writer σ)
    (value : σ → Outcome σ) (builder : ListState σ) :
    (listEntry write value builder).hasFields = true := rfl

theorem listEntry_error {σ : Type} (write : Writer σ) (value : σ → Outcome σ)
    (state : σ) (hasFields : Bool) :
    listEntry write value ⟨.error state, hasFields⟩ = ⟨.error state, true⟩ := rfl

theorem listFinish_error {σ : Type} (write : Writer σ) (state : σ) (hasFields : Bool) :
    listFinish write ⟨.error state, hasFields⟩ = .error state := rfl

@[simp] theorem listStart_append (before : Chars) :
    listStart appendWriter before = ⟨.ok (before ++ ['[']), false⟩ := rfl

theorem listEntry_append (value before : Chars) (hasFields : Bool)
    (format : Chars → Outcome Chars)
    (hformat : ∀ state, format state = .ok (state ++ value)) :
    listEntry appendWriter format ⟨.ok before, hasFields⟩ =
      ⟨.ok (before ++ (if hasFields then [',', ' '] else []) ++ value), true⟩ := by
  cases hasFields <;> simp [listEntry, appendWriter, hformat]

@[simp] theorem listFinish_append (before : Chars) (hasFields : Bool) :
    listFinish appendWriter ⟨.ok before, hasFields⟩ = .ok (before ++ [']']) := rfl

/-! ## Independent ordinary layouts -/

def fieldChars (field : Chars × Chars) : Chars :=
  field.1 ++ [':', ' '] ++ field.2

def joinedTail : List Chars → Chars
  | [] => []
  | value :: rest => [',', ' '] ++ value ++ joinedTail rest

def joined : List Chars → Chars
  | [] => []
  | value :: rest => value ++ joinedTail rest

def recordChars (name : Chars) : List (Chars × Chars) → Chars
  | [] => name
  | field :: rest =>
      name ++ [' ', '{', ' '] ++ fieldChars field ++
        joinedTail (rest.map fieldChars) ++ [' ', '}']

def tupleChars (name : Chars) : List Chars → Chars
  | [] => name
  | value :: rest =>
      name ++ ['('] ++ value ++ joinedTail rest ++
        tupleClosing (rest.length + 1) name.isEmpty

def listChars (entries : List Chars) : Chars :=
  ['['] ++ joined entries ++ [']']

@[simp] theorem joined_nil : joined [] = [] := rfl

@[simp] theorem joined_singleton (value : Chars) : joined [value] = value := by
  simp [joined, joinedTail]

theorem joined_cons (value : Chars) (rest : List Chars) :
    joined (value :: rest) = value ++ joinedTail rest := rfl

@[simp] theorem recordChars_nil (name : Chars) : recordChars name [] = name := rfl

theorem recordChars_cons (name : Chars) (field : Chars × Chars)
    (rest : List (Chars × Chars)) :
    recordChars name (field :: rest) = name ++ [' ', '{', ' '] ++
      joined ((field :: rest).map fieldChars) ++ [' ', '}'] := by
  simp only [recordChars, List.map_cons, joined, List.append_assoc]

@[simp] theorem tupleChars_nil (name : Chars) : tupleChars name [] = name := rfl

@[simp] theorem tupleChars_singleton (name value : Chars) (hname : name ≠ []) :
    tupleChars name [value] = name ++ ['('] ++ value ++ [')'] := by
  have hempty : name.isEmpty = false := by
    cases name <;> simp_all
  simp [tupleChars, joinedTail, tupleClosing, hempty]

@[simp] theorem tupleChars_unnamed_singleton (value : Chars) :
    tupleChars [] [value] = ['('] ++ value ++ [',', ')'] := by
  simp [tupleChars, joinedTail, tupleClosing]

@[simp] theorem listChars_nil : listChars [] = ['[', ']'] := rfl

/-! ## Finite sequences of source field and entry operations -/

def recordBody (hasFields : Bool) : List (Chars × Chars) → Chars
  | [] => []
  | field :: rest =>
      (if hasFields then [',', ' '] else [' ', '{', ' ']) ++ fieldChars field ++
        recordBody true rest

def structFields {σ : Type} (write : Writer σ) :
    List (Chars × Chars) → StructState σ → StructState σ
  | [], builder => builder
  | (name, value) :: rest, builder =>
      structFields write rest (structField write name (write value) builder)

theorem recordBody_true (fields : List (Chars × Chars)) :
    recordBody true fields = joinedTail (fields.map fieldChars) := by
  induction fields with
  | nil => rfl
  | cons field rest ih => simp only [recordBody, ite_true, ih,
      List.map_cons, joinedTail]

theorem structFields_error {σ : Type} (write : Writer σ)
    (fields : List (Chars × Chars)) (state : σ) (hasFields : Bool) :
    structFields write fields ⟨.error state, hasFields⟩ =
      ⟨.error state, hasFields || !fields.isEmpty⟩ := by
  induction fields generalizing hasFields with
  | nil => simp [structFields]
  | cons field rest ih =>
      rcases field with ⟨name, value⟩
      simp only [structFields, structField_error, ih, List.isEmpty_cons,
        Bool.not_false, Bool.or_true, Bool.true_or]

theorem structFields_append (fields : List (Chars × Chars)) (before : Chars)
    (hasFields : Bool) :
    structFields appendWriter fields ⟨.ok before, hasFields⟩ =
      ⟨.ok (before ++ recordBody hasFields fields), hasFields || !fields.isEmpty⟩ := by
  induction fields generalizing before hasFields with
  | nil => simp [structFields, recordBody]
  | cons field rest ih =>
      rcases field with ⟨name, value⟩
      rw [structFields, structField_append name value before hasFields
        (appendWriter value) (fun _ => rfl), ih]
      simp only [recordBody, fieldChars, List.isEmpty_cons, Bool.not_false,
        Bool.or_true, Bool.true_or, List.append_assoc]

def runRecord {σ : Type} (write : Writer σ) (name : Chars)
    (fields : List (Chars × Chars)) (initial : σ) : Outcome σ :=
  structFinish write (structFields write fields (structStart write name initial))

theorem runRecord_append (name : Chars) (fields : List (Chars × Chars))
    (before : Chars) :
    runRecord appendWriter name fields before = .ok (before ++ recordChars name fields) := by
  rw [runRecord, structStart_append, structFields_append, structFinish_append]
  cases fields with
  | nil => simp [recordBody, recordChars]
  | cons field rest =>
      simp [recordBody, recordBody_true, recordChars, List.append_assoc]

def tupleBody (fields : Nat) : List Chars → Chars
  | [] => []
  | value :: rest =>
      (if fields = 0 then ['('] else [',', ' ']) ++ value ++
        tupleBody (fields + 1) rest

def tupleFields {σ : Type} (write : Writer σ) : List Chars → TupleState σ → TupleState σ
  | [], builder => builder
  | value :: rest, builder =>
      tupleFields write rest (tupleField write (write value) builder)

theorem tupleBody_pos (fields : Nat) (hfields : 0 < fields) (values : List Chars) :
    tupleBody fields values = joinedTail values := by
  induction values generalizing fields with
  | nil => rfl
  | cons value rest ih =>
      simp only [tupleBody, Nat.ne_of_gt hfields, ite_false,
        ih (fields + 1) (Nat.succ_pos fields), joinedTail]

theorem tupleFields_error {σ : Type} (write : Writer σ) (values : List Chars)
    (state : σ) (fields : Nat) (emptyName : Bool) :
    tupleFields write values ⟨.error state, fields, emptyName⟩ =
      ⟨.error state, fields + values.length, emptyName⟩ := by
  induction values generalizing fields with
  | nil => simp [tupleFields]
  | cons value rest ih =>
      simp only [tupleFields, tupleField_error, ih, List.length_cons]
      congr 1
      omega

theorem tupleFields_append (values : List Chars) (before : Chars)
    (fields : Nat) (emptyName : Bool) :
    tupleFields appendWriter values ⟨.ok before, fields, emptyName⟩ =
      ⟨.ok (before ++ tupleBody fields values), fields + values.length, emptyName⟩ := by
  induction values generalizing before fields with
  | nil => simp [tupleFields, tupleBody]
  | cons value rest ih =>
      rw [tupleFields, tupleField_append value before fields emptyName
        (appendWriter value) (fun _ => rfl), ih]
      simp only [tupleBody, List.length_cons, List.append_assoc]
      congr 1
      omega

def runTuple {σ : Type} (write : Writer σ) (name : Chars)
    (values : List Chars) (initial : σ) : Outcome σ :=
  tupleFinish write (tupleFields write values (tupleStart write name initial))

theorem runTuple_append (name : Chars) (values : List Chars) (before : Chars) :
    runTuple appendWriter name values before = .ok (before ++ tupleChars name values) := by
  rw [runTuple, tupleStart_append, tupleFields_append, tupleFinish_append]
  cases values with
  | nil => simp [tupleBody, tupleClosing, tupleChars]
  | cons value rest =>
      simp [tupleBody, tupleBody_pos 1 (by decide), tupleChars, List.append_assoc]

def listBody (hasFields : Bool) : List Chars → Chars
  | [] => []
  | value :: rest =>
      (if hasFields then [',', ' '] else []) ++ value ++ listBody true rest

def listEntries {σ : Type} (write : Writer σ) : List Chars → ListState σ → ListState σ
  | [], builder => builder
  | value :: rest, builder => listEntries write rest (listEntry write (write value) builder)

theorem listBody_true (values : List Chars) :
    listBody true values = joinedTail values := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp only [listBody, ite_true, ih, joinedTail]

theorem listBody_false (values : List Chars) : listBody false values = joined values := by
  cases values <;> simp [listBody, listBody_true, joined]

theorem listEntries_error {σ : Type} (write : Writer σ) (values : List Chars)
    (state : σ) (hasFields : Bool) :
    listEntries write values ⟨.error state, hasFields⟩ =
      ⟨.error state, hasFields || !values.isEmpty⟩ := by
  induction values generalizing hasFields with
  | nil => simp [listEntries]
  | cons value rest ih =>
      simp only [listEntries, listEntry_error, ih, List.isEmpty_cons,
        Bool.not_false, Bool.or_true, Bool.true_or]

theorem listEntries_append (values : List Chars) (before : Chars) (hasFields : Bool) :
    listEntries appendWriter values ⟨.ok before, hasFields⟩ =
      ⟨.ok (before ++ listBody hasFields values), hasFields || !values.isEmpty⟩ := by
  induction values generalizing before hasFields with
  | nil => simp [listEntries, listBody]
  | cons value rest ih =>
      rw [listEntries, listEntry_append value before hasFields
        (appendWriter value) (fun _ => rfl), ih]
      simp only [listBody, List.isEmpty_cons, Bool.not_false,
        Bool.or_true, Bool.true_or, List.append_assoc]

def runList {σ : Type} (write : Writer σ) (values : List Chars) (initial : σ) : Outcome σ :=
  listFinish write (listEntries write values (listStart write initial))

theorem runList_append (values : List Chars) (before : Chars) :
    runList appendWriter values before = .ok (before ++ listChars values) := by
  rw [runList, listStart_append, listEntries_append, listFinish_append]
  simp only [listBody_false, listChars, List.append_assoc]

/-! ## Deferred child formatting

The callbacks below are invoked inside the stored result's successful branch.
Thus a caller can pass recursive Debug formatters without evaluating a later
child after an earlier writer or child-formatter failure.
-/

def Outputs (callback : Chars → Outcome Chars) (value : Chars) : Prop :=
  ∀ before, callback before = .ok (before ++ value)

def RecordOutputs (callback : Chars × (Chars → Outcome Chars))
    (field : Chars × Chars) : Prop :=
  callback.1 = field.1 ∧ Outputs callback.2 field.2

def structCallbacks {σ : Type} (write : Writer σ) :
    List (Chars × (σ → Outcome σ)) → StructState σ → StructState σ
  | [], builder => builder
  | (name, format) :: rest, builder =>
      structCallbacks write rest (structField write name format builder)

def tupleCallbacks {σ : Type} (write : Writer σ) :
    List (σ → Outcome σ) → TupleState σ → TupleState σ
  | [], builder => builder
  | format :: rest, builder => tupleCallbacks write rest (tupleField write format builder)

def listCallbacks {σ : Type} (write : Writer σ) :
    List (σ → Outcome σ) → ListState σ → ListState σ
  | [], builder => builder
  | format :: rest, builder => listCallbacks write rest (listEntry write format builder)

theorem structCallbacks_error {σ : Type} (write : Writer σ)
    (callbacks : List (Chars × (σ → Outcome σ))) (state : σ) (hasFields : Bool) :
    structCallbacks write callbacks ⟨.error state, hasFields⟩ =
      ⟨.error state, hasFields || !callbacks.isEmpty⟩ := by
  induction callbacks generalizing hasFields with
  | nil => simp [structCallbacks]
  | cons callback rest ih =>
      rcases callback with ⟨name, format⟩
      simp only [structCallbacks, structField_error, ih, List.isEmpty_cons,
        Bool.not_false, Bool.or_true, Bool.true_or]

theorem tupleCallbacks_error {σ : Type} (write : Writer σ)
    (callbacks : List (σ → Outcome σ)) (state : σ) (fields : Nat) (emptyName : Bool) :
    tupleCallbacks write callbacks ⟨.error state, fields, emptyName⟩ =
      ⟨.error state, fields + callbacks.length, emptyName⟩ := by
  induction callbacks generalizing fields with
  | nil => simp [tupleCallbacks]
  | cons format rest ih =>
      simp only [tupleCallbacks, tupleField_error, ih, List.length_cons]
      congr 1
      omega

theorem listCallbacks_error {σ : Type} (write : Writer σ)
    (callbacks : List (σ → Outcome σ)) (state : σ) (hasFields : Bool) :
    listCallbacks write callbacks ⟨.error state, hasFields⟩ =
      ⟨.error state, hasFields || !callbacks.isEmpty⟩ := by
  induction callbacks generalizing hasFields with
  | nil => simp [listCallbacks]
  | cons format rest ih =>
      simp only [listCallbacks, listEntry_error, ih, List.isEmpty_cons,
        Bool.not_false, Bool.or_true, Bool.true_or]

theorem structCallbacks_append (callbacks : List (Chars × (Chars → Outcome Chars)))
    (fields : List (Chars × Chars)) (before : Chars) (hasFields : Bool)
    (hspec : List.Forall₂ RecordOutputs callbacks fields) :
    structCallbacks appendWriter callbacks ⟨.ok before, hasFields⟩ =
      ⟨.ok (before ++ recordBody hasFields fields), hasFields || !fields.isEmpty⟩ := by
  induction hspec generalizing before hasFields with
  | nil => simp [structCallbacks, recordBody]
  | @cons callback field callbacks fields hhead htail ih =>
      rcases callback with ⟨name, format⟩
      rcases field with ⟨fieldName, value⟩
      rcases hhead with ⟨hname, hformat⟩
      change name = fieldName at hname
      subst fieldName
      rw [structCallbacks, structField_append name value before hasFields format hformat, ih]
      simp only [recordBody, fieldChars, List.isEmpty_cons, Bool.not_false,
        Bool.or_true, Bool.true_or, List.append_assoc]

theorem tupleCallbacks_append (callbacks : List (Chars → Outcome Chars))
    (values : List Chars) (before : Chars) (fields : Nat) (emptyName : Bool)
    (hspec : List.Forall₂ Outputs callbacks values) :
    tupleCallbacks appendWriter callbacks ⟨.ok before, fields, emptyName⟩ =
      ⟨.ok (before ++ tupleBody fields values), fields + values.length, emptyName⟩ := by
  induction hspec generalizing before fields with
  | nil => simp [tupleCallbacks, tupleBody]
  | @cons format value callbacks values hhead htail ih =>
      rw [tupleCallbacks, tupleField_append value before fields emptyName format hhead, ih]
      simp only [tupleBody, List.length_cons, List.append_assoc]
      congr 1
      omega

theorem listCallbacks_append (callbacks : List (Chars → Outcome Chars))
    (values : List Chars) (before : Chars) (hasFields : Bool)
    (hspec : List.Forall₂ Outputs callbacks values) :
    listCallbacks appendWriter callbacks ⟨.ok before, hasFields⟩ =
      ⟨.ok (before ++ listBody hasFields values), hasFields || !values.isEmpty⟩ := by
  induction hspec generalizing before hasFields with
  | nil => simp [listCallbacks, listBody]
  | @cons format value callbacks values hhead htail ih =>
      rw [listCallbacks, listEntry_append value before hasFields format hhead, ih]
      simp only [listBody, List.isEmpty_cons, Bool.not_false,
        Bool.or_true, Bool.true_or, List.append_assoc]

def runRecordCallbacks {σ : Type} (write : Writer σ) (name : Chars)
    (callbacks : List (Chars × (σ → Outcome σ))) (initial : σ) : Outcome σ :=
  structFinish write (structCallbacks write callbacks (structStart write name initial))

def runTupleCallbacks {σ : Type} (write : Writer σ) (name : Chars)
    (callbacks : List (σ → Outcome σ)) (initial : σ) : Outcome σ :=
  tupleFinish write (tupleCallbacks write callbacks (tupleStart write name initial))

def runListCallbacks {σ : Type} (write : Writer σ)
    (callbacks : List (σ → Outcome σ)) (initial : σ) : Outcome σ :=
  listFinish write (listCallbacks write callbacks (listStart write initial))

theorem runRecordCallbacks_append (name : Chars)
    (callbacks : List (Chars × (Chars → Outcome Chars))) (fields : List (Chars × Chars))
    (before : Chars) (hspec : List.Forall₂ RecordOutputs callbacks fields) :
    runRecordCallbacks appendWriter name callbacks before =
      .ok (before ++ recordChars name fields) := by
  rw [runRecordCallbacks, structStart_append,
    structCallbacks_append callbacks fields _ _ hspec, structFinish_append]
  cases fields with
  | nil => simp [recordBody, recordChars]
  | cons field rest =>
      simp [recordBody, recordBody_true, recordChars, List.append_assoc]

theorem runTupleCallbacks_append (name : Chars) (callbacks : List (Chars → Outcome Chars))
    (values : List Chars) (before : Chars) (hspec : List.Forall₂ Outputs callbacks values) :
    runTupleCallbacks appendWriter name callbacks before = .ok (before ++ tupleChars name values) := by
  rw [runTupleCallbacks, tupleStart_append,
    tupleCallbacks_append callbacks values _ _ _ hspec, tupleFinish_append]
  cases values with
  | nil => simp [tupleBody, tupleClosing, tupleChars]
  | cons value rest =>
      simp [tupleBody, tupleBody_pos 1 (by decide), tupleChars, List.append_assoc]

theorem runListCallbacks_append (callbacks : List (Chars → Outcome Chars))
    (values : List Chars) (before : Chars) (hspec : List.Forall₂ Outputs callbacks values) :
    runListCallbacks appendWriter callbacks before = .ok (before ++ listChars values) := by
  rw [runListCallbacks, listStart_append,
    listCallbacks_append callbacks values _ _ hspec, listFinish_append]
  simp only [listBody_false, listChars, List.append_assoc]

end RegexRel.RustDebugBuilder

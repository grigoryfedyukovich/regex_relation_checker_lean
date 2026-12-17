module

public import RegexRel.RustDebugText
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Compositional layout of ordinary Debug values

The existing lexical renderer inserts spaces according to adjacent atoms.
These lemmas show that complete value fragments compose with the punctuation
used by Rust's ordinary tuple, record and list builders. The fragment conditions
are syntactic boundary facts, not assumptions about formatted output.
-/

namespace RegexRel.RustDebugLayout

open RustDebugAtoms (Atom)
open RustDebugTokens (Word Punct)
open RustDebugText (renderChars gap spaceAfter spaceBefore)

def bridge (left right : List Atom) : List Char :=
  match left.getLast?, right.head? with
  | some last, some first => gap last first
  | _, _ => []

theorem render_append (policy : Scalar → Bool) (left right : List Atom) :
    renderChars policy (left ++ right) =
      renderChars policy left ++ bridge left right ++ renderChars policy right := by
  induction left with
  | nil => simp [renderChars, bridge]
  | cons first rest ih =>
      cases rest with
      | nil =>
          cases right <;> simp [renderChars, bridge, List.append_assoc]
      | cons second tail =>
          change RustDebugAtoms.encode policy first ++
              (gap first second ++ renderChars policy ((second :: tail) ++ right)) =
            (RustDebugAtoms.encode policy first ++
              (gap first second ++ renderChars policy (second :: tail))) ++
              bridge (first :: second :: tail) right ++ renderChars policy right
          rw [ih]
          simp only [bridge, List.getLast?_cons_cons, List.append_assoc]

def HeadClear (atoms : List Atom) : Prop :=
  ∀ first, atoms.head? = some first → spaceBefore first = false

def TailClear (atoms : List Atom) : Prop :=
  ∀ last, atoms.getLast? = some last → spaceAfter last = false

def Closed (atoms : List Atom) : Prop :=
  atoms ≠ [] ∧ HeadClear atoms ∧ TailClear atoms

theorem closed_word (word : Word) : Closed [.word word] := by
  simp [Closed, HeadClear, TailClear, spaceBefore, spaceAfter]

theorem closed_number (value : Nat) : Closed [.number value] := by
  simp [Closed, HeadClear, TailClear, spaceBefore, spaceAfter]

theorem closed_character (value : Scalar) : Closed [.character value] := by
  simp [Closed, HeadClear, TailClear, spaceBefore, spaceAfter]

theorem headClear_append (left right : List Atom) (hne : left ≠ [])
    (h : HeadClear left) : HeadClear (left ++ right) := by
  intro first hfirst
  rw [List.head?_append_of_ne_nil left hne] at hfirst
  exact h first hfirst

theorem tailClear_append (left right : List Atom) (hne : right ≠ [])
    (h : TailClear right) : TailClear (left ++ right) := by
  intro last hlast
  rw [List.getLast?_append_of_ne_nil left hne] at hlast
  exact h last hlast

theorem bridge_right_punct (left : List Atom) (punct : Punct)
    (htail : TailClear left) (hbefore : spaceBefore (.punct punct) = false) :
    bridge left [.punct punct] = [] := by
  cases hlast : left.getLast? with
  | none => simp [bridge, hlast]
  | some last =>
      simp [bridge, hlast, gap, RustDebugText.needsSpace,
        htail last hlast, hbefore, RustDebugText.named]

theorem render_close_punct (policy : Scalar → Bool) (atoms : List Atom) (punct : Punct)
    (htail : TailClear atoms) (hbefore : spaceBefore (.punct punct) = false) :
    renderChars policy (atoms ++ [.punct punct]) =
      renderChars policy atoms ++ punct.spelling.toList := by
  rw [render_append, bridge_right_punct atoms punct htail hbefore]
  simp [renderChars, RustDebugAtoms.encode]

theorem render_open_punct (policy : Scalar → Bool) (punct : Punct) (atoms : List Atom)
    (hafter : spaceAfter (.punct punct) = false) (hhead : HeadClear atoms) :
    renderChars policy (.punct punct :: atoms) =
      punct.spelling.toList ++ renderChars policy atoms := by
  cases atoms with
  | nil => simp [renderChars, RustDebugAtoms.encode]
  | cons first rest =>
      have h := hhead first rfl
      simp [renderChars, gap, RustDebugText.needsSpace, hafter, h,
        RustDebugText.named, RustDebugAtoms.encode]

theorem render_comma_append (policy : Scalar → Bool) (left right : List Atom)
    (htail : TailClear left) (hne : right ≠ []) :
    renderChars policy (left ++ (.punct .comma :: right)) =
      renderChars policy left ++ [',', ' '] ++ renderChars policy right := by
  cases right with
  | nil => contradiction
  | cons first rest =>
      rw [render_append]
      have hb : bridge left (.punct .comma :: first :: rest) = [] := by
        cases hlast : left.getLast? with
        | none => simp [bridge, hlast]
        | some last =>
            simp [bridge, hlast, gap, RustDebugText.needsSpace,
              htail last hlast, spaceBefore, RustDebugText.named]
      simp [hb, renderChars, gap, RustDebugText.needsSpace,
        spaceAfter, RustDebugAtoms.encode, Punct.spelling, List.append_assoc]

def commaAtoms : List (List Atom) → List Atom
  | [] => []
  | atoms :: rest => atoms ++
      match rest with
      | [] => []
      | _ :: _ => .punct .comma :: commaAtoms rest

def commaChars : List (List Char) → List Char
  | [] => []
  | chars :: rest => chars ++
      match rest with
      | [] => []
      | _ :: _ => [',', ' '] ++ commaChars rest

theorem commaAtoms_closed (first : List Atom) (rest : List (List Atom))
    (h : ∀ atoms ∈ first :: rest, Closed atoms) :
    Closed (commaAtoms (first :: rest)) := by
  induction rest generalizing first with
  | nil => simpa [commaAtoms] using h first (by simp)
  | cons second tail ih =>
      have hf := h first (by simp)
      have hr := ih second (fun atoms hm => h atoms (by simp only [List.mem_cons] at hm ⊢; tauto))
      change Closed (first ++ (.punct .comma :: commaAtoms (second :: tail)))
      refine ⟨?_, headClear_append _ _ hf.1 hf.2.1, ?_⟩
      · intro he
        exact hf.1 ((List.append_eq_nil_iff.mp he).1)
      · apply tailClear_append first _ (by simp)
        intro last hlast
        rw [List.getLast?_cons_of_ne_nil hr.1] at hlast
        exact hr.2.2 last hlast

theorem render_commaAtoms (policy : Scalar → Bool) (values : List (List Atom))
    (h : ∀ atoms ∈ values, Closed atoms) :
    renderChars policy (commaAtoms values) =
      commaChars (values.map (renderChars policy)) := by
  induction values with
  | nil => simp [commaAtoms, commaChars, renderChars]
  | cons first rest ih =>
      have hf := h first (by simp)
      cases rest with
      | nil => simp [commaAtoms, commaChars]
      | cons second tail =>
          have ht : ∀ atoms ∈ second :: tail, Closed atoms :=
            fun atoms hm => h atoms (List.mem_cons_of_mem first hm)
          have hr := commaAtoms_closed second tail ht
          rw [commaAtoms, List.map_cons, List.map_cons, commaChars]
          change renderChars policy (first ++ (.punct .comma :: commaAtoms (second :: tail))) =
            renderChars policy first ++ ([',', ' '] ++
              commaChars ((second :: tail).map (renderChars policy)))
          rw [render_comma_append policy _ _ hf.2.2 hr.1]
          rw [ih ht]
          simp only [List.append_assoc]

def tupleAtoms (name : Word) (value : List Atom) : List Atom :=
  [.word name, .punct .lParen] ++ value ++ [.punct .rParen]

def listAtoms (values : List (List Atom)) : List Atom :=
  [.punct .lBracket] ++ commaAtoms values ++ [.punct .rBracket]

def fieldAtoms (name : Word) (value : List Atom) : List Atom :=
  [.word name, .punct .colon] ++ value

def recordAtoms (name : Word) (fields : List (Word × List Atom)) : List Atom :=
  match fields with
  | [] => [.word name]
  | _ :: _ => [.word name, .punct .lBrace] ++
      commaAtoms (fields.map (fun field => fieldAtoms field.1 field.2)) ++ [.punct .rBrace]

theorem tupleAtoms_closed (name : Word) (value : List Atom) :
    Closed (tupleAtoms name value) := by
  refine ⟨by simp [tupleAtoms], ?_, ?_⟩
  · simp [HeadClear, tupleAtoms, spaceBefore]
  · apply tailClear_append _ [.punct .rParen] (by simp)
    simp [TailClear, spaceAfter]

theorem listAtoms_closed (values : List (List Atom)) : Closed (listAtoms values) := by
  refine ⟨by simp [listAtoms], ?_, ?_⟩
  · simp [HeadClear, listAtoms, spaceBefore]
  · apply tailClear_append _ [.punct .rBracket] (by simp)
    simp [TailClear, spaceAfter]

theorem fieldAtoms_closed (name : Word) (value : List Atom) (h : Closed value) :
    Closed (fieldAtoms name value) := by
  refine ⟨by simp [fieldAtoms], ?_, ?_⟩
  · simp [HeadClear, fieldAtoms, spaceBefore]
  · exact tailClear_append _ value h.1 h.2.2

theorem recordAtoms_closed (name : Word) (fields : List (Word × List Atom)) :
    Closed (recordAtoms name fields) := by
  cases fields with
  | nil => exact closed_word name
  | cons field fields =>
      refine ⟨by simp [recordAtoms], ?_, ?_⟩
      · simp [HeadClear, recordAtoms, spaceBefore]
      · apply tailClear_append _ [.punct .rBrace] (by simp)
        simp [TailClear, spaceAfter]

theorem render_fieldAtoms (policy : Scalar → Bool) (name : Word) (value : List Atom)
    (hne : value ≠ []) :
    renderChars policy (fieldAtoms name value) =
      name.spelling.toList ++ [':', ' '] ++ renderChars policy value := by
  cases value with
  | nil => contradiction
  | cons first rest =>
      simp [fieldAtoms, renderChars, gap, RustDebugText.needsSpace, spaceBefore,
        spaceAfter, RustDebugText.named, RustDebugAtoms.encode, Punct.spelling,
        List.append_assoc]

theorem render_tupleAtoms (policy : Scalar → Bool) (name : Word) (value : List Atom)
    (h : Closed value) :
    renderChars policy (tupleAtoms name value) =
      name.spelling.toList ++ ['('] ++ renderChars policy value ++ [')'] := by
  change renderChars policy (([.word name, .punct .lParen] ++ value) ++ [.punct .rParen]) = _
  rw [render_close_punct policy _ .rParen]
  ·
    rw [show [.word name, .punct .lParen] ++ value =
      .word name :: .punct .lParen :: value by rfl]
    have hopen : renderChars policy (.word name :: .punct .lParen :: value) =
        name.spelling.toList ++ renderChars policy (.punct .lParen :: value) := rfl
    rw [hopen, render_open_punct policy .lParen value rfl h.2.1]
    simp [Punct.spelling, List.append_assoc]
  · exact tailClear_append _ value h.1 h.2.2
  · rfl

theorem render_listAtoms (policy : Scalar → Bool) (values : List (List Atom))
    (h : ∀ atoms ∈ values, Closed atoms) :
    renderChars policy (listAtoms values) =
      ['['] ++ commaChars (values.map (renderChars policy)) ++ [']'] := by
  cases values with
  | nil => rfl
  | cons first rest =>
      have hc := commaAtoms_closed first rest h
      change renderChars policy
        (([.punct .lBracket] ++ commaAtoms (first :: rest)) ++ [.punct .rBracket]) = _
      rw [render_close_punct policy _ .rBracket
        (tailClear_append _ _ hc.1 hc.2.2) rfl]
      change renderChars policy (.punct .lBracket :: commaAtoms (first :: rest)) ++ _ = _
      rw [render_open_punct policy .lBracket _ rfl hc.2.1, render_commaAtoms policy _ h]
      rfl

theorem render_close_brace (policy : Scalar → Bool) (atoms : List Atom)
    (hne : atoms ≠ []) :
    renderChars policy (atoms ++ [.punct .rBrace]) =
      renderChars policy atoms ++ [' ', '}'] := by
  rw [render_append]
  cases hlast : atoms.getLast? with
  | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp hlast))
  | some last =>
      simp [bridge, hlast, renderChars, gap, RustDebugText.needsSpace,
        spaceBefore, RustDebugAtoms.encode, Punct.spelling, List.append_assoc]

theorem render_record_open (policy : Scalar → Bool) (name : Word) (atoms : List Atom)
    (hne : atoms ≠ []) :
    renderChars policy ([.word name, .punct .lBrace] ++ atoms) =
      name.spelling.toList ++ [' ', '{', ' '] ++ renderChars policy atoms := by
  cases atoms with
  | nil => contradiction
  | cons first rest =>
      simp [renderChars, gap, RustDebugText.needsSpace, spaceBefore,
        spaceAfter, RustDebugText.named, RustDebugAtoms.encode,
        Punct.spelling, List.append_assoc]

theorem render_recordAtoms (policy : Scalar → Bool) (name : Word)
    (field : Word × List Atom) (fields : List (Word × List Atom))
    (h : ∀ entry ∈ field :: fields, Closed entry.2) :
    renderChars policy (recordAtoms name (field :: fields)) =
      name.spelling.toList ++ [' ', '{', ' '] ++
        commaChars ((field :: fields).map (fun entry =>
          entry.1.spelling.toList ++ [':', ' '] ++ renderChars policy entry.2)) ++ [' ', '}'] := by
  have hfields : ∀ atoms ∈ (field :: fields).map (fun entry => fieldAtoms entry.1 entry.2),
      Closed atoms := by
    intro atoms hm
    obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hm
    exact fieldAtoms_closed entry.1 entry.2 (h entry he)
  have hc : Closed (commaAtoms ((field :: fields).map (fun entry => fieldAtoms entry.1 entry.2))) := by
    rw [List.map_cons]
    apply commaAtoms_closed
    simpa only [List.map_cons] using hfields
  change renderChars policy
    (([.word name, .punct .lBrace] ++
      commaAtoms ((field :: fields).map (fun entry => fieldAtoms entry.1 entry.2))) ++
      [.punct .rBrace]) = _
  rw [render_close_brace policy _ (by simp), render_record_open policy _ _ hc.1,
    render_commaAtoms policy _ hfields]
  have heq : ((field :: fields).map (fun entry => fieldAtoms entry.1 entry.2)).map
      (renderChars policy) =
      (field :: fields).map (fun entry =>
        entry.1.spelling.toList ++ [':', ' '] ++ renderChars policy entry.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro entry he
    exact render_fieldAtoms policy entry.1 entry.2 (h entry he).1
  rw [heq]


end RegexRel.RustDebugLayout

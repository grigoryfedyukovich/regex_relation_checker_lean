module

public import RegexRel.SourceRelation.Checked.AuxRoute
public import RegexRel.SourceMatch.Trust.LexicalRoute

/-! A decoder for the selected rustc format byte arrays. It accepts short
ASCII fragments, default sequential arguments, and the terminal zero byte. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisFormatBytes

open SourceMatch.Trust.LexicalRoute (bytes shortLiteral)

def part (data : List Nat) : Option (String × List Nat) :=
  match data with
  | 192 :: _ | [0] => some ("",data)
  | _ => shortLiteral data

def fragments : Nat → List Nat → Option (List String)
  | 0, data => do
    let (literal,[0]) ← part data | none
    return [literal]
  | n + 1, data => do
    let (literal,192 :: rest) ← part data | none
    return literal :: (← fragments n rest)

def decode (size arity : Nat) (literal : String) : Option (List String) := do
  let data ← bytes literal.toList
  guard (data.length == size)
  fragments arity data

def read (rows : Array String) (line dst size arity : Nat) : Option (List String) := do
  let code ← rows[line-1]?
  let literal ← AuxRoute.between code ("        _" ++ toString dst ++ " = const b\"") "\";"
  decode size arity literal

def render : List String → List String → Option String
  | [suffix], [] => some suffix
  | literal :: more, value :: values =>
    (render more values).map (fun rest => literal ++ value ++ rest)
  | _, _ => none

theorem fragments_arity {n : Nat} {data : List Nat} {ps : List String}
    (read : fragments n data = some ps) : ps.length = n + 1 := by
  induction n generalizing data ps with
  | zero =>
    simp only [fragments,Bind.bind] at read
    obtain ⟨⟨partText,rest⟩,_,result⟩ := Option.bind_eq_some_iff.mp read
    split at result
    · cases result; rfl
    · contradiction
  | succ n ih =>
    simp only [fragments,Bind.bind] at read
    obtain ⟨⟨partText,rest⟩,_,result⟩ := Option.bind_eq_some_iff.mp read
    split at result
    next literal more =>
      obtain ⟨tail,parsed,same⟩ := Option.bind_eq_some_iff.mp result
      cases same
      simp only [List.length_cons,ih parsed]
    · contradiction

theorem read_arity {rows : Array String} {line dst size arity : Nat} {ps : List String}
    (readOk : read rows line dst size arity = some ps) : ps.length = arity + 1 := by
  unfold read at readOk
  obtain ⟨row,_,body⟩ := Option.bind_eq_some_iff.mp readOk
  obtain ⟨literal,_,code⟩ := Option.bind_eq_some_iff.mp body
  unfold decode at code
  obtain ⟨data,_,body⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp body
  exact fragments_arity ran

end RegexRel.SourceRelation.Checked.AnalysisFormatBytes

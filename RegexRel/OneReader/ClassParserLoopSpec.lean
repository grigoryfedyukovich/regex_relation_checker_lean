import RegexRel.OneReader.ClassParserClassProof
import RegexRel.OneReader.ClassParserAtomAudit
import RegexRel.OneReader.ClassParserItemModel

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (canExtendRange)
open RustCharsetPrimitives (u32Max)
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

def classLoopSpec (mode : Alphabet) (input : String) (start : Nat) (negated : Bool) :
    Nat → Bool → Nat → List Interval → Option (Val × Nat)
  | 0,_,_,_ => none
  | fuel+1,seen,pos,acc =>
    match peek input pos with
    | none => some (err (FrontendErrors.error (.node "Syntax" []) unterminated start input.utf8ByteSize FrontendErrors.absent),pos)
    | some entry =>
      if seen && entry.character == ']' then
        some (ok (expr (.node "CharSet" [CharSets.charset (finishAcc mode negated acc)]) start (entry.offset+1)),pos+1)
      else do
        let after := atomNext input pos seen
        match (atomSpec mode input pos start seen).1 with
        | .node "Err" [reason] => some (err reason,after)
        | .node "Ok" [.node "ClassAtom" [set,lLit,.node "Span" [.nat a,.nat b]]] =>
          if canExtendRange input after then
            let dash ← peek input after
            let last := atomNext input (after+1) true
            match (atomSpec mode input (after+1) start true).1 with
            | .node "Err" [reason] => some (err reason,last)
            | .node "Ok" [.node "ClassAtom" [_,rLit,.node "Span" [.nat c,.nat e]]] =>
              match lLit,rLit with
              | .node "Some" [.char l],.node "Some" [.char r] =>
                if r.toNat < l.toNat then
                  some (err (FrontendErrors.error (.node "Syntax" []) (MatchCLI.reversed l r) (min a c) (max b e) FrontendErrors.absent),last)
                else classLoopSpec mode input start negated fuel true last (RustCharsetUnion.union u32Max acc [⟨l.toNat,r.toNat⟩])
              | _,_ => some (err (FrontendErrors.error (.node "Unsupported" []) "character-class ranges require literal endpoints" dash.offset e FrontendErrors.absent),last)
            | _ => none
          else
            let xs ← decodeCharset set
            classLoopSpec mode input start negated fuel true after (RustCharsetUnion.union u32Max acc xs)
        | _ => none

def classSpec (mode : Alphabet) (input : String) (pos start : Nat) : Option (Val × Nat) :=
  classLoopSpec mode input start (hasCaret input pos) (input.toList.length+1) false
    (if hasCaret input pos then pos+1 else pos) []

end RegexRel.OneReader.ClassParser

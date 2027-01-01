import RegexRel.OneReader.ReportAssumptionsWorld

namespace RegexRel.OneReader.ReportAssumptions
open ReportAssumptionsCapture
open MatchJSON (Settings dec)
open Decimal (bound readRef)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem step {w g pc s c next t} (fuel : Nat)
    (found : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next,t)) :
    OneReader.run w g (fuel+1) pc s = OneReader.run w g fuel next t := by
  simp only [advance,Option.bind_eq_some_iff] at moved
  obtain ⟨m,body,moved⟩ := moved
  simp [OneReader.run,found,live,body,moved]

def fixedText := "regexes use full-string matching semantics"
def alphabetText (c : Settings) := String.ofList ("alphabet mode is ".toList ++
  (if c.ascii then "Ascii" else "Unicode").toList ++ "".toList)
def argumentVal (kind : String) (r : Val) := Val.node kind [r]
def formatArgs (pre post kind : String) (r : Val) :=
  Val.node "FmtArgs" [.str pre,.str post,argumentVal kind r]
def textGroup (s : Store) (field refSlot tuple extra arg array bytes link fmt : Nat)
    (kind pre post template : String) (inner : String) (res must : Nat) : Store :=
  let r := Val.ref 80 [field]
  let t := (((s.set refSlot r).set tuple (.node "," [r])).set extra r).set arg (argumentVal kind r)
  let u := (((t.set array (.node "[]" [argumentVal kind r])).set bytes (.str template)).set link (.ref array [])).set fmt (formatArgs pre post kind r)
  let result := Val.str (String.ofList (pre.toList ++ inner.toList ++ post.toList))
  (u.set res result).set must result

def st2 (c : Settings) := (((frame c).set slot backing).set 2 (boxVal 8)).set 4 (.str fixedText) |>.set 3 (.str fixedText)
def st6 (c : Settings) := textGroup (st2 c) 0 12 11 53 14 13 15 16 10 "DebugAlphabet"
  "alphabet mode is " "" "b\"\\x11alphabet mode is \\xc0\\x00" (if c.ascii then "Ascii" else "Unicode") 9 8
def st8 (c : Settings) := (((st6 c).set 7 (.ref 8 [])).set 6 (.str (alphabetText c))).set 5 (.str ((alphabetText c).toLower))
def st12 (c : Settings) := textGroup (st8 c) 1 21 20 54 23 22 24 25 19 "DisplayUsize"
  "NFA and product-state limit is " "" "b\"\\x1fNFA and product-state limit is \\xc0\\x00" (String.ofList (dec c.cap)) 18 17
def st16 (c : Settings) := textGroup (st12 c) 2 30 29 55 32 31 33 34 28 "DisplayU64"
  "timeout is " " ms" "b\"\\x0btimeout is \\xc0\\x03 ms\\x00" (String.ofList (dec c.timeout)) 27 26
def st20 (c : Settings) := textGroup (st16 c) 3 39 38 56 41 40 42 43 37 "DisplayUsize"
  "max_repeat is " "" "b\"\\x0emax_repeat is \\xc0\\x00" (String.ofList (dec c.repeatBound)) 36 35
def st24 (c : Settings) := textGroup (st20 c) 4 48 47 57 50 49 51 52 46 "DisplayBool"
  "dot_matches_newline is " "" "b\"\\x17dot_matches_newline is \\xc0\\x00" (toString c.dotNewline) 45 44

theorem startEight {img} (alphaOk : alphabetFmtCheck img = true) (c : Settings) (fuel : Nat) :
    OneReader.run (world img 8) assumptionsCode (fuel+8) 0 (frame c) =
      OneReader.run (world img 8) assumptionsCode fuel 8 (st8 c) := by
  let r := Val.ref 80 [0]
  let t1 := ((frame c).set slot backing).set 2 (boxVal 8)
  let t3 := ((((st2 c).set 12 r).set 11 (.node "," [r])).set 53 r).set 14 (argumentVal "DebugAlphabet" r)
  let t4 := (((t3.set 13 (.node "[]" [argumentVal "DebugAlphabet" r])).set 15 (.str "b\"\\x11alphabet mode is \\xc0\\x00")).set 16 (.ref 13 [])).set 10
      (formatArgs "alphabet mode is " "" "DebugAlphabet" r)
  let t5 := t4.set 9 (.str (alphabetText c))
  let t7 := ((st6 c).set 7 (.ref 8 [])).set 6 (.str (alphabetText c))
  have h0 : advance (world img 8) assumptionsCode[0] (frame c) = some (1,t1) := rfl
  have h1 : advance (world img 8) assumptionsCode[1] t1 = some (2,st2 c) := rfl
  have h2 : advance (world img 8) assumptionsCode[2] (st2 c) = some (3,t3) := by
    rcases c with ⟨a,x,y,z,b⟩; cases a <;> rfl
  have h3 : advance (world img 8) assumptionsCode[3] t3 = some (4,t4) := rfl
  have h4 : advance (world img 8) assumptionsCode[4] t4 = some (5,t5) := by
    have hv : readRef t4 r = some (alphabetVal c.ascii) := rfl
    have hfmt : formatCall img t4 (formatArgs "alphabet mode is " "" "DebugAlphabet" r) =
        some (.str (alphabetText c)) := by
      unfold formatCall
      simp only [formatArgs,argumentVal,hv,Option.bind_some]
      change (do let a ← runAlphabet img (alphabetVal c.ascii); return Val.str (String.ofList ("alphabet mode is ".toList ++ a.toList ++ "".toList))) = _
      rw [alphabet_exact alphaOk]; rfl
    change ((formatCall img t4 (formatArgs "alphabet mode is " "" "DebugAlphabet" r)).bind
      (fun v => some (v,t4))).bind (fun (v,t) => some (5,t.set 9 v)) = _
    rw [hfmt]; rfl
  have h5 : advance (world img 8) assumptionsCode[5] t5 = some (6,st6 c) := rfl
  have h6 : advance (world img 8) assumptionsCode[6] (st6 c) = some (7,t7) := rfl
  have h7 : advance (world img 8) assumptionsCode[7] t7 = some (8,st8 c) := rfl
  rw [show fuel+8=(fuel+7)+1 by omega,step (fuel+7) rfl (by decide) h0,
    show fuel+7=(fuel+6)+1 by omega,step (fuel+6) rfl (by decide) h1,
    show fuel+6=(fuel+5)+1 by omega,step (fuel+5) rfl (by decide) h2,
    show fuel+5=(fuel+4)+1 by omega,step (fuel+4) rfl (by decide) h3,
    show fuel+4=(fuel+3)+1 by omega,step (fuel+3) rfl (by decide) h4,
    show fuel+3=(fuel+2)+1 by omega,step (fuel+2) rfl (by decide) h5,
    show fuel+2=(fuel+1)+1 by omega,step (fuel+1) rfl (by decide) h6,
    step fuel rfl (by decide) h7]

end RegexRel.OneReader.ReportAssumptions

import RegexRel.OneReader.RefusalFitPackets
import RegexRel.OneReader.RefusalFitSelect

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError)
open MatchJSON (Settings)
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

inductive RefusalKind where
  | unsupported | build
  deriving DecidableEq

def RefusalKind.nameOf : RefusalKind → String
  | .unsupported => "unsupported_report"
  | .build => "build_refusal_report"

def RefusalKind.codeOf : RefusalKind → List Code
  | .unsupported => UnsupportedReport.code
  | .build => BuildRefusalCapture.refusalCode

def RefusalKind.arity : RefusalKind → Nat
  | .unsupported => 6
  | .build => 7

def refusalGate (pin img : Array String) :=
  bodyGate pin img RefusalKind.unsupported.nameOf RefusalKind.unsupported.codeOf RefusalKind.unsupported.arity &&
  bodyGate pin img RefusalKind.build.nameOf RefusalKind.build.codeOf RefusalKind.build.arity

theorem refusal_ready (cfg : Setup) (gate : refusalGate cfg.pin cfg.img = true) (f : RefusalKind) :
    BodyReady cfg f.nameOf f.codeOf f.arity := by
  cases f
  · exact body_ready (Bool.and_eq_true_iff.mp gate).1
  · exact body_ready (Bool.and_eq_true_iff.mp gate).2

def observedFrame (p : Portal) (n : RefusalKind) (f : Frame) : Frame :=
  match n with
  | .unsupported => f
  | .build => match p with
    | .membership => SyncReport.instrumentFrame n.nameOf f
    | _ => SyncReport.relationRefusalFrame f

theorem root_refusal_eval (cfg : Setup) (obs : Bool) (p : Portal) (n : RefusalKind)
    (ready : BodyReady cfg n.nameOf n.codeOf n.arity) (d : Nat) (args : List Val) (s : Store)
    (len : args.length = n.arity) (result : Option (Val × Store))
    (ran : ∀ k, 200 < k →
      let original : Frame := ⟨0,n.codeOf,cfg.fuel,0,ClosedStack.enter k args s,ClosedStack.finish k⟩
      (observedFrame p n original).invoke (fun _ => inside cfg obs d n.nameOf) = result) :
    ((machineFor cfg obs).eval (d+1) p.core).call n.nameOf args s = result := by
  obtain ⟨body,loaded,lowered,typed,arity,space⟩ := ready
  have off : LiveRelationJournal.kind n.nameOf = none := by cases n <;> rfl
  have yes : p.core.policy.child n.nameOf = true := by cases p <;> cases n <;> decide
  have notWrapperChild : ClosedCallbacks.isChildName n.nameOf = false := by cases n <;> decide
  have noStatic : staticOwner n.nameOf = none := by cases n <;> rfl
  have noTree : readsTree n.nameOf = false := by cases n <;> rfl
  have normal : cfg.pick p.core n.nameOf args s = cfg.standardPick p.core n.nameOf args s := by
    cases p <;> cases n <;> rfl
  rw [ordinary_child cfg obs p.core yes off,normal]
  rw [standardPick_present cfg p.core n.nameOf args s notWrapperChild noStatic noTree (by cases n <;> rfl) (by cases n <;> decide) loaded lowered
    typed (args_of_length arity len) space]
  have decorate : ∀ f, Sync.observeFrame p.core.journalOwner n.nameOf args s f = observedFrame p n f := by
    intro f
    cases p <;> cases n <;> rfl
  rw [decorate]
  exact ran _ (ClosedStack.cast_private body)

end RegexRel.OneReader.RefusalFit

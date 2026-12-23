module
public import RegexRel.SourceMatch.Trust.LedgerClass
public import RegexRel.SourceMatch.Trust.LedgerAtom
public import RegexRel.SourceMatch.Trust.LedgerRepeat
public import RegexRel.SourceMatch.Trust.NestedMatch

public import RegexRel.SourceMatch.Trust.NativeVectorFrames
public import RegexRel.SourceMatch.Trust.NestedLedger
public import RegexRel.SourceMatch.Trust.NestedRoot

/-! Recovered vector and receipt proofs. The complete readback including
the higher-level layer proofs is preserved in the recovery directory. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedLedger

open NestedFrames (Attempt Cat Branches Trace Layer)
open NativeVectorFrames (catFinish cat altFinish branches)
open ParserFrames (Image)
open ParserReleases (canonical)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (defaultAddress)
open RustAstAdapter (Expr)
open MatchRelG3RawNfa (NativeConfig)
variable {mir : String}

set_option maxHeartbeats 1700000

def SeqOK (go : Cat) := ∀ call i v, Valid (go call i v)
def ArmsOK (go : Branches) := ∀ call i x v, Valid (go call i x v)

theorem end_concat (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) : Valid (catFinish canonical cur s call i parts) := by
  unfold catFinish
  apply valid_bind
  intro tree
  split <;> exact recorded (Aligned.row rfl rfl (by simp))

theorem end_branch (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (x : Expr) (parts : List Expr) :
    Valid (altFinish canonical cur s call i x parts) := by
  unfold altFinish
  apply valid_bind
  intro start
  cases parts <;> exact recorded (Aligned.row rfl rfl (by simp))

theorem concat (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (rep : Nat → Attempt) (rest : Cat) (check : ∀ i, Valid (rep i)) (ih : SeqOK rest) :
    SeqOK (cat canonical cur s rep rest) := by
  intro call i v
  rw [cat]
  dsimp only
  split
  · exact end_concat cur s call i v
  · rcases ran : rep i with _|⟨e|tree,log⟩
    · exact vacant
    · apply valid_if _ _ vacant
      apply valid_before (check _ _ _ ran)
      exact recorded (Aligned.row rfl rfl (by simp))
    · exact valid_if _ (valid_before (check _ _ _ ran) (ih _ _ _)) vacant
  · exact vacant

theorem tails (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front : Cat) (rest : Branches) (check : SeqOK front) (ih : ArmsOK rest) :
    ArmsOK (branches canonical cur s front rest) := by
  intro call i x v
  rw [branches]
  dsimp only
  split
  · exact end_branch cur s call i x v
  · split
    · rename_i e start blocks _
      rcases ran : front start start [] with _|⟨e|tree,log⟩
      · exact vacant
      · apply valid_if _ _ vacant
        apply valid_before (check _ _ _ _ _ ran)
        exact recorded (Aligned.row rfl rfl (by simp))
      · exact valid_if _ (valid_before (check _ _ _ _ _ ran) (ih _ _ _ _)) vacant
    · exact vacant
  · exact vacant

theorem alternate (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front : Cat) (rest : Branches) (check : SeqOK front) (ih : ArmsOK rest) (i : Nat) :
    Valid (NestedFrames.alternate canonical cur s front rest i) := by
  unfold NestedFrames.alternate
  apply valid_bind
  intro _
  rcases ran : front i i [] with _|⟨e|tree,log⟩
  · exact vacant
  · simp only [Bind.bind,Option.bind_some]
    apply valid_if _ _ vacant
    apply valid_before (check _ _ _ _ _ ran)
    exact recorded (Aligned.row rfl rfl (by simp))
  · simp only [Bind.bind,Option.bind_some]
    exact valid_if _ (valid_before (check _ _ _ _ _ ran)
      (valid_before .seed (ih _ _ _ _))) vacant

def ValidLayer (g : Layer) :=
  (∀ i, Valid (g.leaf i)) ∧ SeqOK g.cat ∧ ArmsOK g.branches ∧ ∀ i, Valid (g.alt i)

theorem all_layers (im : Image mir) (cl : ClassCleanup.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (n : Nat) :
    ValidLayer (NestedFuel.loop NestedFuel.empty canonical im p s
      (NestedFuel.handler canonical im p s (ClassFrames.run canonical cl defaultAddress p)) n) := by
  induction n with
  | zero => exact ⟨fun _ => vacant,fun _ _ _ => vacant,fun _ _ _ _ => vacant,fun _ => vacant⟩
  | succ n ih =>
    obtain ⟨leaf,seq,more,alt⟩ := ih
    rw [NestedFuel.loop]
    exact ⟨atom im _ p s _ _ (class_run cl _ p s) alt,
      concat _ s _ _ (fun i => lifted im p s i _ (leaf i)) seq,
      tails _ s _ _ seq more,alternate _ s _ _ seq more⟩

theorem complete {hint : HintOwnership.Certificate mir} {log : Trace} {out r}
    (ok : Aligned log) (h : NestedFrames.complete hint log out = some r) :
    Aligned ⟨r.frame.nested,r.events⟩ := by
  obtain ⟨root,_,next⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨frame,used,same⟩ := Option.bind_eq_some_iff.mp next
  cases (Option.some.inj same).symm
  unfold RecursiveFrames.attach at used
  split at used
  · cases (Option.some.inj used).symm
    exact ok
  · obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp used
    cases (Option.some.inj last).symm
    exact ok

theorem aligned {files : PublicPin.Files} (c : FrameMatch.Certificate files)
    (cfg : NativeConfig) (text : String) {r : NestedFrames.Receipt}
    (ran : NestedMatch.entry c cfg text = some r) :
    Aligned ⟨r.frame.nested,r.events⟩ := by
  rw [NestedMatch.strict,NestedFuel.parse,NestedFuel.parseWith] at ran
  rw [(ParserReleases.decode_exact c.decoded).1,NestedFuel.bracket_exact] at ran
  split at ran
  · obtain ⟨⟨answer,log⟩,nested,rest⟩ := Option.bind_eq_some_iff.mp ran
    exact complete ((all_layers _ _ _ _ _).2.2.2 _ answer log nested) rest
  · contradiction

theorem cleanup {files : PublicPin.Files} (c : FrameMatch.Certificate files)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) :
    ∃ r, NestedMatch.entry c cfg text = some r ∧ r.frame.outer.output = Parse.run cfg text ∧
      r.frame.nested.flatMap ParserFrames.Event.drops = (r.events.map op).filterMap released ∧
      ∀ e ∈ r.frame.nested, Conforms e := by
  obtain ⟨r,ran,parsed⟩ := NestedMatch.entered c cfg text width
  exact ⟨r,ran,parsed,(aligned c cfg text ran).exact⟩

end RegexRel.SourceMatch.Trust.NestedLedger

module

public import RegexRel.SourceMatch.PublishRun
public import RegexRel.SourceMatch.TextOutMachine

/-! Instantiate the text arm on the two shapes reaching the public
renderer. Both observations can start anywhere on the rendering clock.
The supplied interval is in nanoseconds. The actual millisecond counter
is derived from it, including a sub-millisecond remainder. -/

@[expose] public section
namespace RegexRel.SourceMatch.TextOut
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3MeterWidths (DurationReading)
open MatchCLI (Reply utf)
open PublicPin (cli16620)
open _root_.RegexRel.SourceMatch.TextOut.Machine (execute fragment code)
open Public (Time)
open MatchRelA4TextCapacity (bodyBudget)

abbrev Endpoint := MatchRelG3CliEndpoint.Input

variable {files : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {input : Endpoint} {ans : Reply} {t : Time} {ns : Nat}
  {cfg : NativeConfig} {j : MatchConfig.Job} {r : Receipt} {ext : RegexConfig.Error → String}

def call (input : Endpoint) (ans : Reply) (start ns : Nat) : Machine.Input :=
  ⟨successfulQuote,input.options.stats,ans,0,⟨start,start + ns⟩⟩

theorem measured (input : Endpoint) (ans : Reply) (start ns : Nat) :
    (call input ans start ns).clock.ms = MatchSource.millis ns := by
  simp only [call, Machine.Clock.ms, Nat.add_sub_cancel_left, MatchSource.millis]

def Addressable (input : Endpoint) (ans : Reply) : Prop :=
  (utf (draft successfulQuote input.options.stats ans)).size < 2^64

theorem address_from_budget (typed : MatchRelA4NumericWidths.MachineReport ans)
    (room : bodyBudget ans + (if MatchText.verbose input.options.stats ans then 189 else 1) < 2^64) :
    Addressable input ans := by
  rw [Addressable, draft_exact, utf, String.toByteArray_ofList]
  exact Nat.lt_of_le_of_lt (MatchRelA4TextCapacity.draft_text_capacity _ _ typed) room

def Linked (files : ProcessPin.Files) (input : Endpoint) (ans : Reply) (start ns : Nat) : Prop :=
  ∃ text : String, files.builtin.publicFiles.cli = text.toUTF8 ∧
    cli16620.codeAt (Artifact.rows text) = cli16620.program ∧
    fragment cli16620 = code.map Machine.Op.block ∧
    (execute cli16620 (call input ans start ns)).map Except.ok = Publish.render input ans

theorem link (pin : ProcessPin.load files = some p) (text : input.options.json = false)
    (address : Addressable input ans) (time : (MatchText.metrics ans).2.2 = MatchSource.millis ns)
    (start : Nat) : Linked files input ans start ns := by
  have clock : (call input ans start ns).clock.ms =
      (MatchText.metrics (call input ans start ns).reply).2.2 :=
    (measured input ans start ns).trans time.symm
  obtain ⟨source,bytes,body,ops,eq⟩ :=
    Machine.decoded_source pin (call input ans start ns) clock address (fun _ _ => rfl)
  refine ⟨source,bytes,body,ops,?_⟩
  rw [eq, Publish.render_reference input 0 ans, text]
  rfl

theorem reply_link (pin : ProcessPin.load files = some p) (text : input.options.json = false)
    (address : Addressable input (Publish.reply j r t input.options.selection ns))
    (start : Nat) : Linked files input (Publish.reply j r t input.options.selection ns) start ns :=
  link pin text address rfl start

theorem declined_link (pin : ProcessPin.load files = some p) (text : input.options.json = false)
    (e : MatchCLI.Issue)
    (address : Addressable input (Publish.declined cfg t ns input.pattern input.subject e))
    (start : Nat) : Linked files input
      (Publish.declined cfg t ns input.pattern input.subject e) start ns :=
  link pin text address rfl start

theorem Linked.print {start : Nat} (h : Linked files input ans start ns)
    (fits : MatchCLI.FitsTime (.result ans)) :
    execute cli16620 (call input ans start ns) = some (Publish.bytes input ans) := by
  obtain ⟨_,_,_,_,eq⟩ := h
  rw [Publish.render_ok _ fits] at eq
  cases k : execute cli16620 (call input ans start ns) <;> rw [k] at eq
  · contradiction
  · exact congrArg some (Except.ok.inj (Option.some.inj eq))

theorem reply_print (pin : ProcessPin.load files = some p) (text : input.options.json = false)
    (cert : Certified ext j input.options.selection (Builtin.session t input.options.selection) t.worker r)
    (valid : t.Valid j.subject.length) (duration : DurationReading ns)
    (address : Addressable input (Publish.reply j r t input.options.selection ns)) (start : Nat) :
    let ans := Publish.reply j r t input.options.selection ns
    execute cli16620 (call input ans start ns) = some (Publish.bytes input ans) :=
  (reply_link pin text address start).print (Publish.width cert valid duration)

theorem declined_print (pin : ProcessPin.load files = some p) (text : input.options.json = false)
    (e : MatchCLI.Issue) (valid : t.Valid input.subject.length) (duration : DurationReading ns)
    (address : Addressable input (Publish.declined cfg t ns input.pattern input.subject e)) (start : Nat) :
    let ans := Publish.declined cfg t ns input.pattern input.subject e
    execute cli16620 (call input ans start ns) = some (Publish.bytes input ans) :=
  (declined_link pin text e address start).print (Publish.declined_width valid duration e)

end RegexRel.SourceMatch.TextOut

import RegexRel.OneReader.ParseFitFrame
import RegexRel.OneReader.ClosedCanonicalMatch
import RegexRel.OneReader.RankFrontier
import RegexRel.OneReader.ParserAtomNextReportCall
import RegexRel.OneReader.RelationFrontendWorld

/-! Expose the packet and immutable caller of each historical parser
record. Match and the relation commands use distinct configuration
owners, and the relation plan picks each budget by the actual text. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open ValueMemory MatchSizeBuilderCalls ParserOuter
open MatchRelG3RawNfa (NativeConfig)
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def Packet (img : Array String) (p : Portal) (cfg : NativeConfig) (form : ConfigForm)
    (r : CallRecord) : Prop :=
  ∃ text budget,
    r.args = args p text ∧ r.returned = r.caller ∧
    checkedReportParse img budget cfg form (.str text) (r.caller (owner p)) = some r.result

theorem match_parse_call (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (time : SourceMatch.Public.Time) (plan : PublicVMPlan) (vs : List Val) (s : Store) :
    (matchReference img cfg form time plan).call "parse" vs s =
      (installReportParser ClosedCallbacks.inertWorld img plan.parser cfg form).call "parse" vs s := by
  rfl

theorem match_packet {img : Array String} {cfg : NativeConfig} {form : ConfigForm}
    {time : SourceMatch.Public.Time} {plan : PublicVMPlan} {r : CallRecord}
    (old : r.Exact (matchReference img cfg form time plan)) (name : r.name = "parse") :
    Packet img .membership cfg form r := by
  unfold CallRecord.Exact at old
  rw [name,match_parse_call] at old
  simp only [installReportParser,↓reduceIte] at old
  split at old
  · rename_i arg packet
    obtain ⟨v,ran,returned⟩ := Option.bind_eq_some_iff.mp old
    have both := Prod.mk.inj (Option.some.inj returned)
    cases arg <;> try contradiction
    · rename_i text
      exact ⟨text,plan.parser,packet,both.2.symm,both.1 ▸ ran⟩
  · contradiction

/-- Evaluate the shared relation frontend's parse call on its two arguments.
The parse route uses the selected text budget and preserves the caller store. -/
theorem relation_frontend_parse (base : World) (img : Array String) (cfg : NativeConfig)
    (form : ConfigForm) (plan : RelationFrontend.FrontendPlan) (parsing building : Nat)
    (vs : List Val) (s : Store) :
    (RelationFrontend.world base img cfg form plan parsing building).call "parse" vs s =
      (match vs with
      | [.str text,.ref 994 []] => do
        let budget ← plan.parser text
        let result ← checkedReportParse img budget cfg form (.str text) (s 994)
        return (result,s)
      | _ => none) := by
  cases vs with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => cases first <;> rfl
    | cons second rest =>
      cases rest with
      | nil =>
        cases first <;> try rfl
        case str text =>
          cases second <;> try rfl
          case ref owner path =>
            cases path with
            | nil =>
              by_cases same : owner = 994
              · subst owner
                rfl
              · simp [RelationFrontend.world,same]
            | cons _ _ => simp [RelationFrontend.world]
      | cons third rest =>
        cases first <;> first | rfl | (cases second <;> simp [RelationFrontend.world])

/-- An exact relation record has the shared parser packet when its world exposes
the frontend's parse call. -/
theorem relation_packet {img : Array String} {cfg : NativeConfig} {form : ConfigForm}
    {w : World} {plan : RelationFrontend.FrontendPlan} {parsing building : Nat} {r : CallRecord}
    (route : ∀ vs s, w.call "parse" vs s =
      (RelationFrontend.world ClosedCallbacks.inertWorld img cfg form plan parsing building).call "parse" vs s)
    (p : Portal) (relation : p.core.relation = true)
    (old : r.Exact w) (name : r.name = "parse") :
    Packet img p cfg form r := by
  unfold CallRecord.Exact at old
  rw [name,route,relation_frontend_parse] at old
  have own : owner p = 994 := by
    cases p
    · cases relation
    · rfl
    · rfl
  split at old
  · rename_i text packet
    obtain ⟨pb,chosen,more⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨result,ran,returned⟩ := Option.bind_eq_some_iff.mp more
    have both := Prod.mk.inj (Option.some.inj returned)
    exact ⟨text,pb,by simpa [args,own] using packet,both.2.symm,by simpa [own,both.1,RelationFrontend.configOwner] using ran⟩
  · contradiction


theorem Packet.configuration {img p cfg form r} (packet : Packet img p cfg form r) :
    r.caller (owner p) = form.packet cfg := by
  obtain ⟨text,pb,_,_,ran⟩ := packet
  by_contra wrong
  rw [checkedReportParse_wrongConfig _ _ _ _ _ _ wrong] at ran
  contradiction

theorem Packet.exact {img p cfg form r} (packet : Packet img p cfg form r) (name : r.name = "parse")
    {w : World}
    (transfer : ∀ text pb, checkedReportParse img pb cfg form (.str text) (r.caller (owner p)) =
      some r.result → w.call "parse" (args p text) r.caller = some (r.result,r.caller)) :
    r.Exact w := by
  obtain ⟨text,pb,arg,restored,ran⟩ := packet
  simpa [CallRecord.Exact,name,arg,restored] using transfer text pb ran

def remainingOther (a : Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, r.name ∈ a.command.portal.unresolved →
    r.name ≠ "parse" → r.Exact (a.rooted w).evaluator

theorem remaining_except_parse (a : Invocation) (w : World)
    (parse : ∀ r ∈ a.reached w, r.name = "parse" → r.Exact (a.rooted w).evaluator) :
    a.remaining w ↔ remainingOther a w := by
  rw [a.remaining_iff]
  constructor
  · exact fun h r mem inside _ => h r mem inside
  · intro h r mem inside
    by_cases parser : r.name = "parse"
    · exact parse r mem parser
    · exact h r mem inside parser

end RegexRel.OneReader.ClosedRegistry.ParseFit

module

public import RegexRel.SourceRelation.Command

/-! Ordinary relation arguments before configuration. Sort only whole flag
blocks between the executable and the command. Never reorder positionals.
The actual parse_from call is still an explicit external contract on the
original vector, after the draw rewrite and file probe. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Flags
open SourceMatch
open RelationModel (Request)
open MatchRelG3CliEndpoint (Options Format)

abbrev Block := String × Option String

def switches := ["--stats", "--print-config", "--json"]
def keys := ["--config", "--alphabet", "--max-states", "--timeout-ms", "--max-repeat",
  "--dot-matches-newline", "--ci-exit-code", "--fail-on", "--backend",
  "--abstraction-inner", "--orientation"] ++ switches

def tokens (b : Block) := b.1 :: b.2.toList

def scan : List String → Option (List Block)
  | [] => some []
  | k :: xs =>
    if k ∈ switches then (scan xs).map ((k, none) :: ·)
    else match xs with
    | [] => none
    | v :: rest => (scan rest).map ((k, some v) :: ·)

def shape (b : Block) : Prop := b.2 = none ↔ b.1 ∈ switches

theorem scan_sound {xs : List String} {bs : List Block} (h : scan xs = some bs) :
    bs.flatMap tokens = xs ∧ ∀ b ∈ bs, shape b := by
  induction xs using scan.induct generalizing bs with
  | case1 => simp [scan] at h; subst bs; simp
  | case2 k xs hk ih =>
    rw [scan.eq_def] at h; simp only [ite_eq_left hk] at h
    obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨eq, valid⟩ := ih ht
    exact ⟨by simp [tokens] at eq ⊢; exact eq, List.forall_mem_cons.mpr ⟨by simp [shape,hk],valid⟩⟩
  | case3 k hk => simp [scan,hk] at h
  | case4 k hk v rest ih =>
    rw [scan.eq_def] at h; simp only [ite_eq_right hk] at h
    obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨eq, valid⟩ := ih ht
    exact ⟨by simp [tokens] at eq ⊢; exact eq, List.forall_mem_cons.mpr ⟨by simp [shape,hk],valid⟩⟩

theorem scan_complete {bs : List Block} (h : ∀ b ∈ bs, shape b) :
    scan (bs.flatMap tokens) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨here,there⟩ := List.forall_mem_cons.mp h
    specialize ih there
    rcases b with ⟨k,_ | v⟩
    · have hk : k ∈ switches := here.mp rfl
      change scan (k :: bs.flatMap tokens) = _
      rw [scan.eq_def]; simp only [ite_eq_left hk, ih, Option.map_some]
    · have hk : k ∉ switches := fun hk => nomatch here.mpr hk
      change scan (k :: v :: bs.flatMap tokens) = _
      rw [scan.eq_def]
      simp only [ite_eq_right hk, ih, Option.map_some]

def before (a b : Block) : Bool := decide (keys.idxOf a.1 ≤ keys.idxOf b.1)

theorem ordered (bs : List Block) :
    (bs.mergeSort before).Pairwise (fun a b => before a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c; simp only [before,decide_eq_true_eq]; exact Nat.le_trans
  · intro a b; simp only [before,Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total ..

theorem order_unique {as bs : List Block} (perm : as.Perm bs)
    (known : ∀ b ∈ as, b.1 ∈ keys) (unique : (as.map Prod.fst).Nodup) :
    as.mergeSort before = bs.mergeSort before := by
  have pa := List.mergeSort_perm as before
  have pb := List.mergeSort_perm bs before
  refine List.Perm.eq_of_pairwise ?_ (ordered as) (ordered bs) (pa.trans (perm.trans pb.symm))
  intro a b ha hb hab hba
  have left := pa.mem_iff.mp ha
  have right := perm.mem_iff.mpr (pb.mem_iff.mp hb)
  apply List.inj_on_of_nodup_map unique left right
  apply (List.idxOf_inj (known a left)).mp
  exact Nat.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba)

def canonical (bs : List Block) : Option (List String) :=
  if bs.all (fun b => keys.contains b.1) && decide (bs.map Prod.fst).Nodup then
    some ((bs.mergeSort before).flatMap tokens)
  else none

theorem canonical_perm {as bs : List Block} (perm : as.Perm bs) : canonical as = canonical bs := by
  have known : as.all (fun b => keys.contains b.1) = bs.all (fun b => keys.contains b.1) := perm.all_eq
  have uniq := (perm.map Prod.fst).nodup_iff
  unfold canonical
  simp only [Bool.and_eq_true,decide_eq_true_eq,← known,← uniq]
  split
  · rename_i h
    have allKeys : ∀ b ∈ as, b.1 ∈ keys := by simpa using h.1
    rw [order_unique perm allKeys h.2]
  · rfl

def normalize (xs : List String) : Option (List String) := (scan xs).bind canonical

theorem normalization_sound {xs ys : List String} (h : normalize xs = some ys) :
    ∃ as bs : List Block, scan xs = some as ∧ scan ys = some bs ∧
      as.Perm bs ∧ (as.map Prod.fst).Nodup ∧ (∀ b ∈ as, b.1 ∈ keys) ∧
      as.flatMap tokens = xs ∧ bs.flatMap tokens = ys ∧ xs.Perm ys := by
  obtain ⟨as,scanA,ok⟩ := Option.bind_eq_some_iff.mp h
  unfold canonical at ok
  split at ok
  · rename_i accepted
    cases ok
    obtain ⟨eq,valid⟩ := scan_sound scanA
    have perm := (List.mergeSort_perm as before).symm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at accepted
    refine ⟨as,_,scanA,scan_complete (fun b hb => valid b (perm.mem_iff.mpr hb)),perm,
      accepted.2,by simpa using accepted.1,eq,rfl,?_⟩
    exact eq ▸ perm.flatMap_right tokens
  · contradiction

theorem reorder {xs : List String} {as bs : List Block} (read : scan xs = some as)
    (perm : as.Perm bs) : normalize (bs.flatMap tokens) = normalize xs := by
  have ok := (scan_sound read).2
  unfold normalize
  rw [scan_complete (fun b hb => ok b (perm.mem_iff.mpr hb)),read]
  exact (canonical_perm perm).symm

def recognize (args : List String) : Option Startup.Parsed := do
  let (exe :: raw,x) ← Startup.split args.reverse | none
  let sorted ← normalize raw
  let o ← Argv.Syntax.readFlags (exe :: sorted)
  return ⟨o,x⟩

theorem recognize_suffix (exe : String) (xs : List String) (x : Request) :
    recognize ((exe :: xs) ++ Startup.suffix x) =
    (normalize xs).bind (fun ys =>
      (Argv.Syntax.readFlags (exe :: ys)).map (fun o => ⟨o,x⟩)) := by
  unfold recognize
  rw [Startup.split_suffix]
  simp only [Bind.bind,Option.bind_some]
  cases normalize xs with
  | none => rfl
  | some ys => simp only [Option.bind_some]; cases Argv.Syntax.readFlags (exe :: ys) <;> rfl

theorem recognize_reordered (exe : String) (x : Request) {xs : List String} {as bs : List Block}
    (read : scan xs = some as) (perm : as.Perm bs) :
    recognize ((exe :: bs.flatMap tokens) ++ Startup.suffix x) =
    recognize ((exe :: xs) ++ Startup.suffix x) := by
  rw [recognize_suffix,recognize_suffix,reorder read perm]

/-- Local contract on the *original*, unmodified argument vector. The
external parser only commits on accepted inputs. The file probe is still
evaluated on that original vector before the external parser can run. -/
structure Admitted (svc : Startup.Services) (args : List String) : Prop where
  native : Argv.Native args
  plain : Argv.Plain args
  probe : ∀ p, Argv.pathToProbe args = some p → svc.isFile p = false
  clap : ∀ fields, recognize args = some fields → svc.parseFrom args = some fields

theorem decoded {svc : Startup.Services} {args : List String} {p : Startup.Parsed}
    (inputs : Admitted svc args) (read : recognize args = some p) :
    Startup.decode svc args = some p := by
  have actual := inputs.clap _ read
  simp only [Startup.decode, Argv.rewrite_plain inputs.plain]
  cases hp : Argv.pathToProbe args with
  | none => exact actual
  | some path => simp [Option.any,inputs.probe path hp,actual]

/-- Recover the canonical vector and *same* typed input. Width, path, numeric,
enum and complete-consumption checks are the original field readers. -/
theorem parsed_exact {exe : String} {xs : List String} {x : Request} {p : Startup.Parsed}
    (read : recognize ((exe :: xs) ++ Startup.suffix x) = some p) :
    ∃ ys, normalize xs = some ys ∧ xs.Perm ys ∧ p.request = x ∧
      Argv.Syntax.readFlags (exe :: ys) = some p.options ∧
      Startup.recognize ((exe :: ys) ++ Startup.suffix x) = some p := by
  rw [recognize_suffix] at read
  obtain ⟨ys,ok,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨o,typed,rfl⟩ := Option.map_eq_some_iff.mp more
  obtain ⟨_,_,_,_,_,_,_,_,_,perm⟩ := normalization_sound ok
  exact ⟨ys,ok,perm,rfl,typed,Startup.syntax_read _ _ _ typed⟩

/-- A second admitted order produces exactly the same invocation, including
configuration errors, diagnostic selection, streams and CI exit. The command
implementation can be replaced on both sides by any interpretation that
refines Command.invoke. -/
theorem invoke_reordered {svc : Startup.Services} {exe : String} {x : Request}
    {xs : List String} {as bs : List Block} {p : Startup.Parsed}
    (src : Admitted svc ((exe :: xs) ++ Startup.suffix x))
    (dst : Admitted svc ((exe :: bs.flatMap tokens) ++ Startup.suffix x))
    (blocks : scan xs = some as) (perm : as.Perm bs)
    (read : recognize ((exe :: xs) ++ Startup.suffix x) = some p)
    (ctx : Canonical.Context) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    Command.invoke ctx svc ((exe :: bs.flatMap tokens) ++ Startup.suffix x) fs fmt =
    Command.invoke ctx svc ((exe :: xs) ++ Startup.suffix x) fs fmt := by
  have parsed := decoded dst ((recognize_reordered exe x blocks perm).trans read)
  simp only [Command.invoke,Startup.start,parsed,decoded src read]

/-- A specification-side parser for invoking the existing ordered theorems.
Both rewrite and file guards have already been justified on the real argv
by Admitted. No second external parse is assumed. -/
def reference : Startup.Services := ⟨fun _ => false,Startup.recognize⟩

theorem to_entry {svc : Startup.Services} {exe : String} {x : Request} {xs : List String}
    {ctx : Canonical.Context} {fs : MatchRelG3ConfigFile.Services I S} {o : Options}
    (src : Admitted svc ((exe :: xs) ++ Startup.suffix x))
    (read : recognize ((exe :: xs) ++ Startup.suffix x) = some ⟨o,x⟩)
    (silent : o.printConfig = false)
    (effective : ∃ raw, (Config.load fs o.explicit).result = .ok raw ∧
      ctx.cfg.values = Config.writes o.flags raw ∧ RegexConfig.ValidConfig ctx.cfg.values)
    (settings : Startup.Settings ctx.options o ctx.cfg) :
    ∃ ys, normalize xs = some ys ∧ Command.Entry ctx reference (exe :: ys) fs o x ∧
      ∀ fmt : Format I S, Command.invoke ctx svc ((exe :: xs) ++ Startup.suffix x) fs fmt =
        Command.invoke ctx reference ((exe :: ys) ++ Startup.suffix x) fs fmt := by
  obtain ⟨ys,sorted,perm,_,typed,_⟩ := parsed_exact read
  have rearrange : ((exe :: xs) ++ Startup.suffix x).Perm ((exe :: ys) ++ Startup.suffix x) :=
    (perm.cons exe).append_right _
  have native : Argv.Native ((exe :: ys) ++ Startup.suffix x) := by
    refine ⟨by simp,?_,fun a ha => src.native.strings a (rearrange.mem_iff.mpr ha)⟩
    rw [← rearrange.length_eq]
    exact src.native.vector
  have plain : Argv.Plain ((exe :: ys) ++ Startup.suffix x) :=
    fun a ha => src.plain a (rearrange.mem_iff.mpr ha)
  have ordinary : Startup.Ordinary reference ((exe :: ys) ++ Startup.suffix x) :=
    ⟨native,plain,fun _ _ => rfl,fun _ h => h⟩
  refine ⟨ys,sorted,⟨ordinary,typed,silent,effective,settings⟩,fun fmt => ?_⟩
  have target := Startup.decoded ordinary typed
  simp only [Command.invoke,Startup.start,decoded src read,target]

end RegexRel.SourceRelation.Checked.Flags

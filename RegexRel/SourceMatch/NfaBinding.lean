module

public import RegexRel.SourceMatch.NfaPin

/-! The NFA source spans and the MIR bodies are checked in the same call as
the M6 lookup. The external reproducibility check additionally pins the
complete build inputs, compiler and artifact identity. -/

@[expose] public section
namespace RegexRel.SourceMatch.NfaPin

structure Files where
  nfa : ByteArray
  analysis : ByteArray
  config : ByteArray
  report : ByteArray
  charset : ByteArray
  mir : ByteArray

structure Span where
  first : Nat
  count : Nat
  text : String

def Span.present (s : Span) (ls : List String) : Bool :=
  let t := ls.drop (s.first - 1)
  t.length > s.count && Artifact.join (t.take s.count) ++ "\n" == s.text

def nfaSource : List Span := [
  ⟨1, 21, r###"use crate::ast::{Expr, ExprKind};
use crate::charset::CharSet;

#[derive(Clone, Debug)]
pub struct Transition {
    pub set: CharSet,
    pub target: usize,
}

#[derive(Clone, Debug, Default)]
pub struct State {
    pub epsilon: Vec<usize>,
    pub transitions: Vec<Transition>,
}

#[derive(Clone, Debug)]
pub struct Nfa {
    pub states: Vec<State>,
    pub start: usize,
    pub accept: usize,
}
"###⟩,
  ⟨29, 1, r###"impl Nfa {
"###⟩,
  ⟨69, 17, r###"    pub fn start_subset(&self) -> Vec<usize> {
        self.epsilon_closure([self.start])
    }

    pub fn step(&self, subset: &[usize], ch: char) -> Vec<usize> {
        let mut seen = vec![false; self.states.len()];
        let mut targets = Vec::new();
        for state_id in subset {
            for transition in &self.states[*state_id].transitions {
                if transition.set.contains(ch) && !seen[transition.target] {
                    seen[transition.target] = true;
                    targets.push(transition.target);
                }
            }
        }
        self.epsilon_closure(targets)
    }
"###⟩,
  ⟨90, 7, r###"    pub fn is_accepting(&self, subset: &[usize]) -> bool {
        debug_assert!(
            subset.windows(2).all(|window| window[0] < window[1]),
            "NFA subsets must be sorted and duplicate-free"
        );
        subset.binary_search(&self.accept).is_ok()
    }
"###⟩,
  ⟨107, 37, r###"    pub fn matches(&self, input: &str) -> bool {
        let mut subset = self.start_subset();
        for ch in input.chars() {
            subset = self.step(&subset, ch);
            if subset.is_empty() {
                return false;
            }
        }
        self.is_accepting(&subset)
    }

    pub(crate) fn epsilon_closure<I>(&self, initial: I) -> Vec<usize>
    where
        I: IntoIterator<Item = usize>,
    {
        let mut visited = vec![false; self.states.len()];
        let mut stack = Vec::new();
        for state in initial {
            if !visited[state] {
                visited[state] = true;
                stack.push(state);
            }
        }
        while let Some(state) = stack.pop() {
            for target in &self.states[state].epsilon {
                if !visited[*target] {
                    visited[*target] = true;
                    stack.push(*target);
                }
            }
        }
        visited
            .into_iter()
            .enumerate()
            .filter_map(|(state, included)| included.then_some(state))
            .collect()
    }
"###⟩]

def configSource : List Span := [
  ⟨40, 8, r###"pub struct Config {
    pub alphabet: Alphabet,
    pub max_product_states: usize,
    pub timeout_ms: u64,
    pub max_repeat: usize,
    pub dot_matches_newline: bool,
    pub ci_exit_code: i32,
}
"###⟩]

def workerSourceAt (nfaImport : String) (first : Nat) : List Span := [
  ⟨1, 12, r###"use crate::charset::representative_chars;
use crate::config::Config;
"### ++ nfaImport ++ r###"
use crate::parser::{parse, FrontendError, FrontendErrorKind};
use crate::report::{
    relation, BackendInfo, Diagnostic, OrientationProbeStatistics, OrientationSelection, Report,
    Semantics, Statistics, Timings, Verdict, Witness,
};
use serde::Serialize;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::{Duration, Instant};
"###⟩,
  ⟨76, 17, r###"#[derive(Clone, Debug)]
pub struct BackendResult {
    pub status: BackendStatus,
    pub witness: Option<String>,
    pub relation: Option<String>,
    pub visited_states: usize,
    pub generated_transitions: usize,
    pub analysis_ms: u128,
    pub witness_extraction_ms: u128,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BackendStatus {
    Found,
    Exhausted,
    StateLimit,
    Timeout,
"###⟩,
  ⟨first, 71, r###"fn nfa_match_input(nfa: &Nfa, input: &str, config: &Config) -> BackendResult {
    let started = Instant::now();
    let deadline = Duration::from_millis(config.timeout_ms);
    let mut subset = nfa.start_subset();
    let mut seen: HashSet<Vec<usize>> = HashSet::new();
    seen.insert(subset.clone());
    let mut generated = 0usize;
    for ch in input.chars() {
        if started.elapsed() >= deadline {
            return BackendResult {
                status: BackendStatus::Timeout,
                witness: None,
                relation: None,
                visited_states: seen.len(),
                generated_transitions: generated,
                analysis_ms: started.elapsed().as_millis(),
                witness_extraction_ms: 0,
            };
        }
        generated += 1;
        // Always compute the transition for this character first -- only
        // *then* decide whether the resulting subset can be afforded.
        // Revisiting an already-seen subset (e.g. a self-loop) never costs
        // anything and must always be allowed to proceed, even exactly at
        // the cap; checking `seen.len() >= max_product_states` before
        // stepping (the previous behavior) rejected every non-empty input
        // whenever the cap was already reached by the *start* subset alone
        // -- e.g. `--max-states 1` made every non-empty match UNKNOWN,
        // regardless of whether the pattern ever actually needed a second
        // state. Same "intern" shape as `ResidualInterner::intern` /
        // `LinearFormInterner::intern` in derivative.rs/antimirov.rs.
        let next = nfa.step(&subset, ch);
        if !seen.contains(&next) {
            if seen.len() >= config.max_product_states {
                return BackendResult {
                    status: BackendStatus::StateLimit,
                    witness: None,
                    relation: None,
                    visited_states: seen.len(),
                    generated_transitions: generated,
                    analysis_ms: started.elapsed().as_millis(),
                    witness_extraction_ms: 0,
                };
            }
            seen.insert(next.clone());
        }
        subset = next;
    }
    let analysis_ms = started.elapsed().as_millis();
    if nfa.is_accepting(&subset) {
        BackendResult {
            status: BackendStatus::Found,
            witness: Some(input.to_owned()),
            relation: Some(relation::IN_LANGUAGE.to_owned()),
            visited_states: seen.len(),
            generated_transitions: generated,
            analysis_ms,
            witness_extraction_ms: 0,
        }
    } else {
        BackendResult {
            status: BackendStatus::Exhausted,
            witness: None,
            relation: None,
            visited_states: seen.len(),
            generated_transitions: generated,
            analysis_ms,
            witness_extraction_ms: 0,
        }
    }
}
"###⟩]

def workerSource : List Span := workerSourceAt "use crate::nfa::Nfa;" 233

def fix04WorkerSource : List Span :=
  workerSourceAt "use crate::nfa::{required_states, Nfa, NfaBuildError};" 239

def relationSource : List Span := [
  ⟨6, 6, r###"pub mod relation {
    pub const IN_BOTH: &str = "in_both";
    pub const LEFT_ONLY: &str = "left_only";
    pub const RIGHT_ONLY: &str = "right_only";
    pub const IN_LANGUAGE: &str = "in_language";
}
"###⟩]

def selected (ls : List String) (b : Body) : Bool :=
  ls.count b.signature == 1 &&
  match Artifact.readBody b.signature (ls.drop (b.line - 1)) with
  | some (s, _) => s == b.render
  | none => false

def checkText (bs : ByteArray) (test : List String → Bool) : Bool :=
  match String.fromUTF8? bs with
  | some s => test (Artifact.rows s)
  | none => false

def checkSource (spans : List Span) (data : ByteArray) : Bool :=
  checkText data fun ls => spans.all (·.present ls)

def relation : String := "const IN_LANGUAGE: &str = const \"in_language\";"

def checkMir (data : ByteArray) : Bool :=
  checkText data fun ls =>
    ls[64024]? == some relation && ls.count relation == 1 && bodies.all (selected ls)

def checkApi (f : Files) : Bool :=
  checkSource relationSource f.report && checkSource configSource f.config

/-- Both revisions retain the exact worker and type declarations at their
respective positions. Fix 04 adds the NFA build guard import. -/
def checkWorker (bs : ByteArray) : Bool :=
  checkSource workerSource bs || checkSource fix04WorkerSource bs

def load (f : Files) : Option MatchRelA1MirDecode.Lookup :=
  if checkSource nfaSource f.nfa && checkWorker f.analysis &&
      checkApi f && checkMir f.mir then
    Binding.load f.charset f.mir
  else none

theorem load_iff {f : Files} {p} :
    load f = some p ↔
      checkSource nfaSource f.nfa = true ∧ checkWorker f.analysis = true ∧
      checkApi f = true ∧ checkMir f.mir = true ∧
      Binding.load f.charset f.mir = some p := by
  simp only [load, Bool.and_eq_true]
  split <;> simp_all

theorem text_checked {bs : ByteArray} {test : List String → Bool} :
    checkText bs test = true ↔ ∃ s : String, bs = s.toUTF8 ∧ test (Artifact.rows s) = true := by
  constructor
  · intro ok
    by_cases valid : bs.IsValidUTF8
    · exact ⟨String.fromUTF8 bs valid, rfl, by
        simpa only [checkText, String.fromUTF8?, valid, ↓reduceDIte] using ok⟩
    · simp [checkText, String.fromUTF8?, valid] at ok
  · rintro ⟨s, rfl, h⟩
    unfold checkText String.fromUTF8?
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    exact h

theorem source_checked {bs : ByteArray} {spans : List Span}
    (checked : checkSource spans bs = true) :
    ∃ s : String, bs = s.toUTF8 ∧ ∀ t ∈ spans,
      Artifact.join (((Artifact.rows s).drop (t.first - 1)).take t.count) ++ "\n" = t.text := by
  obtain ⟨s, h, test⟩ := text_checked.mp checked
  refine ⟨s, h, fun t mem => ?_⟩
  have ht := List.all_eq_true.mp test t mem
  simp only [Span.present, Bool.and_eq_true, beq_iff_eq] at ht
  exact ht.2

theorem selected_iff {ls b} : selected ls b = true ↔
    ls.count b.signature = 1 ∧
    ∃ tail, Artifact.readBody b.signature (ls.drop (b.line - 1)) = some (b.render, tail) := by
  unfold selected
  cases h : Artifact.readBody b.signature (ls.drop (b.line - 1)) with
  | none => simp
  | some pair => rcases pair with ⟨text, rest⟩; simp

theorem mir_identity {f : Files} {p} (bound : load f = some p) :
    ∃ m : String, f.mir = m.toUTF8 ∧ (Artifact.rows m)[64024]? = some relation ∧
      (Artifact.rows m).count relation = 1 ∧ ∀ b ∈ bodies,
      (Artifact.rows m).count b.signature = 1 ∧
      ∃ tail, Artifact.join ((Artifact.rows m).drop (b.line - 1)) = b.render ++ Artifact.join tail := by
  obtain ⟨m, h, test⟩ := text_checked.mp (load_iff.mp bound).2.2.2.1
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  refine ⟨m, h, test.1.1, test.1.2, fun b mem => ?_⟩
  obtain ⟨unique, tail, read⟩ := selected_iff.mp (List.all_eq_true.mp test.2 b mem)
  exact ⟨unique, tail, Artifact.readBody_exact read⟩

theorem reject_missing {ls : List String} {b : Body} (absent : ls.count b.signature ≠ 1 ∨
    ∀ tail, Artifact.readBody b.signature (ls.drop (b.line - 1)) ≠ some (b.render, tail)) :
    selected ls b = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨one, t, ok⟩ := selected_iff.mp yes
  exact absent.elim (· one) (· t ok)

theorem reject_stale {f : Files} {m : String} (bytes : f.mir = m.toUTF8) {b : Body}
    (inside : b ∈ bodies) (bad : selected (Artifact.rows m) b = false) :
    load f = none := by
  cases h : load f with
  | none => rfl
  | some p =>
    have test := (load_iff.mp h).2.2.2.1
    unfold checkMir checkText at test
    rw [bytes, String.fromUTF8?, dite_eq_left (show m.toUTF8.IsValidUTF8 from m.isValidUTF8)] at test
    simp only [Bool.and_eq_true] at test
    have yes : selected (Artifact.rows m) b = true := List.all_eq_true.mp test.2 b inside
    simp [bad] at yes

end RegexRel.SourceMatch.NfaPin

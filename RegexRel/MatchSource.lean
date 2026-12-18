module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic
public import RegexRel.RustNfaArena
public import RegexRel.RustNfaMatch
public import RegexRel.RustResidualMatch

@[expose] public section

namespace RegexRel.MatchSource

structure Site where
  offset : Nat
  lines : List String
  deriving DecidableEq

def slice (s : Site) (text : List String) := (text.drop s.offset).take s.lines.length

def agrees (s : Site) (text : List String) : Bool :=
  decide (slice s text = s.lines)

theorem slice_exact (s : Site) (text : List String) :
    agrees s text = true ↔ slice s text = s.lines := by
  simp [agrees]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem slice_present {s : Site} {text : List String} (h : agrees s text = true)
    (nonempty : 0 < s.lines.length) :
    s.offset + s.lines.length ≤ text.length := by
  have e := congrArg List.length ((slice_exact ..).mp h)
  simp only [slice,List.length_take,List.length_drop] at e
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem checked_line {s : Site} {text : List String} (h : agrees s text = true)
    (i : Nat) (hi : i < s.lines.length) :
    text[s.offset+i]? = s.lines[i]? := by
  have eq := congrArg (fun xs : List String => xs[i]?) ((slice_exact ..).mp h)
  simpa [slice,List.getElem?_take,hi,List.getElem?_drop,Nat.add_comm] using eq

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem reject_line (s : Site) (text : List String) (i : Nat)
    (hi : i < s.lines.length) (different : text[s.offset+i]? ≠ s.lines[i]?) :
    agrees s text = false := by
  cases h : agrees s text
  · rfl
  · exact False.elim (different (checked_line h i hi))

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def checkedSites (sites : List Site) (text : List String) :=
  sites.all (fun s => agrees s text)

theorem checked_sites (sites : List Site) (text : List String) :
    checkedSites sites text = true ↔ ∀ s ∈ sites, slice s text = s.lines := by
  simp [checkedSites,slice_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def lower {α : Type} (sites : List Site) (program : α) (text : List String) : Option α :=
  if checkedSites sites text then some program else none

theorem lower_exact {α : Type} (sites : List Site) (program p : α) (text : List String) :
    lower sites program text = some p ↔
      (∀ s ∈ sites, slice s text = s.lines) ∧ p = program := by
  unfold lower
  by_cases h : checkedSites sites text = true
  · rw [ite_eq_left h, Option.some.injEq]
    exact ⟨fun e => ⟨(checked_sites ..).mp h,e.symm⟩,fun k => k.2.symm⟩
  · rw [ite_eq_right h]
    constructor
    · intro e; cases e
    · intro k; exact False.elim (h ((checked_sites ..).mpr k.1))

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem lowered_line {α : Type} {sites : List Site} {program p : α} {text : List String}
    (h : lower sites program text = some p) {s : Site} (mem : s ∈ sites)
    (i : Nat) (hi : i < s.lines.length) :
    text[s.offset+i]? = s.lines[i]? :=
  checked_line ((slice_exact ..).mpr ((lower_exact ..).mp h |>.1 s mem)) i hi

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def reverseSite : Site := ⟨48, [
  "    pub fn reversed(&self) -> Self {",
  "        let mut states = vec![State::default(); self.states.len()];",
  "        for (source, state) in self.states.iter().enumerate() {",
  "            for &target in &state.epsilon {",
  "                states[target].epsilon.push(source);",
  "            }",
  "            for transition in &state.transitions {",
  "                states[transition.target].transitions.push(Transition {",
  "                    set: transition.set.clone(),",
  "                    target: source,",
  "                });",
  "            }",
  "        }",
  "        Self {",
  "            states,",
  "            start: self.accept,",
  "            accept: self.start,",
  "        }",
  "    }"]⟩

inductive ReverseProgram where
  | indexedPushes
  deriving DecidableEq

def decodeReverse := lower [reverseSite] ReverseProgram.indexedPushes

theorem reverse_source (text : List String) :
    decodeReverse text = some .indexedPushes ↔ slice reverseSite text = reverseSite.lines := by
  simp [decodeReverse,lower_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem reversal_lines {text : List String} (h : decodeReverse text = some .indexedPushes) :
    text[52]? = some "                states[target].epsilon.push(source);" ∧
    text[55]? = some "                states[transition.target].transitions.push(Transition {" ∧
    text[63]? = some "            start: self.accept," ∧ text[64]? = some "            accept: self.start," := by
  have k := (reverse_source text).mp h
  have p := checked_line ((slice_exact ..).mpr k)
  exact ⟨p 4 (by decide),p 7 (by decide),p 15 (by decide),p 16 (by decide)⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def startStepSite : Site := ⟨68, [
  "    pub fn start_subset(&self) -> Vec<usize> {",
  "        self.epsilon_closure([self.start])",
  "    }",
  "",
  "    pub fn step(&self, subset: &[usize], ch: char) -> Vec<usize> {",
  "        let mut seen = vec![false; self.states.len()];",
  "        let mut targets = Vec::new();",
  "        for state_id in subset {",
  "            for transition in &self.states[*state_id].transitions {",
  "                if transition.set.contains(ch) && !seen[transition.target] {",
  "                    seen[transition.target] = true;",
  "                    targets.push(transition.target);",
  "                }",
  "            }",
  "        }",
  "        self.epsilon_closure(targets)",
  "    }",
  "",
  "    /// Return whether a canonical NFA subset contains the accept state.",
  "    ///",
  "    /// Subsets produced by this type are sorted in ascending state-ID order.",
  "    pub fn is_accepting(&self, subset: &[usize]) -> bool {",
  "        debug_assert!(",
  "            subset.windows(2).all(|window| window[0] < window[1]),",
  "            \"NFA subsets must be sorted and duplicate-free\"",
  "        );",
  "        subset.binary_search(&self.accept).is_ok()",
  "    }"]⟩
def membershipSite : Site := ⟨106, [
  "    pub fn matches(&self, input: &str) -> bool {",
  "        let mut subset = self.start_subset();",
  "        for ch in input.chars() {",
  "            subset = self.step(&subset, ch);",
  "            if subset.is_empty() {",
  "                return false;",
  "            }",
  "        }",
  "        self.is_accepting(&subset)",
  "    }"]⟩
def closureSite : Site := ⟨117, [
  "    pub(crate) fn epsilon_closure<I>(&self, initial: I) -> Vec<usize>",
  "    where",
  "        I: IntoIterator<Item = usize>,",
  "    {",
  "        let mut visited = vec![false; self.states.len()];",
  "        let mut stack = Vec::new();",
  "        for state in initial {",
  "            if !visited[state] {",
  "                visited[state] = true;",
  "                stack.push(state);",
  "            }",
  "        }",
  "        while let Some(state) = stack.pop() {",
  "            for target in &self.states[state].epsilon {",
  "                if !visited[*target] {",
  "                    visited[*target] = true;",
  "                    stack.push(*target);",
  "                }",
  "            }",
  "        }",
  "        visited",
  "            .into_iter()",
  "            .enumerate()",
  "            .filter_map(|(state, included)| included.then_some(state))",
  "            .collect()",
  "    }"]⟩

def decodeGraphOps := lower [startStepSite,membershipSite,closureSite] ()

theorem graph_source (text : List String) :
    decodeGraphOps text = some () ↔
      slice startStepSite text = startStepSite.lines ∧
      slice membershipSite text = membershipSite.lines ∧
      slice closureSite text = closureSite.lines := by
  simp [decodeGraphOps,lower_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def defaultSite : Site := ⟨219, [
  "    fn match_input(",
  "        &self,",
  "        _expr: &crate::ast::Expr,",
  "        nfa: &Nfa,",
  "        input: &str,",
  "        config: &Config,",
  "    ) -> BackendResult {",
  "        nfa_match_input(nfa, input, config)",
  "    }"]⟩
def nfaMatchSite : Site := ⟨232, [
  "fn nfa_match_input(nfa: &Nfa, input: &str, config: &Config) -> BackendResult {",
  "    let started = Instant::now();",
  "    let deadline = Duration::from_millis(config.timeout_ms);",
  "    let mut subset = nfa.start_subset();",
  "    let mut seen: HashSet<Vec<usize>> = HashSet::new();",
  "    seen.insert(subset.clone());",
  "    let mut generated = 0usize;",
  "    for ch in input.chars() {",
  "        if started.elapsed() >= deadline {",
  "            return BackendResult {",
  "                status: BackendStatus::Timeout,",
  "                witness: None,",
  "                relation: None,",
  "                visited_states: seen.len(),",
  "                generated_transitions: generated,",
  "                analysis_ms: started.elapsed().as_millis(),",
  "                witness_extraction_ms: 0,",
  "            };",
  "        }",
  "        generated += 1;",
  "        // Always compute the transition for this character first -- only",
  "        // *then* decide whether the resulting subset can be afforded.",
  "        // Revisiting an already-seen subset (e.g. a self-loop) never costs",
  "        // anything and must always be allowed to proceed, even exactly at",
  "        // the cap; checking `seen.len() >= max_product_states` before",
  "        // stepping (the previous behavior) rejected every non-empty input",
  "        // whenever the cap was already reached by the *start* subset alone",
  "        // -- e.g. `--max-states 1` made every non-empty match UNKNOWN,",
  "        // regardless of whether the pattern ever actually needed a second",
  "        // state. Same \"intern\" shape as `ResidualInterner::intern` /",
  "        // `LinearFormInterner::intern` in derivative.rs/antimirov.rs.",
  "        let next = nfa.step(&subset, ch);",
  "        if !seen.contains(&next) {",
  "            if seen.len() >= config.max_product_states {",
  "                return BackendResult {",
  "                    status: BackendStatus::StateLimit,",
  "                    witness: None,",
  "                    relation: None,",
  "                    visited_states: seen.len(),",
  "                    generated_transitions: generated,",
  "                    analysis_ms: started.elapsed().as_millis(),",
  "                    witness_extraction_ms: 0,",
  "                };",
  "            }",
  "            seen.insert(next.clone());",
  "        }",
  "        subset = next;",
  "    }",
  "    let analysis_ms = started.elapsed().as_millis();",
  "    if nfa.is_accepting(&subset) {",
  "        BackendResult {",
  "            status: BackendStatus::Found,",
  "            witness: Some(input.to_owned()),",
  "            relation: Some(relation::IN_LANGUAGE.to_owned()),",
  "            visited_states: seen.len(),",
  "            generated_transitions: generated,",
  "            analysis_ms,",
  "            witness_extraction_ms: 0,",
  "        }",
  "    } else {",
  "        BackendResult {",
  "            status: BackendStatus::Exhausted,",
  "            witness: None,",
  "            relation: None,",
  "            visited_states: seen.len(),",
  "            generated_transitions: generated,",
  "            analysis_ms,",
  "            witness_extraction_ms: 0,",
  "        }",
  "    }",
  "}"]⟩

inductive WorkerProgram where
  | nfa | derivative | antimirov
  deriving DecidableEq

def decodeNfaMatch := lower [defaultSite,nfaMatchSite] WorkerProgram.nfa

theorem nfa_source (text : List String) :
    decodeNfaMatch text = some .nfa ↔
      slice defaultSite text = defaultSite.lines ∧ slice nfaMatchSite text = nfaMatchSite.lines := by
  simp [decodeNfaMatch,lower_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem nfa_poll_sites {text : List String} (h : decodeNfaMatch text = some .nfa) :
    text[233]? = some "    let started = Instant::now();" ∧
    text[240]? = some "        if started.elapsed() >= deadline {" ∧
    text[251]? = some "        generated += 1;" ∧
    text[263]? = some "        let next = nfa.step(&subset, ch);" ∧
    text[280]? = some "    let analysis_ms = started.elapsed().as_millis();" := by
  have p := checked_line ((slice_exact ..).mpr ((nfa_source text).mp h).2)
  exact ⟨p 1 (by decide),p 8 (by decide),p 19 (by decide),p 31 (by decide),p 48 (by decide)⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def orientationSite : Site := ⟨768, [
  "    fn match_input(",
  "        &self,",
  "        expr: &crate::ast::Expr,",
  "        nfa: &Nfa,",
  "        input: &str,",
  "        config: &Config,",
  "    ) -> BackendResult {",
  "        if self.orientation == Orientation::Auto {",
  "            self.clear_selection();",
  "        }",
  "        match self.orientation {",
  "            Orientation::Reversed => {",
  "                let reversed_expr = expr.reversed();",
  "                let reversed_nfa = nfa.reversed();",
  "                let reversed_input = reverse_string(input);",
  "                map_reversed_result(self.inner.match_input(",
  "                    &reversed_expr,",
  "                    &reversed_nfa,",
  "                    &reversed_input,",
  "                    config,",
  "                ))",
  "            }",
  "            Orientation::Forward | Orientation::Auto => {",
  "                self.inner.match_input(expr, nfa, input, config)",
  "            }",
  "        }",
  "    }"]⟩
def reverseTextSite : Site := ⟨462, [
  "fn reverse_string(value: &str) -> String {",
  "    value.chars().rev().collect()",
  "}",
  "",
  "fn map_reversed_result(mut result: BackendResult) -> BackendResult {",
  "    if let Some(witness) = result.witness.as_mut() {",
  "        *witness = reverse_string(witness);",
  "    }",
  "    result",
  "}"]⟩

def decodeOrientation := lower [orientationSite,reverseTextSite] ()

theorem orientation_source (text : List String) :
    decodeOrientation text = some () ↔
      slice orientationSite text = orientationSite.lines ∧ slice reverseTextSite text = reverseTextSite.lines := by
  simp [decodeOrientation,lower_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem routing_lines {text : List String} (h : decodeOrientation text = some ()) :
    text[776]? = some "            self.clear_selection();" ∧
    text[780]? = some "                let reversed_expr = expr.reversed();" ∧
    text[781]? = some "                let reversed_nfa = nfa.reversed();" ∧
    text[782]? = some "                let reversed_input = reverse_string(input);" ∧
    text[791]? = some "                self.inner.match_input(expr, nfa, input, config)" := by
  have p := checked_line ((slice_exact ..).mpr ((orientation_source text).mp h).1)
  exact ⟨p 8 (by decide),p 12 (by decide),p 13 (by decide),p 14 (by decide),p 23 (by decide)⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def astSite : Site := ⟨39, [
  "    pub fn reversed(&self) -> Self {",
  "        let kind = match &self.kind {",
  "            ExprKind::Empty => ExprKind::Empty,",
  "            ExprKind::Literal(ch) => ExprKind::Literal(*ch),",
  "            ExprKind::CharSet(set) => ExprKind::CharSet(set.clone()),",
  "            ExprKind::Concat(parts) => {",
  "                ExprKind::Concat(parts.iter().rev().map(Expr::reversed).collect())",
  "            }",
  "            ExprKind::Alt(branches) => ExprKind::Alt(branches.iter().map(Expr::reversed).collect()),",
  "            ExprKind::Repeat { expr, min, max } => ExprKind::Repeat {",
  "                expr: Box::new(expr.reversed()),",
  "                min: *min,",
  "                max: *max,",
  "            },",
  "            ExprKind::AnchorStart => ExprKind::AnchorEnd,",
  "            ExprKind::AnchorEnd => ExprKind::AnchorStart,",
  "        };",
  "        Self {",
  "            kind,",
  "            span: self.span,",
  "        }",
  "    }"]⟩

def decodeAst := lower [astSite] ()

theorem ast_source (text : List String) :
    decodeAst text = some () ↔ slice astSite text = astSite.lines := by
  simp [decodeAst,lower_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def derivativeOverride : Site := ⟨463, [
  "    fn match_input(&self, expr: &Expr, _nfa: &Nfa, input: &str, config: &Config) -> BackendResult {",
  "        match_brzozowski(expr, input, config)",
  "    }"]⟩
def derivativeIntern : Site := ⟨506, [
  "    fn intern(&mut self, state: Reg, max_states: usize) -> Option<usize> {",
  "        if let Some(&id) = self.ids.get(&state) {",
  "            return Some(id);",
  "        }",
  "        if self.states.len() >= max_states {",
  "            return None;",
  "        }",
  "        let id = self.states.len();",
  "        self.states.push(state.clone());",
  "        self.ids.insert(state, id);",
  "        Some(id)",
  "    }",
  "}",
  ""]⟩
def derivativeLoop : Site := ⟨522, [
  "fn match_brzozowski(expr: &Expr, input: &str, config: &Config) -> BackendResult {",
  "    let started = Instant::now();",
  "    let deadline = Duration::from_millis(config.timeout_ms);",
  "    let mut interner = ResidualInterner::new(from_expr(expr));",
  "    let mut transitions: HashMap<(usize, char), usize> = HashMap::new();",
  "    // Spans the whole walk, like `search_product`'s/`search_single`'s own",
  "    // caches -- previously this call site had no cache at all, so each new",
  "    // (state, char) transition's derivative was computed from a cold",
  "    // start even when it shared large suffixes with transitions already",
  "    // computed earlier in the same walk.",
  "    let mut cache: HashMap<(Reg, char), Reg> = HashMap::new();",
  "    let mut current = 0usize;",
  "    let mut generated = 0usize;",
  "",
  "    for ch in input.chars() {",
  "        if started.elapsed() >= deadline {",
  "            return BackendResult {",
  "                status: BackendStatus::Timeout,",
  "                witness: None,",
  "                relation: None,",
  "                visited_states: interner.states.len(),",
  "                generated_transitions: generated,",
  "                analysis_ms: started.elapsed().as_millis(),",
  "                witness_extraction_ms: 0,",
  "            };",
  "        }",
  "        generated += 1;",
  "        let next = match transitions.get(&(current, ch)) {",
  "            Some(&id) => id,",
  "            None => {",
  "                let next_reg = interner.states[current].derivative(ch, &mut cache);",
  "                match interner.intern(next_reg, config.max_product_states) {",
  "                    Some(id) => {",
  "                        transitions.insert((current, ch), id);",
  "                        id",
  "                    }",
  "                    None => {",
  "                        return BackendResult {",
  "                            status: BackendStatus::StateLimit,",
  "                            witness: None,",
  "                            relation: None,",
  "                            visited_states: interner.states.len(),",
  "                            generated_transitions: generated,",
  "                            analysis_ms: started.elapsed().as_millis(),",
  "                            witness_extraction_ms: 0,",
  "                        };",
  "                    }",
  "                }",
  "            }",
  "        };",
  "        current = next;",
  "        // Empty residual: no continuation can accept.",
  "        if matches!(interner.states[current].kind(), RegKind::Null) {",
  "            break;",
  "        }",
  "    }",
  "",
  "    let analysis_ms = started.elapsed().as_millis();",
  "    let reg = &interner.states[current];",
  "    if reg.nullable() {",
  "        BackendResult {",
  "            status: BackendStatus::Found,",
  "            witness: Some(input.to_owned()),",
  "            relation: Some(relation::IN_LANGUAGE.to_owned()),",
  "            visited_states: interner.states.len(),",
  "            generated_transitions: generated,",
  "            analysis_ms,",
  "            witness_extraction_ms: 0,",
  "        }",
  "    } else {",
  "        BackendResult {",
  "            status: BackendStatus::Exhausted,",
  "            witness: None,",
  "            relation: None,",
  "            visited_states: interner.states.len(),",
  "            generated_transitions: generated,",
  "            analysis_ms,",
  "            witness_extraction_ms: 0,",
  "        }",
  "    }",
  "}"]⟩

def decodeDerivative := lower [derivativeOverride,derivativeIntern,derivativeLoop] WorkerProgram.derivative

theorem derivative_source (text : List String) :
    decodeDerivative text = some .derivative ↔
      slice derivativeOverride text = derivativeOverride.lines ∧
      slice derivativeIntern text = derivativeIntern.lines ∧ slice derivativeLoop text = derivativeLoop.lines := by
  simp [decodeDerivative,lower_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def partialOverride : Site := ⟨844, [
  "    fn match_input(&self, expr: &Expr, _nfa: &Nfa, input: &str, config: &Config) -> BackendResult {",
  "        match_antimirov(expr, input, config)",
  "    }"]⟩
def partialIntern : Site := ⟨894, [
  "    fn intern(&mut self, state: LinearForm, max_states: usize) -> Option<usize> {",
  "        if let Some(&id) = self.ids.get(&state) {",
  "            return Some(id);",
  "        }",
  "        if self.states.len() >= max_states {",
  "            return None;",
  "        }",
  "        let id = self.states.len();",
  "        self.states.push(state.clone());",
  "        self.ids.insert(state, id);",
  "        Some(id)",
  "    }"]⟩
def partialLoop : Site := ⟨908, [
  "fn match_antimirov(expr: &Expr, input: &str, config: &Config) -> BackendResult {",
  "    let started = Instant::now();",
  "    let deadline = Duration::from_millis(config.timeout_ms);",
  "    let mut interner = LinearFormInterner::new(LinearForm::singleton(from_expr(expr)));",
  "    // Finer-grained than `transitions` below: caches individual `Reg`",
  "    // partial derivatives, which different interned `LinearForm` states",
  "    // can still share as members even when the states themselves differ,",
  "    // so it keeps paying for itself across states, not just within",
  "    // repeated visits to the same one.",
  "    let mut pd_cache: HashMap<(Reg, char), RawForm> = HashMap::new();",
  "    let mut transitions: HashMap<(usize, char), usize> = HashMap::new();",
  "    let mut current = 0usize;",
  "    let mut generated = 0usize;",
  "",
  "    for ch in input.chars() {",
  "        if started.elapsed() >= deadline {",
  "            return BackendResult {",
  "                status: BackendStatus::Timeout,",
  "                witness: None,",
  "                relation: None,",
  "                visited_states: interner.states.len(),",
  "                generated_transitions: generated,",
  "                analysis_ms: started.elapsed().as_millis(),",
  "                witness_extraction_ms: 0,",
  "            };",
  "        }",
  "        generated += 1;",
  "        let next = match transitions.get(&(current, ch)) {",
  "            Some(&id) => id,",
  "            None => {",
  "                let next_form = partial_der_form(&interner.states[current], ch, &mut pd_cache);",
  "                match interner.intern(next_form, config.max_product_states) {",
  "                    Some(id) => {",
  "                        transitions.insert((current, ch), id);",
  "                        id",
  "                    }",
  "                    None => {",
  "                        return BackendResult {",
  "                            status: BackendStatus::StateLimit,",
  "                            witness: None,",
  "                            relation: None,",
  "                            visited_states: interner.states.len(),",
  "                            generated_transitions: generated,",
  "                            analysis_ms: started.elapsed().as_millis(),",
  "                            witness_extraction_ms: 0,",
  "                        };",
  "                    }",
  "                }",
  "            }",
  "        };",
  "        current = next;",
  "        if interner.states[current].is_empty() {",
  "            break;",
  "        }",
  "    }",
  "",
  "    let analysis_ms = started.elapsed().as_millis();",
  "    let form = &interner.states[current];",
  "    if form.nullable() {",
  "        BackendResult {",
  "            status: BackendStatus::Found,",
  "            witness: Some(input.to_owned()),",
  "            relation: Some(relation::IN_LANGUAGE.to_owned()),",
  "            visited_states: interner.states.len(),",
  "            generated_transitions: generated,",
  "            analysis_ms,",
  "            witness_extraction_ms: 0,",
  "        }",
  "    } else {",
  "        BackendResult {",
  "            status: BackendStatus::Exhausted,",
  "            witness: None,",
  "            relation: None,",
  "            visited_states: interner.states.len(),",
  "            generated_transitions: generated,",
  "            analysis_ms,",
  "            witness_extraction_ms: 0,",
  "        }",
  "    }",
  "}"]⟩

def decodePartial := lower [partialOverride,partialIntern,partialLoop] WorkerProgram.antimirov

theorem partial_source (text : List String) :
    decodePartial text = some .antimirov ↔
      slice partialOverride text = partialOverride.lines ∧
      slice partialIntern text = partialIntern.lines ∧ slice partialLoop text = partialLoop.lines := by
  simp [decodePartial,lower_exact]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

structure Sources where
  nfa : List String
  analysis : List String
  ast : List String
  derivative : List String
  partials : List String

def qualify (s : Sources) : Bool :=
  (decodeReverse s.nfa == some .indexedPushes) &&
  (decodeGraphOps s.nfa == some ()) &&
  (decodeNfaMatch s.analysis == some .nfa) &&
  (decodeOrientation s.analysis == some ()) &&
  (decodeAst s.ast == some ()) &&
  (decodeDerivative s.derivative == some .derivative) &&
  (decodePartial s.partials == some .antimirov)

theorem qualifies (s : Sources) : qualify s = true ↔
    decodeReverse s.nfa = some .indexedPushes ∧ decodeGraphOps s.nfa = some () ∧
    decodeNfaMatch s.analysis = some .nfa ∧ decodeOrientation s.analysis = some () ∧
    decodeAst s.ast = some () ∧ decodeDerivative s.derivative = some .derivative ∧
    decodePartial s.partials = some .antimirov := by
  simp [qualify,Bool.and_eq_true,and_assoc]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem changed_reverse {s : Sources} (i : Nat) (hi : i < reverseSite.lines.length)
    (h : s.nfa[reverseSite.offset+i]? ≠ reverseSite.lines[i]?) :
    qualify s = false := by
  cases k : qualify s
  · rfl
  · exact False.elim (h (checked_line ((slice_exact ..).mpr
      ((reverse_source _).mp ((qualifies _).mp k).1)) i hi))

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def millis (n : Nat) : Nat := n / 1000000

theorem poll_boundary (d n : Nat) : d ≤ millis n ↔ d * 1000000 ≤ n := by
  unfold millis
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem poll_timely (d n : Nat) : millis n < d ↔ n < d * 1000000 := by
  rw [← not_le, poll_boundary,not_le]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def elapsed (start stamp : Nat) := stamp - start

theorem absolute_poll (start stamp d : Nat) (ok : start ≤ stamp) :
    d ≤ millis (elapsed start stamp) ↔ start + d * 1000000 ≤ stamp := by
  rw [poll_boundary]
  unfold elapsed
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem elapsed_mono {start a b : Nat} (h : a ≤ b) :
    millis (elapsed start a) ≤ millis (elapsed start b) := by
  unfold millis elapsed
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def durationFits (d : Nat) := d < 2^64
def asNanos (d : Nat) := d * 1000000

theorem duration_bound (d : Nat) (fits : durationFits d) : asNanos d < 2^84 := by
  unfold durationFits at fits
  unfold asNanos
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem elapsed_floor (n : Nat) :
    1000000 * millis n ≤ n ∧ n < 1000000 * (millis n + 1) := by
  unfold millis
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

structure Samples where
  start : Nat
  stamps : Nat → Nat
  ordered : ∀ ⦃i j : Nat⦄, i ≤ j → stamps i ≤ stamps j
  afterStart : ∀ i, start ≤ stamps i

def nanos (s : Samples) (i : Nat) := elapsed s.start (s.stamps i)
def clock (s : Samples) (i : Nat) := millis (nanos s i)

theorem clock_order (s : Samples) {i j : Nat} (h : i ≤ j) : clock s i ≤ clock s j := by
  exact elapsed_mono (s.ordered h)

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def Timely (s : Samples) (d n : Nat) :=
  ∀ i < n, clock s i < d

theorem timely_last (s : Samples) (d n : Nat) :
    Timely s d (n+1) ↔ clock s n < d := by
  refine ⟨fun h => h n (by omega),fun h i k => ?_⟩
  exact lt_of_le_of_lt (clock_order s (by omega : i ≤ n)) h

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem terminal_after (s : Samples) (p i : Nat) (used : i < p) :
    clock s i ≤ clock s p :=
  clock_order s (Nat.le_of_lt used)

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem first_expiration (s : Samples) (d k : Nat) :
    (Timely s d k ∧ d ≤ clock s k) ↔
      (d ≤ clock s k ∧ ∀ i < k, nanos s i < asNanos d) := by
  simp only [Timely,clock,asNanos,poll_timely]
  exact and_comm

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem empty_timely (s : Samples) (d : Nat) : Timely s d 0 := by
  intro i h
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem expiration_persists (s : Samples) (d i j : Nat) (h : i ≤ j)
    (late : d ≤ clock s i) : d ≤ clock s j :=
  Nat.le_trans late (clock_order s h)

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem absolute_window (s : Samples) (d n : Nat) :
    Timely s d (n+1) ↔ s.stamps n < s.start + asNanos d := by
  rw [timely_last,← not_le]
  change ¬ d ≤ millis (elapsed s.start (s.stamps n)) ↔ _
  rw [absolute_poll _ _ _ (s.afterStart n)]
  exact not_le

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem timed_out_publication (s : Samples) (d p : Nat) (late : d ≤ clock s p) :
    d ≤ clock s (p+1) := expiration_persists s d p (p+1) (by omega) late

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem late_publication_example :
    ∃ s : Samples, Timely s 1 1 ∧ 1 ≤ clock s 1 := by
  let s : Samples := ⟨0,fun i => i*1000000,fun i j h => Nat.mul_le_mul_right _ h,fun _ => Nat.zero_le _⟩
  refine ⟨s,?_ ,?_⟩
  · rw [show (1 : Nat) = 0+1 by rfl,timely_last]
    decide
  · decide

end RegexRel.MatchSource

namespace RegexRel.MatchSource

inductive Exit where
  | yes | no | timeout | limit
  deriving DecidableEq

structure Cursor (Q : Type) where
  current : Q
  seen : List Q
  generated : Nat
  deriving DecidableEq

structure Outcome (Q : Type) where
  state : Cursor Q
  exit : Exit
  polls : Nat
  deriving DecidableEq

def begin (q : Q) : Cursor Q := ⟨q,[q],0⟩

theorem begin_counts (q : Q) :
    (begin q).seen.length = 1 ∧ (begin q).generated = 0 := ⟨rfl,rfl⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def install [DecidableEq Q] (p : Cursor Q) (q : Q) : Cursor Q :=
  ⟨q,if q ∈ p.seen then p.seen else q :: p.seen,p.generated+1⟩

theorem install_counts [DecidableEq Q] (p : Cursor Q) (q : Q) :
    (install p q).generated = p.generated+1 ∧
    (install p q).seen.length = p.seen.length + (if q ∈ p.seen then 0 else 1) := by
  by_cases h : q ∈ p.seen <;> simp [install,h]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem install_invariant [DecidableEq Q] (p : Cursor Q) (q : Q) (h : p.seen.Nodup) :
    (install p q).seen.Nodup ∧ q ∈ (install p q).seen := by
  by_cases old : q ∈ p.seen <;> simp [install,old,h,List.nodup_cons]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def admitKey [DecidableEq Q] (cap : Nat) (p : Cursor Q) (q : Q) : Bool :=
  decide (q ∈ p.seen ∨ p.seen.length < cap)

theorem key_admitted [DecidableEq Q] (cap : Nat) (p : Cursor Q) (q : Q) :
    admitKey cap p q = true ↔ q ∈ p.seen ∨ p.seen.length < cap := by
  simp [admitKey]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem key_refused [DecidableEq Q] (cap : Nat) (p : Cursor Q) (q : Q) :
    admitKey cap p q = false ↔ q ∉ p.seen ∧ cap ≤ p.seen.length := by
  simp [admitKey]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem install_cap [DecidableEq Q] {cap : Nat} {p : Cursor Q} {q : Q}
    (h : p.seen.length ≤ cap) (ok : admitKey cap p q = true) :
    (install p q).seen.length ≤ cap := by
  rw [(install_counts p q).2]
  rcases (key_admitted ..).mp ok with old | room
  · simpa [old] using h
  · split <;> omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def finish (p : Cursor Q) (yes : Bool) : Outcome Q :=
  ⟨p,if yes then .yes else .no,p.generated⟩

def timeout (p : Cursor Q) : Outcome Q := ⟨p,.timeout,p.generated+1⟩
def refusal (p : Cursor Q) : Outcome Q :=
  ⟨{p with generated := p.generated+1},.limit,p.generated+1⟩

theorem terminal_counts (p : Cursor Q) (b : Bool) :
    (finish p b).polls = p.generated ∧
    (timeout p).polls = (timeout p).state.generated+1 ∧
    (refusal p).polls = (refusal p).state.generated :=
  ⟨rfl,rfl,rfl⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

def walk [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap deadline : Nat) (ticks : Nat → Nat) : List A → Cursor Q → Outcome Q
  | [],p => finish p (accept p.current)
  | c :: cs,p =>
    if deadline ≤ ticks p.generated then timeout p else
    let q := step p.current c
    if admitKey cap p q then
      let next := install p q
      if dead q then finish next (accept q) else walk step accept dead cap deadline ticks cs next
    else refusal p

theorem walk_empty [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (p : Cursor Q) :
    walk step accept dead cap d ticks [] p = finish p (accept p.current) := rfl

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem walk_timeout [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (p : Cursor Q) (c : A) (cs : List A)
    (late : d ≤ ticks p.generated) :
    walk step accept dead cap d ticks (c::cs) p = timeout p := by
  simp [walk,late]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem walk_refusal [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (p : Cursor Q) (c : A) (cs : List A)
    (early : ticks p.generated < d) (blocked : admitKey cap p (step p.current c) = false) :
    walk step accept dead cap d ticks (c::cs) p = refusal p := by
  simp [walk,Nat.not_le.mpr early,blocked]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem walk_dead [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (p : Cursor Q) (c : A) (cs : List A)
    (early : ticks p.generated < d) (ok : admitKey cap p (step p.current c) = true)
    (stop : dead (step p.current c) = true) :
    walk step accept dead cap d ticks (c::cs) p =
      finish (install p (step p.current c)) (accept (step p.current c)) := by
  simp [walk,Nat.not_le.mpr early,ok,stop]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem walk_live [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (p : Cursor Q) (c : A) (cs : List A)
    (early : ticks p.generated < d) (ok : admitKey cap p (step p.current c) = true)
    (live : dead (step p.current c) = false) :
    walk step accept dead cap d ticks (c::cs) p =
      walk step accept dead cap d ticks cs (install p (step p.current c)) := by
  simp [walk,Nat.not_le.mpr early,ok,live]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem walk_cap [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (w : List A) (p : Cursor Q)
    (h : p.seen.length ≤ cap) :
    (walk step accept dead cap d ticks w p).state.seen.length ≤ cap := by
  induction w generalizing p with
  | nil => exact h
  | cons c cs ih =>
    rw [walk]
    split
    · exact h
    next late =>
      dsimp only
      split
      next ok =>
        have bound := install_cap h ok
        split
        · exact bound
        · exact ih _ bound
      · exact h

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem walk_generated [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (w : List A) (p : Cursor Q) :
    p.generated ≤ (walk step accept dead cap d ticks w p).state.generated ∧
    (walk step accept dead cap d ticks w p).state.generated ≤ p.generated+w.length := by
  induction w generalizing p with
  | nil => simp [walk,finish]
  | cons c cs ih =>
    rw [walk]; split
    · simp [timeout]
    · dsimp only
      split
      · split
        · simp [finish,install]
        · have k := ih (install p (step p.current c))
          simp only [install_counts,List.length_cons] at k ⊢
          omega
      · simp [refusal]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem walk_polls [DecidableEq Q] (step : Q → A → Q) (accept dead : Q → Bool)
    (cap d : Nat) (ticks : Nat → Nat) (w : List A) (p : Cursor Q) :
    let o := walk step accept dead cap d ticks w p
    o.polls = o.state.generated + (if o.exit = .timeout then 1 else 0) := by
  induction w generalizing p with
  | nil => simp [walk,finish]; by_cases h : accept p.current = true <;> simp [h]
  | cons c cs ih =>
    rw [walk]; split
    · simp [timeout]
    · dsimp only
      split
      · split
        · simp [finish]; by_cases h : accept (step p.current c) = true <;> simp [h]
        · exact ih _
      · simp [refusal]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

inductive Write where
  | epsilon (target source : Nat)
  | labeled (target source : Nat) (label : RustAstAdapter.CheckedSet)
  deriving DecidableEq

def destination : Write → Nat
  | .epsilon t _ | .labeled t _ _ => t

def push (w : Write) (s : State) : State :=
  match w with
  | .epsilon _ i => ⟨s.epsilon ++ [i],s.transitions⟩
  | .labeled _ i l => ⟨s.epsilon,s.transitions ++ [⟨l,i⟩]⟩

def indexed (a : Array State) (w : Write) : Option (Array State) :=
  if h : destination w < a.size then
    some (a.set (destination w) (push w a[destination w]) h)
  else none

theorem indexed_domain (a : Array State) (w : Write) :
    (∃ b, indexed a w = some b) ↔ destination w < a.size := by
  unfold indexed
  split <;> simp [*]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem indexed_size {a b : Array State} {w : Write} (h : indexed a w = some b) :
    b.size = a.size := by
  unfold indexed at h
  split at h
  · cases h
    simp
  · cases h

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem indexed_row {a b : Array State} {w : Write} (h : indexed a w = some b)
    (i : Nat) (hi : i < a.size) :
    b[i]'(by rw [indexed_size h]; exact hi) =
      if destination w = i then push w a[i] else a[i] := by
  unfold indexed at h
  split at h
  next ok =>
    cases h
    by_cases e : destination w = i
    · subst i
      simp
    · rw [ite_eq_right e]
      exact Array.getElem_set_ne ok hi e
  · cases h

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem epsilon_write {a b : Array State} {t i : Nat} (ht : t < a.size)
    (h : indexed a (.epsilon t i) = some b) :
    (b[t]'(by rw [indexed_size h]; exact ht)).epsilon = a[t].epsilon ++ [i] ∧
    (b[t]'(by rw [indexed_size h]; exact ht)).transitions = a[t].transitions := by
  have k := indexed_row h t ht
  simp [destination] at k
  rw [k]
  exact ⟨rfl,rfl⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem labeled_write {a b : Array State} {t i : Nat} {l : RustAstAdapter.CheckedSet}
    (ht : t < a.size) (h : indexed a (.labeled t i l) = some b) :
    (b[t]'(by rw [indexed_size h]; exact ht)).transitions = a[t].transitions ++ [⟨l,i⟩] ∧
    (b[t]'(by rw [indexed_size h]; exact ht)).epsilon = a[t].epsilon := by
  have k := indexed_row h t ht
  simp [destination] at k
  rw [k]
  exact ⟨rfl,rfl⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def rowWrites (i : Nat) (s : State) :=
  s.epsilon.map (fun t => Write.epsilon t i) ++
    s.transitions.map (fun e => Write.labeled e.target i e.label)

theorem row_destinations (i : Nat) (s : State) :
    (rowWrites i s).map destination = s.epsilon ++ s.transitions.map Transition.target := by
  simp [rowWrites,destination,List.map_map,Function.comp_def]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def executeWrites : Array State → List Write → Option (Array State)
  | a,[] => some a
  | a,w::ws => (indexed a w).bind (fun b => executeWrites b ws)

theorem execute_size {a b : Array State} {ws : List Write}
    (h : executeWrites a ws = some b) : b.size = a.size := by
  induction ws generalizing a with
  | nil => cases h; rfl
  | cons w ws ih =>
    obtain ⟨c,k,t⟩ := Option.bind_eq_some_iff.mp h
    exact (ih t).trans (indexed_size k)

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem execute_append (a : Array State) (xs ys : List Write) :
    executeWrites a (xs++ys) = (executeWrites a xs).bind (fun b => executeWrites b ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append,executeWrites,Option.bind_assoc]
    cases indexed a w <;> simp [ih]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def Targets (n : Nat) (ws : List Write) := ∀ w ∈ ws, destination w < n

theorem executes_iff (a : Array State) (ws : List Write) :
    (∃ b, executeWrites a ws = some b) ↔ Targets a.size ws := by
  induction ws generalizing a with
  | nil => simp [executeWrites,Targets]
  | cons w ws ih =>
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨c,k,t⟩ := Option.bind_eq_some_iff.mp h
      have ok := (indexed_domain a w).mp ⟨c,k⟩
      have rest := (ih c).mp ⟨b,t⟩
      rw [indexed_size k] at rest
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok
      · exact rest v hv
    · intro ok
      obtain ⟨b,k⟩ := (indexed_domain a w).mpr (ok w (by simp))
      have rest : Targets b.size ws := by
        rw [indexed_size k]
        exact fun v hv => ok v (List.mem_cons_of_mem _ hv)
      obtain ⟨c,t⟩ := (ih b).mpr rest
      exact ⟨c,Option.bind_eq_some_iff.mpr ⟨b,k,t⟩⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def flattenRows : Nat → List State → List Write
  | _,[] => []
  | i,s::ss => rowWrites i s ++ flattenRows (i+1) ss

def nestedRows : Nat → List State → Array State → Option (Array State)
  | _,[],a => some a
  | i,s::ss,a => (executeWrites a (rowWrites i s)).bind (nestedRows (i+1) ss)

theorem nested_flat (i : Nat) (ss : List State) (a : Array State) :
    nestedRows i ss a = executeWrites a (flattenRows i ss) := by
  induction ss generalizing i a with
  | nil => rfl
  | cons s ss ih =>
    rw [nestedRows,flattenRows,execute_append]
    cases executeWrites a (rowWrites i s) <;> simp [ih]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem row_origin (i : Nat) (ss : List State) (w : Write) :
    w ∈ flattenRows i ss ↔ ∃ j : Nat, ∃ h : j < ss.length,
      w ∈ rowWrites (i+j) (ss[j]'h) := by
  induction ss generalizing i with
  | nil => simp [flattenRows]
  | cons s ss ih =>
    rw [flattenRows,List.mem_append,ih]
    constructor
    · rintro (h | ⟨j,b,h⟩)
      · exact ⟨0,by simp,by simpa using h⟩
      · exact ⟨j+1,by simp; omega,by simpa [Nat.add_assoc,Nat.add_comm 1] using h⟩
    · rintro ⟨j,b,h⟩
      cases j with
      | zero => exact .inl (by simpa using h)
      | succ j => exact .inr ⟨j,by simp at b; exact b,by simpa [Nat.add_assoc,Nat.add_comm 1] using h⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem row_safe {rs : Resources} {g : Nfa} (ok : NfaWF rs g)
    (i : Nat) {s : State} (mem : s ∈ g.states) : Targets g.states.length (rowWrites i s) := by
  intro w hw
  rw [rowWrites,List.mem_append] at hw
  rcases hw with h | h
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact ok.epsilonTargets s mem t ht
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact ok.labeledTargets s mem e he

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem tape_safe {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    Targets g.states.length (flattenRows 0 g.states) := by
  intro w hw
  obtain ⟨i,hi,hw⟩ := (row_origin ..).mp hw
  exact row_safe ok (0+i) (List.getElem_mem hi) w hw

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def blankArray (n : Nat) : Array State := Array.replicate n ⟨[],[]⟩

def reverseArray (g : Nfa) : Option Nfa :=
  (nestedRows 0 g.states (blankArray g.states.length)).map
    (fun a => ⟨a.toList,g.accept,g.start⟩)

theorem array_success {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    ∃ h, reverseArray g = some h ∧ h.states.length = g.states.length ∧
      h.start = g.accept ∧ h.accept = g.start := by
  have fit := tape_safe ok
  have sz : (blankArray g.states.length).size = g.states.length := by simp [blankArray]
  obtain ⟨a,p⟩ := (executes_iff (blankArray g.states.length) (flattenRows 0 g.states)).mpr (by rw [sz]; exact fit)
  refine ⟨⟨a.toList,g.accept,g.start⟩,?_,?_,rfl,rfl⟩
  · simp [reverseArray,nested_flat,p]
  · rw [Array.length_toList,execute_size p,sz]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def reverseFromSource (text : List String) (g : Nfa) :=
  (decodeReverse text).bind (fun _ => reverseArray g)

theorem source_reverse {text : List String} (h : decodeReverse text = some .indexedPushes)
    (g : Nfa) : reverseFromSource text g = reverseArray g := by
  simp [reverseFromSource,h]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem source_reverse_domain {text : List String} {rs : Resources} {g : Nfa}
    (ok : NfaWF rs g) :
    (∃ x, reverseFromSource text g = some x) ↔ decodeReverse text = some .indexedPushes := by
  cases k : decodeReverse text with
  | none => simp [reverseFromSource,k]
  | some a =>
    cases a
    obtain ⟨x,p,_⟩ := array_success ok
    simp [reverseFromSource,k,p]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def localWrite (i : Nat) (s : State) (w : Write) : State :=
  if destination w = i then push w s else s

theorem execute_row {a b : Array State} {ws : List Write}
    (ran : executeWrites a ws = some b) (i : Nat) (hi : i < a.size) :
    b[i]'(by rw [execute_size ran]; exact hi) = ws.foldl (localWrite i) a[i] := by
  induction ws generalizing a with
  | nil => cases ran; rfl
  | cons w ws ih =>
    obtain ⟨c,k,t⟩ := Option.bind_eq_some_iff.mp ran
    have hc : i < c.size := by rw [indexed_size k]; exact hi
    rw [ih t hc,List.foldl_cons,indexed_row k i hi]
    rfl

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def epsAt (i : Nat) : Write → Option Nat
  | .epsilon t src => if t = i then some src else none
  | .labeled _ _ _ => none

theorem fold_eps (i : Nat) (s : State) (ws : List Write) :
    (ws.foldl (localWrite i) s).epsilon = s.epsilon ++ ws.filterMap (epsAt i) := by
  induction ws generalizing s with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons,ih]
    cases w with
    | epsilon t src => by_cases h : t = i <;> simp [localWrite,destination,epsAt,push,h,List.append_assoc]
    | labeled t src l => by_cases h : t = i <;> simp [localWrite,destination,epsAt,push,h,List.filterMap_cons]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def labelsAt (i : Nat) : Write → Option Transition
  | .epsilon _ _ => none
  | .labeled t src l => if t = i then some ⟨l,src⟩ else none

theorem fold_labels (i : Nat) (s : State) (ws : List Write) :
    (ws.foldl (localWrite i) s).transitions = s.transitions ++ ws.filterMap (labelsAt i) := by
  induction ws generalizing s with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons,ih]
    cases w with
    | epsilon t src => by_cases h : t = i <;> simp [localWrite,destination,labelsAt,push,h,List.filterMap_cons]
    | labeled t src l => by_cases h : t = i <;> simp [localWrite,destination,labelsAt,push,h,List.append_assoc]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem reverse_vectors {g h : Nfa} (ran : reverseArray g = some h) (i : Nat)
    (hi : i < g.states.length) :
    ∃ hj : i < h.states.length,
      (h.states[i]'hj).epsilon = (flattenRows 0 g.states).filterMap (epsAt i) ∧
      (h.states[i]'hj).transitions = (flattenRows 0 g.states).filterMap (labelsAt i) := by
  rw [reverseArray,nested_flat] at ran
  obtain ⟨a,k,rfl⟩ := Option.map_eq_some_iff.mp ran
  have hs : i < (blankArray g.states.length).size := by simpa [blankArray] using hi
  have row := execute_row k i hs
  have initial : (blankArray g.states.length)[i]'hs = ⟨[],[]⟩ := by simp [blankArray]
  rw [initial] at row
  have bound : i < a.toList.length := by rw [Array.length_toList,execute_size k]; exact hs
  refine ⟨bound,?_,?_⟩
  · simpa [row] using fold_eps i (⟨[],[]⟩ : State) (flattenRows 0 g.states)
  · simpa [row] using fold_labels i (⟨[],[]⟩ : State) (flattenRows 0 g.states)

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem row_eps (i t : Nat) (s : State) :
    (rowWrites i s).filterMap (epsAt t) =
      (s.epsilon.filter (fun x => x == t)).map (fun _ => i) := by
  rw [rowWrites,List.filterMap_append]
  have skip : (s.transitions.map (fun e => Write.labeled e.target i e.label)).filterMap (epsAt t) = [] := by
    induction s.transitions with
    | nil => rfl
    | cons e es ih => simp [epsAt]
  rw [skip,List.append_nil]
  induction s.epsilon with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = t <;> simp [epsAt,h,ih]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem row_labels (i t : Nat) (s : State) :
    (rowWrites i s).filterMap (labelsAt t) =
      (s.transitions.filter (fun e => e.target == t)).map (fun e => ⟨e.label,i⟩) := by
  rw [rowWrites,List.filterMap_append]
  have skip : (s.epsilon.map (fun x => Write.epsilon x i)).filterMap (labelsAt t) = [] := by
    induction s.epsilon with
    | nil => rfl
    | cons x xs ih => simp [labelsAt]
  rw [skip,List.nil_append]
  induction s.transitions with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.target = t <;> simp [labelsAt,h,ih]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem eps_tape (i : Nat) (ss : List State) (t src : Nat) :
    src ∈ (flattenRows i ss).filterMap (epsAt t) ↔
      ∃ j : Nat, ∃ h : j < ss.length, src = i+j ∧ t ∈ ss[j].epsilon := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w,hw,eq⟩
    obtain ⟨j,h,hw⟩ := (row_origin ..).mp hw
    have e : src ∈ (rowWrites (i+j) ss[j]).filterMap (epsAt t) := List.mem_filterMap.mpr ⟨w,hw,eq⟩
    rw [row_eps,List.mem_map] at e
    obtain ⟨x,hx,e⟩ := e
    have k := List.mem_filter.mp hx
    have r : x = t := by simpa using k.2
    exact ⟨j,h,e.symm,r ▸ k.1⟩
  · rintro ⟨j,h,rfl,he⟩
    have e : i+j ∈ (rowWrites (i+j) ss[j]).filterMap (epsAt t) := by
      rw [row_eps,List.mem_map]
      exact ⟨t,List.mem_filter.mpr ⟨he,by simp⟩,rfl⟩
    obtain ⟨w,hw,k⟩ := List.mem_filterMap.mp e
    exact ⟨w,(row_origin ..).mpr ⟨j,h,hw⟩,k⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem labeled_tape (i : Nat) (ss : List State) (t : Nat) (e : Transition) :
    e ∈ (flattenRows i ss).filterMap (labelsAt t) ↔
      ∃ j : Nat, ∃ h : j < ss.length, e.target = i+j ∧ ⟨e.label,t⟩ ∈ ss[j].transitions := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w,hw,eq⟩
    obtain ⟨j,h,hw⟩ := (row_origin ..).mp hw
    have e' : e ∈ (rowWrites (i+j) ss[j]).filterMap (labelsAt t) := List.mem_filterMap.mpr ⟨w,hw,eq⟩
    rw [row_labels,List.mem_map] at e'
    obtain ⟨x,hx,rfl⟩ := e'
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hx
    have same : x.target = t := by simpa using ht
    exact ⟨j,h,rfl,by cases x; simp_all⟩
  · rintro ⟨j,h,k,he⟩
    have e' : e ∈ (rowWrites (i+j) ss[j]).filterMap (labelsAt t) := by
      rw [row_labels,List.mem_map]
      refine ⟨⟨e.label,t⟩,List.mem_filter.mpr ⟨he,by simp⟩,?_⟩
      cases e; simp_all
    obtain ⟨w,hw,q⟩ := List.mem_filterMap.mp e'
    exact ⟨w,(row_origin ..).mpr ⟨j,h,hw⟩,q⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem source_eps {text : List String} {g h : Nfa}
    (src : decodeReverse text = some .indexedPushes)
    (ran : reverseFromSource text g = some h) (t i : Nat) (ht : t < g.states.length) :
    ∃ hj : t < h.states.length,
      i ∈ (h.states[t]'hj).epsilon ↔
        ∃ hi : i < g.states.length, t ∈ g.states[i].epsilon := by
  rw [source_reverse src] at ran
  obtain ⟨hj,e,_⟩ := reverse_vectors ran t ht
  refine ⟨hj,?_⟩
  rw [e,eps_tape]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨j,h,rfl,hm⟩
    exact ⟨h,hm⟩
  · rintro ⟨hi,k⟩
    exact ⟨i,hi,rfl,k⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem reverse_target_safety {g h : Nfa} (ran : reverseArray g = some h)
    (t : Nat) (ht : t < g.states.length) :
    ∃ hj : t < h.states.length,
      (∀ i ∈ (h.states[t]'hj).epsilon, i < g.states.length) ∧
      (∀ e ∈ (h.states[t]'hj).transitions, e.target < g.states.length) := by
  obtain ⟨hj,he,hl⟩ := reverse_vectors ran t ht
  refine ⟨hj,?_,?_⟩
  · intro i hi
    rw [he,eps_tape] at hi
    obtain ⟨j,k,e,_⟩ := hi
    omega
  · intro e hi
    rw [hl,labeled_tape] at hi
    obtain ⟨j,k,e,_⟩ := hi
    omega

theorem count_cons (s : State) (ss : List State) :
    edgeCount (s::ss) = s.epsilon.length+s.transitions.length+edgeCount ss := rfl

theorem push_count (w : Write) (s : State) :
    (push w s).epsilon.length+(push w s).transitions.length =
      s.epsilon.length+s.transitions.length+1 := by
  cases w <;> simp [push] <;> omega

theorem set_count (a : List State) (i : Nat) (hi : i < a.length) (w : Write) :
    edgeCount (a.set i (push w a[i])) = edgeCount a+1 := by
  induction a generalizing i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero =>
      change edgeCount (push w s::ss) = edgeCount (s::ss)+1
      rw [count_cons,count_cons,push_count]
      omega
    | succ i =>
      have k : i < ss.length := by simpa using hi
      change edgeCount (s::ss.set i (push w ss[i])) = edgeCount (s::ss)+1
      rw [count_cons,count_cons,ih i k]
      omega

theorem indexed_cost {a b : Array State} {w : Write} (h : indexed a w = some b) :
    edgeCount b.toList = edgeCount a.toList+1 := by
  unfold indexed at h
  split at h
  next k =>
    cases h
    rw [Array.toList_set]
    exact set_count a.toList (destination w) (by simpa using k) w
  · cases h

theorem sequence_cost {a b : Array State} {ws : List Write}
    (ran : executeWrites a ws = some b) :
    edgeCount b.toList = edgeCount a.toList+ws.length := by
  induction ws generalizing a with
  | nil => cases ran; simp
  | cons w ws ih =>
    obtain ⟨c,k,t⟩ := Option.bind_eq_some_iff.mp ran
    rw [ih t,indexed_cost k,List.length_cons]
    omega

theorem tape_count (i : Nat) (ss : List State) :
    (flattenRows i ss).length = edgeCount ss := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih => simp [flattenRows,rowWrites,ih,count_cons,Nat.add_assoc]

theorem blank_count (n : Nat) : edgeCount (blankArray n).toList = 0 := by
  simp only [blankArray,Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,count_cons,ih]; rfl

theorem reverse_cost {g h : Nfa} (ran : reverseArray g = some h) :
    edgeCount h.states = edgeCount g.states := by
  rw [reverseArray,nested_flat] at ran
  obtain ⟨a,p,rfl⟩ := Option.map_eq_some_iff.mp ran
  exact (sequence_cost p).trans (by rw [blank_count,tape_count,Nat.zero_add])

theorem reverse_valid {rs : Resources} {g h : Nfa} (ok : NfaWF rs g)
    (ran : reverseArray g = some h) : NfaWF rs h := by
  obtain ⟨f,p,sz,a,b⟩ := array_success ok
  obtain rfl := Option.some.inj (p.symm.trans ran)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [sz]; exact ok.stateSlots
  · rw [sz]; exact ok.wordBound
  · rw [reverse_cost ran]; exact ok.edgeSlots
  · intro s hs t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
    have k : i < g.states.length := by omega
    obtain ⟨hj,e,_⟩ := reverse_vectors ran i k
    rw [e,eps_tape] at ht
    obtain ⟨j,hj,eq,_⟩ := ht
    omega
  · intro s hs e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
    have k : i < g.states.length := by omega
    obtain ⟨hj,_,l⟩ := reverse_vectors ran i k
    rw [l,labeled_tape] at he
    obtain ⟨j,hj,eq,_⟩ := he
    omega
  · intro s hs e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
    have k : i < g.states.length := by omega
    obtain ⟨hj,_,l⟩ := reverse_vectors ran i k
    rw [l,labeled_tape] at he
    obtain ⟨j,hj,_,hm⟩ := he
    exact ok.labels _ (List.getElem_mem hj) ⟨e.label,i⟩ hm
  · rw [a,sz]; exact ok.acceptValid
  · rw [b,sz]; exact ok.startValid

theorem reverse_shape {rs : Resources} {g h : Nfa} (ok : NfaWF rs g)
    (ran : reverseArray g = some h) :
    h.states.length = g.states.length ∧ h.start = g.accept ∧ h.accept = g.start := by
  obtain ⟨x,p,sz,a,b⟩ := array_success ok
  exact Option.some.inj (p.symm.trans ran) ▸ ⟨sz,a,b⟩

theorem array_reversed_edge {g h : Nfa} (ran : reverseArray g = some h)
    (sz : h.states.length = g.states.length)
    (p q : Fin h.states.length) (label : Option Scalar) :
    StoredEdge h p label q ↔ StoredEdge g (Fin.cast sz q) label (Fin.cast sz p) := by
  have hp : p.val < g.states.length := by rw [← sz]; exact p.isLt
  obtain ⟨hj,ep,lab⟩ := reverse_vectors ran p.val hp
  cases label with
  | none =>
    change q.val ∈ h.states[p.val].epsilon ↔ p.val ∈ g.states[(Fin.cast sz q).val].epsilon
    rw [ep,eps_tape]
    constructor
    · rintro ⟨i,hi,k,mem⟩
      have eq : q.val = i := by simpa using k
      simpa only [Fin.val_cast,eq] using mem
    · intro mem
      exact ⟨q.val,(Fin.cast sz q).isLt,by simp,mem⟩
  | some c =>
    simp only [StoredEdge, lab, labeled_tape,Fin.val_cast]
    constructor
    · rintro ⟨e,⟨i,hi,k,mem⟩,dest,interval⟩
      have same : i = q.val := by omega
      exact ⟨⟨e.label,p.val⟩,by simpa only [same] using mem,rfl,interval⟩
    · rintro ⟨e,mem,dest,interval⟩
      refine ⟨⟨e.label,q.val⟩,⟨q.val,(Fin.cast sz q).isLt,by simp,?_⟩,rfl,interval⟩
      cases e
      simp_all

theorem array_reverse_path {S : Type} (edge : S → Option Scalar → S → Prop)
    {p q word} (path : EPath edge p word q) :
    EPath (fun start label finish => edge finish label start) q word.reverse p := by
  induction path with
  | refl q => exact .refl q
  | step letter next tail ih =>
    have same : letter.toList.reverse = letter.toList := by cases letter <;> rfl
    rw [List.reverse_append,same]
    exact EPath.append ih (EPath.single letter next)

theorem array_reverse_language {rs : Resources} {g h : Nfa} (ok : NfaWF rs g)
    (ran : reverseArray g = some h) (w : List Scalar) :
    w ∈ (interpret h (reverse_valid ok ran)).toMathlib.accepts ↔
      w.reverse ∈ (interpret g ok).toMathlib.accepts := by
  obtain ⟨sz,a,b⟩ := reverse_shape ok ran
  rw [← FinENFA.accepts_iff_mathlib,← FinENFA.accepts_iff_mathlib]
  constructor
  · rintro ⟨p,pStart,q,qAccept,path⟩
    have pName : p.val = g.accept := (congrArg Fin.val (Finset.mem_singleton.mp pStart)).trans a
    have qName : q.val = g.start := (of_decide_eq_true qAccept).trans b
    have backed := array_reverse_path _ path
    refine ⟨Fin.cast sz q,?_,Fin.cast sz p,?_,?_⟩
    · apply Finset.mem_singleton.mpr
      exact Fin.ext qName
    · exact decide_eq_true pName
    · apply EPath.map (Fin.cast sz) _ backed
      intro source label target edge
      exact (interpret_edge_iff ok _ _ _).mpr
        ((array_reversed_edge ran sz target source _).mp
          ((interpret_edge_iff (reverse_valid ok ran) _ _ _).mp edge))
  · rintro ⟨p,pStart,q,qAccept,path⟩
    have pName : p.val = h.accept := (congrArg Fin.val (Finset.mem_singleton.mp pStart)).trans b.symm
    have qName : q.val = h.start := (of_decide_eq_true qAccept).trans a.symm
    have backed := array_reverse_path _ path
    let uncast := Fin.cast sz.symm
    refine ⟨uncast q,?_,uncast p,?_,?_⟩
    · apply Finset.mem_singleton.mpr
      exact Fin.ext qName
    · exact decide_eq_true pName
    · have lifted : (interpret h (reverse_valid ok ran)).Path
          (uncast q) w.reverse.reverse (uncast p) := by
        apply EPath.map uncast _ backed
        intro source label target edge
        apply (interpret_edge_iff (reverse_valid ok ran) _ _ _).mpr
        apply (array_reversed_edge ran sz (uncast source) (uncast target) _).mpr
        simpa [uncast] using (interpret_edge_iff ok _ _ _).mp edge
      simpa using lifted

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena
open RustNfaMatch (Trace Position Report advance finish expired atLimit)

theorem trace_timely {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {p : Position} {r : Report} (h : Trace g slots cap d (clock s) w p r) :
    ∀ i, p.cursor ≤ i → i < r.position.cursor → clock s i < d := by
  induction h with
  | finish h => intro i a b; simp only [RustNfaMatch.finish] at b; omega
  | timeout h => intro i a b; simp only [expired] at b; omega
  | limit a b c d => intro i h k; simp only [atLimit] at k; omega
  | @take p c w q r early moved room rest ih =>
    intro i a b
    by_cases eq : i = p.cursor
    · simpa [eq] using early
    · exact ih i (by change p.cursor+1 ≤ i; omega) b

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena
open RustNfaMatch (Trace Position Report advance finish expired atLimit)

theorem trace_stop_poll {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {p : Position} {r : Report} (h : Trace g slots cap d (clock s) w p r) :
    (r.stop = .timeout → d ≤ clock s r.position.cursor) ∧
    (∀ key, r.stop = .stateLimit key → clock s r.position.cursor < d) := by
  induction h with
  | finish h => simp [RustNfaMatch.finish]
  | timeout h => simp [expired,h]
  | limit a b c d => simp [atLimit,a]
  | take _ _ _ _ ih => exact ih

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena
open RustNfaMatch (Trace Position Report)

theorem trace_timeout_time {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {p : Position} {r : Report} (h : Trace g slots cap d (clock s) w p r)
    (out : r.stop = .timeout) :
    d ≤ clock s r.position.cursor ∧ d ≤ clock s r.polls := by
  have late := (trace_stop_poll h).1 out
  have flags := (RustNfaMatch.trace_resource_contract h).2.2.2.2
  rw [out] at flags
  rw [flags.2.1]
  exact ⟨late,timed_out_publication s d _ late⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena
open RustNfaMatch (Report run initial loop)

theorem run_timeout {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {r : Report} (ran : run g slots cap d (clock s) w = some r)
    (late : r.stop = .timeout) :
    Timely s d r.position.cursor ∧ d ≤ clock s r.position.cursor ∧
      r.polls = r.position.cursor+1 ∧ d ≤ clock s r.polls := by
  obtain ⟨q,p,k⟩ := Option.bind_eq_some_iff.mp ran
  have tr := (RustNfaMatch.loop_trace ..).mp k
  have timely := trace_timely tr
  have endtime := trace_timeout_time tr late
  have flags := (RustNfaMatch.trace_resource_contract tr).2.2.2.2
  rw [late] at flags
  exact ⟨fun i h => timely i (Nat.zero_le _) h,endtime.1,flags.2.1,endtime.2⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena
open RustNfaMatch (Report run initial)

theorem run_decided {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {r : Report} {answer : Bool} (ran : run g slots cap d (clock s) w = some r)
    (out : r.stop = .decided answer) :
    Timely s d w.length ∧ r.polls = w.length ∧ r.transitions = w.length := by
  obtain ⟨q,p,k⟩ := Option.bind_eq_some_iff.mp ran
  have tr := (RustNfaMatch.loop_trace ..).mp k
  have flags := (RustNfaMatch.trace_resource_contract tr).2.2.2.2
  rw [out] at flags
  simp only [initial,Nat.zero_add] at flags
  exact ⟨fun i h => trace_timely tr i (Nat.zero_le _) (flags.1 ▸ h),
    flags.2.1.trans flags.1,flags.2.2.trans flags.1⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena
open RustNfaMatch (Report run initial)

theorem run_limit {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {r : Report} {key : RustNfaMatch.Key} (ran : run g slots cap d (clock s) w = some r)
    (out : r.stop = .stateLimit key) :
    Timely s d r.polls ∧ r.transitions = r.polls ∧ key ∉ r.position.seen := by
  obtain ⟨q,p,k⟩ := Option.bind_eq_some_iff.mp ran
  have tr := (RustNfaMatch.loop_trace ..).mp k
  have flags := (RustNfaMatch.trace_resource_contract tr).2.2.2.2
  rw [out] at flags
  have last := (trace_stop_poll tr).2 key out
  have polls := flags.2.2.2.1
  exact ⟨fun i h => by rw [polls] at h; exact lt_of_le_of_lt (clock_order s (by omega)) last,
    flags.2.2.2.2.trans polls.symm,flags.2.1⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena
open RustNfaMatch (run)

theorem nfa_completion {rs : Resources} {g : Nfa} (ok : NfaWF rs g)
    (slots cap d : Nat) (fit : g.states.length ≤ slots) (s : Samples) (w : List Scalar)
    (states : w.length+1 ≤ cap)
    (early : ∀ i < w.length, s.stamps i < s.start+asNanos d) :
    ∃ r a, run g slots cap d (clock s) w = some r ∧ r.stop = .decided a := by
  apply RustNfaMatch.scalar_length_bound ok fit states
  intro i hi
  have h := early i hi
  rw [← not_le]
  change ¬ d ≤ millis (elapsed s.start (s.stamps i))
  rw [absolute_poll _ _ _ (s.afterStart i)]
  exact Nat.not_le.mpr h

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def timedNfa (g : Nfa) (slots cap d : Nat) (s : Samples) (w : List Scalar) :=
  (RustNfaMatch.run g slots cap d (clock s) w).map fun r => (r,clock s r.polls)

theorem timed_nfa_exact {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {r : RustNfaMatch.Report} {ms : Nat} :
    timedNfa g slots cap d s w = some (r,ms) ↔
      RustNfaMatch.run g slots cap d (clock s) w = some r ∧ ms = clock s r.polls := by
  unfold timedNfa
  constructor
  · intro h
    obtain ⟨x,k,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨k,rfl⟩
  · rintro ⟨h,rfl⟩
    simp [h]

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem timed_nfa_timeout {g : Nfa} {slots cap d : Nat} {s : Samples} {w : List Scalar}
    {r : RustNfaMatch.Report} {ms : Nat}
    (ran : timedNfa g slots cap d s w = some (r,ms)) (out : r.stop = .timeout) :
    d ≤ ms ∧ r.transitions+1 = r.polls := by
  obtain ⟨p,rfl⟩ := (timed_nfa_exact).mp ran
  obtain ⟨_,_,_,late⟩ := run_timeout p out
  obtain ⟨q,k,h⟩ := Option.bind_eq_some_iff.mp p
  have flags := (RustNfaMatch.trace_resource_contract ((RustNfaMatch.loop_trace ..).mp h)).2.2.2.2
  rw [out] at flags
  exact ⟨late,by rw [flags.2.1,flags.2.2]⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch (Model Report)
open RustDerivativeSearch (Limits)

def limits (cap d : Nat) (s : Samples) : Limits := ⟨cap,d,clock s⟩

def residualPolls (r : Report K) :=
  r.after.generated + (if r.stop = .timeout then 1 else 0)

def timedResidual [DecidableEq K] (m : Model K) (k : K) (cap d : Nat)
    (s : Samples) (w : List Scalar) :=
  let r := RustResidualMatch.run m (limits cap d s) k w
  (r,clock s (residualPolls r))

theorem residual_terminal [DecidableEq K] (m : Model K) (k : K) (cap d : Nat)
    (s : Samples) (w : List Scalar) :
    (timedResidual m k cap d s w).2 =
      clock s (residualPolls (timedResidual m k cap d s w).1) := rfl

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch (Model State advance lookup keyAt intern)

theorem residual_counter [DecidableEq K] (m : Model K) (cap : Nat) (s t : State K)
    (c : Scalar) (h : advance m cap s c = some t) : t.generated = s.generated := by
  unfold advance at h
  split at h
  · cases h; rfl
  · cases k : keyAt s s.current with
    | none => simp [k] at h
    | some key =>
      cases p : intern s.states (m.step key c) cap with
      | none => simp [k,p] at h
      | some pair =>
        obtain ⟨id,states⟩ := pair
        simp [k,p] at h
        cases h
        rfl

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch (Model State Report)

theorem residual_timeout [DecidableEq K] (m : Model K) (cap d : Nat) (s : Samples)
    (w : List Scalar) (p : State K)
    (late : (RustResidualMatch.walk m (limits cap d s) w p).stop = .timeout) :
    d ≤ clock s (RustResidualMatch.walk m (limits cap d s) w p).after.generated := by
  induction w generalizing p with
  | nil =>
    simp only [RustResidualMatch.walk,RustResidualMatch.finish] at late
    split at late <;> cases late
  | cons c cs ih =>
    by_cases h : (limits cap d s).deadline ≤ (limits cap d s).clock p.generated
    · rw [RustResidualMatch.walk,ite_eq_left h]
      exact h
    · simp only [RustResidualMatch.walk,ite_eq_right h] at late ⊢
      cases moved : RustResidualMatch.advance m (limits cap d s).maxStates {p with generated := p.generated+1} c with
      | none => simp [moved] at late
      | some t =>
        simp only [moved] at late ⊢
        cases known : RustResidualMatch.keyAt t t.current with
        | none => simp [known] at late
        | some k =>
          by_cases dead : m.dead k = true
          · simp [known,dead,RustResidualMatch.finish] at late
          · simp only [known,ite_eq_right dead] at late ⊢
            exact ih t late

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch (Model)

theorem residual_timeout_time [DecidableEq K] (m : Model K) (k : K) (cap d : Nat)
    (s : Samples) (w : List Scalar) (h : (timedResidual m k cap d s w).1.stop = .timeout) :
    d ≤ (timedResidual m k cap d s w).2 := by
  let r := RustResidualMatch.run m (limits cap d s) k w
  have late : r.stop = .timeout := h
  have p := residual_timeout m cap d s w (RustResidualMatch.seed k) late
  change d ≤ clock s (residualPolls r)
  rw [residualPolls,late]
  exact timed_out_publication s d _ p

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch (Model State)

theorem residual_poll_bound [DecidableEq K] (m : Model K) (cap d : Nat) (s : Samples)
    (w : List Scalar) (p : State K) :
    residualPolls (RustResidualMatch.walk m (limits cap d s) w p) ≤ p.generated+w.length := by
  induction w generalizing p with
  | nil =>
    simp only [RustResidualMatch.walk,RustResidualMatch.finish]
    split <;> simp [residualPolls]
  | cons c cs ih =>
    rw [RustResidualMatch.walk]; split
    · simp [residualPolls]
    · dsimp only
      split
      · simp [residualPolls]
      next t moved =>
        have count := residual_counter _ _ _ _ _ moved
        split
        · simp [residualPolls,count]
        · split
          · unfold RustResidualMatch.finish
            split <;> simp [residualPolls,count]
          · exact (ih t).trans (by simp only [List.length_cons]; change t.generated+cs.length ≤ _; simp only at count; omega)

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch (Model)

theorem residual_completion [DecidableEq K] (m : Model K) (k : K)
    (cap d : Nat) (s : Samples) (w : List Scalar)
    (space : w.length+1 ≤ cap) (early : ∀ i < w.length, s.stamps i < s.start+asNanos d) :
    ∃ answer, (timedResidual m k cap d s w).1.stop = .decided answer := by
  apply (RustResidualMatch.interner_match_correct m (limits cap d s) k w).2.2.2
  · exact (RustResidualMatch.scalar_cap_bound m k w).trans space
  · intro i hi
    change clock s i < d
    exact (Nat.lt_of_not_le fun h => (Nat.not_le.mpr (early i hi))
      ((absolute_poll _ _ _ (s.afterStart i)).mp h))

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch
open RustResidualAlgebra

def derivativeFromSource (text : List String) (e : RustAstAdapter.Expr) (cap d : Nat)
    (s : Samples) (w : List Scalar) :=
  (decodeDerivative text).map (fun _ => timedResidual brzozowski (Reg.fromExpr e) cap d s w)

theorem derivative_membership {text : List String} (h : decodeDerivative text = some .derivative)
    (e : RustAstAdapter.Expr) (cap d : Nat) (s : Samples) (w : List Scalar)
    (a : Bool) (p : (timedResidual brzozowski (Reg.fromExpr e) cap d s w).1.stop = .decided a) :
    (a = true ↔ w ∈ e.denote) ∧
    derivativeFromSource text e cap d s w = some (timedResidual brzozowski (Reg.fromExpr e) cap d s w) := by
  exact ⟨source_brzozowski e (limits cap d s) w a p,by simp [derivativeFromSource,h]⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch

def partialFromSource (text : List String) (e : RustAstAdapter.Expr) (cap d : Nat)
    (s : Samples) (w : List Scalar) :=
  (decodePartial text).map (fun _ => timedResidual antimirov (RustAntimirovSearch.sourceForm e) cap d s w)

theorem partial_membership {text : List String} (h : decodePartial text = some .antimirov)
    (e : RustAstAdapter.Expr) (cap d : Nat) (s : Samples) (w : List Scalar)
    (a : Bool) (p : (timedResidual antimirov (RustAntimirovSearch.sourceForm e) cap d s w).1.stop = .decided a) :
    (a = true ↔ w ∈ e.denote) ∧
    partialFromSource text e cap d s w = some (timedResidual antimirov (RustAntimirovSearch.sourceForm e) cap d s w) := by
  exact ⟨source_antimirov e (limits cap d s) w a p,by simp [partialFromSource,h]⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch RustResidualAlgebra

theorem residual_agreement (e : RustAstAdapter.Expr) (cap d : Nat)
    (s t : Samples) (w : List Scalar) (a b : Bool)
    (p : (timedResidual brzozowski (Reg.fromExpr e) cap d s w).1.stop = .decided a)
    (q : (timedResidual antimirov (RustAntimirovSearch.sourceForm e) cap d t w).1.stop = .decided b) :
    a = b := by
  have x := source_brzozowski e (limits cap d s) w a p
  have y := source_antimirov e (limits cap d t) w b q
  cases a <;> cases b <;> simp_all

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

def nfaFromSource (text : List String) (g : Nfa) (slots cap d : Nat)
    (s : Samples) (w : List Scalar) :=
  (decodeNfaMatch text).bind (fun _ => timedNfa g slots cap d s w)

theorem source_default {text : List String} {rs : Resources} {g : Nfa}
    (h : decodeNfaMatch text = some .nfa) (ok : NfaWF rs g) (slots cap d : Nat)
    (fit : g.states.length ≤ slots) (s : Samples) (w : List Scalar)
    {r : RustNfaMatch.Report} {ms : Nat} (p : nfaFromSource text g slots cap d s w = some (r,ms))
    {a : Bool} (ans : r.stop = .decided a) :
    (a = true ↔ w ∈ (interpret g ok).toMathlib.accepts) ∧
    RustNfaMatch.witness w r = (if a then some w else none) ∧ ms = clock s r.polls := by
  rw [nfaFromSource,h,Option.bind_some] at p
  obtain ⟨ran,time⟩ := timed_nfa_exact.mp p
  have spec := RustNfaMatch.match_input_contract ok fit ran
  exact ⟨(spec.2.2.2.2.2 a ans).1,(spec.2.2.2.2.2 a ans).2,time⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

structure SetupClock where
  called : Nat
  ready : Nat
  worker : Samples
  setupOrdered : called ≤ ready
  workerStarts : worker.start = ready

theorem wrapper_elapsed (t : SetupClock) (i : Nat) :
    elapsed t.called (t.worker.stamps i) =
      (t.ready-t.called) + nanos t.worker i := by
  have afterStart := t.worker.afterStart i
  have eq := t.workerStarts
  have ord := t.setupOrdered
  unfold nanos elapsed
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

theorem wrapper_millis (t : SetupClock) (i : Nat) :
    clock t.worker i ≤ millis (elapsed t.called (t.worker.stamps i)) ∧
    millis (t.ready-t.called) ≤ millis (elapsed t.called (t.worker.stamps i)) := by
  rw [wrapper_elapsed]
  unfold clock millis
  omega

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

inductive Direction where
  | forward | reversed | auto
  deriving DecidableEq

def prepareGraph (text : List String) (dir : Direction) (g : Nfa) : Option Nfa :=
  match dir with
  | .reversed => reverseFromSource text g
  | _ => some g

theorem orientation_preparation {s : Sources} (h : qualify s = true)
    {rs : Resources} {g : Nfa} (ok : NfaWF rs g) :
    prepareGraph s.nfa .auto g = some g ∧ prepareGraph s.nfa .forward g = some g ∧
      ∃ rev, prepareGraph s.nfa .reversed g = some rev ∧
        rev.start = g.accept ∧ rev.accept = g.start ∧ rev.states.length = g.states.length := by
  have src := ((qualifies _).mp h).1
  obtain ⟨r,ran,sz,a,b⟩ := array_success ok
  exact ⟨rfl,rfl,r,by simp [prepareGraph,source_reverse src,ran],a,b,sz⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena

theorem qualified_nfa {src : Sources} (h : qualify src = true)
    {rs : Resources} {g : Nfa} (ok : NfaWF rs g)
    (slots cap d : Nat) (fit : g.states.length ≤ slots) (s : Samples) (w : List Scalar)
    (space : w.length+1 ≤ cap) (early : ∀ i < w.length, s.stamps i < s.start+asNanos d) :
    ∃ r ms a, nfaFromSource src.analysis g slots cap d s w = some (r,ms) ∧
      r.stop = .decided a ∧ (a = true ↔ w ∈ (interpret g ok).toMathlib.accepts) := by
  obtain ⟨r,a,ran,ans⟩ := nfa_completion ok slots cap d fit s w space early
  have source := ((qualifies _).mp h).2.2.1
  have call : nfaFromSource src.analysis g slots cap d s w = some (r,clock s r.polls) := by
    simp [nfaFromSource,source,timedNfa,ran]
  exact ⟨r,_,a,call,ans,(source_default source ok slots cap d fit s w call ans).1⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustResidualMatch RustResidualAlgebra

theorem qualified_residual {src : Sources} (h : qualify src = true)
    (e : RustAstAdapter.Expr) (cap d : Nat) (s t : Samples) (w : List Scalar)
    (space : w.length+1 ≤ cap)
    (early : ∀ i < w.length, s.stamps i < s.start+asNanos d)
    (early' : ∀ i < w.length, t.stamps i < t.start+asNanos d) :
    ∃ a,
    (timedResidual brzozowski (Reg.fromExpr e) cap d s w).1.stop = .decided a ∧
    (timedResidual antimirov (RustAntimirovSearch.sourceForm e) cap d t w).1.stop = .decided a ∧
    (a = true ↔ w ∈ e.denote) ∧
    derivativeFromSource src.derivative e cap d s w = some (timedResidual brzozowski (Reg.fromExpr e) cap d s w) ∧
    partialFromSource src.partials e cap d t w = some (timedResidual antimirov (RustAntimirovSearch.sourceForm e) cap d t w) := by
  obtain ⟨a,p⟩ := residual_completion brzozowski (Reg.fromExpr e) cap d s w space early
  obtain ⟨b,q⟩ := residual_completion antimirov (RustAntimirovSearch.sourceForm e) cap d t w space early'
  have eq := residual_agreement e cap d s t w a b p q
  subst b
  have srcs := (qualifies _).mp h
  obtain ⟨sem,der⟩ := derivative_membership srcs.2.2.2.2.2.1 e cap d s w a p
  obtain ⟨_,par⟩ := partial_membership srcs.2.2.2.2.2.2 e cap d t w a q
  exact ⟨a,p,q,sem,der,par⟩

end RegexRel.MatchSource

namespace RegexRel.MatchSource

open RustNfaArena RustResidualMatch RustResidualAlgebra

theorem contract {src : Sources} (h : qualify src = true)
    {rs : Resources} {g : Nfa} (ok : NfaWF rs g) (e : RustAstAdapter.Expr)
    (coherent : (interpret g ok).toMathlib.accepts = e.denote)
    (slots cap d : Nat) (fit : g.states.length ≤ slots)
    (s t u : Samples) (w : List Scalar) (space : w.length+1 ≤ cap)
    (early : ∀ i < w.length, s.stamps i < s.start+asNanos d)
    (early' : ∀ i < w.length, t.stamps i < t.start+asNanos d)
    (early'' : ∀ i < w.length, u.stamps i < u.start+asNanos d) :
    (∃ rev, prepareGraph src.nfa .reversed g = some rev ∧
      rev.start = g.accept ∧ rev.accept = g.start ∧ rev.states.length = g.states.length) ∧
    ∃ r ms a, nfaFromSource src.analysis g slots cap d s w = some (r,ms) ∧
      r.stop = .decided a ∧
      (timedResidual brzozowski (Reg.fromExpr e) cap d t w).1.stop = .decided a ∧
      (timedResidual antimirov (RustAntimirovSearch.sourceForm e) cap d u w).1.stop = .decided a ∧
      (a = true ↔ w ∈ e.denote) := by
  refine ⟨(orientation_preparation h ok).2.2,?_⟩
  obtain ⟨r,ms,a,p,q,sem⟩ := qualified_nfa h ok slots cap d fit s w space early
  obtain ⟨b,x,y,z,_⟩ := qualified_residual h e cap d t u w space early' early''
  rw [coherent] at sem
  have eq : a = b := by cases a <;> cases b <;> simp_all
  subst b
  exact ⟨r,ms,a,p,q,x,y,sem⟩

theorem qualified_reversed_nfa {src : Sources} (h : qualify src = true)
    {rs : Resources} {g : Nfa} (ok : NfaWF rs g)
    (slots cap d : Nat) (fit : g.states.length ≤ slots) (s : Samples) (w : List Scalar)
    (space : w.length+1 ≤ cap) (early : ∀ i < w.length, s.stamps i < s.start+asNanos d) :
    ∃ rev r ms a, prepareGraph src.nfa .reversed g = some rev ∧
      nfaFromSource src.analysis rev slots cap d s w.reverse = some (r,ms) ∧
      r.stop = .decided a ∧ (a = true ↔ w ∈ (interpret g ok).toMathlib.accepts) := by
  obtain ⟨v,p,sz,_,_⟩ := array_success ok
  have source := ((qualifies _).mp h).1
  obtain ⟨r,ms,a,ran,ans,sem⟩ := qualified_nfa h (reverse_valid ok p) slots cap d
    (by rw [sz]; exact fit) s w.reverse (by simpa using space) (by simpa using early)
  refine ⟨v,r,ms,a,by simp [prepareGraph,source_reverse source,p],ran,ans,?_⟩
  rw [array_reverse_language ok p,List.reverse_reverse] at sem
  exact sem

end RegexRel.MatchSource

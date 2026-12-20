module

public import RegexRel.SourceMatch.BuiltinPinSpec

/-! Exact Rust declaration and configuration spans and build input identities. -/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin

open PublicPin (Body)

set_option maxRecDepth 4096

def derivativeFile : File :=
  ⟨"rust/src/derivative.rs", fun f => f.derivative, 41609,
   #[0x3a6929a2, 0x0f6f4a13, 0x01740424, 0x26ab8812, 0x26e7f088, 0x8f53aca6, 0x1131b4de, 0x4955d4e5],
   [⟨1, 119, r###"//! Brzozowski-derivative backend for regular-language relation checking.
//!
//! Where [`AutomataBackend`] explores on-the-fly NFA subset products and
//! [`MinimizedBackend`] determinizes then minimizes, this backend derives
//! residual regular expressions symbolically and runs a product BFS over
//! pairs of normalized residuals. Nullable residuals decide acceptance;
//! alphabet partitions come from the character sets appearing in the current
//! residual pair, the same interval-boundary idea used elsewhere.
//!
//! Normalization keeps the residual DAG compact enough for the supported
//! subset: empty/identity elimination, alternation sorting and deduplication,
//! and flattened concatenations. Counted repetition from the AST is expanded
//! into concatenation / optional / star form before derivation begins.
//!
//! The binary product search also prunes product states once the query can
//! no longer be decided by anything reachable from them -- see
//! [`is_dead_end`] for the exact, query-specific, and query-asymmetric
//! condition and why it is sound.

use crate::analysis::{BackendResult, BackendStatus, Query, RelationBackend};
use crate::ast::Expr;
use crate::charset::representative_chars;
use crate::config::Config;
use crate::nfa::Nfa;
use crate::report::relation;
use crate::residual::{dead_end_verdict, from_expr, Reg, RegKind};
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::{Duration, Instant};

impl Reg {
    /// Computes ∂ᶜʰ(self), memoized in `cache`.
    ///
    /// `cache` is expected to live for the whole search -- the same map
    /// `search_product` / `search_single` / the `match` walk already carry
    /// across their own top-level per-state lookups -- not just one call.
    /// That's what lets work done while unwinding one `Concat`'s
    /// derivative stay visible to every *other* state that later turns out
    /// to need one of the same intermediate suffixes: see the `Concat` arm
    /// below and its analogue, `partial_der`'s `Concat` case, in
    /// `antimirov.rs`.
    fn derivative(&self, ch: char, cache: &mut HashMap<(Reg, char), Reg>) -> Reg {
        let key = (self.clone(), ch);
        if let Some(cached) = cache.get(&key) {
            return cached.clone();
        }
        let result = match self.kind() {
            RegKind::Null | RegKind::Eps => Self::null(),
            RegKind::Atom(set) => {
                if set.contains(ch) {
                    Self::eps()
                } else {
                    Self::null()
                }
            }
            RegKind::Concat(parts) => {
                // ∂(e₁e₂…eₖ) = ∂(e₁)·(e₂…eₖ)  ∪  (if ν(e₁)) ∂(e₂…eₖ)
                //
                // Peel exactly one element and recurse into the tail
                // *through `cache`*, rather than looping over every split
                // point and rebuilding an independent O(len) suffix clone
                // for each one (the previous implementation). For a chain
                // of `k` nullable elements -- `a?` repeated, or any
                // `{m,n}`-expanded optional run, both with no wrapping
                // outer `*` -- that old loop cost O(k) per state and ran
                // once per state, with nothing shared between them: O(k²)
                // total for one state's full unwind, repeated
                // independently at each of the ~2k distinct states such a
                // chain produces, for O(k³) overall. Recursing through the
                // shared cache instead means the *first* state to reach
                // any given suffix computes and caches it once; every
                // later state that needs that same suffix (there are many,
                // since each is literally a shorter suffix of the one
                // before it) gets an O(1) hit. Confirmed empirically on a
                // flat (no wrapping `*`) chain of this shape --
                // `mega_equivalent__500-plus-vs-499-counted` went from
                // 7.3s to 0.9s, `mega_equivalent__250-optional` from
                // 13.5s to 4.3s -- bringing per-state cost within ~2% of
                // `AntimirovBackend`'s on the same states. A *star-wrapped*
                // chain of the same shape (`mega_equivalent__antimirov-
                // block-position-*`) sees a smaller win (still real, ~4x
                // fewer ms/state) but remains well outside the default
                // budget: each top-level state there is a
                // `Concat([Alt(..up to N members..), Star(..)])`, and
                // while each *member's* own derivative is cached by this
                // change, the surrounding `Alt`'s flatten/dedup/sort step
                // is reconstructed fresh per distinct wrapping state, an
                // O(N) cost this change doesn't amortize away. Left as a
                // separate, narrower follow-up rather than folded into
                // this fix.
                if parts.is_empty() {
                    Self::null()
                } else {
                    let head = &parts[0];
                    let tail = if parts.len() == 1 {
                        Self::eps()
                    } else {
                        Self::concat(parts[1..].to_vec())
                    };
                    let head_branch = Self::concat(vec![head.derivative(ch, cache), tail.clone()]);
                    if head.nullable() {
                        Self::alt(vec![head_branch, tail.derivative(ch, cache)])
                    } else {
                        head_branch
                    }
                }
            }
            RegKind::Alt(parts) => {
                Self::alt(parts.iter().map(|p| p.derivative(ch, cache)).collect())
            }
            RegKind::Star(inner) => {
                // ∂(r*) = ∂r · r*
                Self::concat(vec![inner.derivative(ch, cache), self.clone()])
            }
        };
        cache.insert(key, result.clone());
        result
    }
}

"###⟩,
   ⟨400, 11, r###"#[derive(Clone, Copy, Debug, Default)]
pub struct DerivativeBackend;

impl RelationBackend for DerivativeBackend {
    fn name(&self) -> &'static str {
        "brzozowski_derivatives"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }
"###⟩,
   ⟨464, 141, r###"    fn match_input(&self, expr: &Expr, _nfa: &Nfa, input: &str, config: &Config) -> BackendResult {
        match_brzozowski(expr, input, config)
    }
}

/// Walk one concrete string under Brzozowski derivation with memoization.
///
/// A tiny lazily-built DFA over `Reg` residual states, keyed by small
/// integer ids rather than by the residuals themselves.
///
/// `match_brzozowski` caches transitions as `HashMap<(usize, char),
/// usize>`, not `HashMap<(Reg, char), Reg>`: the latter would still need
/// to *hash* the current `Reg` on every lookup to find it, hit or miss.
/// `Reg` is hash-consed (its hash is computed once, at construction, and
/// cached -- see `compute_hash`), so that hashing is O(1), but it's still
/// avoided here entirely in favor of comparing small integers, which is
/// cheaper still and needs no hashing at all.
///
/// Interning means a revisited residual is a `(usize, char) -> usize`
/// lookup, cheap regardless of how large the underlying residual is. This
/// is the same "lazy DFA" technique real derivative-based regex engines
/// use to make repeated/long matching fast without a separate upfront
/// determinization pass.
struct ResidualInterner {
    ids: HashMap<Reg, usize>,
    states: Vec<Reg>,
}

impl ResidualInterner {
    fn new(start: Reg) -> Self {
        let mut ids = HashMap::new();
        ids.insert(start.clone(), 0);
        Self {
            ids,
            states: vec![start],
        }
    }

    /// The id for `state`, assigning a new one if it's not already known
    /// and there's room under `max_states`. Only returns `None` when
    /// `state` is genuinely new *and* the limit is already reached --
    /// revisiting an already-known state never fails, even exactly at the
    /// limit, since it doesn't grow the state count.
    fn intern(&mut self, state: Reg, max_states: usize) -> Option<usize> {
        if let Some(&id) = self.ids.get(&state) {
            return Some(id);
        }
        if self.states.len() >= max_states {
            return None;
        }
        let id = self.states.len();
        self.states.push(state.clone());
        self.ids.insert(state, id);
        Some(id)
    }
}

/// Only residuals actually visited by `input` are computed — the classic
/// derivative advantage over building a full automaton for membership.
fn match_brzozowski(expr: &Expr, input: &str, config: &Config) -> BackendResult {
    let started = Instant::now();
    let deadline = Duration::from_millis(config.timeout_ms);
    let mut interner = ResidualInterner::new(from_expr(expr));
    let mut transitions: HashMap<(usize, char), usize> = HashMap::new();
    // Spans the whole walk, like `search_product`'s/`search_single`'s own
    // caches -- previously this call site had no cache at all, so each new
    // (state, char) transition's derivative was computed from a cold
    // start even when it shared large suffixes with transitions already
    // computed earlier in the same walk.
    let mut cache: HashMap<(Reg, char), Reg> = HashMap::new();
    let mut current = 0usize;
    let mut generated = 0usize;

    for ch in input.chars() {
        if started.elapsed() >= deadline {
            return BackendResult {
                status: BackendStatus::Timeout,
                witness: None,
                relation: None,
                visited_states: interner.states.len(),
                generated_transitions: generated,
                analysis_ms: started.elapsed().as_millis(),
                witness_extraction_ms: 0,
            };
        }
        generated += 1;
        let next = match transitions.get(&(current, ch)) {
            Some(&id) => id,
            None => {
                let next_reg = interner.states[current].derivative(ch, &mut cache);
                match interner.intern(next_reg, config.max_product_states) {
                    Some(id) => {
                        transitions.insert((current, ch), id);
                        id
                    }
                    None => {
                        return BackendResult {
                            status: BackendStatus::StateLimit,
                            witness: None,
                            relation: None,
                            visited_states: interner.states.len(),
                            generated_transitions: generated,
                            analysis_ms: started.elapsed().as_millis(),
                            witness_extraction_ms: 0,
                        };
                    }
                }
            }
        };
        current = next;
        // Empty residual: no continuation can accept.
        if matches!(interner.states[current].kind(), RegKind::Null) {
            break;
        }
    }

    let analysis_ms = started.elapsed().as_millis();
    let reg = &interner.states[current];
    if reg.nullable() {
        BackendResult {
            status: BackendStatus::Found,
            witness: Some(input.to_owned()),
            relation: Some(relation::IN_LANGUAGE.to_owned()),
            visited_states: interner.states.len(),
            generated_transitions: generated,
            analysis_ms,
            witness_extraction_ms: 0,
        }
    } else {
        BackendResult {
            status: BackendStatus::Exhausted,
            witness: None,
            relation: None,
            visited_states: interner.states.len(),
            generated_transitions: generated,
            analysis_ms,
            witness_extraction_ms: 0,
        }
    }
}

"###⟩]⟩

def antimirovFile : File :=
  ⟨"rust/src/antimirov.rs", fun f => f.antimirov, 55918,
   #[0xbb6768e4, 0x9a28abab, 0x2b861e49, 0xc3313431, 0xf2ef03d1, 0x058b7c53, 0x55058328, 0x2e48ac34],
   [⟨1, 377, r###"//! Antimirov (partial-derivative) backend for regular-language relation checking.
//!
//! Brzozowski derivatives produce a *single* residual expression per character.
//! Antimirov partial derivatives produce a *finite set* of residuals (a linear
//! form). The union of their languages equals the Brzozowski residual language,
//! but the set representation maps more directly onto NFA states and often
//! stays smaller when alternation would otherwise duplicate structure inside
//! one big residual term.
//!
//! Decision procedure: product BFS over pairs of linear forms. A linear form
//! accepts when any member is nullable. Alphabet partitions are taken from the
//! first-sets of every residual in the current pair, same representative
//! policy as the other backends.
//!
//! References: Antimirov, "Partial Derivatives of Regular Expressions and
//! Finite Automaton Constructions" (Theoretical Computer Science, 1996).

use crate::analysis::{BackendResult, BackendStatus, Query, RelationBackend};
use crate::ast::Expr;
use crate::charset::{representative_chars, CharSet};
use crate::config::Config;
use crate::nfa::Nfa;
use crate::report::relation;
use crate::residual::{dead_end_verdict, from_expr, reg_ord, Reg, RegKind};
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::time::{Duration, Instant};

// ---------------------------------------------------------------------------
// Linear forms = finite sets of residuals (Antimirov)
// ---------------------------------------------------------------------------

/// Sorted, deduplicated set of residual expressions.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct LinearForm(Vec<Reg>);

impl LinearForm {
    fn empty() -> Self {
        Self(Vec::new())
    }

    fn singleton(r: Reg) -> Self {
        if matches!(r.kind(), RegKind::Null) {
            Self::empty()
        } else {
            Self(vec![r])
        }
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn nullable(&self) -> bool {
        self.0.iter().any(Reg::nullable)
    }

    fn first_sets(&self, out: &mut Vec<CharSet>) {
        for r in &self.0 {
            r.first_sets(out);
        }
    }

    /// Build a normalized linear form from raw, possibly-unsorted,
    /// possibly-duplicated, possibly-`Null` members in a single pass.
    ///
    /// Prefer this over folding many sources together with repeated
    /// [`LinearForm::union`] calls: each `union` re-sorts and re-dedups its
    /// accumulator from scratch, so combining `k` sources one at a time
    /// (as in `∂ₐ(E₁|E₂|…|Eₖ) = ∂ₐ(E₁) ∪ ∂ₐ(E₂) ∪ … ∪ ∂ₐ(Eₖ)`) costs
    /// `O(k² log k)`. Collecting every source's raw members into one `Vec`
    /// first and normalizing once is the point of batching in the first
    /// place -- this is exactly the case that matters for wide
    /// alternation, the pattern shape this backend exists to handle well
    /// (see the module doc comment).
    ///
    /// Deliberately hash-based (dedup first, sort only the survivors)
    /// rather than sort-then-dedup, though: `partial_der`'s `Concat` case
    /// is recursive, and each member of a wide linear form can itself
    /// expand into its own full downward-closed derivative set (this is
    /// the "`tail` recurs constantly" case the `Concat` case's own comment
    /// describes). For a chain of `k` nullable elements (`a?` repeated,
    /// with no wrapping `*`, is exactly this shape), the raw `parts`
    /// handed to this function can be `Θ(k^2)` in size even though the
    /// truly distinct count is `Θ(k)` -- almost all of it duplicates.
    /// Sorting that raw list first, the way this used to work, pays for
    /// `Θ(k^2 log k)` comparisons before `dedup()` ever gets to throw
    /// nearly all of them away. Hashing every element into a `HashSet`
    /// first collapses the duplicates in one amortized-O(1)-per-element
    /// pass (each element is still touched once, but never compared
    /// against arbitrarily many others the way a sort does), and only the
    /// true survivors -- `Θ(k)`, not `Θ(k^2)` -- ever reach the sort that
    /// gives this its canonical order.
    #[cfg(test)]
    fn from_parts(parts: Vec<Reg>) -> Self {
        let mut seen: HashSet<Reg> = HashSet::with_capacity(parts.len());
        for r in parts {
            if !matches!(r.kind(), RegKind::Null) {
                seen.insert(r);
            }
        }
        let mut deduped: Vec<Reg> = seen.into_iter().collect();
        deduped.sort_by(reg_ord);
        Self(deduped)
    }

    #[cfg(test)]
    fn union(mut self, other: LinearForm) -> Self {
        self.0.extend(other.0);
        Self::from_parts(self.0)
    }

    /// Right-concatenate every member with `tail`. Reference-only now (see
    /// `RawForm::then_all` for the production path).
    #[cfg(test)]
    fn then_all(self, tail: &Reg) -> Self {
        if matches!(tail.kind(), RegKind::Null) {
            return Self::empty();
        }
        if matches!(tail.kind(), RegKind::Eps) {
            return self;
        }
        let mut out = Vec::with_capacity(self.0.len());
        for r in self.0 {
            out.push(r.then(tail.clone()));
        }
        Self::from_parts(out)
    }
}

/// A lazily-combined multiset of residual terms, used internally while
/// `partial_der` recurses and `partial_der_form` aggregates a linear
/// form's members.
///
/// Building a union or a right-concatenation ("then_all") is O(1) here --
/// it just links `Rc`-shared subtrees together -- deferring the O(size)
/// work of actually visiting every member to `flatten()`, which callers
/// invoke exactly once, at the point they need a canonical, deduplicated,
/// sorted `LinearForm` for state-identity purposes. That's the point:
/// `LinearForm::union`/`then_all` (above) re-normalize their *entire*
/// accumulator on every call, which is correct but means a long recursive
/// unwind (the `Concat` case below, called once per member of a wide
/// state) pays that normalization cost once per level, and once per
/// member the level is reached from. When a state has ~k members and each
/// member's own derivative is itself ~k-sized (a `Star`-wrapped run of
/// k roughly-interchangeable elements is exactly this shape -- see
/// `mega_equivalent__antimirov-block-position-*`), that's k separate
/// members each independently re-normalizing a ~k-sized result: O(k^2)
/// raw element-touches minimum, confirmed by direct instrumentation
/// (a temporary `from_parts` call-size counter, not just wall-clock
/// timing) to be dominated by a *single* call receiving exactly k^2
/// elements -- not k calls of ~k each, one call of size k^2, from a wide
/// member unioning in another wide member's already-computed result and
/// having to copy every element of it out to do so.
///
/// `flatten()` memoizes by `Rc` pointer identity (not by value): a
/// sub-tree that's referenced from many places in the combined tree --
/// e.g. `partial_der(Star(inner), ch, cache)`'s cached result, pulled in
/// by every one of a wide state's members because each of them has that
/// same trailing `Star` branch -- is only ever walked once no matter how
/// many places link to it, because every one of those links is the *same*
/// `Rc` allocation (it came from the same cache entry, and `Rc::clone`
/// preserves pointer identity, so `Rc::as_ptr` is a sound identity key).
///
/// There is a second, *different* wide-state shape -- a run of `k`
/// distinct, individually-*cheap* members that don't share one large
/// sub-component (a flat `a+` repeated `k` times with no wrapping `*` is
/// exactly this: at any point the state has up to `k` members, one per
/// "which of the first `k` copies could still be absorbing extra `a`s",
/// but each member's own derivative is small on its own -- there's
/// nothing large being redundantly re-touched). Folding `k` such members
/// through repeated pairwise `union()` still costs only O(k) `Rc`
/// allocations *per state*, same asymptotic class as the old eager
/// `Vec`-based accumulation -- but O(k) *heap allocations* is a
/// meaningfully worse constant than the old approach's O(k) plain
/// `Vec::extend` pushes, and summed over the ~k states such a pattern
/// produces, that constant-factor gap is what a first version of this
/// type regressed on (confirmed by direct profiling against the
/// unmodified backend on the same pattern, not just wall-clock
/// comparison). `union_many` exists for exactly this: combining `k`
/// members costs one `Vec` allocation plus one `Rc::new` wrapping it,
/// not `k` separate ones, while `flatten()` still memoizes each element's
/// *own* shared sub-structure (if any) exactly as it would under `Union`.
#[derive(Clone)]
enum RawForm {
    Empty,
    Leaf(Reg),
    Union(Rc<RawForm>, Rc<RawForm>),
    /// Combines many parts in one allocation rather than folding them
    /// pairwise through `Union`; see the type's own doc comment above.
    UnionMany(Rc<Vec<RawForm>>),
    /// Every eventual leaf reachable through `Rc<RawForm>` should be
    /// right-concatenated with `Reg` once flattened. Kept as an explicit
    /// node (rather than eagerly mapped over the subtree) so building it
    /// stays O(1); see `flatten`'s `combined_tail` for how nested
    /// `ThenAll`s compose correctly when finally applied.
    ThenAll(Rc<RawForm>, Reg),
}

impl RawForm {
    fn empty() -> Self {
        RawForm::Empty
    }

    fn singleton(r: Reg) -> Self {
        if matches!(r.kind(), RegKind::Null) {
            RawForm::Empty
        } else {
            RawForm::Leaf(r)
        }
    }

    fn union(self, other: RawForm) -> Self {
        match (&self, &other) {
            (RawForm::Empty, _) => other,
            (_, RawForm::Empty) => self,
            _ => RawForm::Union(Rc::new(self), Rc::new(other)),
        }
    }

    /// Combine many parts in one allocation. See the type's own doc
    /// comment for why this exists alongside `union`: folding `k` parts
    /// through repeated pairwise `union()` calls costs `k` separate `Rc`
    /// allocations; this costs one, regardless of `k`.
    fn union_many(parts: Vec<RawForm>) -> Self {
        let mut filtered: Vec<RawForm> = Vec::with_capacity(parts.len());
        for p in parts {
            if !matches!(p, RawForm::Empty) {
                filtered.push(p);
            }
        }
        match filtered.len() {
            0 => RawForm::Empty,
            1 => filtered.pop().unwrap(),
            _ => RawForm::UnionMany(Rc::new(filtered)),
        }
    }

    /// Right-concatenate every eventual leaf with `tail`. Matches
    /// `LinearForm::then_all`'s short-circuiting exactly (`Null` tail
    /// collapses everything to empty; `Eps` tail is a no-op) so a
    /// `RawForm` built this way flattens to the same result
    /// `LinearForm::then_all` would have produced.
    fn then_all(self, tail: &Reg) -> Self {
        match tail.kind() {
            RegKind::Null => RawForm::Empty,
            RegKind::Eps => self,
            _ => match self {
                RawForm::Empty => RawForm::Empty,
                other => RawForm::ThenAll(Rc::new(other), tail.clone()),
            },
        }
    }

    /// Canonicalize into a `LinearForm`: dedupe, drop any stray `Null`s,
    /// sort. Semantically equivalent to eagerly `union`/`then_all`-ing
    /// through `LinearForm` the whole way and calling `from_parts` once
    /// at the end, but visits each *distinct* (by `Rc` pointer, under a
    /// given composed pending tail) subtree only once regardless of how
    /// many places in the tree link to it.
    fn flatten(&self) -> LinearForm {
        // Memo key: (subtree pointer, the single Reg that composes every
        // `ThenAll` wrapping encountered on the path from the flatten
        // root down to this subtree so far). Composing pending tails into
        // one `Reg` via `Reg::concat` -- rather than carrying a `Vec<Reg>`
        // -- works because `Reg::concat` is associative/flattening:
        // `x.then(a).then(b)` and `x.then(Reg::concat([a, b]))` normalize
        // to the same term. That collapses the memo key to something
        // `Reg`'s already-O(1) `Hash`/`Eq` handles directly, and -- for
        // this backend's motivating shape -- every reference to a shared
        // subtree like `S = partial_der(Star(_), ch, cache)` arrives with
        // the *same* composed tail (`Eps`, i.e. unioned in untransformed),
        // so the very first visit's memo entry is reused by every other
        // member that pulls the same `S` in, which is exactly the
        // redundant work this type exists to avoid.
        let mut memo_eps: HashSet<usize> = HashSet::new();
        let mut memo_tailed: HashSet<(usize, Reg)> = HashSet::new();
        let mut seen: HashSet<Reg> = HashSet::new();
        fn visit(
            ptr: usize,
            combined_tail: &Reg,
            memo_eps: &mut HashSet<usize>,
            memo_tailed: &mut HashSet<(usize, Reg)>,
        ) -> bool {
            if matches!(combined_tail.kind(), RegKind::Eps) {
                memo_eps.insert(ptr)
            } else {
                memo_tailed.insert((ptr, combined_tail.clone()))
            }
        }
        fn walk(
            node: &RawForm,
            combined_tail: &Reg,
            memo_eps: &mut HashSet<usize>,
            memo_tailed: &mut HashSet<(usize, Reg)>,
            seen: &mut HashSet<Reg>,
        ) {
            match node {
                RawForm::Empty => {}
                RawForm::Leaf(r) => {
                    let applied = if matches!(combined_tail.kind(), RegKind::Eps) {
                        r.clone()
                    } else {
                        r.clone().then(combined_tail.clone())
                    };
                    if !matches!(applied.kind(), RegKind::Null) {
                        seen.insert(applied);
                    }
                }
                RawForm::Union(a, b) => {
                    if visit(Rc::as_ptr(a) as usize, combined_tail, memo_eps, memo_tailed) {
                        walk(a, combined_tail, memo_eps, memo_tailed, seen);
                    }
                    if visit(Rc::as_ptr(b) as usize, combined_tail, memo_eps, memo_tailed) {
                        walk(b, combined_tail, memo_eps, memo_tailed, seen);
                    }
                }
                RawForm::UnionMany(parts) => {
                    // Memoize the whole group by its own Rc<Vec<_>>
                    // pointer -- if this exact group is reached again
                    // (same allocation, same pending tail), every one of
                    // its members' contributions is already in `seen`.
                    // Each individual member's *own* internal sharing
                    // (e.g. a ThenAll wrapping some large cached S) still
                    // memoizes correctly when recursed into below, since
                    // that sharing lives at the member's own Rc-wrapped
                    // sub-structure, independent of how this group itself
                    // is stored.
                    if visit(
                        Rc::as_ptr(parts) as usize,
                        combined_tail,
                        memo_eps,
                        memo_tailed,
                    ) {
                        for p in parts.iter() {
                            walk(p, combined_tail, memo_eps, memo_tailed, seen);
                        }
                    }
                }
                RawForm::ThenAll(inner, tail) => {
                    let new_combined = if matches!(combined_tail.kind(), RegKind::Eps) {
                        tail.clone()
                    } else {
                        Reg::concat(vec![tail.clone(), combined_tail.clone()])
                    };
                    if visit(
                        Rc::as_ptr(inner) as usize,
                        &new_combined,
                        memo_eps,
                        memo_tailed,
                    ) {
                        walk(inner, &new_combined, memo_eps, memo_tailed, seen);
                    }
                }
            }
        }
        walk(
            self,
            &Reg::eps(),
            &mut memo_eps,
            &mut memo_tailed,
            &mut seen,
        );
        let mut deduped: Vec<Reg> = seen.into_iter().collect();
        deduped.sort_by(reg_ord);
        LinearForm(deduped)
    }
}

/// Antimirov partial derivative: finite set of residuals.
/// Reference implementation, kept for cross-checking `partial_der`/
/// `partial_der_form` (below) against: eagerly normalizes at every
/// combining step rather than deferring to a single memoized `flatten()`.
/// Correct, just not what production code paths call anymore -- see
/// `partial_der_matches_naive_reference` and `RawForm`'s doc comment for
/// why the two can still disagree on *speed* but must never disagree on
/// *result*.
"###⟩,
   ⟨447, 55, r###"fn partial_der(r: &Reg, ch: char, cache: &mut HashMap<(Reg, char), RawForm>) -> RawForm {
    if let Some(cached) = cache.get(&(r.clone(), ch)) {
        return cached.clone();
    }
    let result = match r.kind() {
        RegKind::Null | RegKind::Eps => RawForm::empty(),
        RegKind::Atom(set) => {
            if set.contains(ch) {
                RawForm::singleton(Reg::eps())
            } else {
                RawForm::empty()
            }
        }
        RegKind::Alt(branches) => {
            // ∂ₐ(E₁|…|Eₖ) = ∂ₐ(E₁) ∪ … ∪ ∂ₐ(Eₖ). `union_many` costs one
            // allocation for the whole group, not k separate ones the
            // way folding branch-by-branch through `union` would -- see
            // `RawForm`'s doc comment for why that distinction matters.
            RawForm::union_many(branches.iter().map(|b| partial_der(b, ch, cache)).collect())
        }
        RegKind::Concat(parts) => {
            // ∂(e1 e2 … ek) = ∂(e1)·(e2…ek) ∪ ν(e1)·∂(e2…ek)
            if parts.is_empty() {
                RawForm::empty()
            } else {
                let head = &parts[0];
                let tail = if parts.len() == 1 {
                    Reg::eps()
                } else {
                    Reg::concat(parts[1..].to_vec())
                };
                let mut acc = partial_der(head, ch, cache).then_all(&tail);
                if head.nullable() {
                    acc = acc.union(partial_der(&tail, ch, cache));
                }
                acc
            }
        }
        RegKind::Star(inner) => {
            // ∂(e*) = ∂(e)·e*
            partial_der(inner, ch, cache).then_all(r)
        }
    };
    cache.insert((r.clone(), ch), result.clone());
    result
}

fn partial_der_form(
    form: &LinearForm,
    ch: char,
    cache: &mut HashMap<(Reg, char), RawForm>,
) -> LinearForm {
    RawForm::union_many(form.0.iter().map(|r| partial_der(r, ch, cache)).collect()).flatten()
}

"###⟩,
   ⟨780, 11, r###"/// Antimirov partial-derivative engine.
pub struct AntimirovBackend;

impl RelationBackend for AntimirovBackend {
    fn name(&self) -> &'static str {
        "antimirov"
    }

    fn version(&self) -> &'static str {
        "1"
    }
"###⟩,
   ⟨845, 145, r###"    fn match_input(&self, expr: &Expr, _nfa: &Nfa, input: &str, config: &Config) -> BackendResult {
        match_antimirov(expr, input, config)
    }
}

/// A tiny lazily-built DFA over `LinearForm` states, keyed by small integer
/// ids rather than by the linear forms themselves.
///
/// `match_antimirov` used to cache transitions as `HashMap<(LinearForm,
/// char), LinearForm>`: that avoids *recomputing* an already-seen
/// transition, but every lookup still has to *hash* the current
/// `LinearForm` to find it -- and hashing one costs O(total size of its
/// member residuals), since a `LinearForm` is a `Vec<Reg>` and each `Reg`
/// hashes its whole pointed-to tree. For patterns whose distinct
/// linear-form *count* stays small but whose individual member terms stay
/// large -- wide alternation wrapped in an outer repetition, exactly the
/// shape `docs/backends.md`'s antimirov section describes as this
/// backend's target case -- that made every step of a long match walk pay
/// a cost proportional to term size, even on a cache hit. That's a real
/// gap: precisely the patterns this backend is supposed to be small for
/// (few distinct linear forms) were paying full price on every step of a
/// walk anyway.
///
/// Interning pays the hashing cost once per *distinct* linear form, the
/// first time it's seen; every revisit after that is a
/// `(usize, char) -> usize` lookup, cheap regardless of how large the
/// underlying linear form is. This is the same "lazy DFA" technique real
/// derivative-based regex engines use to make repeated/long matching fast
/// without a separate upfront determinization pass -- see the identical
/// structure in `derivative.rs`'s `ResidualInterner`.
struct LinearFormInterner {
    ids: HashMap<LinearForm, usize>,
    states: Vec<LinearForm>,
}

impl LinearFormInterner {
    fn new(start: LinearForm) -> Self {
        let mut ids = HashMap::new();
        ids.insert(start.clone(), 0);
        Self {
            ids,
            states: vec![start],
        }
    }

    /// The id for `state`, assigning a new one if it's not already known
    /// and there's room under `max_states`. Only returns `None` when
    /// `state` is genuinely new *and* the limit is already reached --
    /// revisiting an already-known state never fails, even exactly at the
    /// limit, since it doesn't grow the state count.
    fn intern(&mut self, state: LinearForm, max_states: usize) -> Option<usize> {
        if let Some(&id) = self.ids.get(&state) {
            return Some(id);
        }
        if self.states.len() >= max_states {
            return None;
        }
        let id = self.states.len();
        self.states.push(state.clone());
        self.ids.insert(state, id);
        Some(id)
    }
}

fn match_antimirov(expr: &Expr, input: &str, config: &Config) -> BackendResult {
    let started = Instant::now();
    let deadline = Duration::from_millis(config.timeout_ms);
    let mut interner = LinearFormInterner::new(LinearForm::singleton(from_expr(expr)));
    // Finer-grained than `transitions` below: caches individual `Reg`
    // partial derivatives, which different interned `LinearForm` states
    // can still share as members even when the states themselves differ,
    // so it keeps paying for itself across states, not just within
    // repeated visits to the same one.
    let mut pd_cache: HashMap<(Reg, char), RawForm> = HashMap::new();
    let mut transitions: HashMap<(usize, char), usize> = HashMap::new();
    let mut current = 0usize;
    let mut generated = 0usize;

    for ch in input.chars() {
        if started.elapsed() >= deadline {
            return BackendResult {
                status: BackendStatus::Timeout,
                witness: None,
                relation: None,
                visited_states: interner.states.len(),
                generated_transitions: generated,
                analysis_ms: started.elapsed().as_millis(),
                witness_extraction_ms: 0,
            };
        }
        generated += 1;
        let next = match transitions.get(&(current, ch)) {
            Some(&id) => id,
            None => {
                let next_form = partial_der_form(&interner.states[current], ch, &mut pd_cache);
                match interner.intern(next_form, config.max_product_states) {
                    Some(id) => {
                        transitions.insert((current, ch), id);
                        id
                    }
                    None => {
                        return BackendResult {
                            status: BackendStatus::StateLimit,
                            witness: None,
                            relation: None,
                            visited_states: interner.states.len(),
                            generated_transitions: generated,
                            analysis_ms: started.elapsed().as_millis(),
                            witness_extraction_ms: 0,
                        };
                    }
                }
            }
        };
        current = next;
        if interner.states[current].is_empty() {
            break;
        }
    }

    let analysis_ms = started.elapsed().as_millis();
    let form = &interner.states[current];
    if form.nullable() {
        BackendResult {
            status: BackendStatus::Found,
            witness: Some(input.to_owned()),
            relation: Some(relation::IN_LANGUAGE.to_owned()),
            visited_states: interner.states.len(),
            generated_transitions: generated,
            analysis_ms,
            witness_extraction_ms: 0,
        }
    } else {
        BackendResult {
            status: BackendStatus::Exhausted,
            witness: None,
            relation: None,
            visited_states: interner.states.len(),
            generated_transitions: generated,
            analysis_ms,
            witness_extraction_ms: 0,
        }
    }
}

"###⟩]⟩

def residualFile : File :=
  ⟨"rust/src/residual.rs", fun f => f.residual, 17051,
   #[0x49f42fb7, 0xa5033e99, 0x12214ce4, 0x42921518, 0x42c8a655, 0x822e7d08, 0xcfaa6911, 0x327248aa],
   [⟨1, 327, r###"//! Shared residual-expression algebra for the two symbolic backends
//! ([`derivative`](crate::derivative) and [`antimirov`](crate::antimirov)).
//!
//! Both backends derive regular expressions symbolically rather than
//! building an explicit automaton up front, and both need the same
//! underlying term representation to do it: a hash-consed `Reg` (so
//! product states can share structure and compare/hash in O(1)), smart
//! constructors that keep it normalized (empty/identity elimination,
//! flattened concatenation, sorted deduplicated alternation), and the
//! handful of structural queries (`nullable`, `first_sets`) every search
//! needs regardless of *how* it steps through the term.
//!
//! What's deliberately **not** here: how a `Reg` is actually stepped.
//! Brzozowski derivatives (`derivative.rs`) compute one residual `Reg` per
//! character; Antimirov partial derivatives (`antimirov.rs`) compute a
//! *set* of residuals (a linear form) per character. That's a genuine
//! algorithmic difference, not incidental duplication, so `Reg::derivative`
//! and `partial_der`/`LinearForm` stay in their respective backends.
//!
//! This module used to be two independent copies, one per backend --
//! "written independently... so a bug in one copy doesn't automatically
//! show up in the other," the same reasoning (and the same failure mode)
//! behind the `alphabet_partition` duplication `charset.rs` now
//! consolidates. In practice the two copies just drifted: `Reg::alt`'s
//! hash-based dedup-then-sort (an O(1)-hashing-enabled improvement over the
//! naive sort-then-dedup, documented where it was first introduced) was
//! ported to only one of the two identical implementations, and
//! `expand_repeat`'s `Vec::with_capacity` sizing hint likewise. Neither
//! drift changed either backend's answers -- both were performance-only --
//! but there's no reason a *future* one has to be as harmless, and no way
//! to be sure of that in advance from two copies whose whole premise is
//! that a change to one doesn't have to be reflected in the other.

use crate::ast::{Expr, ExprKind};
use crate::charset::CharSet;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// Normalized residual expression. Interned via [`Rc`] so product states can
/// share structure and cheaply clone keys for the visited set.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) enum RegKind {
    /// Empty language ∅.
    Null,
    /// Language {ε}.
    Eps,
    /// Single-character language drawn from a (possibly multi-interval) set.
    Atom(CharSet),
    /// Ordered concatenation; never empty, never nested Concat at the top.
    Concat(Vec<Reg>),
    /// Sorted, duplicate-free alternation; never empty, never nested Alt.
    Alt(Vec<Reg>),
    /// Kleene star.
    Star(Reg),
}

/// Computes a `RegKind`'s hash once, at construction time (see `Reg::wrap`).
///
/// This is the basis for hash-consing `Reg`: because `RegKind`'s derived
/// `Hash` impl hashes its `Vec<Reg>`/`Reg` fields through *their* `Hash`
/// impl, and `Reg::hash` (below) is overridden to just return this cached
/// value in O(1), computing a *new* parent node's hash only means
/// combining its immediate children's already-cached hashes -- not
/// re-walking their entire subtrees. Without this, hashing the same large
/// shared subterm repeatedly (e.g. as a product-search cache key, or while
/// deduplicating a wide alternation) costs O(size) *every single time*,
/// hit or miss.
fn compute_hash(kind: &RegKind) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    kind.hash(&mut hasher);
    hasher.finish()
}

#[derive(Clone, Debug)]
pub(crate) struct Reg(Rc<(RegKind, u64)>);

impl Hash for Reg {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // O(1): just the cached hash, never a tree walk. See `compute_hash`.
        self.0.as_ref().1.hash(state);
    }
}

impl PartialEq for Reg {
    fn eq(&self, other: &Self) -> bool {
        // Fast rejection on the cached hash before ever touching the
        // (potentially large) `RegKind` comparison. The `RegKind` compare
        // only runs when hashes already match -- true equality, or an
        // astronomically rare 64-bit collision.
        self.0.as_ref().1 == other.0.as_ref().1 && self.0.as_ref().0 == other.0.as_ref().0
    }
}
impl Eq for Reg {}

impl Reg {
    pub(crate) fn kind(&self) -> &RegKind {
        &self.0.as_ref().0
    }

    /// Build a `Reg` from a fresh `RegKind`, computing and caching its
    /// hash once. Every smart constructor below goes through this instead
    /// of `Self(Rc::new(...))` directly.
    fn wrap(kind: RegKind) -> Self {
        let h = compute_hash(&kind);
        Self(Rc::new((kind, h)))
    }

    pub(crate) fn null() -> Self {
        Self::wrap(RegKind::Null)
    }

    pub(crate) fn eps() -> Self {
        Self::wrap(RegKind::Eps)
    }

    pub(crate) fn atom(set: CharSet) -> Self {
        if set.is_empty() {
            Self::null()
        } else {
            Self::wrap(RegKind::Atom(set))
        }
    }

    pub(crate) fn star(inner: Reg) -> Self {
        match inner.kind() {
            RegKind::Null | RegKind::Eps => Self::eps(),
            RegKind::Star(_) => inner,
            _ => Self::wrap(RegKind::Star(inner)),
        }
    }

    pub(crate) fn concat(parts: Vec<Reg>) -> Self {
        let mut flat = Vec::new();
        for part in parts {
            match part.kind() {
                RegKind::Null => return Self::null(),
                RegKind::Eps => {}
                RegKind::Concat(inner) => flat.extend(inner.iter().cloned()),
                _ => flat.push(part),
            }
        }
        match flat.len() {
            0 => Self::eps(),
            1 => flat.pop().unwrap(),
            _ => Self::wrap(RegKind::Concat(flat)),
        }
    }

    pub(crate) fn alt(parts: Vec<Reg>) -> Self {
        let mut flat = Vec::new();
        for part in parts {
            match part.kind() {
                RegKind::Null => {}
                RegKind::Alt(inner) => flat.extend(inner.iter().cloned()),
                _ => flat.push(part),
            }
        }
        // Hash-based dedup, not sort-then-dedup: cheap now that hashing a
        // `Reg` is O(1) (see `compute_hash`), and avoids paying for a full
        // `O(k log k)` comparison-based sort over entries that might
        // largely be duplicates before ever throwing most of them away.
        // The final canonical order still needs `reg_ord`, so the
        // (now much smaller, deduplicated) survivors get sorted after.
        let mut seen: std::collections::HashSet<Reg> =
            std::collections::HashSet::with_capacity(flat.len());
        for r in flat {
            seen.insert(r);
        }
        let mut flat: Vec<Reg> = seen.into_iter().collect();
        flat.sort_by(reg_ord);
        match flat.len() {
            0 => Self::null(),
            1 => flat.pop().unwrap(),
            _ => Self::wrap(RegKind::Alt(flat)),
        }
    }

    /// Concatenate `self` on the left of `tail`, with normalization.
    pub(crate) fn then(self, tail: Reg) -> Reg {
        Reg::concat(vec![self, tail])
    }

    pub(crate) fn nullable(&self) -> bool {
        match self.kind() {
            RegKind::Null | RegKind::Atom(_) => false,
            RegKind::Eps | RegKind::Star(_) => true,
            RegKind::Concat(parts) => parts.iter().all(Reg::nullable),
            RegKind::Alt(parts) => parts.iter().any(Reg::nullable),
        }
    }

    /// Collect outermost character sets that can start a non-empty word.
    pub(crate) fn first_sets(&self, out: &mut Vec<CharSet>) {
        match self.kind() {
            RegKind::Null | RegKind::Eps => {}
            RegKind::Atom(set) => out.push(set.clone()),
            RegKind::Concat(parts) => {
                for part in parts {
                    part.first_sets(out);
                    if !part.nullable() {
                        break;
                    }
                }
            }
            RegKind::Alt(parts) => {
                for part in parts {
                    part.first_sets(out);
                }
            }
            RegKind::Star(inner) => inner.first_sets(out),
        }
    }
}

/// Deterministic total order for alternation sorting / dedup.
pub(crate) fn reg_ord(a: &Reg, b: &Reg) -> Ordering {
    fn rank(k: &RegKind) -> u8 {
        match k {
            RegKind::Null => 0,
            RegKind::Eps => 1,
            RegKind::Atom(_) => 2,
            RegKind::Concat(_) => 3,
            RegKind::Alt(_) => 4,
            RegKind::Star(_) => 5,
        }
    }
    let (ka, kb) = (a.kind(), b.kind());
    match rank(ka).cmp(&rank(kb)) {
        Ordering::Equal => {}
        other => return other,
    }
    match (ka, kb) {
        (RegKind::Null, RegKind::Null) | (RegKind::Eps, RegKind::Eps) => Ordering::Equal,
        (RegKind::Atom(sa), RegKind::Atom(sb)) => {
            let ia = sa.intervals();
            let ib = sb.intervals();
            // Length first: sets with a different number of intervals can
            // never be equal, so this decides most unequal pairs in O(1)
            // instead of walking min(len) intervals first. Same rationale
            // as the Concat/Alt cases below.
            match ia.len().cmp(&ib.len()) {
                Ordering::Equal => {}
                other => return other,
            }
            for (x, y) in ia.iter().zip(ib.iter()) {
                match (x.start, x.end).cmp(&(y.start, y.end)) {
                    Ordering::Equal => {}
                    other => return other,
                }
            }
            Ordering::Equal
        }
        (RegKind::Concat(pa), RegKind::Concat(pb)) | (RegKind::Alt(pa), RegKind::Alt(pb)) => {
            // Length first, *then* elementwise -- not the reverse. Two
            // lists of different length can never be equal, so checking
            // length up front lets most comparisons between
            // differently-sized terms finish in O(1) instead of walking
            // min(len) shared elements only to fall back to the same
            // length check anyway. Matters far more than it looks: for a
            // pattern like 500 concatenated `a?`s (no wrapping `*`), each
            // derivative step's residual is a `Concat`/`Alt` chain that's
            // literally a suffix of the one before it, differing *only* in
            // length -- comparing elementwise-first walks every shared
            // (trivially equal) element before ever reaching the part that
            // actually distinguishes them.
            match pa.len().cmp(&pb.len()) {
                Ordering::Equal => {}
                other => return other,
            }
            for (x, y) in pa.iter().zip(pb.iter()) {
                match reg_ord(x, y) {
                    Ordering::Equal => {}
                    other => return other,
                }
            }
            Ordering::Equal
        }
        (RegKind::Star(ia), RegKind::Star(ib)) => reg_ord(ia, ib),
        _ => Ordering::Equal,
    }
}

pub(crate) fn from_expr(expr: &Expr) -> Reg {
    match &expr.kind {
        ExprKind::Empty | ExprKind::AnchorStart | ExprKind::AnchorEnd => Reg::eps(),
        ExprKind::Literal(ch) => Reg::atom(CharSet::singleton(*ch)),
        ExprKind::CharSet(set) => Reg::atom(set.clone()),
        ExprKind::Concat(parts) => {
            if parts.is_empty() {
                Reg::eps()
            } else {
                Reg::concat(parts.iter().map(from_expr).collect())
            }
        }
        ExprKind::Alt(branches) => {
            if branches.is_empty() {
                Reg::null()
            } else {
                Reg::alt(branches.iter().map(from_expr).collect())
            }
        }
        ExprKind::Repeat { expr, min, max } => expand_repeat(from_expr(expr), *min, *max),
    }
}

pub(crate) fn expand_repeat(inner: Reg, min: usize, max: Option<usize>) -> Reg {
    let mut parts = Vec::with_capacity(min.saturating_add(1));
    for _ in 0..min {
        parts.push(inner.clone());
    }
    match max {
        None => {
            parts.push(Reg::star(inner));
            Reg::concat(parts)
        }
        Some(maximum) => {
            // After the required `min` copies, each remaining slot up to
            // `maximum` is optional: (ε | inner) chained `maximum - min` times.
            for _ in min..maximum {
                parts.push(Reg::alt(vec![Reg::eps(), inner.clone()]));
            }
            Reg::concat(parts)
        }
    }
}

"###⟩]⟩

def antichainFile : File :=
  ⟨"rust/src/antichain.rs", fun f => f.antichain, 35863,
   #[0x2a372695, 0x804c2e8e, 0x405ccd0c, 0xe5f8d5f7, 0x2d5257e2, 0xa6f929d3, 0x3502632e, 0xb8fe31a0],
   [⟨887, 11, r###"#[derive(Clone, Copy, Debug, Default)]
pub struct AntichainBackend;

impl RelationBackend for AntichainBackend {
    fn name(&self) -> &'static str {
        "antichain"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }
"###⟩]⟩

def hkcFile : File :=
  ⟨"rust/src/hkc.rs", fun f => f.hkc, 21121,
   #[0xd7a96abe, 0xaaf667dd, 0x899e1d0d, 0xf0acd092, 0x21b31cb7, 0xc0bdbae5, 0xe17fb83b, 0xe2d8d137],
   [⟨475, 11, r###"#[derive(Clone, Copy, Debug, Default)]
pub struct HkcBackend;

impl RelationBackend for HkcBackend {
    fn name(&self) -> &'static str {
        "hkc"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }
"###⟩]⟩

def minimizeFile : File :=
  ⟨"rust/src/minimize.rs", fun f => f.minimize, 31877,
   #[0x84e6b07a, 0xe1823e55, 0x1068ce38, 0x8bbff100, 0xfa529405, 0xd2796651, 0x20680d72, 0xfdb1398f],
   [⟨575, 11, r###"#[derive(Clone, Copy, Debug, Default)]
pub struct MinimizedBackend;

impl RelationBackend for MinimizedBackend {
    fn name(&self) -> &'static str {
        "minimized_dfa"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }
"###⟩]⟩

def portfolioFile : File :=
  ⟨"rust/src/portfolio.rs", fun f => f.portfolio, 32033,
   #[0xd12bc0a4, 0xb74a8975, 0x55f3eef9, 0xded42981, 0x42dec0d5, 0x726df8f3, 0x9a66f92a, 0x6cf804e3],
   [⟨44, 11, r###"#[derive(Clone, Copy, Debug, Default)]
pub struct PortfolioBackend;

impl RelationBackend for PortfolioBackend {
    fn name(&self) -> &'static str {
        "portfolio"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }
"###⟩]⟩

def abstractionFile : File :=
  ⟨"rust/src/abstraction.rs", fun f => f.publicFiles.abstraction, 67352,
   #[0xac323cc1, 0x8f6eb1b7, 0x69b2f807, 0x5336be78, 0xd68df73e, 0x5bfdbbb8, 0xde3e38c0, 0x8980cf7c],
   [⟨684, 40, r###"pub struct AbstractionBackend<B: RelationBackend> {
    pub inner: B,
    /// Max number of common subexpressions to abstract initially.
    pub max_abstractions: usize,
}

impl AbstractionBackend<crate::analysis::AutomataBackend> {
    /// Convenience constructor: CEGAR over the default automata backend.
    pub fn new() -> Self {
        Self::with_inner(crate::analysis::AutomataBackend)
    }
}

impl Default for AbstractionBackend<crate::analysis::AutomataBackend> {
    fn default() -> Self {
        Self::new()
    }
}

impl<B: RelationBackend> AbstractionBackend<B> {
    /// Build a CEGAR driver that delegates abstract rounds and the concrete
    /// fall-back to `inner`. Uses the default abstraction budget (8).
    pub fn with_inner(inner: B) -> Self {
        Self {
            inner,
            max_abstractions: 8,
        }
    }

    /// Like [`with_inner`] but with an explicit initial abstraction budget.
    pub fn with_inner_and_budget(inner: B, max_abstractions: usize) -> Self {
        Self {
            inner,
            max_abstractions,
        }
    }

    /// All CEGAR dispatches, including fallback, consult one budget source.
    /// The production caller supplies the original query's remaining time;
    /// tests can advance that same source without wall-clock sleeps.
"###⟩,
   ⟨812, 11, r###"impl<B: RelationBackend> RelationBackend for AbstractionBackend<B> {
    fn name(&self) -> &'static str {
        // Stable short label so existing tests / JSON consumers that key on
        // "abstraction" keep working. The concrete inner is chosen at
        // construction time (`with_inner` / CLI `--abstraction-inner`).
        "abstraction"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }
"###⟩]⟩

def analysisFile : File :=
  ⟨"rust/src/analysis.rs", fun f => f.publicFiles.nfa.analysis, 108974,
   #[0x2734c7f1, 0x269c33c2, 0xd42162a7, 0xacf42b43, 0xc7c004fa, 0x4d3e00e1, 0x4e227143, 0xf0b543ce],
   [⟨112, 29, r###"    fn name(&self) -> &'static str;

    fn version(&self) -> &'static str;

    /// Orientation layer applied around this backend. Plain backends are
    /// forward; [`OrientedBackend`] overrides this for reporting.
    fn orientation(&self) -> &'static str {
        "forward"
    }

    /// Per-query decision telemetry for an adaptive orientation wrapper.
    fn orientation_selection(&self) -> Option<OrientationSelection> {
        None
    }

    /// Witness-order contract advertised in reports.
    fn witness_order(&self) -> &'static str {
        "shortest_codepoint_length_then_lowest_scalar_value"
    }

    /// Witness ordering after a reversed-language search is mapped back to
    /// the original direction. Most backends preserve minimum length but not
    /// the original lexical tie-break. A backend with an exact reverse search
    /// can override this together with [`analyze_binary_reversed_nfa`].
    fn reversed_witness_order(&self) -> &'static str {
        "shortest_codepoint_length_then_orientation_specific_tie_break"
    }

    /// NFA-only entry point. Backends whose analysis genuinely only needs
"###⟩,
   ⟨220, 122, r###"    fn match_input(
        &self,
        _expr: &crate::ast::Expr,
        nfa: &Nfa,
        input: &str,
        config: &Config,
    ) -> BackendResult {
        nfa_match_input(nfa, input, config)
    }
}

/// NFA simulation along a concrete string. Visited-state count is the number of
/// distinct subsets encountered (including the start subset).
fn nfa_match_input(nfa: &Nfa, input: &str, config: &Config) -> BackendResult {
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

#[derive(Clone, Copy, Debug, Default)]
pub struct AutomataBackend;

impl RelationBackend for AutomataBackend {
    fn name(&self) -> &'static str {
        "in_process_automata"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }

    fn analyze_binary(
        &self,
        query: Query,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult {
        search_product(query, left, right, config)
    }

    fn analyze_binary_reversed_nfa(
        &self,
        query: Query,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> Option<BackendResult> {
        Some(search_product_reversed(query, left, right, config))
    }

    fn reversed_witness_order(&self) -> &'static str {
        self.witness_order()
    }

    fn analyze_empty(&self, nfa: &Nfa, config: &Config) -> BackendResult {
"###⟩,
   ⟨352, 15, r###"#[derive(Clone, Copy, Debug, Default)]
pub struct ReversalBackend;

impl RelationBackend for ReversalBackend {
    fn name(&self) -> &'static str {
        "reversal"
    }

    fn version(&self) -> &'static str {
        env!("CARGO_PKG_VERSION")
    }

    fn orientation(&self) -> &'static str {
        "auto"
    }
"###⟩,
   ⟨392, 86, r###"pub struct OrientedBackend<'a> {
    inner: &'a dyn RelationBackend,
    orientation: Orientation,
    selection: RefCell<Option<OrientationSelection>>,
}

impl<'a> OrientedBackend<'a> {
    pub fn new(inner: &'a dyn RelationBackend, orientation: Orientation) -> Self {
        Self {
            inner,
            orientation,
            selection: RefCell::new(None),
        }
    }

    pub fn inner(&self) -> &'a dyn RelationBackend {
        self.inner
    }

    pub fn selected_orientation(&self) -> Orientation {
        self.orientation
    }

    fn clear_selection(&self) {
        *self.selection.borrow_mut() = None;
    }

    fn record_selection(
        &self,
        selected: &str,
        reason: &str,
        forward: OrientationProbeStatistics,
        reversed: Option<OrientationProbeStatistics>,
    ) {
        *self.selection.borrow_mut() = Some(OrientationSelection {
            selector: AUTO_SELECTOR_VERSION,
            selected: selected.to_owned(),
            reason: reason.to_owned(),
            hysteresis_percent: AUTO_HYSTERESIS_PERCENT,
            forward,
            reversed,
        });
    }

    fn analyze_binary_reversed_nfa(
        &self,
        query: Query,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult {
        if let Some(result) = self
            .inner
            .analyze_binary_reversed_nfa(query, left, right, config)
        {
            return result;
        }
        let left_reversed = left.reversed();
        let right_reversed = right.reversed();
        map_reversed_result(self.inner.analyze_binary(
            query,
            &left_reversed,
            &right_reversed,
            config,
        ))
    }
}

const ORIENTATION_PROBE_STATES: usize = 512;
const ORIENTATION_PROBE_MS: u64 = 50;

fn reverse_string(value: &str) -> String {
    value.chars().rev().collect()
}

fn map_reversed_result(mut result: BackendResult) -> BackendResult {
    if let Some(witness) = result.witness.as_mut() {
        *witness = reverse_string(witness);
    }
    result
}

fn is_definitive(status: BackendStatus) -> bool {
    matches!(status, BackendStatus::Found | BackendStatus::Exhausted)
}

"###⟩,
   ⟨661, 33, r###"impl RelationBackend for OrientedBackend<'_> {
    fn name(&self) -> &'static str {
        self.inner.name()
    }

    fn version(&self) -> &'static str {
        self.inner.version()
    }

    fn orientation(&self) -> &'static str {
        match self.orientation {
            Orientation::Forward => self.inner.orientation(),
            Orientation::Reversed => "reversed",
            Orientation::Auto => "auto",
        }
    }

    fn orientation_selection(&self) -> Option<OrientationSelection> {
        self.selection.borrow().clone()
    }

    fn witness_order(&self) -> &'static str {
        match self.orientation {
            Orientation::Forward => self.inner.witness_order(),
            Orientation::Reversed => self.inner.reversed_witness_order(),
            Orientation::Auto
                if self.inner.witness_order() == self.inner.reversed_witness_order() =>
            {
                self.inner.witness_order()
            }
            Orientation::Auto => "shortest_codepoint_length_then_orientation_specific_tie_break",
        }
    }
"###⟩,
   ⟨769, 29, r###"    fn match_input(
        &self,
        expr: &crate::ast::Expr,
        nfa: &Nfa,
        input: &str,
        config: &Config,
    ) -> BackendResult {
        if self.orientation == Orientation::Auto {
            self.clear_selection();
        }
        match self.orientation {
            Orientation::Reversed => {
                let reversed_expr = expr.reversed();
                let reversed_nfa = nfa.reversed();
                let reversed_input = reverse_string(input);
                map_reversed_result(self.inner.match_input(
                    &reversed_expr,
                    &reversed_nfa,
                    &reversed_input,
                    config,
                ))
            }
            Orientation::Forward | Orientation::Auto => {
                self.inner.match_input(expr, nfa, input, config)
            }
        }
    }
}

"###⟩]⟩

def astFile : File :=
  ⟨"rust/src/ast.rs", fun f => f.publicFiles.ast, 2698,
   #[0xead5f108, 0x032ee276, 0x61a1126e, 0x82c4c286, 0x6e9bc911, 0x26c0cebb, 0xdd899416, 0xf897bfa9],
   [⟨1, 86, r###"use crate::charset::CharSet;
use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Public regular-expression syntax. Prefer [`crate::parser::parse`] for
/// source-text input, since it validates syntax and resolves configuration.
/// Direct construction is supported by the public fields: an empty `Alt`
/// denotes the empty language, while `Empty` and an empty `Concat` denote
/// epsilon. Callers constructing repetition nodes must supply ordered bounds.
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    /// Return an expression denoting the reversed language.
    ///
    /// Concatenation order is reversed recursively; alternation and
    /// repetition keep their structure while reversing their operands.
    /// Outer boundary anchors swap roles under reversal.
    pub fn reversed(&self) -> Self {
        let kind = match &self.kind {
            ExprKind::Empty => ExprKind::Empty,
            ExprKind::Literal(ch) => ExprKind::Literal(*ch),
            ExprKind::CharSet(set) => ExprKind::CharSet(set.clone()),
            ExprKind::Concat(parts) => {
                ExprKind::Concat(parts.iter().rev().map(Expr::reversed).collect())
            }
            ExprKind::Alt(branches) => ExprKind::Alt(branches.iter().map(Expr::reversed).collect()),
            ExprKind::Repeat { expr, min, max } => ExprKind::Repeat {
                expr: Box::new(expr.reversed()),
                min: *min,
                max: *max,
            },
            ExprKind::AnchorStart => ExprKind::AnchorEnd,
            ExprKind::AnchorEnd => ExprKind::AnchorStart,
        };
        Self {
            kind,
            span: self.span,
        }
    }

    /// Internal construction convenience. This is not an encapsulation
    /// boundary: external callers can construct `Expr` through its public
    /// fields, including known variants of the non-exhaustive `ExprKind`.
    pub(crate) fn new(kind: ExprKind, span: Span) -> Self {
        Self { kind, span }
    }
}

#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum ExprKind {
    Empty,
    Literal(char),
    CharSet(CharSet),
    Concat(Vec<Expr>),
    Alt(Vec<Expr>),
    Repeat {
        expr: Box<Expr>,
        min: usize,
        max: Option<usize>,
    },
    AnchorStart,
    AnchorEnd,
}
"###⟩]⟩

def nfaFile : File :=
  ⟨"rust/src/nfa.rs", fun f => f.publicFiles.nfa.nfa, 17071,
   #[0x094d88c6, 0xf23d8335, 0x58363873, 0x667dbbdd, 0xb10daaf4, 0x39b7e626, 0xbaaf0e10, 0x4ab499d0],
   [⟨1, 68, r###"use crate::ast::{Expr, ExprKind};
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

#[derive(Clone, Copy, Debug)]
struct Fragment {
    start: usize,
    end: usize,
}

impl Nfa {
    /// Compile a regular-expression AST. Empty alternation denotes the empty
    /// language; `ExprKind::Empty` and empty concatenation denote epsilon.
    /// Source-text callers should use `parse` to validate syntax and resolve
    /// alphabet/configuration choices before compilation.
    pub fn from_expr(expr: &Expr) -> Self {
        let mut builder = Builder { states: Vec::new() };
        let fragment = builder.build(expr);
        Self {
            states: builder.states,
            start: fragment.start,
            accept: fragment.end,
        }
    }

    /// Return an NFA for the reversed language.
    ///
    /// Thompson NFAs in this crate have a single start and accept state, so
    /// language reversal is just edge reversal plus swapping those two roles.
    /// Character labels are unchanged.
    pub fn reversed(&self) -> Self {
        let mut states = vec![State::default(); self.states.len()];
        for (source, state) in self.states.iter().enumerate() {
            for &target in &state.epsilon {
                states[target].epsilon.push(source);
            }
            for transition in &state.transitions {
                states[transition.target].transitions.push(Transition {
                    set: transition.set.clone(),
                    target: source,
                });
            }
        }
        Self {
            states,
            start: self.accept,
            accept: self.start,
        }
    }

"###⟩]⟩

def libFile : File :=
  ⟨"rust/src/lib.rs", fun f => f.publicFiles.lib, 1314,
   #[0x1cbb5636, 0x35830ec2, 0x449f2815, 0x16119bbb, 0xd2a412bd, 0x5d0726cb, 0xdf183b10, 0x4238b68e],
   [⟨1, 42, r###"#![forbid(unsafe_code)]

//! Library API for `regexrel`.
//!
//! The implementation deliberately targets a documented regular subset and
//! uses full-string semantics. It never treats a bounded search as a proof.

pub mod abstraction;
pub mod analysis;
pub mod antichain;
pub mod antimirov;
pub mod ast;
pub mod charset;
pub mod config;
pub mod derivative;
pub mod draw;
pub mod hkc;
pub mod minimize;
pub mod nfa;
pub mod parser;
pub mod portfolio;
pub mod report;
mod residual;

pub use abstraction::AbstractionBackend;
pub use analysis::{
    analyze_binary, analyze_binary_with_backend, analyze_empty, analyze_empty_with_backend,
    analyze_match, analyze_match_with_backend, AnalyzeError, AutomataBackend, BackendResult,
    BackendStatus, Orientation, OrientedBackend, Query, RelationBackend, ReversalBackend,
};
pub use antichain::AntichainBackend;
pub use antimirov::AntimirovBackend;
pub use config::{Alphabet, Config};
pub use derivative::DerivativeBackend;
pub use draw::{draw_dot, render_graph, DrawError, DrawKind, DrawResult};
pub use hkc::HkcBackend;
pub use minimize::MinimizedBackend;
pub use parser::{parse, FrontendError, FrontendErrorKind};
pub use portfolio::PortfolioBackend;
pub use report::{
    BackendInfo, OrientationProbeStatistics, OrientationSelection, Report, Verdict, Witness,
};
"###⟩]⟩

def mainFile : File :=
  ⟨"rust/src/main.rs", fun f => f.publicFiles.main, 33008,
   #[0xc42ebf67, 0x30192287, 0x2823fdde, 0xefb3a81a, 0x86079358, 0xaf04551c, 0xe6880215, 0xde0153d5],
   [⟨154, 73, r###"#[derive(Clone, Copy, Debug, Default, ValueEnum)]
enum BackendArg {
    /// Historical forward-only on-the-fly subset product. The default;
    /// well-exercised, no upfront determinization cost.
    #[default]
    Automata,
    /// Automata backend with a bounded reverse-language probe for
    /// inclusion/equivalence before falling back to the forward BFS.
    Reversal,
    /// Determinize and minimize each pattern first, then check equivalence
    /// via canonical-form isomorphism (no search needed when it holds) or
    /// fall back to a product search over the minimized DFAs otherwise.
    Minimized,
    /// Brzozowski derivatives: residual expressions + product BFS over
    /// normalized residual pairs. Independent technique for cross-checking
    /// and for patterns whose residual space is small.
    Derivatives,
    /// Antimirov partial derivatives: finite sets of residuals (linear
    /// forms) + product BFS over form pairs. Same language theory as
    /// Brzozowski, but the set representation maps more directly to NFA
    /// states and can stay smaller under alternation.
    Antimirov,
    /// Common-subexpression abstraction + CEGAR for inclusion/equivalence.
    /// Shared subexpressions become fresh markers; positive proofs transfer
    /// to the original languages, and unresolved cases use the chosen inner
    /// backend on the originals. Overlap uses exact minimum-word checking
    /// followed by concrete automata search to preserve canonical witnesses.
    Abstraction,
    /// Antichain inclusion (De Wulf et al., CAV'06): individual NFA-A states
    /// paired with subsets of B, pruned by subsumption. Independent engine;
    /// designed for suffix-tracking / window languages where subset
    /// construction is Θ(2ⁿ).
    Antichain,
    /// Bisimulation up to congruence (Bonchi & Pous, POPL'13): decides
    /// `equivalent` directly over a combined `A ⊔ B` NFA without
    /// determinizing either side, pruning states already implied by unions
    /// of previously-confirmed pairs. `includes` reduces to equivalence
    /// (`A ∪ B == B`); `overlap` delegates to `automata` (HKC brings no
    /// advantage there — nothing to determinize away).
    Hkc,
    /// Complementary solver portfolio. First tries exact decomposition at a
    /// provably unique shared separator, then uses bounded automata followed
    /// by HKC under one shared state/time budget. Intended for hard instances
    /// where the two engines have complementary failure modes.
    Portfolio,
}

/// Concrete engine used inside `--backend abstraction`.
#[derive(Clone, Copy, Debug, Default, ValueEnum)]
enum AbstractionInnerArg {
    /// On-the-fly product (default; matches historical `abstraction` behaviour).
    #[default]
    Automata,
    /// Determinize + minimize, then product / isomorphism.
    Minimized,
    /// Brzozowski residual product.
    Derivatives,
    /// Antimirov partial-derivative product.
    Antimirov,
    /// Antichain inclusion / NFA-product engine.
    Antichain,
    /// Bisimulation up to congruence.
    Hkc,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum AlphabetArg {
    Ascii,
    Unicode,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
enum DrawKindArg {
"###⟩,
   ⟨499, 41, r###"
    if let Command::Draw { kind, regex } = command {
        return run_draw(*kind, regex, &cli, &config);
    }

    // Own the abstraction wrappers so their addresses stay valid for the
    // subsequent analysis call. Only the selected one is actually used.
    let abs_automata = AbstractionBackend::with_inner(AutomataBackend);
    let abs_minimized = AbstractionBackend::with_inner(MinimizedBackend);
    let abs_derivatives = AbstractionBackend::with_inner(DerivativeBackend);
    let abs_antimirov = AbstractionBackend::with_inner(AntimirovBackend);
    let abs_antichain = AbstractionBackend::with_inner(AntichainBackend);
    let abs_hkc = AbstractionBackend::with_inner(HkcBackend);

    let base_backend: &dyn RelationBackend = match (cli.backend, cli.abstraction_inner) {
        (BackendArg::Automata, _) => &AutomataBackend,
        (BackendArg::Reversal, _) => &ReversalBackend,
        (BackendArg::Minimized, _) => &MinimizedBackend,
        (BackendArg::Derivatives, _) => &DerivativeBackend,
        (BackendArg::Antimirov, _) => &AntimirovBackend,
        (BackendArg::Antichain, _) => &AntichainBackend,
        (BackendArg::Hkc, _) => &HkcBackend,
        (BackendArg::Portfolio, _) => &PortfolioBackend,
        (BackendArg::Abstraction, AbstractionInnerArg::Automata) => &abs_automata,
        (BackendArg::Abstraction, AbstractionInnerArg::Minimized) => &abs_minimized,
        (BackendArg::Abstraction, AbstractionInnerArg::Derivatives) => &abs_derivatives,
        (BackendArg::Abstraction, AbstractionInnerArg::Antimirov) => &abs_antimirov,
        (BackendArg::Abstraction, AbstractionInnerArg::Antichain) => &abs_antichain,
        (BackendArg::Abstraction, AbstractionInnerArg::Hkc) => &abs_hkc,
    };
    let oriented_backend = OrientedBackend::new(base_backend, cli.orientation.into());
    let backend: &dyn RelationBackend = &oriented_backend;

    let mut report = match command {
        Command::Empty { regex } => analyze_empty_with_backend(regex, &config, backend),
        Command::Match { regex, input } => {
            analyze_match_with_backend(regex, input, &config, backend)
        }
        Command::Overlap { left, right } => {
            analyze_binary_with_backend(Query::Overlap, left, right, &config, backend)
        }
"###⟩]⟩

def files : List File := [derivativeFile, antimirovFile, residualFile, antichainFile, hkcFile, minimizeFile, portfolioFile, abstractionFile, analysisFile, astFile, nfaFile, libFile, mainFile]

end RegexRel.SourceMatch.BuiltinPin

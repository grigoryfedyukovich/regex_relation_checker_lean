module

public import RegexRel.MatchSource

@[expose] public section

namespace RegexRel.MatchRelG3ResidualGuard

open MatchSource

/-! Exact source-text guards for two pinned residual helper bodies. These
check content at fixed source offsets independently of the legacy worker
selector and introduce no program semantics. -/

/-- derivative.rs, source lines 41 through 117. -/
def derivativeHelper : Site := ⟨40, [
  "    fn derivative(&self, ch: char, cache: &mut HashMap<(Reg, char), Reg>) -> Reg {",
  "        let key = (self.clone(), ch);",
  "        if let Some(cached) = cache.get(&key) {",
  "            return cached.clone();",
  "        }",
  "        let result = match self.kind() {",
  "            RegKind::Null | RegKind::Eps => Self::null(),",
  "            RegKind::Atom(set) => {",
  "                if set.contains(ch) {",
  "                    Self::eps()",
  "                } else {",
  "                    Self::null()",
  "                }",
  "            }",
  "            RegKind::Concat(parts) => {",
  "                // ∂(e₁e₂…eₖ) = ∂(e₁)·(e₂…eₖ)  ∪  (if ν(e₁)) ∂(e₂…eₖ)",
  "                //",
  "                // Peel exactly one element and recurse into the tail",
  "                // *through `cache`*, rather than looping over every split",
  "                // point and rebuilding an independent O(len) suffix clone",
  "                // for each one (the previous implementation). For a chain",
  "                // of `k` nullable elements -- `a?` repeated, or any",
  "                // `{m,n}`-expanded optional run, both with no wrapping",
  "                // outer `*` -- that old loop cost O(k) per state and ran",
  "                // once per state, with nothing shared between them: O(k²)",
  "                // total for one state's full unwind, repeated",
  "                // independently at each of the ~2k distinct states such a",
  "                // chain produces, for O(k³) overall. Recursing through the",
  "                // shared cache instead means the *first* state to reach",
  "                // any given suffix computes and caches it once; every",
  "                // later state that needs that same suffix (there are many,",
  "                // since each is literally a shorter suffix of the one",
  "                // before it) gets an O(1) hit. Confirmed empirically on a",
  "                // flat (no wrapping `*`) chain of this shape --",
  "                // `mega_equivalent__500-plus-vs-499-counted` went from",
  "                // 7.3s to 0.9s, `mega_equivalent__250-optional` from",
  "                // 13.5s to 4.3s -- bringing per-state cost within ~2% of",
  "                // `AntimirovBackend`'s on the same states. A *star-wrapped*",
  "                // chain of the same shape (`mega_equivalent__antimirov-",
  "                // block-position-*`) sees a smaller win (still real, ~4x",
  "                // fewer ms/state) but remains well outside the default",
  "                // budget: each top-level state there is a",
  "                // `Concat([Alt(..up to N members..), Star(..)])`, and",
  "                // while each *member's* own derivative is cached by this",
  "                // change, the surrounding `Alt`'s flatten/dedup/sort step",
  "                // is reconstructed fresh per distinct wrapping state, an",
  "                // O(N) cost this change doesn't amortize away. Left as a",
  "                // separate, narrower follow-up rather than folded into",
  "                // this fix.",
  "                if parts.is_empty() {",
  "                    Self::null()",
  "                } else {",
  "                    let head = &parts[0];",
  "                    let tail = if parts.len() == 1 {",
  "                        Self::eps()",
  "                    } else {",
  "                        Self::concat(parts[1..].to_vec())",
  "                    };",
  "                    let head_branch = Self::concat(vec![head.derivative(ch, cache), tail.clone()]);",
  "                    if head.nullable() {",
  "                        Self::alt(vec![head_branch, tail.derivative(ch, cache)])",
  "                    } else {",
  "                        head_branch",
  "                    }",
  "                }",
  "            }",
  "            RegKind::Alt(parts) => {",
  "                Self::alt(parts.iter().map(|p| p.derivative(ch, cache)).collect())",
  "            }",
  "            RegKind::Star(inner) => {",
  "                // ∂(r*) = ∂r · r*",
  "                Self::concat(vec![inner.derivative(ch, cache), self.clone()])",
  "            }",
  "        };",
  "        cache.insert(key, result.clone());",
  "        result",
  "    }"]⟩

/-- antimirov.rs, source lines 447 through 492. -/
def partialHelper : Site := ⟨446, [
  "fn partial_der(r: &Reg, ch: char, cache: &mut HashMap<(Reg, char), RawForm>) -> RawForm {",
  "    if let Some(cached) = cache.get(&(r.clone(), ch)) {",
  "        return cached.clone();",
  "    }",
  "    let result = match r.kind() {",
  "        RegKind::Null | RegKind::Eps => RawForm::empty(),",
  "        RegKind::Atom(set) => {",
  "            if set.contains(ch) {",
  "                RawForm::singleton(Reg::eps())",
  "            } else {",
  "                RawForm::empty()",
  "            }",
  "        }",
  "        RegKind::Alt(branches) => {",
  "            // ∂ₐ(E₁|…|Eₖ) = ∂ₐ(E₁) ∪ … ∪ ∂ₐ(Eₖ). `union_many` costs one",
  "            // allocation for the whole group, not k separate ones the",
  "            // way folding branch-by-branch through `union` would -- see",
  "            // `RawForm`'s doc comment for why that distinction matters.",
  "            RawForm::union_many(branches.iter().map(|b| partial_der(b, ch, cache)).collect())",
  "        }",
  "        RegKind::Concat(parts) => {",
  "            // ∂(e1 e2 … ek) = ∂(e1)·(e2…ek) ∪ ν(e1)·∂(e2…ek)",
  "            if parts.is_empty() {",
  "                RawForm::empty()",
  "            } else {",
  "                let head = &parts[0];",
  "                let tail = if parts.len() == 1 {",
  "                    Reg::eps()",
  "                } else {",
  "                    Reg::concat(parts[1..].to_vec())",
  "                };",
  "                let mut acc = partial_der(head, ch, cache).then_all(&tail);",
  "                if head.nullable() {",
  "                    acc = acc.union(partial_der(&tail, ch, cache));",
  "                }",
  "                acc",
  "            }",
  "        }",
  "        RegKind::Star(inner) => {",
  "            // ∂(e*) = ∂(e)·e*",
  "            partial_der(inner, ch, cache).then_all(r)",
  "        }",
  "    };",
  "    cache.insert((r.clone(), ch), result.clone());",
  "    result",
  "}"]⟩

/-- Keep the checker executable using only Lean's list and string operations. -/
def checkBody (site : Site) (text : List String) : Bool :=
  decide ((text.drop site.offset).take site.lines.length = site.lines)

def helperGuard (derivative antimirov : List String) : Bool :=
  checkBody derivativeHelper derivative && checkBody partialHelper antimirov

theorem guard_passes_iff (derivative antimirov : List String) :
    helperGuard derivative antimirov = true ↔
      slice derivativeHelper derivative = derivativeHelper.lines ∧
        slice partialHelper antimirov = partialHelper.lines := by
  change (agrees derivativeHelper derivative && agrees partialHelper antimirov) = true ↔ _
  simp only [Bool.and_eq_true, slice_exact]

/-- Editing one in-range line of previously accepted text is detected
whenever its replacement differs from the certified line. -/
theorem rejects_unequal_replacement {site : Site} {text : List String}
    (accepted : agrees site text = true) {i : Nat} (inside : i < site.lines.length)
    (replacement : String) (changed : text[site.offset + i]? ≠ some replacement) :
    agrees site (text.set (site.offset + i) replacement) = false := by
  have sitePresent := slice_present accepted (Nat.zero_lt_of_lt inside)
  have inText : site.offset + i < text.length := by omega
  apply reject_line site _ i inside
  rw [List.getElem?_set_self inText, ← checked_line accepted i inside]
  exact Ne.symm changed

theorem derivative_changed_line_rejected {derivative antimirov : List String}
    (accepted : helperGuard derivative antimirov = true)
    {i : Nat} (inside : i < derivativeHelper.lines.length)
    (replacement : String) (changed : derivative[derivativeHelper.offset + i]? ≠ some replacement) :
    helperGuard (derivative.set (derivativeHelper.offset + i) replacement) antimirov = false := by
  have acceptedBody := (slice_exact ..).mpr ((guard_passes_iff ..).mp accepted).1
  have rejected := rejects_unequal_replacement acceptedBody inside replacement changed
  change (agrees derivativeHelper (derivative.set (derivativeHelper.offset + i) replacement) &&
    agrees partialHelper antimirov) = false
  simp only [rejected, Bool.false_and]

theorem partial_changed_line_rejected {derivative antimirov : List String}
    (accepted : helperGuard derivative antimirov = true)
    {i : Nat} (inside : i < partialHelper.lines.length)
    (replacement : String) (changed : antimirov[partialHelper.offset + i]? ≠ some replacement) :
    helperGuard derivative (antimirov.set (partialHelper.offset + i) replacement) = false := by
  have acceptedBody := (slice_exact ..).mpr ((guard_passes_iff ..).mp accepted).2
  have rejected := rejects_unequal_replacement acceptedBody inside replacement changed
  change (agrees derivativeHelper derivative &&
    agrees partialHelper (antimirov.set (partialHelper.offset + i) replacement)) = false
  simp only [rejected, Bool.and_false]

end RegexRel.MatchRelG3ResidualGuard

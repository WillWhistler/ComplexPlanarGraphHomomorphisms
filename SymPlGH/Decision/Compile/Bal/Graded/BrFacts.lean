module

public import SymPlGH.Decision.Compile.Bal.Graded.BrOvl

/-!
# The graded checks from a passing grading part

Section 44 with the listed checks of the sentence of the shape. In a model of the shape
with data read from the shape passing the listed checks, the further identities and the literals, a grading
part passing `gpOK` with grading letters gives the facts of the model (`BrEnv`), passing letter entries
(`LetH`) for every letter of the factors and passing rule entries (`RuleH`) for every legal rule, hence the
graded checks (`gradedChecks_of_gpOK`): grading letters with both snakes, rules, the checks and the
overlap tests. With no grading letters the factor list is empty and the graded checks are those of the empty
string system (`gradedChecks_empty`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

/-! ### Unpacking the test -/

/-- A passing grading part passes its combinatorial check, has its required identities among the
    extra identities, has its required memberships witnessed, and passes its extra and input
    checks. -/
theorem gp_parts (h : gpOK s g = true) :
    combOK s g = true ∧ (∀ e ∈ reqIds s g, memE e s.extra = true) ∧ (∀ m ∈ reqMems s g, witnessed s g m = true) ∧
      gpExtra s g = true ∧ gpIn s g = true := by
  unfold gpOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The conditions of the combinatorial test, unpacked. -/
structure CombFacts (s : Shape) (g : GPart) : Prop where
  ord : ∀ o ∈ g.fac, o ≠ 1
  vlets : ∀ a ∈ validLets g.fac, ∃ ℓ ∈ g.lets, ℓ.1 = a
  letc : ∀ ℓ ∈ g.lets, (0 < lS ℓ ∧ lS ℓ ≤ nO s g) ∧ (0 < lSb ℓ ∧ lSb ℓ ≤ nO s g)
  outer : outerOK s g = true
  wfind : ∀ li < g.lets.length, ∀ a ∈ objCodes s, (findWrap g.wraps li a).isSome = true
  wle : ∀ w ∈ g.wraps, ∀ x ∈ w.2.2, ∀ c ∈ x.1, c ≤ s.dims.length
  catle : ∀ e ∈ s.catGens, ∀ c ∈ e.1 ++ e.2.1, c ≤ s.dims.length
  rules : ∀ r ∈ allRules g.fac, ∃ x ∈ g.rules, x.1 = r
  rle : ∀ x ∈ g.rules, ∀ y ∈ x.2.1.2, ∀ c ∈ y.1, c ≤ s.dims.length
  ovl : ∀ o ∈ overlaps g.fac, ovlEq g.fac o = true
  last : g.lets.length = 0 ∨ (basisLit s g = true ∧ actSizesB s = true ∧ 0 < s.kdim)

/-- A grading part passing the combinatorial check has the combinatorial facts `CombFacts`. -/
theorem comb_facts (h : combOK s g = true) : CombFacts s g := by
  unfold combOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h3b⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h85⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h3b, fun li hli a ha => h4 li hli a ha, h5, h6, h7, h8, h85, ?_⟩
  rcases h9 with h | ⟨⟨hb, ha⟩, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, ha, hk⟩

/-- The further conditions with grading letters, unpacked. -/
structure ExtraFacts (s : Shape) (g : GPart) : Prop where
  lets : ∀ a ∈ allLets g.fac, ∃ ℓ ∈ g.lets, ℓ.1 = a
  sym : s.nsym ≤ s.dims.length
  wne : ∀ w ∈ g.wraps, 0 < w.2.2.length ∧ ∀ x ∈ w.2.2, 0 < x.1.length
  rne : ∀ x ∈ g.rules, (0 < x.2.1.1.length ∧ 0 < x.2.1.2.length) ∧ ∀ y ∈ x.2.1.2, 0 < y.1.length
  rle : ∀ x ∈ g.rules, ∀ c ∈ x.2.1.1, c ≤ nO s g
  catne : ∀ e ∈ s.catGens, 0 < e.1.length ∧ 0 < e.2.1.length
  rd : ∀ x ∈ slotsG s g, ∀ e ∈ rdIds (ltabOf s g) x.1 x.2.1 x.2.2, memE e s.extra = true

/-- A grading part with letters that passes its extra check has the facts `ExtraFacts`. -/
theorem extraFacts (h : gpExtra s g = true) (hl : g.lets.length ≠ 0) : ExtraFacts s g := by
  unfold gpExtra wordsOK at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, hl, false_or, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩, h6⟩ := h
  exact ⟨h1, h2, h3, fun x hx => (h4 x hx).1, fun x hx c hc => (h4 x hx).2 c hc, h5, h6⟩

/-! ### Memberships in the required lists -/

section Mem

variable {li : ℕ}

/-- The identities required by a grading letter are among the required identities of the grading
    part. -/
theorem mem_reqIds_let (hli : li < g.lets.length) {e : List MTok × List MTok}
    (he : e ∈ letIds (ltabOf s g) (g.lets.getD li default)) : e ∈ reqIds s g := by
  unfold reqIds
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨li, List.mem_range.2 hli, List.mem_append_left _ he⟩))

/-- The identities required by a wrap of a grading letter are among the required identities of the
    grading part. -/
theorem mem_reqIds_wrap (hli : li < g.lets.length) {w : WrapC} (hw : w ∈ g.wraps) (hw1 : w.1 = li)
    {e : List MTok × List MTok} (he : e ∈ wrapIds (ltabOf s g) (g.lets.getD li default) w) : e ∈ reqIds s g := by
  unfold reqIds
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨li, List.mem_range.2 hli, List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, ?_⟩)⟩))
  rw [ite_of hw1]; exact he

/-- The identities required by a rule are among the required identities of the grading part. -/
theorem mem_reqIds_rule {x : RulC} (hx : x ∈ g.rules) {e : List MTok × List MTok}
    (he : e ∈ ruleIds (ltabOf s g) g.lets g.fac x) : e ∈ reqIds s g := by
  unfold reqIds
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, he⟩)

/-- The memberships required by a grading letter are among the required memberships of the grading
    part. -/
theorem mem_reqMems_let (hli : li < g.lets.length) {m : List ℕ × List ℕ × List MTok}
    (hm : m ∈ letMems (ltabOf s g) (g.lets.getD li default) g.wraps li (objCodes s) s.catGens) :
    m ∈ reqMems s g := by
  unfold reqMems
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨li, hli, Or.inl hm⟩))

/-- The memberships required by a wrap of a grading letter are among the required memberships of
    the grading part. -/
theorem mem_reqMems_wrap (hli : li < g.lets.length) {w : WrapC} (hw : w ∈ g.wraps) (hw1 : w.1 = li)
    {m : List ℕ × List ℕ × List MTok} (hm : m ∈ wrapMems (g.lets.getD li default) w) : m ∈ reqMems s g := by
  unfold reqMems
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inl (Or.inl ⟨li, hli, Or.inr ⟨w, hw, ?_⟩⟩))
  rw [ite_of hw1]; exact hm

/-- The memberships required by a rule are among the required memberships of the grading part. -/
theorem mem_reqMems_rule {x : RulC} (hx : x ∈ g.rules) {m : List ℕ × List ℕ × List MTok}
    (hm : m ∈ ruleMems x) : m ∈ reqMems s g := by
  unfold reqMems
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, hx, hm⟩)))

/-- The non-membership tests of a rule are among the required memberships of the grading part. -/
theorem mem_reqMems_nmem {x : RulC} (hx : x ∈ g.rules) {m : List ℕ × List ℕ × List MTok}
    (hm : m ∈ ruleNMems (ltabOf s g) g.lets g.wraps (objCodes s) g.fac x) : m ∈ reqMems s g := by
  unfold reqMems
  simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨x, hx, hm⟩))

/-- The memberships required by a critical overlap are among the required memberships of the
    grading part. -/
theorem mem_reqMems_ovl {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)} (ho : o ∈ overlaps g.fac)
    {m : List ℕ × List ℕ × List MTok} (hm : m ∈ ovlMem (ltabOf s g) g.lets g.wraps g.rules g.fac o) :
    m ∈ reqMems s g := by
  unfold reqMems
  simp only [List.mem_append]
  exact Or.inr (List.mem_flatMap.2 ⟨o, ho, hm⟩)

/-- The cup of every grading letter is among the grading slots. -/
theorem mem_slotsG_cup (hli : li < g.lets.length) :
    ([0], [lSb (g.lets.getD li default), lS (g.lets.getD li default)], (g.lets.getD li default).2.2.1.1) ∈
      slotsG s g := by
  unfold slotsG
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨li, List.mem_range.2 hli,
    List.mem_append_left _ (List.mem_cons_self ..)⟩)

/-- The reversed cup of every grading letter is among the grading slots. -/
theorem mem_slotsG_cupR (hli : li < g.lets.length) :
    ([0], [lS (g.lets.getD li default), lSb (g.lets.getD li default)], (g.lets.getD li default).2.2.2) ∈
      slotsG s g := by
  unfold slotsG
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨li, List.mem_range.2 hli,
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩)

/-- Every summand of a wrap of a grading letter is among the grading slots. -/
theorem mem_slotsG_wrap (hli : li < g.lets.length) {w : WrapC} (hw : w ∈ g.wraps) (hw1 : w.1 = li)
    {x : SumC} (hx : x ∈ w.2.2) : (wrapL (g.lets.getD li default) [w.2.1], x.1, x.2) ∈ slotsG s g := by
  unfold slotsG
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨li, List.mem_range.2 hli,
    List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, ?_⟩)⟩)
  rw [ite_of hw1]; exact List.mem_map.2 ⟨x, hx, rfl⟩

/-- Every summand of the presentation of a rule object is among the grading slots. -/
theorem mem_slotsG_ruleB {x : RulC} (hx : x ∈ g.rules) {y : SumC} (hy : y ∈ x.2.1.2) :
    (x.2.1.1, y.1, y.2) ∈ slotsG s g := by
  unfold slotsG
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩)⟩)

/-- The map of every rule is among the grading slots. -/
theorem mem_slotsG_ruleR {x : RulC} (hx : x ∈ g.rules) :
    ((strandOf (ltabOf s g) g.lets (rLhs g.fac x.1)).1,
      x.2.1.1 ++ (strandOf (ltabOf s g) g.lets (rRhs x.1)).1, x.2.2.1) ∈ slotsG s g := by
  unfold slotsG
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_append_right _ (List.mem_singleton_self _)⟩)

end Mem

end SymPlGH.Decision.Compile.Bal.Graded

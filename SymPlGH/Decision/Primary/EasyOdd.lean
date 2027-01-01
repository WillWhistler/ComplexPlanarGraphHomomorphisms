module

public import SymPlGH.Decision.Primary.Split
public import SymPlGH.Decision.Primary.Torsion
public import SymPlGH.Core.Finite.FiniteGroupCopyPairingPhase
public import SymPlGH.Core.Finite.FiniteGroupCopyCoordinateSumClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyMarkHomPullback

/-!
# The odd tensor has finitely many lines

Lemmas 11.2 and 11.3 give both facts needed about `Z_odd`. At a fixed boundary its
tensors lie on finitely many lines. The odd tensor of a gadget is a sum over the odd labels of
the private vertices of a product of three kinds of factors, read additively on the odd group `G`
and its dual: the pairing `b(a)` on every edge (a bicharacter), the odd weight of every vertex
(quadratic on a coset by the check of Theorem 11.1), and the pin at every port (the indicator of a
coset). Each is a zero-or-quadratic-coset table, products and partial sums keep this class
(`groupCopyEasyMark_mul`, `groupCopyEasyMark_sum_snd`), and such tables have torsion ratios
(`hasTorsionRatios_of_easyMark`).

* `oddIntegrand`: the integrand on boundary labels and private labels.
* `oddValue_eq_sum`: the odd tensor at well-typed odd labels, read in `ℂ`, is the sum of the
  integrand over the private labels.
* `groupCopyEasyMark_oddIntegrand`, `oddValue_hasTorsionRatios`: the odd tensor has torsion
  ratios along any family of well-typed boundary labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Core
open scoped Classical BigOperators

/-- The indicator of zero is a zero-or-quadratic-coset table. -/
theorem groupCopyEasyMark_zeroIndicator {A : Type*} [AddCommGroup A] :
    GroupCopyEasyMark (fun a : A => if a = 0 then (1 : ℂ) else 0) := by
  let hphase : GroupCopyQuadraticPhase (⊥ : AddSubgroup A) (fun _ => (1 : ℂ)) := by
    constructor
    · rfl
    · intro x
      simp
    · intro x y z
      simp [groupCopyPolarization]
    · intro x y z
      simp [groupCopyPolarization]
  right
  refine ⟨{
    subgroup := ⊥
    shift := 0
    scalar := 1
    scalar_ne_zero := one_ne_zero
    phase := fun _ => 1
    phase_quadratic := hphase
    on_coset := ?_
    outside_coset := ?_ }⟩
  · intro x
    have : x.val = 0 := (AddSubgroup.mem_bot.mp x.2)
    simp [this]
  · intro a ha
    have : a ≠ 0 := fun h => ha (by simp [h])
    simp [this]

section Odd

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (L : TwoPrimaryMarkLift (m := m) (n := n) D.normalizedCompletedPresentation
    D.normalizedCompletedPalette)
  (A : Matrix (Fin m) (Fin m) F.K) (row column : Fin q ≃ Fin m × Fin n) (oddPeriod t : ℕ)
  {G₀ : Type} [CommGroup G₀] (oddRows : Fin m ≃ G₀) (oddColumns : Fin m ≃ (G₀ →* ℂˣ))
  {n' : ℕ} {word : Fin n' → Bool}

/-- The additive label of an odd colour: a row label in `G`, a column label in its dual. -/
def oddLabel (o : Fin m ⊕ Fin m) : Additive G₀ × Additive (G₀ →* ℂˣ) :=
  Sum.elim (fun a => (Additive.ofMul (oddRows a), 0)) (fun b => (0, Additive.ofMul (oddColumns b))) o

/-- The pairing of a row label with a column label. -/
def oddPairing (a : Additive G₀) (b : Additive (G₀ →* ℂˣ)) : ℂ := (b.toMul a.toMul : ℂ)

/-- The integrand of the odd tensor: edge pairings, odd weights, and port pins. -/
def oddIntegrand (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
    (x : (Fin n' → Additive G₀ × Additive (G₀ →* ℂˣ)) ×
      ((Fin G.input.graph.val.leftVertices → Additive G₀) ×
        (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ)))) : ℂ :=
  (∏ e : Fin G.input.graph.val.edges.length,
      oddPairing (x.2.1 ⟨(G.input.graph.val.edges.get e).1,
          (Classical.choose G.input.graph.property e).1⟩)
        (x.2.2 ⟨(G.input.graph.val.edges.get e).2,
          (Classical.choose G.input.graph.property e).2⟩)) *
    ((∏ v, F.complexEmbedding (oddWeight D L row column oddPeriod t false (G.input.leftMarks v)
          (oddRows.symm (x.2.1 v).toMul))) *
      ∏ v, if h : ∃ i, G.ports i = Sum.inl v then
        (if x.2.1 v - (x.1 (Classical.choose h)).1 = 0 then (1 : ℂ) else 0) else 1) *
    ((∏ w, F.complexEmbedding (oddWeight D L row column oddPeriod t true (G.input.rightMarks w)
          (oddColumns.symm (x.2.2 w).toMul))) *
      ∏ w, if h : ∃ i, G.ports i = Sum.inr w then
        (if x.2.2 w - (x.1 (Classical.choose h)).2 = 0 then (1 : ℂ) else 0) else 1)

set_option backward.isDefEq.respectTransparency false in
/-- The pin indicator at a left vertex tests the odd row label of its port. -/
theorem pinIndicator_left_eq (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
    {o : Fin n' → Fin m ⊕ Fin m} (typed : ∀ i, shoreSide (o i) = word i)
    (v : Fin G.input.graph.val.leftVertices) (a : Fin m) :
    F.complexEmbedding (pinIndicator (boundaryLeftPin G.ports o v) a) =
      if h : ∃ i, G.ports i = Sum.inl v then
        (if Additive.ofMul (oddRows a) - (oddLabel oddRows oddColumns (o (Classical.choose h))).1 = 0
          then (1 : ℂ) else 0) else 1 := by
  by_cases h : ∃ i, G.ports i = Sum.inl v
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have side : shoreSide (o (Classical.choose h)) = false := by
      rw [typed, ← G.typed, Classical.choose_spec h]
      rfl
    have pin : boundaryLeftPin G.ports o v = (o (Classical.choose h)).elim some (fun _ => none) := by
      unfold boundaryLeftPin portState
      rw [dite_eq_left_of_eq_true (eq_true h)]
      rcases o (Classical.choose h) with a' | b' <;> rfl
    rw [pin]
    rcases hc : o (Classical.choose h) with a' | b'
    · simp only [Sum.elim_inl, pinIndicator, oddLabel]
      by_cases e : a = a'
      · subst e
        simp
      · have : Additive.ofMul (oddRows a) - Additive.ofMul (oddRows a') ≠ 0 := by
          intro z
          apply e
          apply oddRows.injective
          have := sub_eq_zero.mp z
          exact Additive.ofMul.injective this
        simp [e, this]
    · rw [hc] at side
      exact absurd side (by simp [shoreSide])
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have pin : boundaryLeftPin G.ports o v = none := by
      unfold boundaryLeftPin portState
      rw [dite_eq_right_of_eq_false (eq_false h)]
      rfl
    rw [pin]
    simp [pinIndicator]

set_option backward.isDefEq.respectTransparency false in
/-- The pin indicator at a right vertex tests the odd column label of its port. -/
theorem pinIndicator_right_eq (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
    {o : Fin n' → Fin m ⊕ Fin m} (typed : ∀ i, shoreSide (o i) = word i)
    (w : Fin G.input.graph.val.rightVertices) (b : Fin m) :
    F.complexEmbedding (pinIndicator (boundaryRightPin G.ports o w) b) =
      if h : ∃ i, G.ports i = Sum.inr w then
        (if Additive.ofMul (oddColumns b) - (oddLabel oddRows oddColumns (o (Classical.choose h))).2 = 0
          then (1 : ℂ) else 0) else 1 := by
  by_cases h : ∃ i, G.ports i = Sum.inr w
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have side : shoreSide (o (Classical.choose h)) = true := by
      rw [typed, ← G.typed, Classical.choose_spec h]
      rfl
    have pin : boundaryRightPin G.ports o w = (o (Classical.choose h)).elim (fun _ => none) some := by
      unfold boundaryRightPin portState
      rw [dite_eq_left_of_eq_true (eq_true h)]
      rcases o (Classical.choose h) with a' | b' <;> rfl
    rw [pin]
    rcases hc : o (Classical.choose h) with a' | b'
    · rw [hc] at side
      exact absurd side (by simp [shoreSide])
    · simp only [Sum.elim_inr, pinIndicator, oddLabel]
      by_cases e : b = b'
      · subst e
        have : Additive.ofMul (oddColumns b) - Additive.ofMul (oddColumns b) = 0 := by
          change Additive.ofMul (oddColumns b / oddColumns b) = Additive.ofMul 1
          exact congrArg Additive.ofMul (div_self' (oddColumns b))
        simp [this]
      · have : Additive.ofMul (oddColumns b) - Additive.ofMul (oddColumns b') ≠ 0 := by
          intro z
          apply e
          apply oddColumns.injective
          change Additive.ofMul (oddColumns b / oddColumns b') = Additive.ofMul 1 at z
          exact div_eq_one.mp (Additive.ofMul.injective z)
        simp [e, this]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have pin : boundaryRightPin G.ports o w = none := by
      unfold boundaryRightPin portState
      rw [dite_eq_right_of_eq_false (eq_false h)]
      rfl
    rw [pin]
    simp [pinIndicator]

variable [Fintype G₀] [Fintype (G₀ →* ℂˣ)]

set_option backward.isDefEq.respectTransparency false in
/-- The odd tensor at well-typed odd labels, read in `ℂ`, is the sum of the integrand over the
additive labels of the private vertices. -/
theorem oddValue_eq_sum
    (read : ∀ a b, F.complexEmbedding (A a b) = (oddColumns b (oddRows a) : ℂ))
    (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
    {o : Fin n' → Fin m ⊕ Fin m} (typed : ∀ i, shoreSide (o i) = word i) :
    F.complexEmbedding (oddValue D L A row column oddPeriod t G o) =
      ∑ β : (Fin G.input.graph.val.leftVertices → Additive G₀) ×
          (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ)),
        oddIntegrand D L row column oddPeriod t oddRows oddColumns G
          (fun i => oddLabel oddRows oddColumns (o i), β) := by
  let eL : (Fin G.input.graph.val.leftVertices → Fin m) ≃
      (Fin G.input.graph.val.leftVertices → Additive G₀) :=
    Equiv.arrowCongr (Equiv.refl _) (oddRows.trans Additive.ofMul)
  let eR : (Fin G.input.graph.val.rightVertices → Fin m) ≃
      (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ)) :=
    Equiv.arrowCongr (Equiv.refl _) (oddColumns.trans Additive.ofMul)
  unfold oddValue
  rw [ite_eq_left typed]
  unfold SymPlGH.TwoSorted.GraphCode.weightedBaseValue
  rw [map_sum, Fintype.sum_prod_type, ← eL.sum_comp]
  refine Finset.sum_congr rfl fun la _ => ?_
  rw [map_sum, ← eR.sum_comp]
  refine Finset.sum_congr rfl fun ra _ => ?_
  have hL (v : Fin G.input.graph.val.leftVertices) : eL la v = Additive.ofMul (oddRows (la v)) := rfl
  have hR (w : Fin G.input.graph.val.rightVertices) :
      eR ra w = Additive.ofMul (oddColumns (ra w)) := rfl
  simp only [oddIntegrand, map_mul, map_prod, Finset.prod_mul_distrib, hL, hR, toMul_ofMul,
    Equiv.symm_apply_apply]
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun e _ => read _ _
    · congr 1
      exact Finset.prod_congr rfl fun v _ => by
        rw [pinIndicator_left_eq D oddRows oddColumns G typed v (la v)]
  · congr 1
    exact Finset.prod_congr rfl fun w _ => by
      rw [pinIndicator_right_eq D oddRows oddColumns G typed w (ra w)]
      split_ifs <;> rfl

omit [Fintype (G₀ →* ℂˣ)] in
/-- The odd pairing is an easy mark for the group copy. -/
theorem groupCopyEasyMark_oddPairing :
    GroupCopyEasyMark (fun p : Additive G₀ × Additive (G₀ →* ℂˣ) => oddPairing p.1 p.2) := by
  apply groupCopyEasyMark_of_pairing
  · intro x y z
    simp [oddPairing, toMul_add, map_mul, Units.val_mul]
  · intro x y z
    simp [oddPairing, toMul_add, MonoidHom.mul_apply, Units.val_mul]
  · intro x y
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G₀) _ Fintype.card_pos.ne'
    unfold oddPairing
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]

variable {D L row column oddPeriod t oddRows oddColumns}

omit [CommGroup G₀] [Fintype G₀] [Fintype (G₀ →* ℂˣ)] in
/-- The odd exponent is positive and divisible by `2^t`. -/
theorem exponent_facts (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod) :
    2 ^ t ∣ oddExponent oddPeriod t L.period.power ∧ 0 < oddExponent oddPeriod t L.period.power := by
  have ho : 0 < oddPeriod := oddEq ▸ L.period.odd.pos
  exact ⟨two_dvd_oddExponent ho (two ▸ L.period.power_mod_two), oddExponent_pos ho⟩

section Checks

variable
    (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (quadraticLeft : ∀ (d : ℕ) (b : Fin n), GroupCopyEasyMark (fun a : Additive G₀ =>
      F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a.toMul, b))) ^ (2 ^ t)))
    (quadraticRight : ∀ (d : ℕ) (b : Fin n), GroupCopyEasyMark (fun a : Additive (G₀ →* ℂˣ) =>
      F.complexEmbedding (D.normalizedMomentAt true d
        (column.symm (oddColumns.symm a.toMul, b))) ^ (2 ^ t)))
include two oddEq laws

omit [Fintype G₀] [Fintype (G₀ →* ℂˣ)] in
include quadraticLeft in
/-- The odd factor of a left mark is an easy mark. -/
theorem groupCopyEasyMark_leftOddFactor (mark : ShoreMark D.normalizedCompletedPresentation false) :
    GroupCopyEasyMark (fun a : Additive G₀ =>
      F.complexEmbedding (markOddFactor D L row column oddPeriod t false mark (oddRows.symm a.toMul))) := by
  obtain ⟨div, upos⟩ := exponent_facts two oddEq
  apply groupCopyEasyMark_oddFactor F.complexEmbedding oddRows _ div upos
  · intro a x
    simp only [numberedMarkTable_eq_momentAt]
    exact laws.rectangle false _ a x
  · intro a y y' hy hy'
    simp only [numberedMarkTable_eq_momentAt] at hy hy' ⊢
    exact laws.oddPart false _ a y y' hy hy'
  · intro b
    simp only [numberedMarkTable_eq_momentAt, Bool.false_eq_true, ↓reduceIte]
    exact quadraticLeft _ b

omit [Fintype G₀] [Fintype (G₀ →* ℂˣ)] in
include quadraticRight in
/-- The odd factor of a right mark is an easy mark. -/
theorem groupCopyEasyMark_rightOddFactor (mark : ShoreMark D.normalizedCompletedPresentation true) :
    GroupCopyEasyMark (fun a : Additive (G₀ →* ℂˣ) =>
      F.complexEmbedding (markOddFactor D L row column oddPeriod t true mark
        (oddColumns.symm a.toMul))) := by
  obtain ⟨div, upos⟩ := exponent_facts two oddEq
  apply groupCopyEasyMark_oddFactor F.complexEmbedding oddColumns _ div upos
  · intro a x
    simp only [numberedMarkTable_eq_momentAt]
    exact laws.rectangle true _ a x
  · intro a y y' hy hy'
    simp only [numberedMarkTable_eq_momentAt] at hy hy' ⊢
    exact laws.oddPart true _ a y y' hy hy'
  · intro b
    simp only [numberedMarkTable_eq_momentAt, ↓reduceIte]
    exact quadraticRight _ b

omit [Fintype G₀] [Fintype (G₀ →* ℂˣ)] in
include quadraticLeft in
/-- The odd weight of a list of left marks is an easy mark. -/
theorem groupCopyEasyMark_leftOddWeight
    (marks : List (ShoreMark D.normalizedCompletedPresentation false)) :
    GroupCopyEasyMark (fun a : Additive G₀ =>
      F.complexEmbedding (oddWeight D L row column oddPeriod t false marks (oddRows.symm a.toMul))) := by
  induction marks with
  | nil => simpa [oddWeight] using groupCopyEasyMark_one (A := Additive G₀)
  | cons mark tail ih =>
    simp only [oddWeight, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    exact groupCopyEasyMark_mul
      (groupCopyEasyMark_leftOddFactor two oddEq laws quadraticLeft mark) ih

omit [Fintype G₀] [Fintype (G₀ →* ℂˣ)] in
include quadraticRight in
/-- The odd weight of a list of right marks is an easy mark. -/
theorem groupCopyEasyMark_rightOddWeight
    (marks : List (ShoreMark D.normalizedCompletedPresentation true)) :
    GroupCopyEasyMark (fun a : Additive (G₀ →* ℂˣ) =>
      F.complexEmbedding (oddWeight D L row column oddPeriod t true marks
        (oddColumns.symm a.toMul))) := by
  induction marks with
  | nil => simpa [oddWeight] using groupCopyEasyMark_one (A := Additive (G₀ →* ℂˣ))
  | cons mark tail ih =>
    simp only [oddWeight, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    exact groupCopyEasyMark_mul
      (groupCopyEasyMark_rightOddFactor two oddEq laws quadraticRight mark) ih

omit [Fintype (G₀ →* ℂˣ)] in
include quadraticLeft quadraticRight in
/-- **The integrand of the odd tensor is a zero-or-quadratic-coset table** on boundary labels and
private labels together. -/
theorem groupCopyEasyMark_oddIntegrand (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) :
    GroupCopyEasyMark (oddIntegrand D L row column oddPeriod t oddRows oddColumns G) := by
  unfold oddIntegrand
  refine groupCopyEasyMark_mul (groupCopyEasyMark_mul ?_ (groupCopyEasyMark_mul ?_ ?_))
    (groupCopyEasyMark_mul ?_ ?_)
  · refine groupCopyEasyMark_finset_prod _ _ fun e _ => ?_
    exact groupCopyEasyMark_compAddHom groupCopyEasyMark_oddPairing
      (AddMonoidHom.mk' (fun x : (Fin n' → Additive G₀ × Additive (G₀ →* ℂˣ)) ×
          ((Fin G.input.graph.val.leftVertices → Additive G₀) ×
            (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ))) =>
        (x.2.1 ⟨(G.input.graph.val.edges.get e).1, (Classical.choose G.input.graph.property e).1⟩,
          x.2.2 ⟨(G.input.graph.val.edges.get e).2, (Classical.choose G.input.graph.property e).2⟩))
        (fun _ _ => rfl))
  · refine groupCopyEasyMark_finset_prod _ _ fun v _ => ?_
    exact groupCopyEasyMark_compAddHom
      (groupCopyEasyMark_leftOddWeight two oddEq laws quadraticLeft (G.input.leftMarks v))
      (AddMonoidHom.mk' (fun x : (Fin n' → Additive G₀ × Additive (G₀ →* ℂˣ)) ×
          ((Fin G.input.graph.val.leftVertices → Additive G₀) ×
            (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ))) => x.2.1 v)
        (fun _ _ => rfl))
  · refine groupCopyEasyMark_finset_prod _ _ fun v _ => ?_
    by_cases h : ∃ i, G.ports i = Sum.inl v
    · simp only [h, ↓reduceDIte]
      exact groupCopyEasyMark_compAddHom groupCopyEasyMark_zeroIndicator
        (AddMonoidHom.mk' (fun x : (Fin n' → Additive G₀ × Additive (G₀ →* ℂˣ)) ×
            ((Fin G.input.graph.val.leftVertices → Additive G₀) ×
              (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ))) =>
          x.2.1 v - (x.1 (Classical.choose h)).1)
          (fun x y => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel))
    · simp only [h, ↓reduceDIte]
      exact groupCopyEasyMark_one
  · refine groupCopyEasyMark_finset_prod _ _ fun w _ => ?_
    exact groupCopyEasyMark_compAddHom
      (groupCopyEasyMark_rightOddWeight two oddEq laws quadraticRight (G.input.rightMarks w))
      (AddMonoidHom.mk' (fun x : (Fin n' → Additive G₀ × Additive (G₀ →* ℂˣ)) ×
          ((Fin G.input.graph.val.leftVertices → Additive G₀) ×
            (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ))) => x.2.2 w)
        (fun _ _ => rfl))
  · refine groupCopyEasyMark_finset_prod _ _ fun w _ => ?_
    by_cases h : ∃ i, G.ports i = Sum.inr w
    · simp only [h, ↓reduceDIte]
      exact groupCopyEasyMark_compAddHom groupCopyEasyMark_zeroIndicator
        (AddMonoidHom.mk' (fun x : (Fin n' → Additive G₀ × Additive (G₀ →* ℂˣ)) ×
            ((Fin G.input.graph.val.leftVertices → Additive G₀) ×
              (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ))) =>
          x.2.2 w - (x.1 (Classical.choose h)).2)
          (fun x y => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel))
    · simp only [h, ↓reduceDIte]
      exact groupCopyEasyMark_one

include quadraticLeft quadraticRight in
/-- **The odd tensor has torsion ratios** (Lemma 11.3, the finite-lines assertion for
`Z_odd`): along any family of well-typed odd boundary labels, the odd tensor of a gadget of the
normalized palette has torsion ratios. -/
theorem oddValue_hasTorsionRatios
    (read : ∀ a b, F.complexEmbedding (A a b) = (oddColumns b (oddRows a) : ℂ))
    (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
    {I : Type*} (φ : I → (Fin n' → Fin m ⊕ Fin m)) (typed : ∀ i j, shoreSide (φ i j) = word j) :
    SymPlGH.HasTorsionRatios (fun i => oddValue D L A row column oddPeriod t G (φ i)) := by
  apply HasTorsionRatios.of_map F.complexEmbedding
  have eq (i : I) := oddValue_eq_sum D L A row column oddPeriod t oddRows oddColumns read G (typed i)
  simp only [eq]
  apply HasTorsionRatios.comp (g := fun x : Fin n' → Additive G₀ × Additive (G₀ →* ℂˣ) =>
    ∑ β : (Fin G.input.graph.val.leftVertices → Additive G₀) ×
        (Fin G.input.graph.val.rightVertices → Additive (G₀ →* ℂˣ)),
      oddIntegrand D L row column oddPeriod t oddRows oddColumns G (x, β))
  have cardG : Fintype.card (Additive G₀) = m :=
    (Fintype.card_congr (Additive.ofMul (α := G₀)).symm).trans
      ((Fintype.card_congr oddRows).symm.trans (Fintype.card_fin m))
  have cardH : Fintype.card (Additive (G₀ →* ℂˣ)) = m :=
    (Fintype.card_congr (Additive.ofMul (α := G₀ →* ℂˣ)).symm).trans
      ((Fintype.card_congr oddColumns).symm.trans (Fintype.card_fin m))
  have mpos : 0 < m := cardG ▸ Fintype.card_pos
  refine hasTorsionRatios_of_easyMark
    (groupCopyEasyMark_sum_snd (groupCopyEasyMark_oddIntegrand two oddEq laws quadraticLeft
      quadraticRight G)) m mpos ?_
  intro x
  funext j
  refine Prod.ext ?_ ?_
  · change m • (x j).1 = 0
    rw [← cardG]
    exact card_nsmul_eq_zero (x := (x j).1)
  · change m • (x j).2 = 0
    rw [← cardH]
    exact card_nsmul_eq_zero (x := (x j).2)

end Checks

end Odd

end SymPlGH.Decision.Primary

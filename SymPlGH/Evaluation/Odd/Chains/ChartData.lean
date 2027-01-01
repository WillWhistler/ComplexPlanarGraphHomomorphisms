module

public import SymPlGH.Evaluation.Odd.Chains.FullSupport
public import SymPlGH.Evaluation.Odd.Detectors.Lifts

/-!
# The chart data of the odd branch (Theorem 44.3, Section 44, Theorem 15.11 and Lemma 15.16)

See Theorem 44.3 and its proof (the charts `N N' → Y Yᵛ = End_K(Y)`, `x ⊗ y ↦ π_L(x) π_R(y)`; the
right multiplications by the positions are the left actions of central projections `p_i` of `N` and `q_j` of
`N'`; the maps into the descended probes and the full support of their sources, by Theorem 15.11) and Section 44
(the change between the two realizations of each algebra, through `W Wᵛ` and through `Wᵛ W`, is the composite of one
action inclusion with the adjoint of the other, taking the first coevaluation to the second up to
scale; and `z_c Y Yᵛ z_c` is the image under the chart of the product of the two matching fine corners, the matching
corners `eP` and `eQ` of the full chains of the two shores).

The data are read on the products `Y Yᵛ` of the letters (`Y = W` at `false`, `Y = Wᵛ` at `true`), with the
coevaluation `coev` (`cap^*` at `W`, `cup` at `Wᵛ`), the middle cuts `midCut` (`z` acting between the two
letters) and the outer cuts (the actions of `z` on the left and on the right of `Y Yᵛ`):

* `AlgebraChart zo zp`: one of the algebras `N` (own positions `zo = z^L`, opposite positions `zp = z^R`) and `N'`
  (own `z^R`, opposite `z^L`) through its left action on `Y`: the projection `π` of `Y Yᵛ` onto the image, fixing
  the coevaluation; the middle cut by an own position commutes with it (it is the left action of the
  central projection `p_i`); the middle cut by an opposite position has a constant positive expectation on it
  (Theorem 15.11: the rank fraction of `q_j` in every block); the change `θ` between the realizations through `W Wᵛ`
  and `Wᵛ W`; the full support of the sources of the maps into the descended probes at the source positions.
* `ChartData c₀`: the two algebras and, the maps `Ψ` of `Y Yᵛ` into the product `P Q` of the
  full chains of the two shores, supported on the diagonal corner `z_{c₀} Y Yᵛ z_{c₀}` at the position `c₀` of the two
  chains, carrying the coevaluation to a multiple of the product of the units cut at `c₀`, and isometric up to a
  positive scalar on the corner (the inverse chart followed by the matching corners: Lemma 15.16 and its
  proof give the matching corners
  `e P`, `e Q` at the chain's own position, and Section 44 fixes a full chain at every position).

All maps are actual, so that Lemma 15.16 with the anchors given by the coevaluations and the units makes them arrows
of the natural category (`Alpha/WireCharts.lean`); for `Ψ` the anchor is the unit cut at `c₀`, and Lemma 15.16 is used
on the block of that position.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  (D : ChainData d act)

/-- **The coevaluation of a letter** `Y ∈ {W, Wᵛ}`: `cap^*` at `W`, `cup` at `Wᵛ`. -/
def coev : ∀ b : Bool, 𝟙_ C ⟶ D.letter b ⊗ D.letter (!b)
  | false => d.adjoint D.cap
  | true => D.cup

/-- **The middle cut** of `Y Yᵛ` by an endomorphism `z` of the unit, acting between the two letters. -/
def midCut (b : Bool) (z : 𝟙_ C ⟶ 𝟙_ C) : D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b) :=
  ract z (D.letter b) ▷ D.letter (!b)

/-- **The outer cut** of `Y Yᵛ`: `z` on the left and `z'` on the right. -/
def outerCut (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) : D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b) :=
  lact z _ ≫ ract z' _

/-- **One algebra of the charts** (Section 44), read through its left action on the
letters: `N = F(A_L)` with own positions `zo = z^L` and opposite positions `zp = z^R`, or `N' = F(A_R)` with the
roles exchanged. -/
structure AlgebraChart {ho hp : ℕ} (zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)) (zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)) where
  /-- The projection of `Y Yᵛ = End_K(Y)` onto the image of the algebra by its left action. -/
  π : ∀ b : Bool, D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b)
  π_actual : ∀ b, π b ∈ act.actual
  π_idem : ∀ b, π b ≫ π b = π b
  π_sa : ∀ b, d.adjoint (π b) = π b
  /-- The algebra is unital: its image contains the identity of `Y`. -/
  π_coev : ∀ b, D.coev b ≫ π b = D.coev b
  /-- Section 44: the right multiplication by an own position is the left action of a central projection of the
  algebra (`p_i`, `q_j`). -/
  π_mid : ∀ b i, D.midCut b (zo i) ≫ π b = π b ≫ D.midCut b (zo i)
  /-- See Theorem 15.11: an opposite position has a constant positive expectation on the algebra. -/
  π_exp : ∀ b x, ∃ c : ℝ, 0 < c ∧ π b ≫ D.midCut b (zp x) ≫ π b = (c : ℂ) • π b
  /-- Section 44: the change between the realizations through `W Wᵛ` and through `Wᵛ W`. -/
  θ : D.letter false ⊗ D.letter true ⟶ D.letter true ⊗ D.letter false
  θ_actual : θ ∈ act.actual
  θ_left : θ ≫ d.adjoint θ = π false
  θ_right : d.adjoint θ ≫ θ = π true
  θ_coev : ∃ s : ℂ, s ≠ 0 ∧ D.coev false ≫ θ = s • D.coev true
  /-- Theorem 44.3 (with Theorem 15.11): the sources of the chart maps have full support at the source
  position. -/
  supp : ∀ (b : Bool) (o : Fin ho) (x x' : Fin hp) (i : Fin ho) (p : 𝟙_ C ⟶ 𝟙_ C), p ≫ p = p →
    d.adjoint p = p → p ≠ 0 → p ≫ (zo o ≫ zp x') = p →
    lact (zo o ≫ zp x) _ ≫ π b ≫ D.midCut b (zo i) ≫ ract p _ ≠ 0

/-- **The chart data of the odd branch at the position `c₀` of its two chains** (Theorem 44.3, Section 44,
Theorem 15.11 and Lemma 15.16). -/
structure ChartData (c₀ : Fin D.hL × Fin D.hR) where
  /-- The algebra `N = F(A_L)`. -/
  A : D.AlgebraChart D.zL D.zR
  /-- The algebra `N' = F(A_R)`. -/
  B : D.AlgebraChart D.zR D.zL
  /-- Section 44 and Lemma 15.16: the inverse chart followed by the matching corners `eP`, `eQ`. -/
  Ψ : ∀ b : Bool, D.letter b ⊗ D.letter (!b) ⟶ D.P.obj ⊗ D.Q.obj
  Ψ_actual : ∀ b, Ψ b ∈ act.actual
  /-- `Ψ` is supported on the diagonal corner at `c₀`. -/
  Ψ_supp : ∀ b, D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ b = Ψ b
  /-- `Ψ` carries the coevaluation to a nonzero multiple of the product of the units cut at `c₀`. -/
  Ψ_coev : ∀ b, ∃ s : ℂ, s ≠ 0 ∧
    D.coev b ≫ Ψ b = s • ((D.zL c₀.1 ≫ D.zR c₀.2) ≫ (λ_ (𝟙_ C)).inv ≫ (D.P.unit ⊗ₘ D.Q.unit))
  Ψ_iso : ∀ b : Bool, ∃ κ : ℝ, 0 < κ ∧
    D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ b ≫ d.adjoint (Ψ b) ≫
        D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) =
      (κ : ℂ) • D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2)

/-! ### Cuts of `Y Yᵛ` -/

/-- Middle cuts compose. -/
theorem midCut_comp (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) : D.midCut b z ≫ D.midCut b z' = D.midCut b (z ≫ z') := by
  unfold midCut
  rw [← comp_whiskerRight, ract_comp]

/-- The adjoint of the left action of a unit endomorphism is the left action of its adjoint. -/
theorem lact_adjoint' (z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : d.adjoint (lact z X) = lact (d.adjoint z) X := by
  unfold lact
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerRight', LiftDagger.adjoint_leftUnitor_hom,
    LiftDagger.adjoint_leftUnitor_inv, Category.assoc]

/-- The adjoint of the right action of a unit endomorphism is the right action of its adjoint. -/
theorem ract_adjoint' (z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : d.adjoint (ract z X) = ract (d.adjoint z) X := by
  unfold ract
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft', LiftDagger.adjoint_rightUnitor_hom,
    LiftDagger.adjoint_rightUnitor_inv, Category.assoc]

/-- The adjoint of a middle cut is the middle cut of the adjoint. -/
theorem midCut_adjoint (b : Bool) (z : 𝟙_ C ⟶ 𝟙_ C) : d.adjoint (D.midCut b z) = D.midCut b (d.adjoint z) := by
  unfold midCut
  rw [LiftDagger.adjoint_whiskerRight', ract_adjoint']

/-- The middle cut by the identity is the identity. -/
theorem midCut_id (b : Bool) : D.midCut b (𝟙 _) = 𝟙 _ := by
  unfold midCut ract
  simp

/-- Middle cuts are additive. -/
theorem midCut_add (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) : D.midCut b (z + z') = D.midCut b z + D.midCut b z' := by
  unfold midCut ract
  simp [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]

/-- The middle cut by zero is zero. -/
theorem midCut_zero (b : Bool) : D.midCut b 0 = 0 := by
  unfold midCut ract
  simp

/-- Middle cuts are additive over finite sums. -/
theorem midCut_sum (b : Bool) {n : ℕ} (z : Fin n → (𝟙_ C ⟶ 𝟙_ C)) :
    ∑ i, D.midCut b (z i) = D.midCut b (∑ i, z i) := by
  induction n with
  | zero => simp [midCut_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ih, midCut_add]

/-- The middle cut commutes with the outer cuts. -/
theorem midCut_outerCut (b : Bool) (z a a' : 𝟙_ C ⟶ 𝟙_ C) :
    D.midCut b z ≫ D.outerCut b a a' = D.outerCut b a a' ≫ D.midCut b z := by
  unfold outerCut
  rw [← Category.assoc, ← lact_natural, Category.assoc, ← ract_natural, Category.assoc]

/-- Outer cuts compose. -/
theorem outerCut_comp (b : Bool) (a a' e e' : 𝟙_ C ⟶ 𝟙_ C) :
    D.outerCut b a a' ≫ D.outerCut b e e' = D.outerCut b (a ≫ e) (a' ≫ e') := by
  unfold outerCut
  rw [Category.assoc, ← Category.assoc (ract a' _), ← lact_natural, Category.assoc, ract_comp,
    ← Category.assoc, lact_comp]

/-- The adjoint of an outer cut is the outer cut of the adjoints. -/
theorem outerCut_adjoint (b : Bool) (a a' : 𝟙_ C ⟶ 𝟙_ C) :
    d.adjoint (D.outerCut b a a') = D.outerCut b (d.adjoint a) (d.adjoint a') := by
  unfold outerCut
  rw [LiftDagger.adjoint_comp', lact_adjoint', ract_adjoint', ← lact_natural]

/-- Every map of `Y Yᵛ` commutes with the outer cuts (the actions of scalars are central). -/
theorem outerCut_natural (b : Bool) (a a' : 𝟙_ C ⟶ 𝟙_ C)
    (g : D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b)) :
    D.outerCut b a a' ≫ g = g ≫ D.outerCut b a a' := by
  unfold outerCut
  rw [Category.assoc, ract_natural, ← Category.assoc, lact_natural, Category.assoc]

/-- **The tensor of two cut letters is the outer cut followed by the middle cut.** -/
theorem cut_tensor (b : Bool) (a m m' s : 𝟙_ C ⟶ 𝟙_ C) :
    (lact a (D.letter b) ≫ ract m (D.letter b)) ⊗ₘ (lact m' (D.letter (!b)) ≫ ract s (D.letter (!b))) =
      D.outerCut b a s ≫ D.midCut b (m ≫ m') := by
  unfold outerCut midCut
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_lact, ← lact_tensor, ← ract_tensor, ← ract_comp, comp_whiskerRight]
  simp only [Category.assoc]
  congr 1
  rw [ract_natural]
  simp only [Category.assoc]

/-- Endomorphisms of the unit commute (the actions of scalars are natural). -/
theorem unit_scalar_comm (z z' : 𝟙_ C ⟶ 𝟙_ C) : z ≫ z' = z' ≫ z := by
  have h := lact_natural z z'
  rwa [lact_unit] at h

/-- An outer cut by idempotents is idempotent. -/
theorem outerCut_idem (b : Bool) {t s : 𝟙_ C ⟶ 𝟙_ C} (ht : t ≫ t = t) (hs : s ≫ s = s) :
    D.outerCut b t s ≫ D.outerCut b t s = D.outerCut b t s := by
  rw [outerCut_comp, ht, hs]

/-- The outer cuts commute with every map between the products of two letters. -/
theorem outerCut_natural2 {b b' : Bool} (t s : 𝟙_ C ⟶ 𝟙_ C)
    (g : D.letter b ⊗ D.letter (!b) ⟶ D.letter b' ⊗ D.letter (!b')) :
    D.outerCut b t s ≫ g = g ≫ D.outerCut b' t s := by
  unfold outerCut
  rw [Category.assoc, ract_natural, ← Category.assoc, lact_natural, Category.assoc]

/-- Middle cuts by idempotents are idempotent. -/
theorem midCut_idem (b : Bool) {z : 𝟙_ C ⟶ 𝟙_ C} (hz : z ≫ z = z) : D.midCut b z ≫ D.midCut b z = D.midCut b z := by
  rw [midCut_comp, hz]

/-- Middle cuts commute. -/
theorem midCut_comm (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) : D.midCut b z ≫ D.midCut b z' = D.midCut b z' ≫ D.midCut b z := by
  rw [midCut_comp, midCut_comp, unit_scalar_comm]

/-! ### The corners and the sources of the corner embeddings -/

namespace AlgebraChart

variable {D} {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)} (AC : D.AlgebraChart zo zp)

/-- The projection of the corner `z_t N z_s` of the algebra, in the realization through `Y Yᵛ`. -/
def cornerP (b : Bool) (t s : 𝟙_ C ⟶ 𝟙_ C) : D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b) :=
  D.outerCut b t s ≫ AC.π b

/-- The projection of the source `z_t p_a N z_s` of the corner embedding. -/
def sourceP (b : Bool) (t s : 𝟙_ C ⟶ 𝟙_ C) (a : Fin ho) :
    D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b) :=
  AC.cornerP b t s ≫ D.midCut b (zo a)

/-- **The map**: the source followed by the middle cut by an opposite position. -/
def lineMap (b : Bool) (t s : 𝟙_ C ⟶ 𝟙_ C) (a : Fin ho) (x : Fin hp) :
    D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b) :=
  AC.sourceP b t s a ≫ D.midCut b (zp x)

/-- Middle cuts commute with the corner projections. -/
theorem mid_cornerP (b : Bool) (t s : 𝟙_ C ⟶ 𝟙_ C) (a : Fin ho) :
    D.midCut b (zo a) ≫ AC.cornerP b t s = AC.cornerP b t s ≫ D.midCut b (zo a) := by
  unfold cornerP
  rw [← Category.assoc, D.midCut_outerCut, Category.assoc, AC.π_mid, Category.assoc]

variable {t s : 𝟙_ C ⟶ 𝟙_ C} (ht : t ≫ t = t) (hs : s ≫ s = s)

include ht hs in
/-- The corner projection of the chart is idempotent. -/
theorem cornerP_idem (b : Bool) : AC.cornerP b t s ≫ AC.cornerP b t s = AC.cornerP b t s := by
  unfold cornerP
  simp only [Category.assoc]
  rw [← Category.assoc (AC.π b) (D.outerCut b t s), ← D.outerCut_natural]
  simp only [← Category.assoc]
  rw [D.outerCut_idem b ht hs, Category.assoc, AC.π_idem]

include ht hs in
/-- The corner projection lies under the outer cut. -/
theorem cornerP_outer (b : Bool) : AC.cornerP b t s ≫ D.outerCut b t s = AC.cornerP b t s := by
  unfold cornerP
  rw [Category.assoc, ← D.outerCut_natural, ← Category.assoc, D.outerCut_idem b ht hs]

/-- The corner projection lies under the projection `π`. -/
theorem cornerP_π (b : Bool) : AC.cornerP b t s ≫ AC.π b = AC.cornerP b t s := by
  unfold cornerP
  rw [Category.assoc, AC.π_idem]

/-- The corner projection of the chart is self-adjoint for self-adjoint `t`, `s`. -/
theorem cornerP_adjoint (hta : d.adjoint t = t) (hsa : d.adjoint s = s) (b : Bool) :
    d.adjoint (AC.cornerP b t s) = AC.cornerP b t s := by
  unfold cornerP
  rw [adjoint_comp', AC.π_sa, D.outerCut_adjoint, hta, hsa, D.outerCut_natural]

include ht hs in
/-- The source projection at `a` is idempotent. -/
theorem sourceP_idem (b : Bool) (a : Fin ho) (ha : zo a ≫ zo a = zo a) :
    AC.sourceP b t s a ≫ AC.sourceP b t s a = AC.sourceP b t s a := by
  unfold sourceP
  rw [Category.assoc, ← Category.assoc (D.midCut b (zo a)), AC.mid_cornerP, Category.assoc,
    D.midCut_idem b ha, ← Category.assoc, AC.cornerP_idem ht hs]

/-- The source projection at `a` is self-adjoint. -/
theorem sourceP_adjoint (hta : d.adjoint t = t) (hsa : d.adjoint s = s) (b : Bool) (a : Fin ho)
    (haa : d.adjoint (zo a) = zo a) : d.adjoint (AC.sourceP b t s a) = AC.sourceP b t s a := by
  unfold sourceP
  rw [adjoint_comp', AC.cornerP_adjoint hta hsa, D.midCut_adjoint, haa, AC.mid_cornerP]

include ht hs in
/-- The source projection at `a` lies under the corner projection. -/
theorem sourceP_le (b : Bool) (a : Fin ho) : AC.sourceP b t s a ≫ AC.cornerP b t s = AC.sourceP b t s a := by
  unfold sourceP
  rw [Category.assoc, AC.mid_cornerP, ← Category.assoc, AC.cornerP_idem ht hs]

/-- The source projections sum to the corner projection. -/
theorem sum_sourceP (b : Bool) (hsum : ∑ a, zo a = 𝟙 _) : ∑ a, AC.sourceP b t s a = AC.cornerP b t s := by
  unfold sourceP
  rw [← Preadditive.comp_sum, D.midCut_sum, hsum, D.midCut_id, Category.comp_id]

include ht hs in
/-- The source projections lie under the outer cut. -/
theorem sourceP_outer (b : Bool) (a : Fin ho) : AC.sourceP b t s a ≫ D.outerCut b t s = AC.sourceP b t s a := by
  unfold sourceP
  rw [Category.assoc, D.midCut_outerCut, ← Category.assoc, AC.cornerP_outer ht hs]

/-- The source projections lie under the projection `π`. -/
theorem sourceP_π (b : Bool) (a : Fin ho) : AC.sourceP b t s a ≫ AC.π b = AC.sourceP b t s a := by
  unfold sourceP
  rw [Category.assoc, AC.π_mid, ← Category.assoc, AC.cornerP_π]

include ht hs in
/-- The line map at `a` is fixed by the source projection at `a`. -/
theorem lineMap_source (b : Bool) (a : Fin ho) (ha : zo a ≫ zo a = zo a) (x : Fin hp) :
    AC.sourceP b t s a ≫ AC.lineMap b t s a x = AC.lineMap b t s a x := by
  unfold lineMap
  rw [← Category.assoc, AC.sourceP_idem ht hs b a ha]

include ht hs in
/-- The image of the corner embedding lies in the cut `z_t Y z_(a x) Yᵛ z_s`. -/
theorem lineMap_target (b : Bool) (a : Fin ho) (ha : zo a ≫ zo a = zo a) (x : Fin hp) (hx : zp x ≫ zp x = zp x) :
    AC.lineMap b t s a x ≫ (D.outerCut b t s ≫ D.midCut b (zo a ≫ zp x)) = AC.lineMap b t s a x := by
  have hS : AC.sourceP b t s a ≫ D.midCut b (zo a) = AC.sourceP b t s a := by
    unfold sourceP
    rw [Category.assoc, D.midCut_idem b ha]
  have e : zp x ≫ zo a ≫ zp x = zo a ≫ zp x := by
    rw [← Category.assoc, unit_scalar_comm (zp x) (zo a), Category.assoc, hx]
  unfold lineMap
  simp only [Category.assoc]
  rw [← Category.assoc (D.midCut b (zp x)) (D.outerCut b t s), D.midCut_outerCut, Category.assoc,
    ← Category.assoc (AC.sourceP b t s a) (D.outerCut b t s), AC.sourceP_outer ht hs, D.midCut_comp, e,
    ← D.midCut_comp, ← Category.assoc, hS]

include ht hs in
/-- An opposite middle cut between two corner projections is a positive multiple of the corner (Theorem 15.11). -/
theorem cornerP_opp (b : Bool) (x : Fin hp) (c : ℝ)
    (he : AC.π b ≫ D.midCut b (zp x) ≫ AC.π b = (c : ℂ) • AC.π b) :
    AC.cornerP b t s ≫ D.midCut b (zp x) ≫ AC.cornerP b t s = (c : ℂ) • AC.cornerP b t s := by
  unfold cornerP
  simp only [Category.assoc]
  rw [← Category.assoc (D.midCut b (zp x)) (D.outerCut b t s), D.midCut_outerCut, Category.assoc,
    ← Category.assoc (AC.π b) (D.outerCut b t s), ← D.outerCut_natural, Category.assoc,
    ← Category.assoc (D.outerCut b t s) (D.outerCut b t s), D.outerCut_idem b ht hs, he, Linear.comp_smul]

include ht hs in
/-- **The chart map is an isometry of the source up to a positive scalar** (Theorem 15.11). -/
theorem lineMap_iso (hta : d.adjoint t = t) (hsa : d.adjoint s = s) (b : Bool) (a : Fin ho)
    (ha : zo a ≫ zo a = zo a) (haa : d.adjoint (zo a) = zo a) (x : Fin hp) (hx : zp x ≫ zp x = zp x)
    (hxa : d.adjoint (zp x) = zp x) :
    ∃ c : ℝ, 0 < c ∧ AC.lineMap b t s a x ≫ d.adjoint (AC.lineMap b t s a x) = (c : ℂ) • AC.sourceP b t s a := by
  obtain ⟨c, hc, he⟩ := AC.π_exp b x
  refine ⟨c, hc, ?_⟩
  unfold lineMap
  rw [adjoint_comp', AC.sourceP_adjoint hta hsa b a haa, D.midCut_adjoint, hxa, Category.assoc,
    ← Category.assoc (D.midCut b (zp x)), D.midCut_idem b hx]
  unfold sourceP
  simp only [Category.assoc]
  rw [← Category.assoc (D.midCut b (zo a)) (D.midCut b (zp x)), D.midCut_comm, Category.assoc,
    ← Category.assoc (D.midCut b (zo a)) (AC.cornerP b t s), AC.mid_cornerP, Category.assoc,
    D.midCut_idem b ha, ← Category.assoc (D.midCut b (zp x)), ← Category.assoc (AC.cornerP b t s),
    AC.cornerP_opp ht hs b x c he, Linear.smul_comp]

include ht hs in
/-- **The sources of the corner embeddings have full support at the source position** (Theorem 44.3): the right action
of a nonzero projection under the source position does not vanish on the source. -/
theorem sourceP_ract_ne_zero (b : Bool) (a : Fin ho) (ha : zo a ≫ zo a = zo a) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hpz : p ≫ s = p) (hne : lact t _ ≫ AC.π b ≫ D.midCut b (zo a) ≫ ract p _ ≠ 0) :
    AC.sourceP b t s a ≫ ract p _ ≫ AC.sourceP b t s a ≠ 0 := by
  have e : AC.sourceP b t s a ≫ ract p _ = lact t _ ≫ AC.π b ≫ D.midCut b (zo a) ≫ ract p _ := by
    unfold sourceP cornerP outerCut
    simp only [Category.assoc]
    rw [ract_natural s (AC.π b ≫ D.midCut b (zo a) ≫ ract p _)]
    simp only [Category.assoc]
    rw [ract_comp, hpz]
  rw [ract_natural, ← Category.assoc, AC.sourceP_idem ht hs b a ha, e]
  exact hne

/-! ### The change of realization -/

/-- The adjoint chart intertwines the two projections `π`. -/
theorem adjoint_θ_π : d.adjoint AC.θ ≫ AC.π false = AC.π true ≫ d.adjoint AC.θ := by
  rw [← AC.θ_left, ← Category.assoc, AC.θ_right]

include ht hs in
/-- The change of realization carries the source of the corner embedding through `Wᵛ W` into the
corner through `W Wᵛ`. -/
theorem theta_corner (a : Fin ho) :
    (AC.sourceP true t s a ≫ d.adjoint AC.θ) ≫ AC.cornerP false t s = AC.sourceP true t s a ≫ d.adjoint AC.θ := by
  unfold cornerP
  rw [Category.assoc, ← Category.assoc (d.adjoint AC.θ), ← D.outerCut_natural2, Category.assoc,
    AC.adjoint_θ_π, ← Category.assoc, ← Category.assoc, AC.sourceP_outer ht hs, AC.sourceP_π]

include ht hs in
/-- The chart `θ` restricted to the source at `a` is an isometry. -/
theorem theta_iso (hta : d.adjoint t = t) (hsa : d.adjoint s = s) (a : Fin ho) (ha : zo a ≫ zo a = zo a)
    (haa : d.adjoint (zo a) = zo a) :
    (AC.sourceP true t s a ≫ d.adjoint AC.θ) ≫ d.adjoint (AC.sourceP true t s a ≫ d.adjoint AC.θ) =
      AC.sourceP true t s a := by
  rw [adjoint_comp', adjoint_adjoint', AC.sourceP_adjoint hta hsa true a haa, Category.assoc,
    ← Category.assoc (d.adjoint AC.θ), AC.θ_right, ← Category.assoc, AC.sourceP_π,
    AC.sourceP_idem ht hs true a ha]

include ht hs in
/-- The chart `θ` restricted to the sources together is a partial isometry onto the corner. -/
theorem theta_sum (hta : d.adjoint t = t) (hsa : d.adjoint s = s) (ha : ∀ a, zo a ≫ zo a = zo a)
    (haa : ∀ a, d.adjoint (zo a) = zo a) (hsum : ∑ a, zo a = 𝟙 _) :
    ∑ a, d.adjoint (AC.sourceP true t s a ≫ AC.sourceP true t s a ≫ d.adjoint AC.θ) ≫
      (AC.sourceP true t s a ≫ AC.sourceP true t s a ≫ d.adjoint AC.θ) = AC.cornerP false t s := by
  have e : ∀ a, d.adjoint (AC.sourceP true t s a ≫ AC.sourceP true t s a ≫ d.adjoint AC.θ) ≫
      (AC.sourceP true t s a ≫ AC.sourceP true t s a ≫ d.adjoint AC.θ) =
        AC.θ ≫ AC.sourceP true t s a ≫ d.adjoint AC.θ := by
    intro a
    rw [← Category.assoc (AC.sourceP true t s a) (AC.sourceP true t s a), AC.sourceP_idem ht hs true a (ha a),
      adjoint_comp', adjoint_adjoint', AC.sourceP_adjoint hta hsa true a (haa a), Category.assoc,
      ← Category.assoc (AC.sourceP true t s a) (AC.sourceP true t s a), AC.sourceP_idem ht hs true a (ha a)]
  rw [Finset.sum_congr rfl (fun a _ => e a), ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    AC.sum_sourceP true hsum]
  have h1 : AC.θ ≫ AC.π true ≫ d.adjoint AC.θ = AC.π false := by
    rw [← AC.θ_right, ← Category.assoc, ← Category.assoc, AC.θ_left, Category.assoc, AC.θ_left, AC.π_idem]
  unfold cornerP
  simp only [Category.assoc]
  rw [← Category.assoc AC.θ (D.outerCut true t s), ← D.outerCut_natural2, Category.assoc, h1]

end AlgebraChart

end SymPlGH.Evaluation.Odd.Chains.ChainData

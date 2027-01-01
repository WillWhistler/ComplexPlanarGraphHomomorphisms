module

public import SymPlGH.Paper.Section14StepsChannelWire
public import SymPlGH.Paper.Section14StepsChannelConj
public import SymPlGH.Paper.Section14StepsClassChannelAt
public import SymPlGH.Paper.Section14StepsDecompositions
public import SymPlGH.Paper.Section14StepsDisplacementTranspose

@[expose] public section

attribute [local simp] Function.swap

/-!
# The displacement wires of a side (Section 14.6, Lemma 14.17 (c))

A displacement wire `𝕄 = W 𝒜` of a side is one whose unitary `W` is the unitary of the normal form of a channel
(`StepsChannelWire.IsDisplacementWire`). With the algebra `𝒜` of the side a channel (its family `E_g`):

* `isDisplacementWire_iff` : `𝕄` is a displacement wire if and only if the family `W E_g` is a channel, the channel
  `Φ ∘ E_s` of the normal form;
* `isDisplacementWire_one` : `𝒜` itself is a displacement wire;
* `isDisplacementWire_conj`, `isDisplacementWire_dual` : the complex conjugate `conj 𝕄` and the dual
  `𝕄^* = W^* 𝒜` of a displacement wire are displacement wires;
* `isDisplacementWire_transpose` : so is the transpose `𝕄ᵀ = Wᵀ 𝒜`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDisplacementWireClass

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsChannelWire SymPlGH.CopyPartition SymPlGH.TwoSorted

section Algebra

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- `Ψ` of the family `W E_g` of a unitary `W` is the expectation `X ↦ ∑_g E_g X E_g`. -/
theorem psi_WE {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) (X : Matrix ι ι ℂ) :
    psi (fun g => W * A.E g) X = ∑ g, A.E g * X * A.E g := by
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  simp only [psi, kraus, krausAdj, conjTranspose_mul, E_herm, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · have : A.E g * Wᴴ * (W * A.E g * X * (A.E g * Wᴴ)) * (W * A.E g) =
        (A.E g * A.E g) * X * (A.E g * A.E g) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, WW, Matrix.one_mul,
        ← Matrix.mul_assoc Wᴴ W, WW, Matrix.one_mul]
    rw [this, A.orth g g, if_pos rfl]
  · intro h _ hh
    have : A.E h * Wᴴ * (W * A.E g * X * (A.E g * Wᴴ)) * (W * A.E h) =
        (A.E h * A.E g) * X * (A.E g * A.E h) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, WW, Matrix.one_mul,
        ← Matrix.mul_assoc Wᴴ W, WW, Matrix.one_mul]
    rw [this, A.orth h g, if_neg hh]
    simp
  · simp

/-- Every element of the algebra commutes with the fixed matrices of the expectation `∑_g E_g · E_g`. -/
theorem coefSet_WE {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) (c : Fin r → ℂ) :
    c ∈ coefSet A {X | psi (fun g => W * A.E g) X = X} := by
  intro X hX
  simp only [Set.mem_setOf_eq, psi_WE hU] at hX
  rw [← hX, comb, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single h, Finset.sum_eq_single h]
  · have e1 : A.E h * X * A.E h * (c h • A.E h) = c h • (A.E h * X * (A.E h * A.E h)) := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    have e2 : c h • A.E h * (A.E h * X * A.E h) = c h • ((A.E h * A.E h) * X * A.E h) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [e1, e2, A.orth h h, if_pos rfl]
  · intro g _ hg
    have : c g • A.E g * (A.E h * X * A.E h) = c g • ((A.E g * A.E h) * X * A.E h) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [this, A.orth g h, if_neg hg]; simp
  · simp
  · intro g _ hg
    have : A.E h * X * A.E h * (c g • A.E g) = c g • (A.E h * X * (A.E h * A.E g)) := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    rw [this, A.orth h g, if_neg (Ne.symm hg)]; simp
  · simp

/-- For the family `W E_g` the classes of labels are single labels. -/
theorem mk_injective_WE {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) :
    Function.Injective (fun g : Fin r => (Quotient.mk _ g : Cls A {X | psi (fun g => W * A.E g) X = X})) := by
  intro g h e
  have := Quotient.exact e (fun k => if k = g then 1 else 0) (coefSet_WE hU _)
  by_contra hne
  simp only [if_pos rfl, if_neg (Ne.symm hne)] at this
  exact one_ne_zero this

/-- The labels and the classes for the family `W E_g`. -/
def clsEquiv {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) :
    Fin r ≃ Cls A {X | psi (fun g => W * A.E g) X = X} :=
  Equiv.ofBijective _ ⟨mk_injective_WE hU, fun k => Quotient.inductionOn k fun g => ⟨g, rfl⟩⟩

theorem clsEquiv_apply {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) (g : Fin r) :
    clsEquiv (A := A) hU g = Quotient.mk _ g := rfl

theorem Ep_clsEquiv {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) (g : Fin r) :
    Ep A {X | psi (fun g => W * A.E g) X = X} (clsEquiv hU g) = A.E g := by
  rw [Ep, comb, Finset.sum_eq_single g]
  · simp [ind, clsEquiv_apply]
  · intro h _ hh
    have : (Quotient.mk _ h : Cls A {X | psi (fun g => W * A.E g) X = X}) ≠ Quotient.mk _ g :=
      fun e => hh (mk_injective_WE hU e)
    simp [ind, clsEquiv_apply, this]
  · simp

/-- The normal form of the family `W E_g`, with its own classes. -/
theorem kraus_WE_normal (M : DisplacementWire A) (X : Matrix ι ι ℂ) :
    kraus (fun g => M.W * A.E g) X = ∑ k : Cls A {X | psi (fun g => M.W * A.E g) X = X},
      M.W * Ep A {X | psi (fun g => M.W * A.E g) X = X} k * X *
        Ep A {X | psi (fun g => M.W * A.E g) X = X} k * M.Wᴴ := by
  rw [← (clsEquiv M.unitary).sum_comp]
  simp only [Ep_clsEquiv M.unitary, kraus, conjTranspose_mul, E_herm, Matrix.mul_assoc]

theorem WE_tp (M : DisplacementWire A) : ∑ g, (M.W * A.E g)ᴴ * (M.W * A.E g) = 1 := by
  have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
  simp only [conjTranspose_mul, E_herm, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc M.Wᴴ M.W, WW, Matrix.one_mul, A.orth, if_true, A.sum_one]

theorem WE_unital (M : DisplacementWire A) : ∑ g, (M.W * A.E g) * (M.W * A.E g)ᴴ = 1 := by
  simp only [conjTranspose_mul, E_herm, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (A.E _) (A.E _), A.orth, if_true]
  rw [← Finset.mul_sum, ← Finset.sum_mul, A.sum_one, Matrix.one_mul, M.unitary]

end Algebra

section Datum

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- A family with the Kraus map of a channel, and unital, trace preserving and fixing `𝟙𝟙^*`, is a channel. -/
theorem isChannel_congr {V : FramedWire D ι} {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L']
    [DecidableEq L'] {G : L → Matrix ι ι ℂ} {G' : L' → Matrix ι ι ℂ} (h : IsChannel D V G)
    (hk : ∀ X, kraus G X = kraus G' X) (unital : ∑ l, G' l * (G' l)ᴴ = 1) (tp : ∑ l, (G' l)ᴴ * G' l = 1) :
    IsChannel D V G' := by
  obtain ⟨M, _, _, H, K, hK, hH⟩ := h.aux
  exact ⟨⟨M, inferInstance, inferInstance, H, K, hK, fun X => (hH X).trans (hk X)⟩, unital, tp,
    by rw [← hk]; exact h.ones⟩

/-- **The displacement wires are the wires of the channels `Φ ∘ E_s`**: `𝕄 = W 𝒜` is a displacement wire if and
only if the family `W E_g` is a channel. -/
theorem isDisplacementWire_iff {V : FramedWire D ι} (hE : IsChannel D V A.E) (M : DisplacementWire A) :
    IsDisplacementWire D V M ↔ IsChannel D V (fun g => M.W * A.E g) := by
  constructor
  · rintro ⟨L, _, _, G, hG, hform⟩
    exact isChannel_congr (hG.comp hE) (fun X => StepsCommutant.kraus_compFamily_eq A G _ hform X) (WE_unital M) (WE_tp M)
  · intro h
    exact ⟨Fin r, inferInstance, inferInstance, _, h, kraus_WE_normal M⟩

/-- **The algebra of the side is a displacement wire.** -/
theorem isDisplacementWire_one {V : FramedWire D ι} (hE : IsChannel D V A.E) :
    IsDisplacementWire D V (StepsDecompositions.DisplacementWire.one A) := by
  rw [isDisplacementWire_iff hE]
  have e : (fun g => (StepsDecompositions.DisplacementWire.one A).W * A.E g) = A.E :=
    funext fun g => Matrix.one_mul _
  rw [e]; exact hE

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The dual `𝕄^* = W^* 𝒜` of a displacement wire is a displacement wire**: its family `W^* E_g` has the Kraus
map of the adjoint of the channel `W E_g`. -/
theorem isDisplacementWire_dual {V : FramedWire D ι} (hE : IsChannel D V A.E) {M : DisplacementWire A}
    (hM : IsDisplacementWire D V M) : IsDisplacementWire D V (StepsBaseVectorMap.dualWire M) := by
  rw [isDisplacementWire_iff hE] at hM ⊢
  have hadj := hM.adj entryPeriod positive periodic
  refine isChannel_congr hadj (fun X => ?_) (WE_unital _) (WE_tp _)
  -- `(W E_g)^* = E_g W^* = W^* E_{π⁻¹ g}`
  have e : ∀ g, (M.W * A.E g)ᴴ = M.Wᴴ * A.E (M.π g) := fun g => by
    have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
    rw [conjTranspose_mul, E_herm, ← M.conjE g]
    simp only [← Matrix.mul_assoc]; rw [WW, Matrix.one_mul]
  simp only [kraus, e]
  exact Equiv.sum_comp (M.π : Fin r ≃ Fin r) (fun g => M.Wᴴ * A.E g * X * (M.Wᴴ * A.E g)ᴴ)

include positive periodic in
/-- **The complex conjugate `conj 𝕄` of a displacement wire is a displacement wire** (on a colour wire with a real
chart, `conj 𝒜 = 𝒜`): its family has the Kraus map of the conjugate channel, Lemma 6.6. -/
theorem isDisplacementWire_conj [Nonempty ι] {V : FramedWire D ι} (hV : V.chart.map star = V.chart)
    (hE : IsChannel D V A.E) (hcA : ∀ g, ∃ h, (A.E g).map star = A.E h) {M : DisplacementWire A}
    (hM : IsDisplacementWire D V M) : IsDisplacementWire D V (StepsClassChannelAt.conjWire hcA M) := by
  rw [isDisplacementWire_iff hE] at hM ⊢
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have hc := hM.conjSame mirror edges left right hV
  refine isChannel_congr hc (fun X => ?_) (WE_unital _) (WE_tp _)
  have e : ∀ g, (M.W * A.E g).map star =
      (StepsClassChannelAt.conjWire hcA M).W * A.E (StepsBaseVectorMap.conjPerm hcA g) := fun g => by
    rw [StepsClassChannelAt.conjWire_W, StepsClassChannelAt.map_star_mul, StepsClassChannelAt.E_map_star hcA]
  simp only [kraus, e]
  exact Equiv.sum_comp (StepsBaseVectorMap.conjPerm hcA : Fin r ≃ Fin r)
    (fun g => (StepsClassChannelAt.conjWire hcA M).W * A.E g * X *
      ((StepsClassChannelAt.conjWire hcA M).W * A.E g)ᴴ)

/-- A displacement wire `𝕄` is one when some channel has the family `W E_{e(g)}`, for a permutation `e`. -/
theorem isDisplacementWire_of_family {V : FramedWire D ι} (hE : IsChannel D V A.E) (M : DisplacementWire A)
    {G : Fin r → Matrix ι ι ℂ} (hG : IsChannel D V G) (e : Fin r ≃ Fin r) (he : ∀ h, G h = M.W * A.E (e h)) :
    IsDisplacementWire D V M := by
  rw [isDisplacementWire_iff hE]
  refine isChannel_congr hG (fun X => ?_) (WE_unital M) (WE_tp M)
  simp only [kraus, he]
  exact Equiv.sum_comp e (fun g => M.W * A.E g * X * (M.W * A.E g)ᴴ)

include positive periodic in
/-- **The transpose `𝕄ᵀ = Wᵀ 𝒜` of a displacement wire is a displacement wire** (on a colour wire with a real
chart, `conj 𝒜 = 𝒜`): its family has the Kraus map of the conjugate of the adjoint channel. -/
theorem isDisplacementWire_transpose [Nonempty ι] {V : FramedWire D ι} (hV : V.chart.map star = V.chart)
    (hE : IsChannel D V A.E) (hcA : ∀ g, ∃ h, (A.E g).map star = A.E h) {M : DisplacementWire A}
    (hM : IsDisplacementWire D V M) :
    IsDisplacementWire D V (StepsBaseVectorMap.ofConj hcA (StepsBaseVectorMap.transposeWire M)) := by
  rw [isDisplacementWire_iff hE] at hM
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have hc := (hM.adj entryPeriod positive periodic).conjSame mirror edges left right hV
  set N := StepsBaseVectorMap.ofConj hcA (StepsBaseVectorMap.transposeWire M)
  have hW : N.W = M.Wᵀ := rfl
  have WW : N.Wᴴ * N.W = 1 := mul_eq_one_comm.mp N.unitary
  -- `E_k Wᵀ = Wᵀ E_{π⁻¹ k}`
  have hk : ∀ k, A.E k * N.W = N.W * A.E (N.π.symm k) := fun k => by
    have := N.conjE (N.π.symm k)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]; simp only [Matrix.mul_assoc]; rw [WW, Matrix.mul_one]
  refine isDisplacementWire_of_family hE N hc
    ((StepsBaseVectorMap.conjPerm hcA).trans N.π.symm) (fun h => ?_)
  have hT : (M.Wᴴ).map star = N.W := by rw [hW]; ext; simp
  rw [conjTranspose_mul, E_herm, StepsClassChannelAt.map_star_mul, StepsClassChannelAt.E_map_star hcA, hT, hk]
  rfl

end Datum

end SymPlGH.Paper.StepsDisplacementWireClass

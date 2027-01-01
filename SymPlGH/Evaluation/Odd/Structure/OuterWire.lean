module

public import SymPlGH.Evaluation.Odd.Fine.CarrierBim
public import SymPlGH.Evaluation.Odd.Structure.OuterSeed
public import SymPlGH.Evaluation.Odd.Structure.OuterTransparent
public import SymPlGH.Evaluation.Odd.Chains.BimWire

/-!
# The wire `W = F(V)` and its seed at a support pair (Lemma 15.16)

`W := F(V)`; the seed `v : K → W` is the opening of the state `U w / |U w|` of `V`, an isometry of
`K`-bimodules: both outer codes pass `w` literally (Theorem 15.11), so `w` is natural for the passages of `K` and its
opening is `I_K ⊗ w` (Lemma 13.19); `vᵛ : K → Wᵛ` is its genuine dual (Lemma 15.16).

* `OddSupportPair.wireSeed_of_cyclic`: the left carrier at grade one with the normalized state
  `U w / |U w|`, passed literally by every block of both outer codes;
* `OuterOpening.wireSeed`: on every joint old opening and every passing component, the opened
  carrier `W = carrierData …` with the opened seed, an isometric map of bimodules from the corner
  (`OuterOpening.wireSeed_iso`), hence the wire of the chains `BimCat.wireDataOf W v`
  (`OuterOpening.wireData`), with the genuine dual `Wᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe
open scoped Kronecker Classical

/-- The normalization of a nonzero column. -/
def normalizedColumn {Y : Type} [Fintype Y] (u : Matrix Y Unit ℂ) : Matrix Y Unit ℂ :=
  (((Real.sqrt (∑ b, Complex.normSq (u b ())))⁻¹ : ℝ) : ℂ) • u

/-- The normalized column has norm one. -/
theorem normalizedColumn_norm {Y : Type} [Fintype Y] (u : Matrix Y Unit ℂ) (hu : u ≠ 0) :
    ((normalizedColumn u)ᴴ * normalizedColumn u) () () = 1 := by
  set t : ℝ := ∑ b, Complex.normSq (u b ())
  have ht : 0 < t := by
    obtain ⟨b, hb⟩ : ∃ b, u b () ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (by ext b x; cases x; exact h b)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hb)
      (Finset.single_le_sum (fun c _ => Complex.normSq_nonneg (u c ())) (Finset.mem_univ b))
  have e : ((normalizedColumn u)ᴴ * normalizedColumn u) () () = ((((Real.sqrt t)⁻¹) ^ 2 * t : ℝ) : ℂ) := by
    simp only [normalizedColumn, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
    simp only [t, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [e, inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne', Complex.ofReal_one]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The seed of the wire for a given source vector** `w₀` of the pair (Lemma 15.16): the left carrier at
grade one with the normalized state `U w₀ / |U w₀|`, passed literally by every block of both outer codes. -/
theorem OddSupportPair.wireSeed_of_cyclic_at
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (w₀ : Fin q → ℂ) (hw₀ : w₀ ≠ 0) (hS₀ : ∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport)
    (hT₀ : ∀ b, (core D.presentation *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))
      charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (L1 : (outerCodeFamily VL VR hL hR).Carrier (Fin q)) (w : Matrix (Fin q) Unit ℂ),
      L1.pass true = carrierPowerPassage P_L 1 ∧
      L1.pass false = carrierPowerPassage Q_L ((period - 1) * 1) ∧
      (wᴴ * w) () () = 1 ∧
      (∀ s (x x' : (outerCodeFamily VL VR hL hR).X s),
        passageBlock (L1.pass s) x x' * w = if x = x' then w else 0) ∧
      w = normalizedColumn (Matrix.of fun b _ =>
        (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w₀) b) := by
  intro VR VL P_L Q_L
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hadamard := core_isHadamard_of_cyclic C positive
  have hS : ∀ a, a ∉ pair.rightSupport → w₀ a = 0 := fun a ha => by
    by_contra h
    exact ha ((hS₀ a).1 h)
  have hT : ∀ b, b ∉ pair.leftSupport →
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w₀) b = 0 := fun b hb => by
    have z : (core D.presentation *ᵥ w₀) b = 0 := by
      by_contra h
      exact hb ((hT₀ b).1 h)
    rw [MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_mulVec, Pi.smul_apply, z, smul_zero]
  obtain ⟨hL, hR, -, ⟨L1, l1t, l1f⟩⟩ := pair.outerCarriers_of_cyclic C finite charts conj keep roots 1
  set U := MaskedDoubleHadamardForm.normalizedSource (core D.presentation)
  set u : Matrix (Fin q) Unit ℂ := Matrix.of fun b _ => (U *ᵥ w₀) b
  have hu : u ≠ 0 := by
    intro h0
    have hU := normalizedHadamard_unitary (core D.presentation) hadamard
    have e : U *ᵥ w₀ = 0 := funext fun b => by
      have := congrFun (congrFun h0 b) ()
      simpa [u] using this
    apply hw₀
    have e2 : Uᴴ *ᵥ (U *ᵥ w₀) = w₀ := by
      rw [Matrix.mulVec_mulVec]
      have h1 : Uᴴ * U = 1 := hU.1
      rw [h1, Matrix.one_mulVec]
    rw [← e2, e, Matrix.mulVec_zero]
  have lit := pair.leftCarrier_transparent_of_cyclic C finite charts w₀ hS hT hL hR L1 l1t l1f
  refine ⟨hL, hR, L1, normalizedColumn u, l1t, l1f, normalizedColumn_norm u hu, fun s x x' => ?_, rfl⟩
  unfold normalizedColumn
  rw [Matrix.mul_smul, lit s x x']
  by_cases e : x = x'
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e, smul_zero]

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y]
  (P : F.Carrier Y) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg)
  (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass P O.sort O.res.ι)
    (V * Vᴴ))
  {w : Matrix Y Unit ℂ}
  (hw : ∀ s (x x' : F.X s), passageBlock (P.pass s) x x' * w = if x = x' then w else 0)

include hw in
/-- The state is passed literally by the reference. -/
theorem wire_passesLiterally : (carrierData O.res P hV hp pass).PassesLiterally w :=
  fun k => O.pass_transparent P w hw k

/-- **The opened seed** `v : K → W` (Lemma 15.16). -/
def wireSeed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData O.res P hV hp pass).letter :=
  (carrierData O.res P hV hp pass).seed (O.wire_passesLiterally P hV hp pass hw)

/-- **The opened seed is an isometry** (Lemma 15.16). -/
theorem wireSeed_iso (hn : (wᴴ * w) () () = 1) :
    O.wireSeed P hV hp pass hw ≫ bimMonoidalDagger.adjoint (O.wireSeed P hV hp pass hw) = 𝟙 _ :=
  (carrierData O.res P hV hp pass).seed_iso _ hn

end OuterOpening

end SymPlGH.Evaluation.Odd

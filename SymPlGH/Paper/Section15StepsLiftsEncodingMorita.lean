module

public import SymPlGH.Paper.Section15StepsLiftsEncoding

/-!
# Section 15.11, group D8: the two encodings of a lift agree under the Morita identity

The Morita identity of a lift at the place says: from `l ⊗ Ω` in `X^♮ ⊗ (H ⊗ M)`, applying `ψ` on `X^♮ ⊗ H` and then
`1_H ⊗ φ` gives `(1_H ⊗ φ φ^*)(Ω ⊗ l)`. Then the two encodings `A = (1_H ⊗ φ^*)(Ω ⊗ 1)` and
`B = (ψ ⊗ 1_M)(1 ⊗ Ω)` agree.

* `capVec_cut_M`: `Ω` is cut by the leg `M`.
* `liftEncodingR_eq_liftEncoding`: `B = A`, from the Morita identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **`Ω` is cut by the leg `M`**: `∑_{m'} P(m, m') Ω(h, m') = Ω(h, m)`. -/
theorem capVec_cut_M (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc) (h : G × strType q [false]) (m : G × strType q [true]) :
    ∑ m' : G × strType q [true], legMs (q := q) sort pc m m' * capVec M sort pc (h, m') = capVec M sort pc (h, m) := by
  set Pm := legMs (q := q) sort pc with hPm
  set ev := legCap (shoreKindCharts M) sort pc with hev
  have e := legCap_mul_one_legMs (M := M) (pc := pc) hP
  rw [← hPm, ← hev] at e
  have hentry : ∀ g : G, ∑ m' : G × strType q [true], ev g (h, m') * Pm m' m = ev g (h, m) := by
    intro g
    have := congrFun (congrFun e g) (h, m)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact this
  have hstar : ∀ m' : G × strType q [true], star (Pm m' m) = Pm m m' := by
    intro m'
    have := congrFun (congrFun hPh m) m'
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [capVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hev]
  have h2 := congrArg star (hentry g)
  rw [star_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [star_mul', hstar, mul_comm]

/-- The last of three sums moved first. -/
theorem sum_three_last_first {A B C' : Type} [Fintype A] [Fintype B] [Fintype C'] (f : A → B → C' → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- ** The two encodings of a lift agree**: `B = A`, from the Morita identity of the lift
(`hmorita`, the field `morita` of the lift). -/
theorem liftEncodingR_eq_liftEncoding {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (hmorita : ∀ l : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          l p.1 * ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2)) :
    liftEncodingR Y = liftEncoding Y := by
  set φ := Y.Λ.φ with hφ
  set ψ := Y.Λ.ψ with hψ
  set Ψ' := (ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
    (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
    (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm with hΨ
  set I1 := (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) with hI1
  -- the vector forms of the two encodings
  have eB : ∀ l : Y.Λ.L → ℂ, Ψ' *ᵥ (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
      l p.1 * capVec M sort pc p.2) = liftEncodingR Y *ᵥ l := by
    intro l
    funext ⟨h, ξ, m⟩
    simp only [hΨ, liftEncodingR, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_mul, hψ]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eA : ∀ l : Y.Λ.L → ℂ, (I1 ⊗ₖ φᴴ) *ᵥ (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
      capVec M sort pc (p.1, p.2.1) * l p.2.2) = liftEncoding Y *ᵥ l := by
    intro l
    funext ⟨⟨h₁, h₂⟩, ξ, m⟩
    simp only [hI1, liftEncoding, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul, hφ]
    rw [sum_three_last_first]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- `φ^* φ = 1 ⊗ P` fixes the image of `B`
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := Y.Λ.φ_source
  have hfixM : (I1 ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc)) * liftEncodingR Y = liftEncodingR Y := by
    set Pm := legMs (q := q) sort pc with hPm
    have hc := capVec_cut_M (M := M) (pc := pc) hP hPh
    ext ⟨h, ξ, m⟩ x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hI1, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp only [liftEncodingR, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← hc h' m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => by ring
  have hfixB : ∀ l : Y.Λ.L → ℂ, (I1 ⊗ₖ (φᴴ * φ)) *ᵥ (liftEncodingR Y *ᵥ l) = liftEncodingR Y *ᵥ l := by
    intro l
    rw [hsrc, Matrix.mulVec_mulVec, hfixM]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
        (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hcap : (legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort = capVec M sort pc := rfl
  -- apply `1 ⊗ φ^*` to the Morita identity
  have key : ∀ l : Y.Λ.L → ℂ, liftEncodingR Y *ᵥ l = liftEncoding Y *ᵥ l := by
    intro l
    have hm := congrArg (fun v => (I1 ⊗ₖ φᴴ) *ᵥ v) (hmorita l)
    simp only [hcap, Matrix.mulVec_mulVec] at hm
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hI1, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, eB, hpi] at hm
    rw [← hI1, hfixB] at hm
    rw [hm, eA]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

end SymPlGH.Paper.Section15Steps

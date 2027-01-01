module

public import SymPlGH.Paper.Section15StepsLiftsLetterB0

/-!
# Section 15.11, group D8: the Gram of the realisation of a letter (Lemma 15.46, (J2))

For a lift `Y` of a single fine letter at a place, the realisation `ρ = J A` read out by `J` satisfies
`ρ^† ρ = k λ₀`, `k` the common size of the fine classes and `λ₀` the Gram of the cap of the leg
(`letterReal_gram`). The proof: `J A = ε (1 ⊗ B₀) A` (the cuts are dropped against the range of
`A`), the Gram of `ε` is the product over `𝒩`, `B₀^† ℓ(e_i) B₀ = k C_i`, and the encoding carries `C_i` on its
row to the right action on `H` (from the twisted left law of `φ`, `φ C_i = (ℓ_M(e_i) ⊗ 1) φ`).

* `capCol`: `Ω ⊗ 1_L` as a matrix; `liftEncoding_eq_capCol`: `A = (1 ⊗ φ^†)(Ω ⊗ 1)`.
* `capVec_cut_legH`, `capVec_cut_M'`, `capVec_balance`: the cuts and the balance of `Ω`.
* `liftEncoding_cut`: `(Q ⊗ 1 ⊗ P) A = A`.
* `liftEncoding_twist_row`: `A^† (1 ⊗ C_i) = A^† (r_H(e_i) ⊗ 1)`.
* `list_coUnit_sum`: `∑ t_p r(e_{p₂}) r(e_{p₁}) = 1`.
* `letterReal_gram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frame

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The product over `𝒩` closes on a right action**: `∑_p t_p r(e_{p₂}) r(e_{p₁}) = 1`, `t = m^*(1)`. -/
theorem coUnit_right_sum {X : Type} [Fintype X] [DecidableEq X] (rX : (F.Tup sort → ℂ) → Matrix X X ℂ)
    (hr : IsRightActionOf sort rX) :
    ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
      (rX (Pi.single p.2 1) * rX (Pi.single p.1 1)) = 1 := by
  have hfp : ∀ (a b z : F.Tup sort), F.frameProd sort (Pi.single a 1) (Pi.single b 1) z = F.frameMul sort z (a, b) := by
    intro a b z
    simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have e : ∀ p : F.Tup sort × F.Tup sort, rX (Pi.single p.2 1) * rX (Pi.single p.1 1) =
      ∑ z, F.frameMul sort z p • rX (Pi.single z 1) := by
    intro p
    rw [← hr.mul, hr.expand]
    exact Finset.sum_congr rfl fun z _ => by rw [hfp]
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h1 : ∀ z : F.Tup sort, ∑ p : F.Tup sort × F.Tup sort,
      (coUnit (F.frameMul sort) (F.frameUnit sort) p * F.frameMul sort z p) • rX (Pi.single z 1) =
      F.frameUnit sort z • rX (Pi.single z 1) := by
    intro z
    rw [← Finset.sum_smul, coUnit_prod]
    rfl
  simp only [h1]
  rw [← hr.expand, hr.unit]

end Frame

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]

/-- **`v ⊗ 1_L`**, a vector `v` of `H ⊗ M` beside the identity of the lift. -/
def capColOf (L : Type) [DecidableEq L] (v : Gh × Gm → ℂ) : Matrix (Gh × (Gm × L)) L ℂ :=
  Matrix.of fun p x => v (p.1, p.2.1) * if p.2.2 = x then 1 else 0

theorem kronH_capColOf (L : Type) [Fintype L] [DecidableEq L] (W : Matrix Gh Gh ℂ) (v : Gh × Gm → ℂ) :
    (W ⊗ₖ (1 : Matrix (Gm × L) (Gm × L) ℂ)) * capColOf M sort L v =
      capColOf M sort L ((W ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ v) := by
  ext ⟨h, m, x⟩ x'
  simp only [capColOf, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  by_cases hx : x = x' <;> simp [hx]

theorem kronM_capColOf (L : Type) [Fintype L] [DecidableEq L] (W : Matrix Gm Gm ℂ) (v : Gh × Gm → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix L L ℂ))) * capColOf M sort L v =
      capColOf M sort L (((1 : Matrix Gh Gh ℂ) ⊗ₖ W) *ᵥ v) := by
  ext ⟨h, m, x⟩ x'
  simp only [capColOf, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  by_cases hx : x = x' <;> simp [hx]

theorem capColOf_adjoint_kronH (L : Type) [Fintype L] [DecidableEq L] (W : Matrix Gh Gh ℂ) (v : Gh × Gm → ℂ) :
    (capColOf M sort L v)ᴴ * (W ⊗ₖ (1 : Matrix (Gm × L) (Gm × L) ℂ)) =
      (capColOf M sort L ((Wᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ v))ᴴ := by
  rw [← kronH_capColOf, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]

theorem capColOf_adjoint_kronM (L : Type) [Fintype L] [DecidableEq L] (W : Matrix Gm Gm ℂ) (v : Gh × Gm → ℂ) :
    (capColOf M sort L v)ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix L L ℂ))) =
      (capColOf M sort L (((1 : Matrix Gh Gh ℂ) ⊗ₖ Wᴴ) *ᵥ v))ᴴ := by
  rw [← kronM_capColOf, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]

variable {M sort pc}

/-- **The encoding is `(1 ⊗ φ^†)(Ω ⊗ 1)`**. -/
theorem liftEncoding_eq_capCol {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    liftEncoding Y = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Y.Λ.φ)ᴴ) * capColOf M sort Y.Λ.L (capVec M sort pc) := by
  ext ⟨h, ξ, m⟩ x
  show (∑ m' : Gm, capVec M sort pc (h, m') * (Y.Λ.φ)ᴴ (ξ, m) (m', x)) =
    ∑ p : Gh × (Gm × Y.Λ.L), ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Y.Λ.φ)ᴴ) (h, (ξ, m)) p * capColOf M sort Y.Λ.L (capVec M sort pc) p x
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single h (fun h' _ hh => Finset.sum_eq_zero fun _ _ => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hh), zero_mul, zero_mul]) (by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_eq_single x (fun x' _ hx => by
    rw [capColOf, Matrix.of_apply, if_neg hx, mul_zero, mul_zero]) (by simp)]
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, capColOf, Matrix.of_apply, if_pos rfl, mul_one,
    mul_comm]

variable (M sort pc)

/-- **The cut of `Ω` on `H`**: `(Q ⊗ 1) Ω = Ω`. -/
theorem capVec_cut_legH (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc =
      legHs (shoreKindCharts M) sort pc)
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc) :
    (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ capVec M sort pc = capVec M sort pc := by
  have e := legCap_mul_legHs_one (M := M) (pc := pc) hQ
  rw [capVec, Matrix.mulVec_mulVec]
  conv_rhs => rw [← e]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh]

/-- **The cut of `Ω` on `M`**: `(1 ⊗ P) Ω = Ω`. -/
theorem capVec_cut_M' (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ legMs (q := q) sort pc) *ᵥ capVec M sort pc = capVec M sort pc := by
  have e := legCap_mul_one_legMs (M := M) (pc := pc) hP
  rw [capVec, Matrix.mulVec_mulVec]
  conv_rhs => rw [← e]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh]

/-- **The balance of `Ω`**: `(r_H(η)^† ⊗ 1) Ω = (1 ⊗ ℓ_M(η)^†) Ω`. -/
theorem capVec_balance (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (η : G → ℂ) :
    ((adjRight Fs sort ((Ks).strCarrier [false]) η)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ capVec M sort pc =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (adjLeft (Y := strType q [true]) Fs sort η)ᴴ) *ᵥ capVec M sort pc := by
  have e := congrArg Matrix.conjTranspose (legCap_balance M sort pc hc η)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one] at e
  rw [capVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e]

variable {M sort pc}

/-- **The encoding lies in the range of the cuts**: `(Q ⊗ 1 ⊗ P) A = A`. -/
theorem liftEncoding_cut {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc =
      legHs (shoreKindCharts M) sort pc)
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    (legHs (shoreKindCharts M) sort pc ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc)) * liftEncoding Y =
      liftEncoding Y := by
  set φ := Y.Λ.φ with hφ
  set Pm := legMs (q := q) sort pc with hPm
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hPφ : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * φᴴ = φᴴ := by
    rw [← hsrc, Matrix.mul_assoc, hpi]
  rw [liftEncoding_eq_capCol, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPφ,
    show legHs (shoreKindCharts M) sort pc ⊗ₖ φᴴ =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ φᴴ) * (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix (Gm × Y.Λ.L) (Gm × Y.Λ.L) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.mul_assoc, kronH_capColOf, capVec_cut_legH M sort pc hQ hQh]

/-- **The encoding carries the twisted action on its row to the right action on `H`**: from the
twisted left law `φ C = (ℓ_M(y) ⊗ 1) φ` and the balance of `Ω`, `A^† (1 ⊗ C) = A^† (r_H(y) ⊗ 1)`. -/
theorem liftEncoding_twist_row {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (y : G → ℂ) (Cy : Matrix (Xo × Gm) (Xo × Gm) ℂ)
    (hφ : Y.Λ.φ * Cy = (adjLeft (Y := strType q [true]) Fs sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ) :
    (liftEncoding Y)ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Cy) =
      (liftEncoding Y)ᴴ * (adjRight Fs sort ((Ks).strCarrier [false]) y ⊗ₖ (1 : Matrix (Xo × Gm) (Xo × Gm) ℂ)) := by
  set φ := Y.Λ.φ with hφd
  set Ωm := capColOf M sort Y.Λ.L (capVec M sort pc) with hΩm
  have hb := capVec_balance M sort pc hc y
  -- `Ω^† (1 ⊗ ℓ ⊗ 1) = Ω^† (r ⊗ 1)` on the columns
  have hcol : Ωmᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (adjLeft (Y := strType q [true]) Fs sort y ⊗ₖ
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) =
      Ωmᴴ * (adjRight Fs sort ((Ks).strCarrier [false]) y ⊗ₖ (1 : Matrix (Gm × Y.Λ.L) (Gm × Y.Λ.L) ℂ)) := by
    rw [hΩm, capColOf_adjoint_kronM, capColOf_adjoint_kronH, hb]
  have hA : (liftEncoding Y)ᴴ = Ωmᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ φ) := by
    rw [liftEncoding_eq_capCol, Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    rfl
  have hc1 : ((1 : Matrix Gh Gh ℂ) ⊗ₖ φ) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Cy) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (adjLeft (Y := strType q [true]) Fs sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ φ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hφ]
  have hc2 : (adjRight Fs sort ((Ks).strCarrier [false]) y ⊗ₖ (1 : Matrix (Gm × Y.Λ.L) (Gm × Y.Λ.L) ℂ)) *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ φ) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ φ) *
      (adjRight Fs sort ((Ks).strCarrier [false]) y ⊗ₖ (1 : Matrix (Xo × Gm) (Xo × Gm) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [hA, Matrix.mul_assoc, hc1, ← Matrix.mul_assoc, hcol, Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]

variable (M sort) in
/-- The passage of the lists through the wire of a letter, read through a relabelling `e` of the wire. -/
def letterPassAt {Xo : Type} (l : FineLetter) (e : Xo ≃ fineWire d l.1) : Matrix (G × Xo) (Xo × G) ℂ :=
  (((shoreFamily M).framePassage (fineCarrier M d l.1) sort)ᴴ).submatrix (Prod.map id e) (Prod.map e id)

/-- **Lemma 15.46 ((J2)), the Gram of the realisation of a letter**: for a lift `Y` of a fine letter at a place
whose padding carries the left action twisted by the passage of the letter through the lists to the left
action on `M ⊗_𝒩 X^♮`, `ρ^† ρ = k λ₀` for `ρ = J A`, with `k` the common size of the fine classes of the side
and `λ₀ = |S| |T| / q` the Gram of the cap of the leg. -/
theorem letterReal_gram {N' : ℕ} {sort' : Fin (N' + 1) → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort' × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort' × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort') (pc := pc') Xo cX) (l : FineLetter) (e : Xo ≃ fineWire d l.1)
    (had : (core D.presentation).IsHadamard) (positive : 0 < q) (hpc : IsPlace M sort' pc')
    (hφ : ∀ i, Y.Λ.φ * twistLeft M sort' (letterPassAt M d sort' l e) i =
      (adjLeft (Y := strType q [true]) (shoreFamily M) sort' (Pi.single i 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        Y.Λ.φ) :
    (letterReadoutAt M d sort' pc' l e * liftEncoding Y)ᴴ * (letterReadoutAt M d sort' pc' l e * liftEncoding Y) =
      ((((fineSize pair l.1 : ℕ) : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ) •
        1 := by
  obtain ⟨hp, hc, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort' pc' hpc
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, hpe⟩ := hpc
  have hgram := (legCap_gram_shore M sort' lnum rnum hl hr a b ha hb).1
  rw [← hpe] at hgram
  set E : Xo × (CodeFamily.Tup (shoreFamily M) sort' × strType q [true]) ≃
      fineWire d l.1 × (CodeFamily.Tup (shoreFamily M) sort' × strType q [true]) :=
    Equiv.prodCongr e (Equiv.refl _) with hE
  set B0' := (letterB0 M d sort' l).submatrix id E with hB0'
  have hJ : letterReadoutAt M d sort' pc' l e =
      strConcatTo (shoreKindCharts M) sort' [false] [true, false, true] realString rfl *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort' × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort' × strType q [false]) ℂ) ⊗ₖ B0') *
        (legHs (shoreKindCharts M) sort' pc' ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort' pc')) := by
    rw [letterReadoutAt, letterReadout_eq_uncut, Matrix.submatrix_mul _ _ id (letterIdx M d sort' l e) _
      (Equiv.bijective _), letterIdx_kron, ← mul_submatrix_id]
    congr 2
  have hρ : letterReadoutAt M d sort' pc' l e * liftEncoding Y =
      strConcatTo (shoreKindCharts M) sort' [false] [true, false, true] realString rfl *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort' × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort' × strType q [false]) ℂ) ⊗ₖ B0') * liftEncoding Y := by
    rw [hJ, Matrix.mul_assoc _ _ (liftEncoding Y), liftEncoding_cut Y hQ hQh hP]
  have hC : ∀ i, (twistLeft M sort' ((shoreFamily M).framePassage (fineCarrier M d l.1) sort')ᴴ i).submatrix E E =
      twistLeft M sort' (letterPassAt M d sort' l e) i := by
    intro i
    ext ⟨x, m⟩ ⟨x', m'⟩
    simp [twistLeft, letterPassAt, hE]
  have hBB : B0'ᴴ * B0' = ((fineSize pair l.1 : ℕ) : ℂ) • 1 := by
    rw [hB0', Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      letterB0_gram M d sort' had positive l]
    ext x y
    simp [Matrix.one_apply, E.injective.eq_iff]
  have hB : ∀ j, B0'ᴴ * adjLeft (Y := strType q [true, false, true]) (shoreFamily M) sort' (Pi.single j 1) * B0' =
      ((fineSize pair l.1 : ℕ) : ℂ) • twistLeft M sort' (letterPassAt M d sort' l e) j := by
    intro j
    have h1 : adjLeft (Y := strType q [true, false, true]) (shoreFamily M) sort' (Pi.single j 1) * B0' =
        B0' * twistLeft M sort' (letterPassAt M d sort' l e) j := by
      rw [hB0', ← hC, mul_submatrix_id, letterB0_twist, Matrix.submatrix_mul _ _ id E E E.bijective]
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hBB, Matrix.smul_mul, Matrix.one_mul]
  rw [hρ]
  have := sandwich_gram (strConcatTo (shoreKindCharts M) sort' [false] [true, false, true] realString rfl) B0'
    (liftEncoding Y) (fun g => adjRight (shoreFamily M) sort' ((shoreKindCharts M).strCarrier [false]) (Pi.single g 1))
    (fun g => adjLeft (Y := strType q [true, false, true]) (shoreFamily M) sort' (Pi.single g 1))
    (fun g => twistLeft M sort' (letterPassAt M d sort' l e) g)
    (fun p => coUnit ((shoreFamily M).frameMul sort') ((shoreFamily M).frameUnit sort') p) (fun p => p.1)
    (fun p => p.2) ((fineSize pair l.1 : ℕ) : ℂ)
    (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ)
    (strConcat_adjoint_mul_succ (shoreKindCharts M) sort' [false] [true, false, true]) (fun p => hB p.2)
    (fun p => liftEncoding_twist_row Y hc _ _ (hφ p.2))
    (coUnit_right_sum sort' _ (isRightActionOf_adjRight _))
    (liftEncoding_gram Y _ hgram hP)
  rw [this]
  push_cast
  ring_nf

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Paper.Section15PiecesLiftCupGram
public import SymPlGH.Paper.Section15PiecesLiftDualsCut

/-!
# The normalisation of the printed lifted cups

The lifted cup `c = U f̲ e` of a map `w` of `𝔉₀` from the unit object into `X ⊗ Y` (`liftedCupCol`), read through
the paddings `ψ` of the lifts: by the padding of the product (rule (L2)), the lift of `w` and the lift of the unit
vector, `(ψ_X ⊗ 1)(1 ⊗ ψ_Y)(c ⊗ 1) = Q ⊗ w(v)`, `Q` the leg `H` and `v = ι^* 𝟙` the unit vector of the unit object;
and `(1 ⊗ ψ_Y)(c ⊗ 1)` lies in the range of `ψ_X^* ψ_X`, the cup being balanced. So the Gram of `c` on `X̲` is the
Gram of `w(v)` on `X`: **if the cup of `𝔉₀` has the Gram `1`, so has the lifted cup** (`liftedCup_gram`,
`cupGram_liftedCup`).

* `kronOneX_oneKronPsi`: a product of maps carried through `1 ⊗ ψ`.
* `psi_unitVec`: `ψ_∅ (e ⊗ 1) = Q ⊗ v`.
* `liftedCup_padding`: `(1 ⊗ ψ_Y)(c ⊗ 1) = ψ_X^* (Q ⊗ w(v))`, entrywise.
* `liftedCup_gram`, `cupGram_liftedCup`: **the Gram of the lifted cup is the identity**.
* `trace_rightCupClosure`, `trace_rightCupClosure_one`, `trace_leftCupClosure`, `trace_leftCupClosure_one`: **the
  closures by cups with the Gram `1` preserve the trace**, from the right (every word, one letter) and from the left
  (every word, one letter), the cup passed by `𝒩`.
* `cupGram_genCupCol`, `genCupCol_gram_second`, `genCupCol_hom`: the printed cups of the letters of the generating wire.
* `trace_rightCutClosure_gen`, `trace_leftCutClosure_one_gen`, `trace_leftCutClosure_gen`: the closures at a cut `e`,
  for the cups and caps of the letters cut by `e`.

Paper: Lemma 15.43 (8b), rule (L2); Lemma 15.58; the proof of Lemma 15.72 (*the calculus of the lifts*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Passing a product of maps through `1 ⊗ ψ` -/

section Generic

variable {A B H Xb : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]
  [Fintype Xb] [DecidableEq Xb]

/-- `1_A ⊗ ψ`, from `(A ⊗ B) ⊗ H` to `A ⊗ (H ⊗ X)`. -/
def oneKronPsi (ψ : Matrix (H × Xb) (B × H) ℂ) : Matrix (A × (H × Xb)) ((A × B) × H) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ ψ).submatrix id (Equiv.prodAssoc A B H)

/-- `T ⊗ 1_X` on `A ⊗ (H ⊗ X)`, for a matrix `T` of `A ⊗ H`. -/
def kronOneX (T : Matrix (A × H) (A × H) ℂ) : Matrix (A × (H × Xb)) (A × (H × Xb)) ℂ :=
  (T ⊗ₖ (1 : Matrix Xb Xb ℂ)).submatrix (Equiv.prodAssoc A H Xb).symm (Equiv.prodAssoc A H Xb).symm

theorem kronOneX_mul (T T' : Matrix (A × H) (A × H) ℂ) :
    kronOneX (Xb := Xb) (T * T') = kronOneX T * kronOneX T' := by
  unfold kronOneX
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem kronOneX_sum {ι : Type} [Fintype ι] (cf : ι → ℂ) (T : ι → Matrix (A × H) (A × H) ℂ) :
    kronOneX (Xb := Xb) (∑ i, cf i • T i) = ∑ i, cf i • kronOneX (T i) := by
  ext p r
  simp only [kronOneX, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem sum_smul_kron_one {X : Type} [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι] (cf : ι → ℂ)
    (T : ι → Matrix X X ℂ) :
    (∑ i, cf i • T i) ⊗ₖ (1 : Matrix H H ℂ) = ∑ i, cf i • (T i ⊗ₖ (1 : Matrix H H ℂ)) := by
  ext p r
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

/-- **A product of maps carried through `1 ⊗ ψ`**: if `ψ (l ⊗ 1) = (l_H ⊗ 1) ψ`, then
`((r ⊗ l_H) ⊗ 1)(1 ⊗ ψ) = (1 ⊗ ψ)((r ⊗ l) ⊗ 1)`. -/
theorem kronOneX_oneKronPsi (ψ : Matrix (H × Xb) (B × H) ℂ) (r : Matrix A A ℂ) (l : Matrix B B ℂ)
    (lH : Matrix H H ℂ) (hψ : ψ * (l ⊗ₖ (1 : Matrix H H ℂ)) = (lH ⊗ₖ (1 : Matrix Xb Xb ℂ)) * ψ) :
    kronOneX (r ⊗ₖ lH) * oneKronPsi ψ = oneKronPsi (A := A) ψ * ((r ⊗ₖ l) ⊗ₖ (1 : Matrix H H ℂ)) := by
  ext ⟨x, h, xb⟩ ⟨⟨x', y⟩, h'⟩
  have e := congrFun (congrFun hψ (h, xb)) (y, h')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e
  simp only [kronOneX, oneKronPsi, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have L : (∑ x₁ : A, ∑ h₁ : H, ∑ x₃ : Xb, if x₁ = x' then if xb = x₃ then r x x₁ * lH h h₁ * ψ (h₁, x₃) (y, h') else 0
      else 0) = r x x' * ∑ h₁, lH h h₁ * ψ (h₁, xb) (y, h') := by
    rw [Finset.sum_eq_single x' (fun b _ hb => by simp [hb]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_eq_single xb (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true]
    ring
  have Rr : (∑ x₁ : A, ∑ y₁ : B, if x = x₁ then ψ (h, xb) (y₁, h') * (r x₁ x' * l y₁ y) else 0) =
      r x x' * ∑ y₁, ψ (h, xb) (y₁, h') * l y₁ y := by
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    simp only [ite_true]
    ring
  rw [L, Rr, e]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "G" => (shoreFamily M).Tup bundleSort

set_option quotPrecheck false in
set_option hygiene false in
local notation "Hh" => (shoreFamily M).Tup bundleSort × strType q [false]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

section CupNormal

/-! ### The unit vector of the unit object, read on the padding -/

/-- The unit vector `e = u_∅(𝟙)` of the unit object, as a column. -/
def unitVecCol : Matrix (U0).base.Λ.L Unit ℂ :=
  Matrix.of fun l _ => (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) l

/-- The unit vector `v = ι^* 𝟙` of the unit object of `𝔉₀`. -/
def unitObjVec : (U0).X.Xo → ℂ := (U0).X.inclᴴ *ᵥ fun _ => 1

/-- **The padding carries the unit vector of the unit object to `Q ⊗ v`**: `ψ_∅ (e ⊗ 1) = Q ⊗ v`. -/
theorem psi_unitVec :
    (U0).base.Λ.ψ * (unitVecCol M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix _ _ ℂ)) =
      Matrix.of fun (p : Hh × (U0).X.Xo) (r : Unit × Hh) =>
        Qh p.1 r.2 * unitObjVec M xfer roots conj keep positive d hpc p.2 := by
  set u : Matrix (U0).base.Λ.L G ℂ := unitBundleLift M xfer roots conj keep positive d hpc with hu_def
  have hu := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  set ψ := (U0).base.Λ.ψ with hψ
  set Bal0 := balanceWith bundleSort (U0).base.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort)
    with hBal0
  set Bal' := balanceWith bundleSort (listRight (shoreFamily M) bundleSort)
    (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) with hBal'
  set ins : Matrix (G × Hh) Hh ℂ := Matrix.of fun p h => if p.2 = h then 1 else 0 with hins
  set eH : Matrix Hh (Unit × Hh) ℂ := Matrix.of fun h r => if h = r.2 then 1 else 0 with heH
  have h3 : ψ * (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) * Bal' * ins =
      (Matrix.of fun (p : Hh × (U0).X.Xo) (h : Hh) =>
        (if p.1 = h then (1 : ℂ) else 0) * unitObjVec M xfer roots conj keep positive d hpc p.2) * Qh := hu.2.2
  have hpart : ψ = ψ * (Bal0 * ((1 : Matrix (U0).base.Λ.L (U0).base.Λ.L ℂ) ⊗ₖ Qh)) := by
    have k := lift_psi_partial hpc (U0).base
    rw [Matrix.mul_assoc, (U0).base.Λ.ψ_source] at k
    exact k.symm
  have hbal : Bal0 * (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) = (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) * Bal' := by
    rw [hBal0, hBal', balanceWith, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, (hu.1 (Pi.single p.1 1)).2]
  have hQ2 : Qh * Qh = Qh := (isPlace_legs hpc).2.1
  have hcol : unitVecCol M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix Hh Hh ℂ) =
      (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) * ins * eH := by
    ext ⟨l, h⟩ ⟨⟨⟩, h'⟩
    simp only [unitVecCol, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply, hins, heH, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    split_ifs <;> simp [hu_def]
  have hQins : ((1 : Matrix G G ℂ) ⊗ₖ Qh) * ins = ins * Qh := by
    ext ⟨g, h⟩ h'
    simp only [hins, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have key : ψ * (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) * ins =
      (Matrix.of fun (p : Hh × (U0).X.Xo) (h : Hh) =>
        (if p.1 = h then (1 : ℂ) else 0) * unitObjVec M xfer roots conj keep positive d hpc p.2) * Qh := by
    calc ψ * (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) * ins
        = ψ * Bal0 * (((1 : Matrix (U0).base.Λ.L (U0).base.Λ.L ℂ) ⊗ₖ Qh) * (u ⊗ₖ (1 : Matrix Hh Hh ℂ))) * ins := by
          conv_lhs => rw [hpart]
          simp only [Matrix.mul_assoc]
      _ = ψ * (Bal0 * (u ⊗ₖ (1 : Matrix Hh Hh ℂ))) * (((1 : Matrix G G ℂ) ⊗ₖ Qh) * ins) := by
          have hc : ((1 : Matrix (U0).base.Λ.L (U0).base.Λ.L ℂ) ⊗ₖ Qh) * (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) =
              (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ Qh) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_one, Matrix.one_mul]
          rw [hc]
          simp only [Matrix.mul_assoc]
      _ = ψ * (u ⊗ₖ (1 : Matrix Hh Hh ℂ)) * Bal' * ins * Qh := by
          rw [hbal, hQins]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3, Matrix.mul_assoc, hQ2]
  rw [hcol, ← Matrix.mul_assoc, ← Matrix.mul_assoc, key]
  ext ⟨h, z⟩ ⟨⟨⟩, h'⟩
  simp only [heH, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-! ### The lifted cup read through the paddings -/

variable (a b : LO) {U : Matrix (a.L × b.L) (a.juxt b).L ℂ} {w : Matrix (a.juxt b).X.Xo (U0).X.Xo ℂ}
  {fl : Matrix (a.juxt b).L (U0).L ℂ}

/-- **The lifted cup read through the paddings** (rule (L2), Lemma 15.58): `(1 ⊗ ψ_Y)(c ⊗ 1) = ψ_X^* (Q ⊗ w(v))`, for
the lifted cup `c = U f̲ e`, entrywise. -/
theorem liftedCup_padding
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hfl : IsLiftOf (U0).base (a.juxt b).base w fl) (h₀ : Hh) (x : a.L) (h : Hh) (xb : b.X.Xo) :
    ∑ y, b.base.Λ.ψ (h, xb) (y, h₀) * liftedCupCol M xfer roots conj keep positive d hpc a b U fl (x, y) () =
      ∑ h₁, ∑ x₁, star (a.base.Λ.ψ (h₁, x₁) (x, h)) *
        (Qh h₁ h₀ * (w *ᵥ unitObjVec M xfer roots conj keep positive d hpc) (x₁, xb)) := by
  set ψa := a.base.Λ.ψ with hψa
  set ψb := b.base.Λ.ψ with hψb
  set Uc : Matrix (a.base.Λ.L × b.base.Λ.L) (a.juxt b).base.Λ.L ℂ := U with hUc
  set flc : Matrix (a.juxt b).base.Λ.L (U0).base.Λ.L ℂ := fl with hflc
  set e0 := unitVecCol M xfer roots conj keep positive d hpc with he0
  set cvec : Matrix (a.base.Λ.L × b.base.Λ.L) Unit ℂ :=
    liftedCupCol M xfer roots conj keep positive d hpc a b U fl with hcvec
  set Pb : Matrix (a.base.Λ.L × (Hh × b.X.Xo)) ((a.base.Λ.L × b.base.Λ.L) × Hh) ℂ := oneKronPsi ψb with hPb
  set Pa : Matrix (Hh × (a.X.Xo × b.X.Xo)) (a.base.Λ.L × (Hh × b.X.Xo)) ℂ :=
    (ψa ⊗ₖ (1 : Matrix b.X.Xo b.X.Xo ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hPa
  set Ym := Pb * (cvec ⊗ₖ (1 : Matrix Hh Hh ℂ)) with hYm
  -- the cup is `U f̲ e`
  have hcv : cvec = Uc * (flc * e0) := by
    ext p ⟨⟩
    simp only [hcvec, liftedCupCol, unitVecL, onesCol, tupOnesCol, he0, unitVecCol, hUc, hflc, Matrix.of_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, mul_one]
  -- (i) the padding of the product
  have hProd : Pa * Pb * (Uc ⊗ₖ (1 : Matrix Hh Hh ℂ)) = (a.juxt b).base.Λ.ψ := by
    have k := hU.2.2.2.2.2.2
    rw [Matrix.one_kronecker_one, Matrix.one_mul] at k
    exact k.symm
  -- (iii) through `ψ_X`
  have hkey : Pa * Ym = ((1 : Matrix Hh Hh ℂ) ⊗ₖ w) *
      Matrix.of fun (p : Hh × (U0).X.Xo) (r : Unit × Hh) =>
        Qh p.1 r.2 * unitObjVec M xfer roots conj keep positive d hpc p.2 := by
    have hk : cvec ⊗ₖ (1 : Matrix Hh Hh ℂ) =
        (Uc ⊗ₖ (1 : Matrix Hh Hh ℂ)) * ((flc ⊗ₖ (1 : Matrix Hh Hh ℂ)) * (e0 ⊗ₖ (1 : Matrix Hh Hh ℂ))) := by
      rw [hcv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    calc Pa * Ym = Pa * Pb * (Uc ⊗ₖ (1 : Matrix Hh Hh ℂ)) * (flc ⊗ₖ (1 : Matrix Hh Hh ℂ)) *
          (e0 ⊗ₖ (1 : Matrix Hh Hh ℂ)) := by rw [hYm, hk]; simp only [Matrix.mul_assoc]
      _ = (a.juxt b).base.Λ.ψ * (flc ⊗ₖ (1 : Matrix Hh Hh ℂ)) * (e0 ⊗ₖ (1 : Matrix Hh Hh ℂ)) := by rw [hProd]
      _ = ((1 : Matrix Hh Hh ℂ) ⊗ₖ w) * ((U0).base.Λ.ψ * (e0 ⊗ₖ (1 : Matrix Hh Hh ℂ))) := by
          rw [hflc, hfl.2.2, Matrix.mul_assoc]
      _ = _ := by rw [he0, psi_unitVec]
  -- (iv) the range of `ψ_X^* ψ_X`
  have hpb : ψb * ψbᴴ * ψb = ψb := lift_psi_partial hpc b.base
  have hQpart : kronOneX ((1 : Matrix a.base.Λ.L a.base.Λ.L ℂ) ⊗ₖ Qh) * Pb = Pb := by
    have k := kronOneX_oneKronPsi (A := a.base.Λ.L) ψb (1 : Matrix a.base.Λ.L a.base.Λ.L ℂ)
      (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ) Qh (by
        rw [Matrix.one_kronecker_one, Matrix.mul_one, ← b.base.Λ.ψ_range]
        exact hpb.symm)
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one] at k
    exact k
  have hBpart : kronOneX (balanceWith bundleSort a.base.Λ.bim.r
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort)) * Pb =
      Pb * (balanceWith bundleSort a.base.Λ.bim.r b.base.Λ.bim.l ⊗ₖ (1 : Matrix Hh Hh ℂ)) := by
    unfold balanceWith
    rw [kronOneX_sum, Matrix.sum_mul, sum_smul_kron_one, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, kronOneX_oneKronPsi ψb _ _ _ (b.base.Λ.ψ_left _)]
  have hbalc : balanceWith bundleSort a.base.Λ.bim.r b.base.Λ.bim.l * cvec = cvec := by
    rw [← hU.2.1, hcv]
    show Uc * Ucᴴ * (Uc * (flc * e0)) = Uc * (flc * e0)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ucᴴ, hU.1, Matrix.one_mul]
  have hRange : kronOneX (ψaᴴ * ψa) * Ym = Ym := by
    rw [hψa, a.base.Λ.ψ_source, kronOneX_mul, Matrix.mul_assoc, hYm, ← Matrix.mul_assoc _ Pb, hQpart,
      ← Matrix.mul_assoc, hBpart, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hbalc]
  -- (v) `ψ_X^* ψ_X ⊗ 1 = P^* P`
  have hPP : Paᴴ * Pa = kronOneX (ψaᴴ * ψa) := by
    rw [hPa, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rfl
  have hY : Ym = Paᴴ * (((1 : Matrix Hh Hh ℂ) ⊗ₖ w) *
      Matrix.of fun (p : Hh × (U0).X.Xo) (r : Unit × Hh) =>
        Qh p.1 r.2 * unitObjVec M xfer roots conj keep positive d hpc p.2) := by
    rw [← hkey, ← Matrix.mul_assoc, hPP, hRange]
  -- (vi) the entries
  have e := congrFun (congrFun hY (x, (h, xb))) ((), h₀)
  simp only [hYm, hPb, oneKronPsi, hPa, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply, id,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_zero, star_one, star_ite] at e
  simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  simp only [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The Gram of the lifted cup is the identity** (the normalisation of the printed cup): if the cup `w` of `𝔉₀`
has the Gram `1` on `X`, `∑_{x̄} w(v)(x, x̄) w̄(v)(x', x̄) = δ_{x x'}`, then the lifted cup `c = U f̲ e` has the Gram `1`
on `X̲`, `∑_y c(x, y) c̄(x', y) = δ_{x x'}`. -/
theorem liftedCup_gram
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hfl : IsLiftOf (U0).base (a.juxt b).base w fl)
    (hw : ∀ x₁ x₂ : a.X.Xo, ∑ xb : b.X.Xo, (w *ᵥ unitObjVec M xfer roots conj keep positive d hpc) (x₁, xb) *
      star ((w *ᵥ unitObjVec M xfer roots conj keep positive d hpc) (x₂, xb)) = if x₁ = x₂ then 1 else 0)
    (x x' : a.L) :
    ∑ y, liftedCupCol M xfer roots conj keep positive d hpc a b U fl (x, y) () *
      star (liftedCupCol M xfer roots conj keep positive d hpc a b U fl (x', y) ()) = if x = x' then 1 else 0 := by
  have hQh : Qhᴴ = Qh := (longerHostHyps M xfer roots conj keep positive d bundleSort hpc a.X).hQh
  exact gram_eq_one_of_padding a.base.Λ.ψ b.base.Λ.ψ Qh
    (fun x y => liftedCupCol M xfer roots conj keep positive d hpc a b U fl (x, y) ())
    (fun x₁ xb => (w *ᵥ unitObjVec M xfer roots conj keep positive d hpc) (x₁, xb)) (shore_size_ne_zero M)
    (lift_ptrR_psi hpc a.base) (lift_ptrR_psi hpc b.base) (lift_psi_partial hpc a.base) a.base.Λ.ψ_range
    (by rw [hQh]; exact (isPlace_legs hpc).2.1) hw
    (fun h₀ x h xb => liftedCup_padding M xfer roots conj keep positive d hpc a b hU hfl h₀ x h xb) x x'

/-- **The Gram of the lifted cup is the identity, as a cup beside `𝒩`**: `cupGram (c) = 1` on the coordinates of the
word `[X]`, for the lifted cup `c` of a cup of `𝔉₀` with the Gram `1`. -/
theorem cupGram_liftedCup
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hfl : IsLiftOf (U0).base (a.juxt b).base w fl)
    (hw : ∀ x₁ x₂ : a.X.Xo, ∑ xb : b.X.Xo, (w *ᵥ unitObjVec M xfer roots conj keep positive d hpc) (x₁, xb) *
      star ((w *ᵥ unitObjVec M xfer roots conj keep positive d hpc) (x₂, xb)) = if x₁ = x₂ then 1 else 0) :
    cupGram M xfer roots conj keep positive d hpc (U := [a]) (U' := [b])
      (fun x y => liftedCupCol M xfer roots conj keep positive d hpc a b U fl (x.1, y.1) ()) = 1 := by
  ext ⟨x, u⟩ ⟨x', u'⟩
  have hu : u = u' := Subsingleton.elim _ _
  subst hu
  simp only [cupGram, Matrix.of_apply, Matrix.one_apply]
  change (∑ y : b.L × strType q [], _) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [liftedCup_gram M xfer roots conj keep positive d hpc a b hU hfl hw x x']
  simp only [Prod.mk.injEq, and_true]

/-! ### The closures by the lifted cups preserve the trace -/

section Closure

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- The coordinates of `(W X) Y` are those of `W (X Y)`. -/
def assocWord (W : List LO) (a b : LO) : WL ((W ++ [a]) ++ [b]) ≃ WL (W ++ [a, b]) :=
  Equiv.cast (congrArg (wordL M xfer roots conj keep positive d hpc) (List.append_assoc W [a] [b]))

/-- The coordinates of the lifts of `(W X) Y` are those of `W (X Y)`. -/
def assocLift (W : List LO) (a b : LO) : LL k ((W ++ [a]) ++ [b]) ≃ LL k (W ++ [a, b]) :=
  Equiv.prodCongr (Equiv.refl _) (assocWord M xfer roots conj keep positive d hpc W a b)

theorem cast_wordL_cons (B : LO) {L₁ L₂ : List LO} (h : L₁ = L₂) (z : B.L) (x : WL L₁) :
    cast (congrArg (wordL M xfer roots conj keep positive d hpc) (congrArg (B :: ·) h)) ((z, x) : WL (B :: L₁)) =
      ((z, cast (congrArg (wordL M xfer roots conj keep positive d hpc) h) x) : WL (B :: L₂)) := by
  subst h
  rfl

/-- **The split of `W (X Y)` read through `(W X) Y`.** -/
theorem wordAppend_assocWord (a b : LO) : ∀ (W : List LO) (x : WL ((W ++ [a]) ++ [b])),
    WA W [a, b] (assocWord M xfer roots conj keep positive d hpc W a b x) =
      ((WA W [a] (WA (W ++ [a]) [b] x).1).1, ((WA W [a] (WA (W ++ [a]) [b] x).1).2.1, (WA (W ++ [a]) [b] x).2))
  | [], x => rfl
  | B :: W, ⟨z, x⟩ => by
    have ih := wordAppend_assocWord a b W x
    have e : assocWord M xfer roots conj keep positive d hpc (B :: W) a b (z, x) =
        (z, assocWord M xfer roots conj keep positive d hpc W a b x) :=
      cast_wordL_cons M xfer roots conj keep positive d hpc B (List.append_assoc W [a] [b]) z x
    rw [e, show WA ((B :: W) ++ [a]) [b] (z, x) = ((z, (WA (W ++ [a]) [b] x).1), (WA (W ++ [a]) [b] x).2) from rfl,
      show WA (B :: W) [a, b] (z, assocWord M xfer roots conj keep positive d hpc W a b x) =
        ((z, (WA W [a, b] (assocWord M xfer roots conj keep positive d hpc W a b x)).1),
          (WA W [a, b] (assocWord M xfer roots conj keep positive d hpc W a b x)).2) from rfl, ih]
    rfl

/-- `1_W ⊗_𝒩 (1_𝒩 ⊗ T) = 1_𝒩 ⊗ (1_W ⊗ T)`: a map beside the identity of `𝒩`, carried past a word. -/
theorem liftWordProd_one_beside_kron (W : List LO) {V V' : List LO} (T : Matrix (WL V') (WL V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL k W) (LL k W) ℂ)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (((1 : Matrix (WL W) (WL W) ℂ) ⊗ₖ T).submatrix (WA W V') (WA W V)) := by
  unfold liftWordProd
  have hu := (R.carrierPass_unitary (liftWordCarrier M xfer roots conj keep positive d lxfer hpc W)).1
  rw [carriedPast_kron]
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul, hu]
  ext ⟨κ, ω⟩ ⟨κ', ω'⟩
  simp only [liftAppend, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
    ite_and]
  split_ifs <;> simp

theorem trace_submatrix_self {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X X ℂ) (g : Y ≃ X) :
    Matrix.trace (A.submatrix g g) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv g _ _ (fun _ => rfl)

theorem trace_kron_one_mul {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : Matrix X X ℂ) (Z : Matrix (X × Y) (X × Y) ℂ) :
    Matrix.trace ((f ⊗ₖ (1 : Matrix Y Y ℂ)) * Z) = Matrix.trace (f * ptrR Z) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ptrR, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- **(R) The closure of a letter from the right by a cup with the Gram `1` preserves the trace**: for a cup
`c` of `X̲ ⊗ Y̲` with `∑_y c(x, y) c̄(x', y) = δ_{x x'}`, every word `W` and every map `f` of the lifts of `W X`,
`tr ((1_W ⊗_𝒩 c^*)(f ⊗_𝒩 1_Y)(1_W ⊗_𝒩 c)) = tr f`, the coordinates of `(W X) Y` read as those of `W (X Y)`. -/
theorem trace_rightCupClosure (a b : LO) (c : Matrix (a.L × b.L) Unit ℂ)
    (hG : ∀ x x' : a.L, ∑ y, c (x, y) () * star (c (x', y) ()) = if x = x' then 1 else 0) (W : List LO)
    (f : Matrix (LL k (W ++ [a])) (LL k (W ++ [a])) ℂ) :
    Matrix.trace (liftWordProd M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL k W) (LL k W) ℂ)
        (liftCoev M xfer roots conj keep positive d hpc a b c)ᴴ *
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R f (1 : Matrix (LL k [b]) (LL k [b]) ℂ)).submatrix
        (assocLift M xfer roots conj keep positive d hpc W a b).symm
        (assocLift M xfer roots conj keep positive d hpc W a b).symm *
      liftWordProd M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL k W) (LL k W) ℂ)
        (liftCoev M xfer roots conj keep positive d hpc a b c)) = Matrix.trace f := by
  set X := pairVec M xfer roots conj keep positive d hpc a b c with hX
  set e := assocLift M xfer roots conj keep positive d hpc W a b with he
  set la := liftAppend M xfer roots conj keep positive d hpc (k := k) (W ++ [a]) [b] with hla
  have hA : (liftCoev M xfer roots conj keep positive d hpc a b c)ᴴ = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Xᴴ := by
    rw [liftCoev, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hA, liftCoev, liftWordProd_one_beside_kron, liftWordProd_one_beside_kron, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, liftWordProd_one_right]
  set Y : Matrix (LL k (W ++ [a, b])) (LL k (W ++ [a, b])) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
    (((1 : Matrix (WL W) (WL W) ℂ) ⊗ₖ (X * Xᴴ)).submatrix (WA W [a, b]) (WA W [a, b])) with hY
  set Z := (Y.submatrix e e).submatrix la.symm la.symm with hZ
  have hYZ : Y = (Z.submatrix la la).submatrix e.symm e.symm := by
    ext i j
    simp only [hZ, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hYZ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, trace_submatrix_self, trace_submatrix_self,
    trace_kron_one_mul]
  have hZ1 : ptrR Z = 1 := by
    ext ⟨κ, ω⟩ ⟨κ', ω'⟩
    simp only [ptrR, Matrix.of_apply, hZ, hY, he, hla, Matrix.submatrix_apply, assocLift, liftAppend,
      Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_apply,
      Equiv.symm_symm, Equiv.coe_refl, Equiv.refl_symm, Prod.map_apply, id, wordAppend_assocWord,
      Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hX, pairVec]
    set s₁ := WA W [a] ω with hs₁
    set s₂ := WA W [a] ω' with hs₂
    have hω : ω = ω' ↔ (s₁.1 = s₂.1 ∧ s₁.2.1 = s₂.2.1) := by
      rw [← (WA W [a]).injective.eq_iff, ← hs₁, ← hs₂, Prod.ext_iff, Prod.ext_iff]
      simp [Subsingleton.elim s₁.2.2 s₂.2.2]
    change (∑ y : b.L × strType q [], _) = _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, ← Finset.mul_sum, Prod.mk.injEq, hω]
    trans (if κ = κ' then (1 : ℂ) else 0) * ((if s₁.1 = s₂.1 then (1 : ℂ) else 0) *
      (if s₁.2.1 = s₂.2.1 then (1 : ℂ) else 0))
    · rw [← hG s₁.2.1 s₂.2.1, Finset.mul_sum, Finset.mul_sum]
    by_cases h1 : κ = κ' <;> by_cases h2 : s₁.1 = s₂.1 <;> by_cases h3 : s₁.2.1 = s₂.2.1 <;> simp [h1, h2, h3]
  rw [hZ1, Matrix.mul_one]

/-- `f ⊗_𝒩 1 = f ⊗ 1` for a map `f` between two words. -/
theorem liftWordProd_one_right_rect {U U' V : List LO} (f : Matrix (LL k U') (LL k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f (1 : Matrix (LL k V) (LL k V) ℂ) =
      (f ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix (liftAppend M xfer roots conj keep positive d hpc U' V)
        (liftAppend M xfer roots conj keep positive d hpc U V) := by
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one]

/-- **A cup passed by `𝒩`, read on the passages of its two letters**: for a map `c` of the carriers from the empty word
into `[Y, X]`, `∑_β ∑_x' P_X((x₁, κ₂), (β, x')) ∑_y' P_Y((y₁, β), (κ₀, y')) c(y', x') = δ_{κ₂ κ₀} c(y₁, x₁)`. -/
theorem liftCup_passed_entries (a b : LO) (c : Matrix (b.L × a.L) Unit ℂ)
    (hc : FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b, a])
      (pairVec M xfer roots conj keep positive d hpc b a c)) :
    ∀ y₁ x₁ κ₂ κ₀, ∑ β, ∑ x', R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) a)
        (x₁, κ₂) (β, x') * ∑ y', R.carrierPass (bundleJointCarrier lxfer
          (partCFamily M xfer roots conj keep positive d hpc) b) (y₁, β) (κ₀, y') * c (y', x') () =
      if κ₂ = κ₀ then c (y₁, x₁) () else 0 := by
  set X := pairVec M xfer roots conj keep positive d hpc b a c with hX
  set Pb := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) b) with hPb
  set Pa := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) a) with hPa
  have hhom := carrierPass_mul_of_hom R hc
  rw [show R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b, a]) =
      passComp Pb (passComp Pa (passNil (k := k))) by
    rw [← liftWordCarrier_nil_pass M xfer roots conj keep positive d lxfer hpc R,
      ← wordPass_cons M xfer roots conj keep positive d lxfer hpc R a [],
      ← wordPass_cons M xfer roots conj keep positive d lxfer hpc R b [a]],
    liftWordCarrier_nil_pass M xfer roots conj keep positive d lxfer hpc R] at hhom
  intro y₁ x₁ κ₂ κ₀
  have e := congrFun (congrFun hhom ((y₁, (x₁, ())), κ₂)) (κ₀, ())
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passComp, passNil, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, hX, pairVec, Fintype.sum_unique, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  have e' : ∑ y', ∑ x', ∑ β, Pb (y₁, β) (κ₀, y') * Pa (x₁, κ₂) (β, x') * c (y', x') () =
      if κ₂ = κ₀ then c (y₁, x₁) () else 0 := by
    rw [← e, Finset.sum_eq_single κ₀ (fun b _ hb => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => if_neg hb) (by simp)]
    simp only [if_pos rfl, Finset.sum_mul, ite_true]
  rw [← e']
  calc ∑ β, ∑ x', Pa (x₁, κ₂) (β, x') * ∑ y', Pb (y₁, β) (κ₀, y') * c (y', x') ()
      = ∑ β, ∑ x', ∑ y', Pb (y₁, β) (κ₀, y') * Pa (x₁, κ₂) (β, x') * c (y', x') () := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ β, ∑ y', ∑ x', Pb (y₁, β) (κ₀, y') * Pa (x₁, κ₂) (β, x') * c (y', x') () :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y', ∑ β, ∑ x', Pb (y₁, β) (κ₀, y') * Pa (x₁, κ₂) (β, x') * c (y', x') () := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **(L) The closure of a letter from the left by a cap with the Gram `1` preserves the trace**: for a cup `c'` of
`Y̲ ⊗ X̲` passed by `𝒩` (a map of the carriers from the empty word into `[Y, X]`) with `∑_y c'(y, x) c̄'(y, x') =
δ_{x x'}`, every word `W` and every map `f` of the lifts of `X W`,
`tr ((c'^* ⊗_𝒩 1_W)(1_Y ⊗_𝒩 f)(c' ⊗_𝒩 1_W)) = tr f`. -/
theorem trace_leftCupClosure (a b : LO) (c : Matrix (b.L × a.L) Unit ℂ)
    (hc : FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b, a])
      (pairVec M xfer roots conj keep positive d hpc b a c))
    (hG : ∀ x x' : a.L, ∑ y, c (y, x) () * star (c (y, x') ()) = if x = x' then 1 else 0) (W : List LO)
    (f : Matrix (LL k ([a] ++ W)) (LL k ([a] ++ W)) ℂ) :
    Matrix.trace (liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (liftEv M xfer roots conj keep positive d hpc a b c) (1 : Matrix (LL k W) (LL k W) ℂ) *
      @id (Matrix (LL k ([b, a] ++ W)) (LL k ([b, a] ++ W)) ℂ)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b]) (U' := [b]) (V := [a] ++ W)
          (V' := [a] ++ W) (1 : Matrix (LL k [b]) (LL k [b]) ℂ) f) *
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (liftEv M xfer roots conj keep positive d hpc a b c)ᴴ (1 : Matrix (LL k W) (LL k W) ℂ)) =
      Matrix.trace f := by
  set X := pairVec M xfer roots conj keep positive d hpc b a c with hX
  simp only [id]
  set Bm : Matrix (LL k ([b, a] ++ W)) (LL k ([b, a] ++ W)) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b]) (U' := [b]) (V := [a] ++ W)
      (V' := [a] ++ W) (1 : Matrix (LL k [b]) (LL k [b]) ℂ) f with hBm
  set Am := liftWordProd M xfer roots conj keep positive d lxfer hpc R
    (liftEv M xfer roots conj keep positive d hpc a b c) (1 : Matrix (LL k W) (LL k W) ℂ) with hAm
  set Cm := liftWordProd M xfer roots conj keep positive d lxfer hpc R
    (liftEv M xfer roots conj keep positive d hpc a b c)ᴴ (1 : Matrix (LL k W) (LL k W) ℂ) with hCm
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  have hCA : Cm * Am = (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X * Xᴴ)) ⊗ₖ (1 : Matrix (WL W) (WL W) ℂ)).submatrix
      (liftAppend M xfer roots conj keep positive d hpc [b, a] W)
      (liftAppend M xfer roots conj keep positive d hpc [b, a] W) := by
    rw [hCm, hAm, liftEv, Matrix.conjTranspose_conjTranspose]
    rw [liftWordProd_one_right_rect, liftWordProd_one_right_rect, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hCA]
  have htr : ∀ {Y Z : Type} [Fintype Y] [Fintype Z] (A : Matrix Z Z ℂ) (B : Matrix Y Y ℂ) (g : Y ≃ Z),
      Matrix.trace (A.submatrix g g * B) = Matrix.trace (A * B.submatrix g.symm g.symm) := by
    intro Y Z _ _ A B g
    rw [show A.submatrix g g * B = (A * B.submatrix g.symm g.symm).submatrix g g by
      rw [← Matrix.submatrix_mul_equiv _ _ _ g]; simp, trace_submatrix_self]
  rw [hBm]
  unfold liftWordProd
  rw [Matrix.one_kronecker_one, Matrix.one_mul, carriedPast_eq_passOver]
  set l₁ := liftAppend M xfer roots conj keep positive d hpc (k := k) [b] ([a] ++ W) with hl₁
  set Qc : Matrix (LL k ([b] ++ ([a] ++ W))) (LL k ([b] ++ ([a] ++ W))) ℂ :=
    (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X * Xᴴ)) ⊗ₖ (1 : Matrix (WL W) (WL W) ℂ)).submatrix
      (liftAppend M xfer roots conj keep positive d hpc [b, a] W)
      (liftAppend M xfer roots conj keep positive d hpc [b, a] W) with hQc
  show Matrix.trace ((passOver (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b])) f).submatrix
    l₁ l₁ * Qc) = _
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, passOver_apply,
    Matrix.submatrix_apply, liftAppend, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Equiv.symm_symm, Equiv.coe_refl, Equiv.refl_symm, Prod.map_apply, id, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hR₁ : R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b]) =
      passComp (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) b))
        (passNil (k := k)) := by
    rw [← liftWordCarrier_nil_pass M xfer roots conj keep positive d lxfer hpc R]
    exact wordPass_cons M xfer roots conj keep positive d lxfer hpc R b []
  have hQ : ∀ (κ' : Fin k) (Y' : WL [b]) (t' : WL ([a] ++ W)) (κ : Fin k) (Y : WL [b]) (t : WL ([a] ++ W)),
      Qc (l₁.symm ((κ', Y'), t')) (l₁.symm ((κ, Y), t)) =
        (if κ' = κ then 1 else 0) * (c (Y'.1, t'.1) () * star (c (Y.1, t.1) ())) * (if t'.2 = t.2 then 1 else 0) := by
    intro κ' Y' t' κ Y t
    have hwa : ∀ (Y : WL [b]) (t : WL ([a] ++ W)),
        WA [b, a] W ((WA [b] ([a] ++ W)).symm (Y, t)) = ((Y.1, (t.1, ())), t.2) := by
      rintro ⟨y, ⟨⟩⟩ ⟨x, w⟩
      rfl
    simp only [hQc, hl₁, hwa, Fintype.sum_unique, Matrix.submatrix_apply, liftAppend, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Equiv.symm_symm, Equiv.coe_refl, Equiv.refl_symm, Prod.map_apply,
      id, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, hX, pairVec, Matrix.of_apply]
  simp only [hQ, hR₁, passComp, passNil, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set Pb := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) b) with hPb
  set Pa := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) a) with hPa
  have hPa1 : Paᴴ * Pa = 1 := (R.carrierPass_unitary _).1
  have hH := liftCup_passed_entries M xfer roots conj keep positive d lxfer hpc R a b c hc
  exact left_closure_trace (Un := strType q []) Pb Pa c f hPa1 hH hG

theorem trace_submatrix_mul_eq {Y Z : Type} [Fintype Y] [Fintype Z] (A : Matrix Z Z ℂ) (B : Matrix Y Y ℂ)
    (g : Y ≃ Z) : Matrix.trace (A.submatrix g g * B) = Matrix.trace (A * B.submatrix g.symm g.symm) := by
  rw [show A.submatrix g g * B = (A * B.submatrix g.symm g.symm).submatrix g g by
    rw [← Matrix.submatrix_mul_equiv _ _ _ g]; simp, trace_submatrix_self]

/-- **(R) for one letter**: for a cup `c` of `X̲ ⊗ Y̲` with the Gram `1`, `tr (c^* (f ⊗_𝒩 1_Y) c) = tr f` for every
map `f` of the lifts of `[X]`. -/
theorem trace_rightCupClosure_one (a b : LO) (c : Matrix (a.L × b.L) Unit ℂ)
    (hG : ∀ x x' : a.L, ∑ y, c (x, y) () * star (c (x', y) ()) = if x = x' then 1 else 0)
    (f : Matrix (LL k [a]) (LL k [a]) ℂ) :
    Matrix.trace (@HMul.hMul (Matrix (LL k []) (LL k ([a] ++ [b])) ℂ) (Matrix (LL k ([a] ++ [b])) (LL k []) ℂ)
      (Matrix (LL k []) (LL k []) ℂ) _
      (@HMul.hMul (Matrix (LL k []) (LL k ([a] ++ [b])) ℂ) (Matrix (LL k ([a] ++ [b])) (LL k ([a] ++ [b])) ℂ)
        (Matrix (LL k []) (LL k ([a] ++ [b])) ℂ) _
        (liftCoev M xfer roots conj keep positive d hpc a b c)ᴴ
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [b]) (V' := [b]) f
          (1 : Matrix (LL k [b]) (LL k [b]) ℂ)))
      (liftCoev M xfer roots conj keep positive d hpc a b c)) = Matrix.trace f := by
  set X := pairVec M xfer roots conj keep positive d hpc a b c with hX
  set la := liftAppend M xfer roots conj keep positive d hpc (k := k) [a] [b] with hla
  set Bm : Matrix (LL k [a, b]) (LL k [a, b]) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [b]) (V' := [b]) f
      (1 : Matrix (LL k [b]) (LL k [b]) ℂ) with hBm
  set Am := liftCoev M xfer roots conj keep positive d hpc a b c with hAm
  show Matrix.trace (Amᴴ * Bm * Am) = _
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  have hAA : Am * Amᴴ = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X * Xᴴ) := by
    rw [hAm, liftCoev, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  rw [hAA]
  set Qc : Matrix (LL k ([a] ++ [b])) (LL k ([a] ++ [b])) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X * Xᴴ) with hQc
  show Matrix.trace ((liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [b])
    (V' := [b]) f (1 : Matrix (LL k [b]) (LL k [b]) ℂ)) * Qc) = _
  rw [liftWordProd_one_right, trace_submatrix_mul_eq, trace_kron_one_mul]
  have hZ1 : ptrR (Qc.submatrix la.symm la.symm) = 1 := by
    ext ⟨κ, x, u⟩ ⟨κ', x', u'⟩
    have hu : u = u' := Subsingleton.elim _ _
    subst hu
    have hw : ∀ (x : a.L) (y : WL [b]), (WA [a] [b]).symm ((x, u), y) = ((x, y) : WL [a, b]) := fun _ _ => rfl
    simp only [ptrR, Matrix.of_apply, hQc, hla, Matrix.submatrix_apply, liftAppend, Equiv.symm_trans_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Equiv.symm_symm, Equiv.coe_refl,
      Equiv.refl_symm, Prod.map_apply, id, hw, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hX, pairVec, Fintype.sum_unique]
    change (∑ y : b.L × strType q [], _) = _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Prod.mk.injEq, and_true]
    trans (if κ = κ' then (1 : ℂ) else 0) * (if x = x' then (1 : ℂ) else 0)
    · rw [← hG x x', Finset.mul_sum]
    by_cases h1 : κ = κ'
    · subst h1
      by_cases h2 : x = x'
      · subst h2; simp
      · rw [if_neg (fun h => h2 (congrArg (fun p : WL [a] => p.1) (congrArg Prod.snd h)))]
        simp [h2]
    · rw [if_neg (fun h => h1 (congrArg Prod.fst h))]
      simp [h1]
  rw [hZ1, Matrix.mul_one]

/-- **(L) for one letter**: for a cup `c'` of `Y̲ ⊗ X̲` passed by `𝒩` with `∑_y c'(y, x) c̄'(y, x') = δ_{x x'}`,
`tr (c'^* (1_Y ⊗_𝒩 f) c') = tr f` for every map `f` of the lifts of `[X]`. -/
theorem trace_leftCupClosure_one (a b : LO) (c : Matrix (b.L × a.L) Unit ℂ)
    (hc : FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b, a])
      (pairVec M xfer roots conj keep positive d hpc b a c))
    (hG : ∀ x x' : a.L, ∑ y, c (y, x) () * star (c (y, x') ()) = if x = x' then 1 else 0)
    (f : Matrix (LL k [a]) (LL k [a]) ℂ) :
    Matrix.trace (@HMul.hMul (Matrix (LL k []) (LL k ([b] ++ [a])) ℂ) (Matrix (LL k ([b] ++ [a])) (LL k []) ℂ)
      (Matrix (LL k []) (LL k []) ℂ) _
      (@HMul.hMul (Matrix (LL k []) (LL k ([b] ++ [a])) ℂ) (Matrix (LL k ([b] ++ [a])) (LL k ([b] ++ [a])) ℂ)
        (Matrix (LL k []) (LL k ([b] ++ [a])) ℂ) _
        (liftEv M xfer roots conj keep positive d hpc a b c)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b]) (U' := [b]) (V := [a]) (V' := [a])
          (1 : Matrix (LL k [b]) (LL k [b]) ℂ) f))
      (liftEv M xfer roots conj keep positive d hpc a b c)ᴴ) = Matrix.trace f := by
  set X := pairVec M xfer roots conj keep positive d hpc b a c with hX
  set Bm : Matrix (LL k [b, a]) (LL k [b, a]) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b]) (U' := [b]) (V := [a]) (V' := [a])
      (1 : Matrix (LL k [b]) (LL k [b]) ℂ) f with hBm
  set Am := liftEv M xfer roots conj keep positive d hpc a b c with hAm
  show Matrix.trace (Am * Bm * Amᴴ) = _
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  have hCA : Amᴴ * Am = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X * Xᴴ) := by
    rw [hAm, liftEv, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hCA, hBm]
  unfold liftWordProd
  rw [Matrix.one_kronecker_one, Matrix.one_mul, carriedPast_eq_passOver]
  set l₁ := liftAppend M xfer roots conj keep positive d hpc (k := k) [b] [a] with hl₁
  set Qc : Matrix (LL k ([b] ++ [a])) (LL k ([b] ++ [a])) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X * Xᴴ) with hQc
  show Matrix.trace ((passOver (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b])) f).submatrix
    l₁ l₁ * Qc) = _
  rw [trace_submatrix_mul_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, passOver_apply,
    Matrix.submatrix_apply]
  have hR₁ : R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [b]) =
      passComp (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) b))
        (passNil (k := k)) := by
    rw [← liftWordCarrier_nil_pass M xfer roots conj keep positive d lxfer hpc R]
    exact wordPass_cons M xfer roots conj keep positive d lxfer hpc R b []
  have hQ : ∀ (κ' : Fin k) (Y' : WL [b]) (t' : WL [a]) (κ : Fin k) (Y : WL [b]) (t : WL [a]),
      Qc (l₁.symm ((κ', Y'), t')) (l₁.symm ((κ, Y), t)) =
        if t'.2 = t.2 then (if κ' = κ then 1 else 0) * (c (Y'.1, t'.1) () * star (c (Y.1, t.1) ())) else 0 := by
    intro κ' Y' t' κ Y t
    obtain ⟨y', ⟨⟩⟩ := Y'
    obtain ⟨y, ⟨⟩⟩ := Y
    obtain ⟨x', u'⟩ := t'
    obtain ⟨x, u⟩ := t
    have hu : u = u' := Subsingleton.elim _ _
    subst hu
    simp only [ite_true]
    change ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X * Xᴴ)) (κ', (y', (x', u))) (κ, (y, (x, u))) = _
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hX,
      pairVec, Matrix.of_apply, Fintype.sum_unique]
  simp only [hQ, hR₁, passComp, passNil, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set Pb := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) b) with hPb
  set Pa := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) a) with hPa
  have hPa1 : Paᴴ * Pa = 1 := (R.carrierPass_unitary _).1
  have hH := liftCup_passed_entries M xfer roots conj keep positive d lxfer hpc R a b c hc
  exact left_closure_trace (Un := strType q []) (Wt := strType q []) Pb Pa c f hPa1 hH hG

end Closure

/-! ### The printed cups of the letters of the generating wire -/

section GenLetters

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "GB" => genBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "gc" => genCupCol M xfer roots conj keep positive d hpc

variable (b : Bool)

/-- The unit object of `𝔉₀` lives on a point. -/
instance unitObjXo_unique : Unique (U0).X.Xo := inferInstanceAs (Unique (stringWire d []))

theorem unitObjVec_eq : unitObjVec M xfer roots conj keep positive d hpc = fun _ => 1 := by
  funext u
  have hu : u = default := Subsingleton.elim _ _
  subst hu
  simp [unitObjVec, unitBundle, unitRange, Matrix.mulVec, dotProduct]

/-- **The normalisation of the printed cup of a letter of the generating wire**: the lifted cup `c = U f̲ e` of the
letter `X̲_b` has the Gram `1` on its first factor, `∑_y c(x, y) c̄(x', y) = δ_{x x'}`. -/
theorem genCupCol_gram (x x' : (GB b).L) :
    ∑ y, gc b (x, y) () * star (gc b (x', y) ()) = if x = x' then 1 else 0 := by
  refine liftedCup_gram M xfer roots conj keep positive d hpc (GB b) (GB b)
    (genCupU_spec M xfer roots conj keep positive d hpc b) (genCupFl_spec M xfer roots conj keep positive d hpc b)
    (fun x₁ x₂ => ?_) x x'
  rw [unitObjVec_eq]
  have e := genCup_gram M xfer roots conj keep positive d hpc b x₁ x₂
  refine Eq.trans (Finset.sum_congr rfl fun xb _ => ?_) e
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [Fintype.sum_unique, Fintype.sum_unique]
  rfl

/-- **`cupGram = 1` for the printed cup of a letter of the generating wire.** -/
theorem cupGram_genCupCol :
    cupGram M xfer roots conj keep positive d hpc (U := [GB b]) (U' := [GB b]) (fun x y => gc b (x.1, y.1) ()) = 1 := by
  ext ⟨x, u⟩ ⟨x', u'⟩
  have hu : u = u' := Subsingleton.elim _ _
  subst hu
  simp only [cupGram, Matrix.of_apply, Matrix.one_apply]
  change (∑ y : (GB b).L × strType q [], _) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [genCupCol_gram M xfer roots conj keep positive d hpc b x x']
  simp only [Prod.mk.injEq, and_true]

/-- **The printed cup of a letter has the Gram `1` on its second factor too**: the matrix of `c` is square, so
`C C^* = 1` gives `C^* C = 1`, `∑_y c(y, x) c̄(y, x') = δ_{x x'}`. -/
theorem genCupCol_gram_second (x x' : (GB b).L) :
    ∑ y, gc b (y, x) () * star (gc b (y, x') ()) = if x = x' then 1 else 0 :=
  gram_second_of_gram (fun x y => gc b (x, y) ()) (genCupCol_gram M xfer roots conj keep positive d hpc b) x x'

include lxfer in
/-- **The printed cup of a letter is a map of the carriers** from the empty word into `[X̲_b, X̲_b]`. -/
theorem genCupCol_hom :
    FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [GB b, GB b])
      (pairVec M xfer roots conj keep positive d hpc (GB b) (GB b) (gc b)) :=
  liftedCup_hom M xfer roots conj keep positive d lxfer hpc (GB b) (GB b)
    (genCupU_spec M xfer roots conj keep positive d hpc b) (f0Map_genCup M xfer roots conj keep positive d hpc b)
    (genCupFl_spec M xfer roots conj keep positive d hpc b)

end GenLetters

/-! ### The closures at a cut, for the printed cups of the letters -/

section CutClosures

open SymPlGH.Evaluation.Odd.Codes SignedCoordsAt

set_option quotPrecheck false in
set_option hygiene false in
local notation "GB" => genBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "gc" => genCupCol M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k) (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)

/-- **The maps of the calculus at a cut absorb the cut and commute with the two actions**: for a map `f` of a word
`U` at the cut `e`, `L_e f = f = f L_e`, and `f` commutes with the left and the right actions of `𝒩`. -/
theorem cutMap_props {U : List LO} {f : Matrix (LL k U) (LL k U) ℂ}
    (hf : f ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E.e).maps U U) :
    Lf U E.e * f = f ∧ f * Lf U E.e = f ∧ (∀ z, f * Lf U z = Lf U z * f) ∧ (∀ w, f * Rt U w = Rt U w * f) := by
  have hLL := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R E.central.2.1 U
  refine Submodule.span_induction (p := fun f _ => Lf U E.e * f = f ∧ f * Lf U E.e = f ∧
    (∀ z, f * Lf U z = Lf U z * f) ∧ (∀ w, f * Rt U w = Rt U w * f)) ?_ ?_ ?_ ?_ hf
  · rintro x ⟨g, hg, rfl⟩
    have hgL := hg.2.1 E.e
    refine ⟨by rw [← Matrix.mul_assoc, hLL], by rw [Matrix.mul_assoc, hgL, ← Matrix.mul_assoc, hLL], fun z => ?_,
      fun w => ?_⟩
    · rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc,
        wordLeft_cut_comm' M xfer roots conj keep positive d lxfer hpc R E.central.1, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hg.2.2.1 w, ← Matrix.mul_assoc,
        wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U E.e w, Matrix.mul_assoc]
  · simp
  · rintro x y - - ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨by rw [Matrix.mul_add, h1, k1], by rw [Matrix.add_mul, h2, k2], fun z => ?_, fun w => ?_⟩
    · rw [Matrix.add_mul, Matrix.mul_add, h3, k3]
    · rw [Matrix.add_mul, Matrix.mul_add, h4, k4]
  · rintro a x - ⟨h1, h2, h3, h4⟩
    refine ⟨by rw [Matrix.mul_smul, h1], by rw [Matrix.smul_mul, h2], fun z => ?_, fun w => ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, h3]
    · rw [Matrix.smul_mul, Matrix.mul_smul, h4]

/-- **(R) at the cut, for a letter of the generating wire**: for a map `f` of the lift `X̲_b` at the cut `e`,
`tr ((L_e coev_b)^* (f ⊗_𝒩 L_e) (L_e coev_b)) = tr f`, `coev_b` the printed lifted cup of the letter. -/
theorem trace_rightCutClosure_gen (b : Bool) (f : Matrix (LL k [GB b]) (LL k [GB b]) ℂ)
    (hf : f ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E.e).maps [GB b] [GB b]) :
    Matrix.trace (@HMul.hMul (Matrix (LL k []) (LL k ([GB b] ++ [GB b])) ℂ)
      (Matrix (LL k ([GB b] ++ [GB b])) (LL k []) ℂ) (Matrix (LL k []) (LL k []) ℂ) _
      (@HMul.hMul (Matrix (LL k []) (LL k ([GB b] ++ [GB b])) ℂ)
        (Matrix (LL k ([GB b] ++ [GB b])) (LL k ([GB b] ++ [GB b])) ℂ) (Matrix (LL k []) (LL k ([GB b] ++ [GB b])) ℂ) _
        (Lf [GB b, GB b] E.e * genCoev M xfer roots conj keep positive d hpc b)ᴴ
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b])
          (V' := [GB b]) f (Lf [GB b] E.e)))
      (Lf [GB b, GB b] E.e * genCoev M xfer roots conj keep positive d hpc b)) = Matrix.trace f := by
  obtain ⟨hf1, hf2, hfl, hfr⟩ := cutMap_props M xfer roots conj keep positive d lxfer hpc hper R E hf
  set Lc : Matrix (LL k [GB b, GB b]) (LL k [GB b, GB b]) ℂ := Lf [GB b, GB b] E.e with hLc
  set Cv := genCoev M xfer roots conj keep positive d hpc (k := k) b with hCv
  set Bm : Matrix (LL k [GB b, GB b]) (LL k [GB b, GB b]) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b])
      (V' := [GB b]) f 1 with hBm
  set Bm' : Matrix (LL k [GB b, GB b]) (LL k [GB b, GB b]) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b])
      (V' := [GB b]) f (Lf [GB b] E.e) with hBm'
  show Matrix.trace ((Lc * Cv)ᴴ * Bm' * (Lc * Cv)) = _
  have hLa : Lc = liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b])
      (V := [GB b]) (V' := [GB b]) (Lf [GB b] E.e) 1 :=
    wordLeft_append M xfer roots conj keep positive d lxfer hpc R [GB b] [GB b] E.e
  have h1 : Bm' = Bm * Lc :=
    liftWordProd_wordLeft_right M xfer roots conj keep positive d lxfer hpc R E.alike f [GB b]
  have h2 : Lc * Bm = Bm := by
    rw [hLa, hBm, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R (Lf [GB b] E.e) f 1 1 hfr
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one]), hf1, Matrix.one_mul]
  have h3 : Bm * Lc = Bm := by
    rw [hLa, hBm, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f (Lf [GB b] E.e) 1 1
      (fun w => wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R [GB b] E.e w)
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one]), hf2, Matrix.one_mul]
  have hLL : Lc * Lc = Lc := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R E.central.2.1 _
  have hLh : Lcᴴ = Lc := SignedCoordsAt.wordLeft_cut_herm M xfer roots conj keep positive d lxfer hpc R E _
  rw [h1, Matrix.conjTranspose_mul, hLh,
    show Cvᴴ * Lc * (Bm * Lc) * (Lc * Cv) = Cvᴴ * (Lc * (Bm * (Lc * Lc))) * Cv by simp only [Matrix.mul_assoc],
    hLL, h3, h2]
  exact trace_rightCupClosure_one M xfer roots conj keep positive d lxfer hpc R (GB b) (GB b) (gc b)
    (genCupCol_gram M xfer roots conj keep positive d hpc b) f

/-- **(L) for one letter at the cut, for a letter of the generating wire**: for a map `f` of the lift `X̲_b` at the
cut `e`, `tr ((L_e ev_b)(L_e ⊗_𝒩 f)(L_e ev_b)^*) = tr f`, `ev_b` the printed lifted cap of the letter. -/
theorem trace_leftCutClosure_one_gen (b : Bool) (f : Matrix (LL k [GB b]) (LL k [GB b]) ℂ)
    (hf : f ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E.e).maps [GB b] [GB b]) :
    Matrix.trace (@HMul.hMul (Matrix (LL k []) (LL k ([GB b] ++ [GB b])) ℂ)
      (Matrix (LL k ([GB b] ++ [GB b])) (LL k []) ℂ) (Matrix (LL k []) (LL k []) ℂ) _
      (@HMul.hMul (Matrix (LL k []) (LL k ([GB b] ++ [GB b])) ℂ)
        (Matrix (LL k ([GB b] ++ [GB b])) (LL k ([GB b] ++ [GB b])) ℂ) (Matrix (LL k []) (LL k ([GB b] ++ [GB b])) ℂ) _
        (Lf [] E.e * genEv M xfer roots conj keep positive d hpc b)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b])
          (V' := [GB b]) (Lf [GB b] E.e) f))
      (Lf [] E.e * genEv M xfer roots conj keep positive d hpc b)ᴴ) = Matrix.trace f := by
  obtain ⟨hf1, hf2, hfl, hfr⟩ := cutMap_props M xfer roots conj keep positive d lxfer hpc hper R E hf
  set L2 : Matrix (LL k [GB b, GB b]) (LL k [GB b, GB b]) ℂ := Lf [GB b, GB b] E.e with hL2
  set L0 : Matrix (LL k []) (LL k []) ℂ := Lf [] E.e with hL0
  set Ev := genEv M xfer roots conj keep positive d hpc (k := k) b with hEv
  set Bm : Matrix (LL k [GB b, GB b]) (LL k [GB b, GB b]) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b])
      (V' := [GB b]) 1 f with hBm
  set Bm' : Matrix (LL k [GB b, GB b]) (LL k [GB b, GB b]) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b])
      (V' := [GB b]) (Lf [GB b] E.e) f with hBm'
  show Matrix.trace (L0 * Ev * Bm' * (L0 * Ev)ᴴ) = _
  have hLa : L2 = liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b])
      (V := [GB b]) (V' := [GB b]) 1 (Lf [GB b] E.e) :=
    (liftWordProd_one_wordLeft M xfer roots conj keep positive d lxfer hpc R E.alike [GB b] [GB b]).symm
  have h1 : Bm' = Bm * L2 :=
    liftWordProd_wordLeft_left M xfer roots conj keep positive d lxfer hpc R [GB b] f hfl
  have h3 : Bm * L2 = Bm := by
    rw [hLa, hBm, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R 1 1 f (Lf [GB b] E.e)
      (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hfl, hf2, Matrix.one_mul]
  have hE : Ev * L2 = L0 * Ev :=
    (genEv_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper).2.1 E.e
  have hL0 : L0 * L0 = L0 := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R E.central.2.1 _
  have hL0h : L0ᴴ = L0 := SignedCoordsAt.wordLeft_cut_herm M xfer roots conj keep positive d lxfer hpc R E _
  have hL2h : L2ᴴ = L2 := SignedCoordsAt.wordLeft_cut_herm M xfer roots conj keep positive d lxfer hpc R E _
  have hA : (L0 * Ev)ᴴ * L0 = (L0 * Ev)ᴴ := by
    rw [← hL0h, ← Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hL0h, hL0]
  have hB : (L0 * Ev)ᴴ = L2 * Evᴴ := by rw [← hE, Matrix.conjTranspose_mul, hL2h]
  have hL2 : L2 * L2 = L2 := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R E.central.2.1 _
  rw [h1, Matrix.mul_assoc (L0 * Ev), Matrix.mul_assoc L0, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [hA, hB, ← Matrix.mul_assoc L2 L2, hL2, ← Matrix.mul_assoc Bm L2, h3, ← Matrix.mul_assoc]
  exact trace_leftCupClosure_one M xfer roots conj keep positive d lxfer hpc R (GB b) (GB b) (gc b)
    (genCupCol_hom M xfer roots conj keep positive d lxfer hpc b)
    (genCupCol_gram_second M xfer roots conj keep positive d hpc b) f

/-- **(L) at the cut, for a letter of the generating wire and every word**: for a map `f` of the lifts of `X̲_b W`
at the cut `e`, `tr ((L_e ev_b ⊗_𝒩 L_e)(L_e ⊗_𝒩 f)((L_e ev_b)^* ⊗_𝒩 L_e)) = tr f`, `ev_b` the printed lifted cap. -/
theorem trace_leftCutClosure_gen (b : Bool) (W : List LO) (f : Matrix (LL k ([GB b] ++ W)) (LL k ([GB b] ++ W)) ℂ)
    (hf : f ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E.e).maps ([GB b] ++ W) ([GB b] ++ W)) :
    Matrix.trace (@HMul.hMul (Matrix (LL k W) (LL k ([GB b] ++ ([GB b] ++ W))) ℂ)
      (Matrix (LL k ([GB b] ++ ([GB b] ++ W))) (LL k W) ℂ) (Matrix (LL k W) (LL k W) ℂ) _
      (@HMul.hMul (Matrix (LL k W) (LL k ([GB b] ++ ([GB b] ++ W))) ℂ)
        (Matrix (LL k ([GB b] ++ ([GB b] ++ W))) (LL k ([GB b] ++ ([GB b] ++ W))) ℂ)
        (Matrix (LL k W) (LL k ([GB b] ++ ([GB b] ++ W))) ℂ) _
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b, GB b]) (U' := []) (V := W) (V' := W)
          (Lf [] E.e * genEv M xfer roots conj keep positive d hpc b) (Lf W E.e))
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b] ++ W)
          (V' := [GB b] ++ W) (Lf [GB b] E.e) f))
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [GB b, GB b]) (V := W) (V' := W)
        (Lf [] E.e * genEv M xfer roots conj keep positive d hpc b)ᴴ (Lf W E.e))) = Matrix.trace f := by
  obtain ⟨hf1, hf2, hfl, hfr⟩ := cutMap_props M xfer roots conj keep positive d lxfer hpc hper R E hf
  have hEvL := genEv_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper
  have hCvL := genCoev_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper
  set L0 : Matrix (LL k []) (LL k []) ℂ := Lf [] E.e with hL0
  set L2 : Matrix (LL k [GB b, GB b]) (LL k [GB b, GB b]) ℂ := Lf [GB b, GB b] E.e with hL2
  set Ev := genEv M xfer roots conj keep positive d hpc (k := k) b with hEv
  set Lt : Matrix (LL k W) (LL k W) ℂ := Lf W E.e with hLt
  set Lb : Matrix (LL k ([GB b, GB b] ++ W)) (LL k ([GB b, GB b] ++ W)) ℂ := Lf ([GB b, GB b] ++ W) E.e with hLb
  set A : Matrix (LL k W) (LL k ([GB b, GB b] ++ W)) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b, GB b]) (U' := []) (V := W) (V' := W) Ev 1
    with hA
  set Ah : Matrix (LL k ([GB b, GB b] ++ W)) (LL k W) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [GB b, GB b]) (V := W) (V' := W) Evᴴ 1
    with hAh
  set Bm : Matrix (LL k ([GB b, GB b] ++ W)) (LL k ([GB b, GB b] ++ W)) ℂ :=
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b] ++ W)
      (V' := [GB b] ++ W) 1 f with hBm
  have hLt0 : Lt = liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := []) (V := W) (V' := W)
      L0 1 := wordLeft_append M xfer roots conj keep positive d lxfer hpc R [] W E.e
  have hLtt : Lt * Lt = Lt := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R E.central.2.1 _
  have hL0h : L0ᴴ = L0 := SignedCoordsAt.wordLeft_cut_herm M xfer roots conj keep positive d lxfer hpc R E _
  -- the cap beside the cut
  have ha : liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b, GB b]) (U' := []) (V := W)
      (V' := W) (L0 * Ev) (Lf W E.e) = Lt * A := by
    have hcomm : A * Lb = Lt * A :=
      liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hEvL.2.1 hEvL.2.2.1
        (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) E.e
    rw [liftWordProd_wordLeft_right M xfer roots conj keep positive d lxfer hpc R E.alike,
      liftWordProd_mul_one, ← hLt0]
    show Lt * A * Lb = Lt * A
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hLtt]
  have hb : liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [GB b, GB b]) (V := W)
      (V' := W) (L0 * Ev)ᴴ (Lf W E.e) = Ah * Lt := by
    rw [liftWordProd_wordLeft_right M xfer roots conj keep positive d lxfer hpc R E.alike, Matrix.conjTranspose_mul,
      hL0h, liftWordProd_mul_one, ← hLt0]
    show Ah * Lt * Lt = Ah * Lt
    rw [Matrix.mul_assoc, hLtt]
  -- the map beside the cut
  have hc : liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b])
      (V := [GB b] ++ W) (V' := [GB b] ++ W) (Lf [GB b] E.e) f = Bm := by
    rw [liftWordProd_wordLeft_left M xfer roots conj keep positive d lxfer hpc R [GB b] f hfl,
      ← liftWordProd_one_wordLeft M xfer roots conj keep positive d lxfer hpc R E.alike [GB b] ([GB b] ++ W),
      ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R 1 1 f (Lf ([GB b] ++ W) E.e)
        (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hfl, hf2, Matrix.one_mul]
  have hBL : Bm * Lb = Bm := by
    rw [hLb, show Lf ([GB b, GB b] ++ W) E.e = liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (U := [GB b]) (U' := [GB b]) (V := [GB b] ++ W) (V' := [GB b] ++ W) 1 (Lf ([GB b] ++ W) E.e) from
      (liftWordProd_one_wordLeft M xfer roots conj keep positive d lxfer hpc R E.alike [GB b] ([GB b] ++ W)).symm,
      hBm, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R 1 1 f (Lf ([GB b] ++ W) E.e)
        (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hfl, hf2, Matrix.one_mul]
  -- the cup carries the cut across
  have hAhL : Ah * Lt = Lb * Ah := by
    have hEvh : Evᴴ * L0 = L2 * Evᴴ := by
      rw [hEv, genEv_eq, Matrix.conjTranspose_conjTranspose]
      exact hCvL.2.1 E.e
    rw [hLt0, hAh, ← liftWordProd_mul_one, hEvh, liftWordProd_mul_one, hL2,
      ← wordLeft_append M xfer roots conj keep positive d lxfer hpc R [GB b, GB b] W E.e]
  rw [ha, hb, hc, Matrix.mul_assoc Lt, Matrix.mul_assoc Lt, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [hLtt, hAhL, ← Matrix.mul_assoc Bm, hBL, ← Matrix.mul_assoc]
  exact trace_leftCupClosure M xfer roots conj keep positive d lxfer hpc R (GB b) (GB b) (gc b)
    (genCupCol_hom M xfer roots conj keep positive d lxfer hpc b)
    (genCupCol_gram_second M xfer roots conj keep positive d hpc b) W f

end CutClosures

end CupNormal

end SymPlGH.Paper.Section15Steps

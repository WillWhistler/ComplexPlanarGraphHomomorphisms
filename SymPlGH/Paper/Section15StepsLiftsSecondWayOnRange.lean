module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayCarry
public import SymPlGH.Paper.Section15StepsLiftsPassageOfColumns

/-!
# Section 15.11, Lemma 15.48 ((10d)): the second way as a passage on `Z` and on `Q_Z`

A passage on the range of `Π_Z` of the raw second way gives the second way `c^Z_D` (its labels read on the fine
wire) as a passage on the range of `Π_Z`, and, carried by the realised padding, the second way in `T_Y⁺` as a passage
on the range of `Q_Z`.

* `zLegs_mul_zOp`, `zOp_mul_zLegs`: the legs are absorbed by `Π_Z`.
* `PassageOnRange.relabel`: a passage relabelled along a bijection of the label wire.
* `secondPass_onRange_of_raw`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Relabel

variable {Z D D' : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

theorem passageBlock_relabel (c : Matrix (Z × D) (D × Z) ℂ) (e : D ≃ D') (a b : D') :
    passageBlock (c.submatrix (fun p => (p.1, e.symm p.2)) (fun p => (e.symm p.1, p.2))) a b =
      passageBlock c (e.symm a) (e.symm b) := rfl

/-- **A passage relabelled along a bijection of the label wire** is a passage on the same range. -/
theorem PassageOnRange.relabel {Q : Matrix Z Z ℂ} {c : Matrix (Z × D) (D × Z) ℂ} (h : PassageOnRange Q c)
    (e : D ≃ D') :
    PassageOnRange Q (c.submatrix (fun p => (p.1, e.symm p.2)) (fun p => (e.symm p.1, p.2))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set f : Z × D' ≃ Z × D := Equiv.prodCongr (Equiv.refl Z) e.symm
  set g : D' × Z ≃ D × Z := Equiv.prodCongr e.symm (Equiv.refl Z)
  have hc : c.submatrix (fun p => (p.1, e.symm p.2)) (fun p => (e.symm p.1, p.2)) = c.submatrix f g := rfl
  refine ⟨?_, ?_, fun a b => by rw [passageBlock_relabel]; exact h3 _ _, fun x a b => ?_, fun a => ?_, fun x => ?_⟩
  · rw [hc, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h1]
    ext ⟨a, z⟩ ⟨b, z'⟩
    simp [g, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · rw [hc, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h2]
    ext ⟨z, a⟩ ⟨z', b⟩
    simp [f, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · rw [passageBlock_relabel, passageBlock_relabel, h4]
    simp only [e.symm.injective.eq_iff]
  · simp only [passageBlock_relabel]
    rw [← h5 (e.symm a)]
    exact Equiv.sum_comp e.symm (fun y => passageBlock c (e.symm a) y)
  · simp only [passageBlock_relabel]
    rw [← h6 (e.symm x)]
    exact Equiv.sum_comp e.symm (fun y => passageBlock c y (e.symm x))

end Relabel

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Yo Ut : Type} [Fintype Yo] [DecidableEq Yo] [Fintype Ut] [DecidableEq Ut]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The legs are absorbed by `Π_Z`.** -/
theorem zLegs_mul_zOp (hpc : IsPlace M sort pc)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut) :
    zLegs M sort pc Ut * zOp M sort pc BY = zOp M sort pc BY ∧
      zOp M sort pc BY * zLegs M sort pc Ut = zOp M sort pc BY := by
  obtain ⟨iL1, iL2, c12, c34, c13, c14, c24⟩ := zOp_legs_facts hpc BY
  set L1 := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ
    (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) with hL1
  set B1 := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ
    (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) with hB1
  set S2 := ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ
    balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) with hS2
  set L2 := ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ
    legHs (shoreKindCharts M) sort pc with hL2
  have hLg : zLegs M sort pc Ut = L1 * L2 := by
    rw [hL1, hL2, zLegs]; simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hz : zOp M sort pc BY = L1 * B1 * S2 * L2 := rfl
  have sw : ∀ {A B : Matrix ((((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × Ut) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false])))
      (((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × Ut) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false])) ℂ}, A * B = B * A → ∀ X, B * (A * X) = A * (B * X) :=
    fun c X => by rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc]
  have id' : ∀ {A : Matrix ((((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × Ut) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false])))
      (((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × Ut) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [false])) ℂ}, A * A = A → ∀ X, A * (A * X) = A * X :=
    fun h X => by rw [← Matrix.mul_assoc, h]
  rw [hLg, hz]
  simp only [Matrix.mul_assoc]
  constructor
  · rw [sw c14, id' iL1, sw c24, sw c34, iL2]
  · rw [sw c14, iL2, sw c13, sw c12, id' iL1]

/-- **The second way as a passage on `Z` and on `Q_Z`**, from the raw second way as a passage on the range of `Π_Z`:
relabelled along the letter, it is a passage on the range of `Π_Z`; carried by the realised padding `ρ⁺ (M ⊗ 1 ⊗ H)`
(`√ν` times a partial isometry with initial projection `Π_Z`), it is a passage on the range of `Q_Z`. -/
theorem secondPass_onRange_of_raw (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (b : Bool)
    (Pw : LiftedString (FP := FP) [(b, false)]) (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ)
    (νP : ℝ) (hraw : PassageOnRange (zOp M sort pc Y.Λ.bim) (secondPassRaw Pw.Λ (liftCross Y Pw 1 ρP νP))) :
    PassageOnRange (zOp M sort pc Y.Λ.bim) (secondPassZ Y b Pw ρP νP) ∧
      ∀ (n : ℕ) (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ),
        IsRealisation Y n ρ ν →
        PassageOnRange (zRange M sort pc Y.Λ.bim (realPow n) ρ ν) (secondPass Y n ρ ν b Pw ρP νP) := by
  have h₁ : PassageOnRange (zOp M sort pc Y.Λ.bim) (secondPassZ Y b Pw ρP νP) :=
    hraw.relabel (letterEquiv b)
  refine ⟨h₁, fun n ρ ν hρ => ?_⟩
  obtain ⟨hLZ, hZL⟩ := zLegs_mul_zOp hpc Y.Λ.bim
  have hν : ν ≠ 0 := ne_of_gt hρ.1
  set K := secondPassZ Y b Pw ρP νP
  have hKr : K * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) = K :=
    mul_kron_of_blocks_right fun a b => (h₁.2.2.1 a b).1
  have hKl : (zOp M sort pc Y.Λ.bim ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K = K :=
    kron_mul_of_blocks_left fun a b => (h₁.2.2.1 a b).2
  have hKr' : K * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ zLegs M sort pc Y.Λ.L) = K := by
    rw [← hKr, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hZL]
  have hKl' : (zLegs M sort pc Y.Λ.L ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K = K := by
    rw [← hKl, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hLZ]
  set F := realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L with hF
  have hc := PassageOnRange.carry_scaled F ν hν (realPadLegs_gram hpc Y n ρ ν hρ) (zOp_idem hpc Y.Λ.bim) h₁
  have e1 : zRange M sort pc Y.Λ.bim (realPow n) ρ ν = ((ν : ℂ)⁻¹) • (F * Fᴴ) := by
    rw [zRange, hF, conjTranspose_mul, zLegs_herm hpc,
      show realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L * (zLegs M sort pc Y.Λ.L * (realPad M sort (realPow n) ρ)ᴴ) =
        realPad M sort (realPow n) ρ * (zLegs M sort pc Y.Λ.L * zLegs M sort pc Y.Λ.L) * (realPad M sort (realPow n) ρ)ᴴ by
        simp only [Matrix.mul_assoc], zLegs_idem hpc]
  have e2 : secondPass Y n ρ ν b Pw ρP νP =
      ((ν : ℂ)⁻¹) • ((F ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Fᴴ)) := by
    rw [secondPass, hF, conjTranspose_mul, zLegs_herm hpc,
      show (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) =
        (realPad M sort (realPow n) ρ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          (zLegs M sort pc Y.Λ.L ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      show (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (zLegs M sort pc Y.Λ.L * (realPad M sort (realPow n) ρ)ᴴ) =
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ zLegs M sort pc Y.Λ.L) *
          ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (realPad M sort (realPow n) ρ)ᴴ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
    conv_rhs => rw [Matrix.mul_assoc (realPad M sort (realPow n) ρ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ))
        (zLegs M sort pc Y.Λ.L ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) K, hKl', Matrix.mul_assoc _ K,
        ← Matrix.mul_assoc K, hKr']
    simp only [Matrix.mul_assoc]
    rfl
  rw [e1, e2]
  exact hc

/-- **The raw second way is a passage on the range of `Π_Z`** once its columns are orthogonal idempotents (it respects
the coproduct of the letter) and its rows sum to `Π_Z` (it carries `𝟙` across): the unitarity on `Z` is that of `u`. -/
theorem secondPassRaw_onRange_of_blocks (hpc : IsPlace M sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    [Nonempty Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) (hu1 : uᴴ * u = balanceWith sort BY.r Λ.bim.l)
    (hu2 : u * uᴴ = balanceWith sort Λ.bim.r BY.l)
    (hul : ∀ η, u * (BY.l η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) = (Λ.bim.l η ⊗ₖ (1 : Matrix Ut Ut ℂ)) * u)
    (hur : ∀ η, u * ((1 : Matrix Ut Ut ℂ) ⊗ₖ Λ.bim.r η) = ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ BY.r η) * u)
    (hcol : ∀ x a c, passageBlock (secondPassRaw Λ u) a x * passageBlock (secondPassRaw Λ u) c x =
      if a = c then passageBlock (secondPassRaw Λ u) a x else 0)
    (hrow : ∀ a, ∑ x, passageBlock (secondPassRaw Λ u) a x = zOp M sort pc BY) :
    PassageOnRange (zOp M sort pc BY) (secondPassRaw Λ u) :=
  passageOnRange_of_columns _ (zOp_herm Λ BY u hu1 hul) (zOp_idem hpc BY) _
    (secondPassRaw_gram_kron Λ BY u hu2 hur) (secondPassRaw_cogram Λ BY u hu1 hul)
    (secondPassRaw_fix_right hpc Λ BY u hu2 hur) (secondPassRaw_fix_left hpc Λ BY u hu1 hul) hcol hrow

end Shore

end SymPlGH.Paper.Section15Steps

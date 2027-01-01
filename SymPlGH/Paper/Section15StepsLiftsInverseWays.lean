module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayMapRule

/-!
# Section 15.11, Lemma 15.48 ((10d)): the padded passages agree

Assembly of the comparison of the two ways: from the map rule from the first way to the second (`hmap`), the
projection rule for `Q_Z` in the first way (`hproj`), the second way carried into `T_Y⁺` by `F = ρ_Y⁺ (M ⊗ 1 ⊗ H)`
(`hcarry`) and the identification of the second way of `X` with the padding of `c_{Y,X}^*` (`hobj`, (C)), the two
paddings of Lemma 15.48 agree: `padGen(R_{X,T_Y} (1 ⊗ E)) = padGen(ν⁻¹ (ρ_Y ⊗ 1) c_{Y,X}^* (1 ⊗ ρ_Y^*))`.

* `padTriple_conj`: the padding of a conjugated passage.
* `mul_eq_of_scaled_gram`, `realPad_mul_zOp`: `ρ⁺ Π_Z = ρ⁺ (M ⊗ 1 ⊗ H)`.
* `padGen_eq_of_ways`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic
variable {Mt U U' Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]

/-- **The padding of a conjugated passage**: `K_{(A ⊗ 1) w (1 ⊗ B)} = (1 ⊗ A ⊗ 1 ⊗ 1) K_w (1 ⊗ 1 ⊗ B ⊗ 1)`. -/
theorem padTriple_conj (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ)
    (w : Matrix (U' × Lt) (Lt × U') ℂ) (A : Matrix U U' ℂ) (B : Matrix U' U ℂ) :
    padA2 (Mt := Mt) (Ut := U) ψ * padA3 (Mt := Mt) (Ht := Ht) ((A ⊗ₖ (1 : Matrix Lt Lt ℂ)) * w *
        ((1 : Matrix Lt Lt ℂ) ⊗ₖ B)) * padA4 (Ut := U) (Ht := Ht) φ =
      ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (padA2 (Mt := Mt) (Ut := U') ψ * padA3 (Mt := Mt) (Ht := Ht) w * padA4 (Ut := U') (Ht := Ht) φ) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  have h₁ := padTriple_apply (Mt := Mt) (Ut := U) ψ ((A ⊗ₖ (1 : Matrix Lt Lt ℂ)) * w * ((1 : Matrix Lt Lt ℂ) ⊗ₖ B)) φ
  have h₀ := padTriple_apply (Mt := Mt) (Ut := U') ψ w φ
  generalize padA2 (Mt := Mt) (Ut := U) ψ * padA3 (Mt := Mt) (Ht := Ht) ((A ⊗ₖ (1 : Matrix Lt Lt ℂ)) * w *
        ((1 : Matrix Lt Lt ℂ) ⊗ₖ B)) * padA4 (Ut := U) (Ht := Ht) φ = K₁ at h₁ ⊢
  generalize padA2 (Mt := Mt) (Ut := U') ψ * padA3 (Mt := Mt) (Ht := Ht) w * padA4 (Ut := U') (Ht := Ht) φ = K₀ at h₀ ⊢
  ext ⟨⟨⟨mm, u⟩, hh⟩, a⟩ ⟨x, ⟨⟨m₀, u₀⟩, h₀'⟩⟩
  rw [h₁]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, h₀,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_perm4_legs]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- A multiple of a partial isometry is fixed by its initial projection: `F^* F = c Z` with `Z` a projection gives
`F Z = F`. -/
theorem mul_eq_of_scaled_gram {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℂ) (c : ℂ) (Z : Matrix n n ℂ) (hZ : Z * Z = Z) (hZh : Zᴴ = Z) (h : Fᴴ * F = c • Z) :
    F * Z = F := by
  have hv : (F * Z - F)ᴴ * (F * Z - F) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, hZh, Matrix.sub_mul, Matrix.mul_sub]
    have e1 : Z * Fᴴ * (F * Z) = c • Z := by
      rw [show Z * Fᴴ * (F * Z) = Z * (Fᴴ * F) * Z by simp only [Matrix.mul_assoc], h, Matrix.mul_smul,
        Matrix.smul_mul, hZ, hZ]
    have e2 : Z * Fᴴ * F = c • Z := by rw [Matrix.mul_assoc, h, Matrix.mul_smul, hZ]
    have e3 : Fᴴ * (F * Z) = c • Z := by rw [← Matrix.mul_assoc, h, Matrix.smul_mul, hZ]
    rw [e1, e2, e3, h]; abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hv)

end Generic

section Shore
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The realised padding is fixed by `Π_Z` as by the legs**: `ρ⁺ Π_Z = ρ⁺ (M ⊗ 1 ⊗ H)`. -/
theorem realPad_mul_zOp (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν) :
    realPad M sort (realPow n) ρ * zOp M sort pc Y.Λ.bim = realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L := by
  obtain ⟨hLZ, -⟩ := zLegs_mul_zOp (pc := pc) hpc Y.Λ.bim
  have hg := realPadLegs_gram (pc := pc) hpc Y n ρ ν hρ
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  have hzh : (zOp M sort pc Y.Λ.bim)ᴴ = zOp M sort pc Y.Λ.bim := by
    have e : zOp M sort pc Y.Λ.bim = ((ν : ℂ)⁻¹) • ((realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L)ᴴ *
        (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L)) := by
      rw [hg, smul_smul, inv_mul_cancel₀ hν, one_smul]
    rw [e, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
  have k := mul_eq_of_scaled_gram _ _ _ (zOp_idem hpc Y.Λ.bim) hzh (realPadLegs_gram (pc := pc) hpc Y n ρ ν hρ)
  rw [Matrix.mul_assoc, hLZ] at k
  exact k

/-- **The blocks of a passage on a range are self-adjoint.** -/
theorem PassageOnRange.block_herm' {Z' D' : Type} [Fintype Z'] [DecidableEq Z'] [Fintype D'] [DecidableEq D']
    {Q : Matrix Z' Z' ℂ} {c : Matrix (Z' × D') (D' × Z') ℂ} (h : PassageOnRange Q c) (a x : D') :
    (passageBlock c a x)ᴴ = passageBlock c a x :=
  passageBlock_herm_of_columns Q c h.1 (kron_mul_of_blocks_left fun a b => (h.2.2.1 a b).2) h.2.2.2.1 a x

end Shore

section Carry
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The realised second way is carried by `F = ρ_Y⁺ (M ⊗ 1 ⊗ H)` from the second way on `Z`**:
`c^{T⁺}_D (1 ⊗ F) = (F ⊗ 1) c^Z_D`. -/
theorem secondPass_carry (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (b : Bool)
    (Pw : LiftedString (FP := FP) [(b, false)]) (ρP : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν)
    (hon : PassageOnRange (zOp M sort pc Y.Λ.bim) (secondPassZ Y b Pw ρP νP)) :
    secondPass Y n ρ ν b Pw ρP νP * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
        (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L)) =
      ((realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        secondPassZ Y b Pw ρP νP := by
  set K := secondPassZ Y b Pw ρP νP
  set ρp := realPad M sort (realPow n) ρ
  set Lg := zLegs M sort pc Y.Λ.L
  set zO := zOp M sort pc Y.Λ.bim
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  have hKr : K * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ zO) = K :=
    mul_kron_of_blocks_right fun a b => (hon.2.2.1 a b).1
  have hKl : (zO ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K = K :=
    kron_mul_of_blocks_left fun a b => (hon.2.2.1 a b).2
  obtain ⟨hLZ, hZL⟩ := zLegs_mul_zOp (pc := pc) hpc Y.Λ.bim
  have hLh := zLegs_herm (pc := pc) hpc Y.Λ.L
  have hg := realPadLegs_gram (pc := pc) hpc Y n ρ ν hρ
  have hmid : zO * (ρpᴴ * (ρp * Lg)) = (ν : ℂ) • zO := by
    calc zO * (ρpᴴ * (ρp * Lg)) = zO * ((ρp * Lg)ᴴ * (ρp * Lg)) := by
          rw [conjTranspose_mul, hLh, Matrix.mul_assoc Lg, ← Matrix.mul_assoc zO Lg, hZL]
      _ = (ν : ℂ) • zO := by rw [hg, Matrix.mul_smul, zOp_idem hpc]
  have h1 : K * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (ρpᴴ * (ρp * Lg))) = (ν : ℂ) • K := by
    rw [← hKr, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hmid, Matrix.kronecker_smul,
      Matrix.mul_smul, hKr]
  have h2 : ((ρp * Lg) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K =
      (ρp ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K := by
    calc ((ρp * Lg) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K
        = ((ρp * Lg) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((zO ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K) := by rw [hKl]
      _ = ((ρp * (Lg * zO)) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (ρp ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((zO ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K) := by
          rw [hLZ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = _ := by rw [hKl]
  rw [h2]
  show ((ν : ℂ)⁻¹ • ((ρp ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * K *
    ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ ρpᴴ))) * _ = _
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hν, one_smul]

end Carry

section Ways
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The padded passages agree** (Lemma 15.48): from the map rule between the two ways of passing `Q_Z`
(`hmap`), the projection rule for `Q_Z` in the first way (`hproj`), the second way carried into `T_Y⁺` by
`F = ρ_Y⁺ (M ⊗ 1 ⊗ H)` (`hcarry`) and the second way of `X` read as the padding of `c_{Y,X}^*` (`hobj`),
`padGen(R_{X,T_Y} (1 ⊗ E)) = padGen(ν⁻¹ (ρ_Y ⊗ 1) c_{Y,X}^* (1 ⊗ ρ_Y^*))`, `E = ν⁻¹ ρ_Y ρ_Y^*`. -/
theorem padGen_eq_of_ways (hpc : IsPlace M sort pc) {X : GradeZeroRange M d sort pc FP} (Y₁ : Lifted X)
    (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (hρ : IsRealisation Y n ρ ν) (c : Matrix (Y₁.Λ.L × Y.Λ.L) (Y.Λ.L × Y₁.Λ.L) ℂ)
    (c₂ : ∀ b : Bool, Matrix ((G × strType q (padded (realPow n))) × fineWire d b)
      (fineWire d b × (G × strType q (padded (realPow n)))) ℂ)
    (cZ : ∀ b : Bool, Matrix (((Gm × Y.Λ.L) × Gh) × fineWire d b) (fineWire d b × ((Gm × Y.Λ.L) × Gh)) ℂ)
    (hPincl : X.part.P * X.incl = X.incl)
    (hproj : stringPass d (finePassOf (FP (realPow n))) X.word *
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ zRange M sort pc Y.Λ.bim (realPow n) ρ ν) *
        (X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) =
      (zRange M sort pc Y.Λ.bim (realPow n) ρ ν ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
        stringPass d (finePassOf (FP (realPow n))) X.word *
        (X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)))
    (hmap : stringPass d c₂ X.word *
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ zRange M sort pc Y.Λ.bim (realPow n) ρ ν) *
        (X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) =
      (zRange M sort pc Y.Λ.bim (realPow n) ρ ν ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
        stringPass d (finePassOf (FP (realPow n))) X.word *
        (X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)))
    (hcarry : stringPass d c₂ X.word * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ
        (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L)) =
      ((realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L) ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
        stringPass d cZ X.word)
    (hobj : ((1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ) ⊗ₖ X.inclᴴ) * stringPass d cZ X.word *
        (X.incl ⊗ₖ (1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) = secondPassRaw Y₁.Λ c)
    (hfix : (zOp M sort pc Y.Λ.bim ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * secondPassRaw Y₁.Λ c = secondPassRaw Y₁.Λ c) :
    padGen (padConc (shoreKindCharts M) sort (realPow n)) Y₁.Λ.ψ Y₁.Λ.φ
        (Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ((ν : ℂ)⁻¹ • (ρ * ρᴴ)))) =
      padGen (padConc (shoreKindCharts M) sort (realPow n)) Y₁.Λ.ψ Y₁.Λ.φ
        ((ν : ℂ)⁻¹ • ((ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * cᴴ * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρᴴ))) := by
  set Cn := padConc (shoreKindCharts M) sort (realPow n) with hCn
  set ρp := realPad M sort (realPow n) ρ with hρp
  set Lg := zLegs M sort pc Y.Λ.L with hLg
  set Q := zRange M sort pc Y.Λ.bim (realPow n) ρ ν with hQ
  set R := returning (shoreKindCharts M) sort pc (padded (realPow n)) with hR
  set zO := zOp M sort pc Y.Λ.bim with hzO
  set Kc := secondPassRaw Y₁.Λ c with hKc
  set sP₁ := stringPass d (finePassOf (FP (realPow n))) X.word
  set sP₂ := stringPass d c₂ X.word
  set sPZ := stringPass d cZ X.word
  set F := ρp * Lg with hF
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  -- facts on `ρ⁺`
  have f2 : R * ρp = ρp * Lg := realPad_returning (pc := pc) (realPow n) ρ
  have f3 : Q * ρp = R * ρp := by
    rw [hQ, zRange, Matrix.smul_mul, ← f2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ρp ρpᴴ, realPad_triple hpc Y n ρ ν hρ, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hν,
      one_smul]
  have f4 : ρp * zO = F := realPad_mul_zOp hpc Y n ρ ν hρ
  obtain ⟨hLZ, hZL⟩ := zLegs_mul_zOp (pc := pc) hpc Y.Λ.bim
  have hRR : R * R = R := returning_idem_of hpc _
  have hLL : Lg * Lg = Lg := zLegs_idem hpc Y.Λ.L
  have hFz : F * zO = F := by rw [hF, Matrix.mul_assoc, hLZ, f4]
  have hRF : R * F = Q * ρp := by rw [hF, ← f2, ← Matrix.mul_assoc, hRR, f3]
  have hFQ : F = Q * ρp := by rw [hF, ← f2, f3]
  have kc : ∀ {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A']
      [DecidableEq A'] [Fintype B'] [DecidableEq B'] (f : Matrix A' A ℂ) (g : Matrix B' B ℂ),
      f ⊗ₖ (1 : Matrix B' B' ℂ) * ((1 : Matrix A A ℂ) ⊗ₖ g) = (1 : Matrix A' A' ℂ) ⊗ₖ g * (f ⊗ₖ (1 : Matrix B B ℂ)) := by
    intro A B A' B' _ _ _ _ _ _ _ _ f g
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have one_kron_mul : ∀ {A B B' B'' : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype B'] (g : Matrix B'' B' ℂ)
      (g' : Matrix B' B ℂ), ((1 : Matrix A A ℂ) ⊗ₖ g) * ((1 : Matrix A A ℂ) ⊗ₖ g') = (1 : Matrix A A ℂ) ⊗ₖ (g * g') := by
    intro A B B' B'' _ _ _ _ g g'
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  -- the core: `X.pass (1 ⊗ F) = (F ⊗ 1) K`
  have core : X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) =
      (F ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * Kc := by
    have hpassdef : X.pass (realPow n) = ((1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ) ⊗ₖ X.inclᴴ) * sP₁ *
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ R) := by
      rw [GradeZeroRange.pass]
    -- commutations, right-associated
    have cP : ∀ {Z' : Type} (W : Matrix (X.Xo × (G × strType q (padded (realPow n)))) Z' ℂ),
        (X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) *
          ((X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) * W) =
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) * W := by
      intro Z' W
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPincl, Matrix.one_mul]
    have cQ : ∀ {Z' : Type} (W : Matrix (X.Xo × (G × strType q (padded (realPow n)))) Z' ℂ),
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) *
          (((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) * W) =
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Q) *
          ((X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) * W) := by
      intro Z' W
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kc]
    have cF : ∀ {Z' : Type} (W : Matrix (X.Xo × ((Gm × Y.Λ.L) × Gh)) Z' ℂ),
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) *
          (((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) * W) =
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ F) *
          ((X.incl ⊗ₖ (1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ)) * W) := by
      intro Z' W
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kc]
    have cF' : ∀ {Z' : Type} (W : Matrix (((Gm × Y.Λ.L) × Gh) × stringWire d X.word) Z' ℂ),
        ((1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ) ⊗ₖ X.inclᴴ) *
          ((F ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * W) =
        (F ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (((1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ) ⊗ₖ X.inclᴴ) * W) := by
      intro Z' W
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kc]
    have hproj' : ∀ {Z' : Type} (W : Matrix ((stringWire d X.word) × (G × strType q (padded (realPow n)))) Z' ℂ),
        sP₁ * (((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Q) *
          ((X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) * W)) =
        (Q ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * (sP₁ *
          ((X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) * W)) := by
      intro Z' W
      have := congrArg (· * W) hproj
      simpa only [Matrix.mul_assoc] using this
    have hmap' : ∀ {Z' : Type} (W : Matrix ((stringWire d X.word) × (G × strType q (padded (realPow n)))) Z' ℂ),
        sP₂ * (((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Q) *
          ((X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) * W)) =
        (Q ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * (sP₁ *
          ((X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) * W)) := by
      intro Z' W
      have := congrArg (· * W) hmap
      simpa only [Matrix.mul_assoc] using this
    have hcarry' : ∀ {Z' : Type} (W : Matrix ((stringWire d X.word) × ((Gm × Y.Λ.L) × Gh)) Z' ℂ),
        sP₂ * (((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ F) * W) =
        (F ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * (sPZ * W) := by
      intro Z' W
      have := congrArg (· * W) hcarry
      simpa only [Matrix.mul_assoc] using this
    have e1 : X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) =
        ((1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ) ⊗ₖ X.inclᴴ) *
          (sP₁ * ((X.incl ⊗ₖ (1 : Matrix (G × strType q (padded (realPow n))) (G × strType q (padded (realPow n))) ℂ)) *
            (((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ ρp)))) := by
      rw [hpassdef, Matrix.mul_assoc _ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ R), one_kron_mul, hRF, ← one_kron_mul]
      simp only [Matrix.mul_assoc]
    have chain : X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) =
        (F ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (((1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ) ⊗ₖ X.inclᴴ) *
          (sPZ * (X.incl ⊗ₖ (1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ)))) := by
      rw [e1, cQ, ← cP, hproj', ← hmap', cP, ← cQ, one_kron_mul, ← hFQ, kc X.incl F, ← Matrix.mul_assoc sP₂, hcarry]
      simp only [Matrix.mul_assoc]
      rw [cF']
    calc X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F)
        = X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ zO) := by
          rw [Matrix.mul_assoc, one_kron_mul, hFz]
      _ = (F ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * Kc := by
          rw [chain, ← hobj]; simp only [Matrix.mul_assoc]
  -- `X.pass (1 ⊗ ρ⁺) = (ρ⁺ ⊗ 1) K`
  have hpassR : X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ R) = X.pass (realPow n) := by
    rw [GradeZeroRange.pass, Matrix.mul_assoc, one_kron_mul, hRR]
  have hp1 : X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ ρp) = (ρp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * Kc := by
    rw [← hpassR, Matrix.mul_assoc, one_kron_mul, f2, ← hF, core, hF,
      show (ρp * Lg) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) = (ρp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (Lg ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], Matrix.mul_assoc, ← hfix, ← Matrix.mul_assoc (Lg ⊗ₖ _),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hLZ, hfix]
  -- the two paddings
  have hpg : ∀ (Yp : Matrix ((G × strType q (realPow n)) × Y₁.Λ.L) (Y₁.Λ.L × (G × strType q (realPow n))) ℂ),
      padGen Cn Y₁.Λ.ψ Y₁.Λ.φ Yp = (Cn ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        (padA2 (Mt := Gm) (Ut := G × strType q (realPow n)) Y₁.Λ.ψ * padA3 (Mt := Gm) (Ht := Gh) Yp *
          padA4 (Ut := G × strType q (realPow n)) (Ht := Gh) Y₁.Λ.φ) := by
    intro Yp; unfold padGen; simp only [Matrix.mul_assoc]
  have hpR : padGen Cn Y₁.Λ.ψ Y₁.Λ.φ (Y₁.R (realPow n)) =
      X.pass (realPow n) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Cn) := (Y₁.isPass (realPow n)).2.2.2.2
  have hL := padTriple_conj (Mt := Gm) (Ht := Gh) (Xo := X.Xo) Y₁.Λ.ψ Y₁.Λ.φ (Y₁.R (realPow n))
    (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ((ν : ℂ)⁻¹ • (ρ * ρᴴ))
  have hRt := padTriple_conj (Mt := Gm) (Ht := Gh) (Xo := X.Xo) Y₁.Λ.ψ Y₁.Λ.φ cᴴ ρ ρᴴ
  simp only [Matrix.one_kronecker_one, Matrix.one_mul] at hL
  rw [padGen_smul, hpg, hpg, hL, hRt]
  rw [← Matrix.mul_assoc, ← hpg, hpR]
  have eE : Cn * (((1 : Matrix Gm Gm ℂ) ⊗ₖ ((ν : ℂ)⁻¹ • (ρ * ρᴴ))) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (ν : ℂ)⁻¹ • (ρp * (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
    rw [hρp, realPad, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul]
  rw [Matrix.mul_assoc, one_kron_mul, eE, Matrix.kronecker_smul, Matrix.mul_smul, ← one_kron_mul, ← Matrix.mul_assoc,
    hp1]
  congr 1
  have e5 : (Cn ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * ((((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ
      (1 : Matrix X.Xo X.Xo ℂ)) = ρp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; rfl
  simp only [hKc, secondPassRaw, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Cn ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) ((((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ
    (1 : Matrix X.Xo X.Xo ℂ)), e5]

end Ways

end SymPlGH.Paper.Section15Steps

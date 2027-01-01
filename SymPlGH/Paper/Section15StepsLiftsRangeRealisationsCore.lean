module

public import SymPlGH.Paper.Section15StepsLiftsReadout
public import SymPlGH.Paper.Section15StepsLiftsSecondWayCopy
public import SymPlGH.Paper.Section15StepsLiftsLiftedUnitProduct

/-!
# Section 15.11, Lemma 15.46 for the range of a projection on a string: the algebra

Let `X` be an object of grade zero, the range of the projection `ι ι^*` on its string `W`, lifted at a place, with
the lift `ι^♮` of the inclusion from the lift of `X` to a lift of `W`. For readouts `J` of the strings:

* `liftedVector_of_lift`: a lift `f^♮` of a map `f` carries the lift of a vector `v` to the lift of `f v`.
* `realOf_eq_realOfString_mul`: `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X = ρ_W ι^♮`, by the padding of `ι^♮`.
* `range_isRealisation`: `ρ_X` is a realisation with `ν_X = ν_W` when `ν_W⁻¹ ρ_X ρ_X^*` is realisable (`ι^♮` is an
  isometry commuting with the two actions).
* `range_unit_of_mem`: when `𝟙` lies in `X`, the lift of `ι^* 𝟙` is carried to a positive multiple of `U`.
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
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **A lift of a map carries lifted vectors**: if `f^♮` lifts `f` and `u` lifts `v`, then `f^♮ u` lifts `f v`. -/
theorem liftedVector_of_lift {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
    {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (hf : IsLiftOf Y Y' f fl) {v : Xo → ℂ}
    {u : Matrix Y.Λ.L G ℂ} (hu : IsLiftedVector Y v u) : IsLiftedVector Y' (f *ᵥ v) (fl * u) := by
  obtain ⟨hb, hφ, hψ⟩ := hf
  obtain ⟨hm, hp, hq⟩ := hu
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.mul_assoc, (hm η).1, ← Matrix.mul_assoc, (hb η).1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, (hm η).2, ← Matrix.mul_assoc, (hb η).2, Matrix.mul_assoc]
  · have hV : (Matrix.of fun (p : Xo' × Gm) (m : Gm) => (f *ᵥ v) p.1 * if p.2 = m then (1 : ℂ) else 0) =
        (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          (Matrix.of fun (p : Xo × Gm) (m : Gm) => v p.1 * if p.2 = m then (1 : ℂ) else 0) := by
      ext ⟨x, m⟩ m'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mulVec, dotProduct,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    have e2 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (fl * u) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ fl) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ u) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [hV, ← Matrix.mul_assoc, hφ, Matrix.mul_assoc, hp, e2]
    simp only [Matrix.mul_assoc]
  · have e1 : (fl * u) ⊗ₖ (1 : Matrix Gh Gh ℂ) = (fl ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e1, ← Matrix.mul_assoc, hψ]
    simp only [Matrix.mul_assoc] at hq ⊢
    rw [hq, ← Matrix.mul_assoc]
    congr 1
    ext ⟨h, x'⟩ h'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mulVec, dotProduct,
      mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **Lifts compose**: the composite of lifts is a lift of the composite. -/
theorem isLiftOf_comp_of {Xo Xo' Xo'' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    [Fintype Xo''] [DecidableEq Xo'']
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    {cX'' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo'') (Xo'' × (G × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
    {Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX''} {f : Matrix Xo' Xo ℂ} {g : Matrix Xo'' Xo' ℂ}
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} {gl : Matrix Y''.Λ.L Y'.Λ.L ℂ} (hf : IsLiftOf Y Y' f fl) (hg : IsLiftOf Y' Y'' g gl) :
    IsLiftOf Y Y'' (g * f) (gl * fl) := by
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.mul_assoc, (hf.1 η).1, ← Matrix.mul_assoc, (hg.1 η).1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, (hf.1 η).2, ← Matrix.mul_assoc, (hg.1 η).2, Matrix.mul_assoc]
  · have e1 : (g * f) ⊗ₖ (1 : Matrix Gm Gm ℂ) = (g ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (gl * fl) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ gl) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ fl) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [e1, e2, ← Matrix.mul_assoc, hg.2.1, Matrix.mul_assoc, hf.2.1, Matrix.mul_assoc]
  · rw [← Matrix.mul_one (1 : Matrix Gh Gh ℂ), Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hg.2.2,
      Matrix.mul_assoc, hf.2.2, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The lift of an isometry is an isometry**, at a place: `ι^{♮*} ι^♮` lifts `ι^* ι = 1`, and lifts are unique. -/
theorem isLiftOf_isometry_of {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    (hpc : IsPlace M sort pc)
    {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
    {f : Matrix Xo' Xo ℂ} (hiso : fᴴ * f = 1) {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (hfl : IsLiftOf Y Y' f fl) :
    flᴴ * fl = 1 := by
  have h1 : IsLiftOf Y Y (fᴴ * f) (flᴴ * fl) := isLiftOf_comp_of hfl (isLiftOf_conjTranspose hpc hfl)
  rw [hiso] at h1
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  refine isLiftOf_unique hpc h1 ⟨fun η => ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩,
    ?_, ?_⟩ <;>
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **The encoding carries a lifted map**: for a lift `f^♮` of `f : X → X'` whose adjoint lifts `f^*`,
`A_{X'} f^♮ = (1 ⊗ f ⊗ 1) A_X`. -/
theorem liftEncoding_mul_lift_of {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (Y' : PlaceLift (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ)
    (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) (h : IsLiftOf Y' Y fᴴ flᴴ) :
    liftEncoding Y' * fl = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * liftEncoding Y := by
  have k := congrArg conjTranspose h.2.1
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at k
  ext ⟨hh, x', m'⟩ x
  have e : ∀ m, ∑ l, (Y'.Λ.φ)ᴴ (x', m') (m, l) * fl l x = ∑ x₂, f x' x₂ * (Y.Λ.φ)ᴴ (x₂, m') (m, x) := by
    intro m
    have k' := congrFun (congrFun k (x', m')) (m, x)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at k'
    rw [← k']
  have lhs : (liftEncoding Y' * fl) (hh, (x', m')) x =
      ∑ m, capVec M sort pc (hh, m) * ∑ l, (Y'.Λ.φ)ᴴ (x', m') (m, l) * fl l x := by
    simp only [liftEncoding, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have rhs : (((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * liftEncoding Y) (hh, (x', m')) x =
      ∑ x₂, f x' x₂ * ∑ m, capVec M sort pc (hh, m) * (Y.Λ.φ)ᴴ (x₂, m') (m, x) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, liftEncoding, Matrix.of_apply]
  rw [lhs, rhs]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The realisation of a range is that of its string after the lifted inclusion**: `ρ_X = ρ_W ι^♮`. -/
theorem realOf_eq_realOfString_mul (hpc : IsPlace M sort pc) (J : Readout M d sort)
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Yw : LiftedString (FP := FP) X.word)
    (il : Matrix Yw.Λ.L Y.Λ.L ℂ) (hil : IsLiftOf Y Yw X.incl il) :
    realOf J Y = realOfString J Yw * il := by
  have hA := liftEncoding_mul_lift_of Y Yw X.incl il (isLiftOf_conjTranspose hpc hil)
  unfold realOf realOfString
  rw [Matrix.mul_assoc (J X.word) (liftEncoding Yw), hA, Matrix.mul_assoc]

/-- **The realisation of a range is a realisation** with the scale of the string, when its range projection is
realisable: `ι^♮` is an isometry of bimodules. -/
theorem range_isRealisation (hpc : IsPlace M sort pc) (J : Readout M d sort)
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Yw : LiftedString (FP := FP) X.word)
    (il : Matrix Yw.Λ.L Y.Λ.L ℂ) (hil : IsLiftOf Y Yw X.incl il) (ν : ℝ)
    (hW : IsRealisation Yw (wordLen X.word) (realOfString J Yw) ν)
    (hre : (shoreKindCharts M).Realisable sort (realPow (wordLen X.word)) (realPow (wordLen X.word))
      (((ν : ℂ)⁻¹) • (realOf J Y * (realOf J Y)ᴴ))) :
    IsRealisation Y (wordLen X.word) (realOf J Y) ν := by
  have hiso : ilᴴ * il = 1 := isLiftOf_isometry_of hpc X.iso hil
  rw [realOf_eq_realOfString_mul hpc J Y Yw il hil] at hre ⊢
  refine ⟨hW.1, ?_, fun η => ⟨?_, ?_⟩, hre⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (realOfString J Yw)ᴴ, hW.2.1,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hiso]
  · rw [Matrix.mul_assoc, (hil.1 η).1, ← Matrix.mul_assoc, (hW.2.2.1 η).1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, (hil.1 η).2, ← Matrix.mul_assoc, (hW.2.2.1 η).2, Matrix.mul_assoc]

/-- **When `𝟙` lies in the range, the realisation carries the lift of `ι^* 𝟙` to a positive multiple of `U`**:
`ι^♮` carries it to a lift of `ι ι^* 𝟙 = 𝟙` on the string. -/
theorem range_unit_of_mem (hpc : IsPlace M sort pc) (J : Readout M d sort)
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Yw : LiftedString (FP := FP) X.word)
    (il : Matrix Yw.Λ.L Y.Λ.L ℂ) (hil : IsLiftOf Y Yw X.incl il)
    (hunit : ∀ u, IsLiftedVector Yw (fun _ => 1) u →
      ∃ c : ℝ, 0 < c ∧ realOfString J Yw * u = (c : ℂ) • realUnitPow M sort pc (wordLen X.word))
    (hone : (X.incl * X.inclᴴ) *ᵥ (fun _ => 1) = (fun _ => 1)) :
    ∀ u, IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u →
      ∃ c : ℝ, 0 < c ∧ realOf J Y * u = (c : ℂ) • realUnitPow M sort pc (wordLen X.word) := by
  intro u hu
  have h := liftedVector_of_lift hil hu
  rw [Matrix.mulVec_mulVec, hone] at h
  obtain ⟨c, hc, e⟩ := hunit _ h
  refine ⟨c, hc, ?_⟩
  rw [realOf_eq_realOfString_mul hpc J Y Yw il hil, Matrix.mul_assoc, e]

end SymPlGH.Paper.Section15Steps

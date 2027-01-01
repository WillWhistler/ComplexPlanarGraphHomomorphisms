module

public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsEncodingMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingUnit
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: the encoding of a lifted vector (Lemma 15.46), for charts with either leg

The declarations of `Section15StepsLiftsEncodingUnit` that depend on the charts of the wires, restated for any
charts `K` over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged,
Lemma 15.17(a)). Each name carries the suffix `Gen`.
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
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The adjoint of `φ` on a lifted vector**: `φ^* (1 ⊗ u) ι = (1 ⊗ P) V P`, with `ι` the insertion of `𝟙` beside
`M` and `V` the insertion of `v`. -/
theorem phi_adjoint_liftedGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVectorGen (K := K) Y v u) :
    (Y.Λ.φ)ᴴ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
        Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) => if p.1 = m then (1 : ℂ) else 0) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) *
        (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
          v p.1 * if p.2 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc := by
  set φ := Y.Λ.φ with hφ
  set Pm := legMs (q := q) sort pc with hPm
  set ins : Matrix ((G × strType q [true]) × G) (G × strType q [true]) ℂ :=
    Matrix.of fun p m => if p.1 = m then (1 : ℂ) else 0 with hins
  set Vv : Matrix (Xo × (G × strType q [true])) (G × strType q [true]) ℂ :=
    Matrix.of fun p m => v p.1 * if p.2 = m then (1 : ℂ) else 0 with hVv
  set Bmg := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
    (listLeft (shoreFamily M) sort) with hBmg
  set Bml := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Y.Λ.bim.l
    with hBml
  have hpad : φ * Vv = ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * Bmg * ins * Pm :=
    hu.2.1
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := Y.Λ.φ_source
  have hrng : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bml := Y.Λ.φ_range
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hint : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * Bmg =
      Bml * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) :=
    balanceWith_intertwine_right _ _ _ u (fun g => (hu.1 _).1)
  have hPu : (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * (Pm ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hPB : (Pm ⊗ₖ (1 : Matrix G G ℂ)) * Bmg = Bmg * (Pm ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [hBmg, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, hPm, legMs, adjLeft_adjRight_comm]
  have hPi : (Pm ⊗ₖ (1 : Matrix G G ℂ)) * ins = ins * Pm := by
    ext ⟨m, g⟩ m₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [hins, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc φᴴ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * ins)
      = φᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Bml * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u)) * ins := by
        conv_lhs => rw [← hpi, hrng]
        simp only [Matrix.mul_assoc]
    _ = φᴴ * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) * Bmg * ins) * Pm := by
        rw [← hint]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)), hPu, Matrix.mul_assoc, ← Matrix.mul_assoc _ Bmg,
          hPB, Matrix.mul_assoc, hPi]
    _ = φᴴ * (φ * Vv) := by rw [hpad]; simp only [Matrix.mul_assoc]
    _ = Vv * Pm := by rw [← Matrix.mul_assoc, hsrc, hVv, one_kron_mul_vecIns]
    _ = _ := by rw [hVv, one_kron_mul_vecIns, Matrix.mul_assoc, hP]

/-- **The encoding of a lifted vector**: `A (u 𝟙) = v ⊗ Ω`, `v` inserted between the legs of `Ω`. -/
theorem liftEncoding_liftedVectorGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVectorGen (K := K) Y v u) :
    liftEncodingGen (K := K) Y *ᵥ (u *ᵥ (shoreFamily M).frameUnit sort) =
      fun a => v a.2.1 * capVecGen (K := K) M sort pc (a.1, a.2.2) := by
  have hφ := phi_adjoint_liftedGen (K := K) Y hP v u hu
  set Pm := legMs (q := q) sort pc with hPm
  set w := u *ᵥ (shoreFamily M).frameUnit sort with hw
  have hL : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
      (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) => if p.1 = m then (1 : ℂ) else 0) =
      Matrix.of fun (p : (G × strType q [true]) × Y.Λ.L) (m : G × strType q [true]) => if p.1 = m then w p.2 else 0 := by
    ext ⟨m₁, x⟩ m'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hw, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
      CodeFamily.frameUnit, mul_one, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hR : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) *
      (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
        v p.1 * if p.2 = m then (1 : ℂ) else 0) * Pm =
      Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) => v p.1 * Pm p.2 m := by
    ext ⟨ξ, m⟩ m'
    rw [Matrix.mul_apply]
    have e1 : ∀ m₁, (((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) *
        (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
          v p.1 * if p.2 = m then (1 : ℂ) else 0)) (ξ, m) m₁ = v ξ * Pm m m₁ := by
      intro m₁
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    simp only [e1, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, hP]
  rw [hL, hR] at hφ
  have hent : ∀ (ξ : Xo) (m m' : G × strType q [true]),
      ∑ x : Y.Λ.L, (Y.Λ.φ)ᴴ (ξ, m) (m', x) * w x = v ξ * Pm m m' := by
    intro ξ m m'
    have e := congrFun (congrFun hφ (ξ, m)) m'
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    convert e using 1
  have hc := capVec_cut_MGen (K := K) (M := M) (pc := pc) hP hPh
  funext ⟨h, ξ, m⟩
  simp only [liftEncodingGen, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hent]
  rw [← hc h m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => by ring

end SymPlGH.Paper.Section15Steps

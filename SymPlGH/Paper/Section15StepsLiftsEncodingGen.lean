module

public import SymPlGH.Paper.Section15StepsLiftsReadout
public import SymPlGH.Paper.Section15StepsLiftsMorita
public import SymPlGH.Paper.Section15StepsLiftsTraces
public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Paper.Section15StepsLiftsCupsPass
public import SymPlGH.Paper.Section15StepsStringPassagesProofBase
public import SymPlGH.Paper.Section15StepsLiftsEncodingMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsEncoding
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: the encoding of a lift by the cap of the leg, for charts with either leg

The declarations of `Section15StepsLiftsEncoding` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (L : LegPlaceLaws K sort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

include L in
/-- **`Ω^* (1_H ⊗ P r(e_a)) Ω = λ₀`**: the cap absorbs the cut `P` and carries the right action to that of
the list algebra, and `ev ev^* = λ₀`. -/
theorem capVec_sandwichGen (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (a : G) :
    ∑ h : G × strType q [false], ∑ m₂ : G × strType q [true], ∑ m₁ : G × strType q [true],
      star (capVecGen (K := K) M sort pc (h, m₁)) *
        (legMs (q := q) sort pc *
          adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1)) m₁ m₂ *
        capVecGen (K := K) M sort pc (h, m₂) = lam := by
  set ev := legCap K sort pc with hev
  set W := legMs (q := q) sort pc *
    adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1) with hW
  -- `ev (1 ⊗ W) = R(e_a) ev`
  have hW1 : ev * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ W) =
      listRight (shoreFamily M) sort (Pi.single a 1) * ev := by
    rw [hW, show ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        (legMs (q := q) sort pc *
          adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1))) =
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs (q := q) sort pc) *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
            adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hev, legCap_mul_one_legMsGen (K := K) hP, legCap_rightGen (K := K) (L := L)]
  have hS : ev * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ W) * evᴴ =
      lam • listRight (shoreFamily M) sort (Pi.single a 1) := by
    rw [hW1, Matrix.mul_assoc, hgram, Matrix.mul_smul, Matrix.mul_one]
  -- the sum is `𝟙^* (ev (1 ⊗ W) ev^*) 𝟙`
  set ones : Matrix G Unit ℂ := Matrix.of fun _ _ => 1 with hones
  set Ωm : Matrix ((G × strType q [false]) × (G × strType q [true])) Unit ℂ :=
    Matrix.of fun b _ => capVecGen (K := K) M sort pc b with hΩm
  have hΩ : Ωm = evᴴ * ones := by
    ext b u
    rw [Matrix.mul_apply]
    simp [hΩm, hones, capVecGen, hev, Matrix.mulVec, dotProduct, Matrix.mul_apply, CodeFamily.frameUnit]
  have e1 : ∑ h : G × strType q [false], ∑ m₂ : G × strType q [true], ∑ m₁ : G × strType q [true],
      star (capVecGen (K := K) M sort pc (h, m₁)) * W m₁ m₂ * capVecGen (K := K) M sort pc (h, m₂) =
      (Ωmᴴ * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ W) * Ωm) () () := by
    simp only [hΩm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, zero_mul,
      mul_zero, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have e2 : Ωmᴴ * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ W) * Ωm =
      onesᴴ * (ev * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ W) * evᴴ) * ones := by
    rw [hΩ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, hS]
  have hone : ∀ g : G, ∑ g' : G, listRight (shoreFamily M) sort (Pi.single a 1) g g' =
      (Pi.single a (1 : ℂ) : G → ℂ) g := by
    intro g
    have e := congrFun (frameProd_eq_listRight (F := shoreFamily M) (sort := sort)
      ((shoreFamily M).frameUnit sort) (Pi.single a 1)) g
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] at e
    rw [← e]
    simp only [CodeFamily.frameProd, CodeFamily.frameUnit, one_mul]
    simp only [Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (shoreFamily M).frame_unit_mul sort g a
  simp only [hones, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    star_one, one_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hone]
  simp

/-- `K_h^* (W ⊗ Y) K_h = (Ω(h)^* W Ω(h)) Y`. -/
theorem capSlice_sandwichGen {L : Type} [Fintype L] [DecidableEq L] (h : G × strType q [false])
    (W : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) (Yl : Matrix L L ℂ) :
    (capSliceGen (K := K) (M := M) (pc := pc) (L := L) h)ᴴ * (W ⊗ₖ Yl) * capSliceGen (K := K) (M := M) (pc := pc) (L := L) h =
      (∑ m₂ : G × strType q [true], ∑ m₁ : G × strType q [true],
        star (capVecGen (K := K) M sort pc (h, m₁)) * W m₁ m₂ * capVecGen (K := K) M sort pc (h, m₂)) • Yl := by
  ext x x'
  simp only [capSliceGen, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, star_mul', apply_ite star, star_one, star_zero,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

include L in
/-- **The encoding is a multiple of an isometry**: `A_Y^* A_Y = λ₀`, when `ev ev^* = λ₀` and the leg `M`
is cut by an idempotent. -/
theorem liftEncoding_gramGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    (liftEncodingGen (K := K) Y)ᴴ * liftEncodingGen (K := K) Y = lam • 1 := by
  set φ := Y.Λ.φ with hφ
  -- (i) the encoding at each letter of `H` is `φ^* K_h`
  have hA : (liftEncodingGen (K := K) Y)ᴴ * liftEncodingGen (K := K) Y =
      ∑ h : G × strType q [false], (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) h)ᴴ * (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) h) := by
    ext x x'
    simp only [liftEncodingGen, capSliceGen, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hφ]
    simp only [mul_comm (capVecGen (K := K) M sort pc _) _]
  -- (ii)-(iii)
  have hB : φ * φᴴ = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      ((legMs (q := q) sort pc *
          adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single p.1 1)) ⊗ₖ
        Y.Λ.bim.l (Pi.single p.2 1)) := by
    rw [hφ, Y.Λ.φ_range, balanceWith, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hstep : ∀ h : G × strType q [false],
      (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) h)ᴴ * (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) h) =
        (capSliceGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) h)ᴴ * (φ * φᴴ) * capSliceGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) h := by
    intro h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hA]
  simp only [hstep, hB, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, capSlice_sandwichGen (K := K)]
  rw [Finset.sum_comm]
  have hs : ∀ p : G × G, ∑ h : G × strType q [false], ∑ m₂ : G × strType q [true], ∑ m₁ : G × strType q [true],
      star (capVecGen (K := K) M sort pc (h, m₁)) *
        (legMs (q := q) sort pc *
          adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single p.1 1)) m₁ m₂ *
        capVecGen (K := K) M sort pc (h, m₂) = lam := fun p => capVec_sandwichGen (K := K) (L := L) lam hgram hP p.1
  simp only [smul_smul, ← Finset.sum_smul, ← Finset.mul_sum, hs]
  simp only [mul_comm _ lam, ← smul_smul, ← Finset.smul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_smul, coUnit_sum_fst, one_smul]
  exact leftAction_unit_sum sort Y.Λ.bim.isLeftActionOf

/-- **`Ω^* (l(e_b) Q ⊗ 1) Ω = λ₀`** for every basis vector `e_b` of the list algebra. -/
theorem capVec_sandwich_leftGen (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (b : G) :
    ∑ m : G × strType q [true], ∑ h₂ : G × strType q [false], ∑ h₁ : G × strType q [false],
      star (capVecGen (K := K) M sort pc (h₁, m)) *
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) * legHs K sort pc) h₁ h₂ *
        capVecGen (K := K) M sort pc (h₂, m) = lam := by
  set ev := legCap K sort pc with hev
  set W := adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) * legHs K sort pc
    with hW
  have hW1 : ev * (W ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      listLeft (shoreFamily M) sort (Pi.single b 1) * ev := by
    rw [hW, show (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) *
          legHs K sort pc) ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) ⊗ₖ
            (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          (legHs K sort pc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hev, legCap_leftGen (K := K), Matrix.mul_assoc, legCap_mul_legHs_oneGen (K := K) hQ]
  have hS : ev * (W ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * evᴴ =
      lam • listLeft (shoreFamily M) sort (Pi.single b 1) := by
    rw [hW1, Matrix.mul_assoc, hgram, Matrix.mul_smul, Matrix.mul_one]
  set ones : Matrix G Unit ℂ := Matrix.of fun _ _ => 1 with hones
  set Ωm : Matrix ((G × strType q [false]) × (G × strType q [true])) Unit ℂ :=
    Matrix.of fun c _ => capVecGen (K := K) M sort pc c with hΩm
  have hΩ : Ωm = evᴴ * ones := by
    ext c u
    rw [Matrix.mul_apply]
    simp [hΩm, hones, capVecGen, hev, Matrix.mulVec, dotProduct, Matrix.mul_apply, CodeFamily.frameUnit]
  have e1 : ∑ m : G × strType q [true], ∑ h₂ : G × strType q [false], ∑ h₁ : G × strType q [false],
      star (capVecGen (K := K) M sort pc (h₁, m)) * W h₁ h₂ * capVecGen (K := K) M sort pc (h₂, m) =
      (Ωmᴴ * (W ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * Ωm) () () := by
    rw [Finset.sum_comm]
    simp only [hΩm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, zero_mul,
      mul_one, mul_zero, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : Ωmᴴ * (W ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * Ωm =
      onesᴴ * (ev * (W ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * evᴴ) * ones := by
    rw [hΩ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, hS]
  have hone : ∀ g : G, ∑ g' : G, listLeft (shoreFamily M) sort (Pi.single b 1) g g' =
      (Pi.single b (1 : ℂ) : G → ℂ) g := by
    intro g
    have e := congrFun (listLeft_mulVec (F := shoreFamily M) sort (Pi.single b 1) ((shoreFamily M).frameUnit sort)) g
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] at e
    rw [e]
    simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one]
    simp only [Fintype.sum_prod_type, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (shoreFamily M).frame_mul_unit sort g b
  simp only [hones, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    star_one, one_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hone]
  simp

/-- **The encoding at one letter `m` of `M`**: `K'_m : X^♮ → X^♮ ⊗ H`, `y ↦ y ⊗ Ω(·, m)`. -/
def capSliceRGen {L : Type} [Fintype L] [DecidableEq L] (m : G × strType q [true]) :
    Matrix (L × (G × strType q [false])) L ℂ :=
  Matrix.of fun a x => (if a.1 = x then 1 else 0) * capVecGen (K := K) M sort pc (a.2, m)

/-- `K'_m^* (Y ⊗ W) K'_m = (Ω(m)^* W Ω(m)) Y`. -/
theorem capSliceR_sandwichGen {L : Type} [Fintype L] [DecidableEq L] (m : G × strType q [true])
    (W : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) (Yl : Matrix L L ℂ) :
    (capSliceRGen (K := K) (M := M) (pc := pc) (L := L) m)ᴴ * (Yl ⊗ₖ W) * capSliceRGen (K := K) (M := M) (pc := pc) (L := L) m =
      (∑ h₂ : G × strType q [false], ∑ h₁ : G × strType q [false],
        star (capVecGen (K := K) M sort pc (h₁, m)) * W h₁ h₂ * capVecGen (K := K) M sort pc (h₂, m)) • Yl := by
  ext x x'
  simp only [capSliceRGen, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, star_mul', apply_ite star, star_one, star_zero,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **The second encoding is a multiple of an isometry**: `B_Y^* B_Y = λ₀`, when `ev ev^* = λ₀` and the leg
`H` is cut by an idempotent. -/
theorem liftEncodingR_gramGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    (liftEncodingRGen (K := K) Y)ᴴ * liftEncodingRGen (K := K) Y = lam • 1 := by
  set ψ := Y.Λ.ψ with hψ
  have hA : (liftEncodingRGen (K := K) Y)ᴴ * liftEncodingRGen (K := K) Y =
      ∑ m : G × strType q [true], (ψ * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m)ᴴ *
        (ψ * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m) := by
    ext x x'
    rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.mul_apply]
    rw [← Fintype.sum_prod_type']
    let e : (G × strType q [false]) × (Xo × (G × strType q [true])) ≃
        (G × strType q [true]) × ((G × strType q [false]) × Xo) :=
      { toFun := fun a => (a.2.2, (a.1, a.2.1)), invFun := fun b => (b.2.1, (b.2.2, b.1)),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    refine Fintype.sum_equiv e _ _ (fun a => ?_)
    simp only [e, Equiv.coe_fn_mk, liftEncodingRGen, capSliceRGen, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hψ, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hB : ψᴴ * ψ = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (Y.Λ.bim.r (Pi.single p.1 1) ⊗ₖ
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) * legHs K sort pc)) := by
    rw [hψ, Y.Λ.ψ_source, balanceWith, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hstep : ∀ m : G × strType q [true],
      (ψ * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m)ᴴ * (ψ * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m) =
        (capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m)ᴴ * (ψᴴ * ψ) * capSliceRGen (K := K) (M := M) (pc := pc) (L := Y.Λ.L) m := by
    intro m
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hA]
  simp only [hstep, hB, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, capSliceR_sandwichGen (K := K)]
  rw [Finset.sum_comm]
  have hs : ∀ p : G × G, ∑ m : G × strType q [true], ∑ h₂ : G × strType q [false], ∑ h₁ : G × strType q [false],
      star (capVecGen (K := K) M sort pc (h₁, m)) *
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) * legHs K sort pc) h₁ h₂ *
        capVecGen (K := K) M sort pc (h₂, m) = lam := fun p => capVec_sandwich_leftGen (K := K) lam hgram hQ p.2
  simp only [smul_smul, ← Finset.sum_smul, ← Finset.mul_sum, hs]
  simp only [mul_comm _ lam, ← smul_smul, ← Finset.smul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_smul, coUnit_sum_snd, one_smul]
  exact rightAction_unit_sum sort Y.Λ.bim.isRightActionOf

end SymPlGH.Paper.Section15Steps

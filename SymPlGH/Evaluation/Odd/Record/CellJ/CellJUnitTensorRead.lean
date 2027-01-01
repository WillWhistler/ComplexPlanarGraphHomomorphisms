module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeRangeOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit of a code on two words read at a pin by the tensor rule (Lemma 15.17)

Lemma 15.17 (the unit `ι ⊗ ι` of `J`), Lemma 15.17 (the tensor rule of the reading at the pair).

At the cell of a support pair (`RNatCell`), for actual units `f₁ : 𝟙 → X₁`, `f₂ : 𝟙 → X₂`:

* `pairReadAll_unitPair`: **the unit `λ⁻¹ (f₁ ⊗ f₂)` read at a pin `t` is a sum over the pins of products**,
  `Σ_x u₁ₓ(a) u₂ₓ(b)`, with `u₁ₓ = B_(x t) f₁(t)` (the block of the passage of the pins past `X₁`) and `u₂ₓ = f₂(x)`;
* `CellWordCode.embR_unitPair`: the same for the unit of a code on `X₁ X₂` carried by the isometry of its range;
* `unitLegL_kill`: **the second factor at a pin `s ≠ t₀` is killed by a map out of `X₂ W` read at `t₀`**, once the
  blocks of the identity of `X₂` are orthogonal projections (`PinCuts`, `cell_host_pin_cuts` for the host letters).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {X Z Z₀ Y' Y : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype Y'] [DecidableEq Y'] [Fintype Y] [DecidableEq Y]

/-- The entry of the block of the tensor rule at a unit coordinate: a sum over the pins of products. -/
theorem tensorRule_block_apply (c : Matrix (Z × X) (X × Z) ℂ) (h : Matrix (X × Y') (X × Y) ℂ)
    (g : Matrix (X × Z) (X × Z₀) ℂ) (t : X) (a : Z) (b : Y') (e₁ : Z₀) (e : Y) :
    (Fine.tensorRuleLeft c h t * (Fine.pointBlock t g ⊗ₖ (1 : Matrix Y Y ℂ))) (a, b) (e₁, e) =
      ∑ x, (∑ a', passageBlock c x t a a' * g (t, a') (t, e₁)) * h (x, b) (x, e) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fine.tensorRuleLeft, Matrix.sum_apply, kroneckerMap_apply,
    Fine.pointBlock_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a' _ => by ring

/-- A scalar times a sum of products is the sum of the scaled products. -/
theorem mul_sum_mul_assoc (c : ℂ) (F G : X → ℂ) : c * ∑ x, F x * G x = ∑ x, (c * F x) * G x := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

/-- **A block cut on the right by `Kₜ ⊗ 1` kills a vector cut by an orthogonal projection `Kₛ`.** -/
theorem cut_mul_kronecker_eq_zero {Z W W' Z₀ : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    [Fintype Z₀] [DecidableEq Z₀] (G : Matrix W' (Z × W) ℂ) (T : Matrix (Z × W) (Z × W) ℂ) (Kt Ks : Matrix Z Z ℂ)
    (F : Matrix Z Z₀ ℂ) (hG : G = G * (T * (Kt ⊗ₖ (1 : Matrix W W ℂ)))) (hF : Ks * F = F) (hK : Kt * Ks = 0) :
    G * (F ⊗ₖ (1 : Matrix W W ℂ)) = 0 := by
  have h0 : Kt * F = 0 := by rw [← hF, ← Matrix.mul_assoc, hK, Matrix.zero_mul]
  rw [hG, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h0, Matrix.mul_one,
    Matrix.zero_kronecker, Matrix.mul_zero, Matrix.mul_zero]

/-- The entry of a block applied to a vector beside the identity. -/
theorem block_mul_kronecker_one_apply {Z W W' Z₀ : Type} [Fintype Z] [Fintype W] [DecidableEq W]
    (G : Matrix W' (Z × W) ℂ) (F : Matrix Z Z₀ ℂ) (x' : W') (e : Z₀) (x : W) :
    (G * (F ⊗ₖ (1 : Matrix W W ℂ))) x' (e, x) = ∑ b, G x' (b, x) * F b e := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY

/-- **The first factor of the unit `λ⁻¹ (f₁ ⊗ f₂)` read at the pin `t`, at the pin `x`**: `B_(x t) f₁(t)`, the block of
the passage of the pins past `X₁` applied to `f₁` read at `t`. -/
def unitLegR {X₁ : Detectors.Alpha.AWords (LObjY)} (f₁ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁)
    (t x : oneSlotPt S) (a : Fine.wordTy (YB) ((CBaseY) X₁)) : ℂ :=
  ∑ a', passageBlock (cellPairPassMat Y X₁) x t a a' * pairReadAll Y f₁ (t, a') (t, ())

/-- **The second factor of the unit `λ⁻¹ (f₁ ⊗ f₂)` read at a pin, at the pin `x`**: `f₂` read at `x`. -/
def unitLegL {X₂ : Detectors.Alpha.AWords (LObjY)} (f₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₂)
    (x : oneSlotPt S) (b : Fine.wordTy (YB) ((CBaseY) X₂)) : ℂ :=
  pairReadAll Y f₂ (x, b) (x, ())

/-- **The unit `λ⁻¹ (f₁ ⊗ f₂)` read at a pin is a sum over the pins of products** (Lemma 15.17):
`Σ_x (B_(x t) f₁(t))(a) f₂(x)(b)`. -/
theorem pairReadAll_unitPair {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    {f₁ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁} {f₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₂}
    (hf₁ : f₁.hom ∈ (EActY).actual) (hf₂ : f₂.hom ∈ (EActY).actual) (t : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) (b : Fine.wordTy (YB) ((CBaseY) X₂)) :
    pairReadAll Y ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (f₁ ⊗ₘ f₂))
        (t, (cellAppendEquiv Y X₁ X₂).symm (a, b)) (t, ()) =
      ∑ x, unitLegR Y f₁ t x a * unitLegL Y f₂ x b := by
  have hc := pairReadAll_comp Y (f := (λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv) (g := f₁ ⊗ₘ f₂)
    (ActualClass.leftUnitor_inv_mem _) (actual_tensorHom_cell Y hf₁ hf₂)
  have hl := pairReadAll_leftUnitor_inv Y (U := 𝟙_ (Detectors.Alpha.AWords (LObjY))) trivial
  have ht := congrFun (congrFun (pairReadAll_tensorHom Y hf₁ hf₂) (t, (a, b))) (t, ((), ()))
  have hb := congrFun (congrFun (pointBlock_tensorRule (cellPairPassMat_checkerboard Y X₁)
    (h := pairReadAll Y f₂) (fun x x' u w h => pairReadAll_pinDiag Y hf₂ h u w) (pairReadAll Y f₁) t) (a, b)) ((), ())
  have hm := hc.trans ((congrArg (pairReadAll Y (f₁ ⊗ₘ f₂) * ·) hl).trans (Matrix.mul_one _))
  refine (congrFun (congrFun hm _) _).trans (ht.trans ?_)
  exact hb.trans (tensorRule_block_apply _ _ _ t a b () ())

/-- **The second factor at a pin `s` is killed by a map read at another pin `t₀`** when the blocks of the identity of
`X₂` are orthogonal projections (Section 15): `f₂` read at `s` lies in the cut `K_s` of `X₂`, and an
actual map `l : X₂ W → W` read at `t₀` is cut on the right by `K_(t₀)` beside the passage. -/
theorem unitLegL_kill {X₂ W : Detectors.Alpha.AWords (LObjY)} {f₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₂}
    {l : X₂ ⊗ W ⟶ W} (hf₂ : f₂.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hK : PinCuts (Y.cellIdBlock X₂)) {s t₀ : oneSlotPt S} (hs : s ≠ t₀) (x' x : Fine.wordTy (YB) ((CBaseY) W)) :
    ∑ b, unitLegL Y f₂ s b * pairReadAll Y l (t₀, x') (t₀, (cellAppendEquiv Y X₂ W).symm (b, x)) = 0 := by
  have hG := Y.cellReadBlock_mul_idBlock hl t₀
  have hT := Y.cellIdBlock_tensor X₂ W t₀
  have hF := Y.cellIdBlock_mul_readBlock hf₂ s
  have hG' : (Y.cellReadBlock l t₀).submatrix id (cellAppendEquiv Y X₂ W).symm =
      (Y.cellReadBlock l t₀).submatrix id (cellAppendEquiv Y X₂ W).symm *
        (tensorRuleLeft (cellPairPassMat Y X₂) (pairReadAll Y (𝟙 W)) t₀ *
          (Y.cellIdBlock X₂ t₀ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ))) := by
    rw [← hT, Matrix.submatrix_mul_equiv, hG]
  have hz := cut_mul_kronecker_eq_zero _ _ _ _ _ hG' hF (hK.orth t₀ s hs.symm)
  have he := (block_mul_kronecker_one_apply ((Y.cellReadBlock l t₀).submatrix id (cellAppendEquiv Y X₂ W).symm)
    (Y.cellReadBlock f₂ s) x' () x).symm.trans (congrFun (congrFun hz x') ((), x))
  refine Eq.trans ?_ he
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

namespace CellWordCode

variable {Y} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {e : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂} {mu : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁ ⊗ X₂} (K : CellWordCode Y (X₁ ⊗ X₂) e mu u)

/-- **The unit of a code on `X₁ X₂` with unit `λ⁻¹ (f₁ ⊗ f₂)`, carried by the isometry of its range, at a pin**: a
sum over the pins of products of the two factors (Lemma 15.17), in the form of the premise `hu` of
`coordMidSlice_unit_of_support_sum`. -/
theorem embR_unitPair {f₁ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁} {f₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₂}
    (hf₁ : f₁.hom ∈ (EActY).actual) (hf₂ : f₂.hom ∈ (EActY).actual)
    (hu₀ : u = (λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (f₁ ⊗ₘ f₂)) (t : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) (b : Fine.wordTy (YB) ((CBaseY) X₂)) :
    ∑ g, K.embR (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) g * K.codeR.η g () =
      ∑ x, (K.b * unitLegR Y f₁ t x a) * unitLegL Y f₂ x b := by
  have e1 := K.embR_unit_apply (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b)))
  have e2 : K.unitW (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) () =
      K.b * ∑ p, rhat Y u (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) p *
        CellWordCode.unitA Y p () := rfl
  have hv : cellKeptEquiv Y (X₁ ⊗ X₂) ((cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) =
      (cellAppendEquiv Y X₁ X₂).symm (a, b) := Equiv.apply_symm_apply _ _
  have h0 : ∀ p : openedIdx S (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY)))), p ≠ (t, ()) →
      rhat Y u (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) p *
        CellWordCode.unitA Y p () = 0 := fun p hp => by
    have hp1 : t ≠ p.1 := fun h => hp (Prod.ext h.symm rfl)
    exact mul_eq_zero_of_left (pairReadAll_pinDiag Y K.hu hp1 _ _) _
  have h1 : ∑ p, rhat Y u (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) p *
      CellWordCode.unitA Y p () = pairReadAll Y u (t, (cellAppendEquiv Y X₁ X₂).symm (a, b)) (t, ()) :=
    ((Fintype.sum_eq_single (t, ()) h0).trans (mul_one _)).trans
      (congrArg (fun v => pairReadAll Y u (t, v) (t, ())) hv)
  have h2 := (congrArg (fun g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁ ⊗ X₂ => pairReadAll Y g
    (t, (cellAppendEquiv Y X₁ X₂).symm (a, b)) (t, ())) hu₀).trans
    (pairReadAll_unitPair Y hf₁ hf₂ t a b)
  have h3 : K.b * ∑ p, rhat Y u (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) p *
      CellWordCode.unitA Y p () = ∑ x, (K.b * unitLegR Y f₁ t x a) * unitLegL Y f₂ x b :=
    (congrArg (K.b * ·) (h1.trans h2)).trans (mul_sum_mul_assoc _ _ _)
  exact e1.trans (e2.trans h3)

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15CentreBundleChannel

/-!
# Lemma 15.68: the slices of the action of a lift have the Gram of the object

Lemma 15.68 (the adjoint of the action), Lemma 15.43(iv).

The lift carried past `Vᵛ` and cut at the place (`liftPastDual`) has the Gram `Q_H ⊗ 1` on its output, since the
free reading lands in the product over `𝒪` and `ψ ψ^* = Q_H ⊗ 1` (`liftPastDual_gram`). Read by `𝟙^*` on the
lists, its blocks `N_(l, x)` at the object coordinates satisfy `Σ_l N_(l, x) N_(l, x')^* = [x = x'] 1`
(`sum_liftJunctionBlock_gram`). So the slices of the action `υ_l = Σ_x a(x) (N_(l, x) ⊗ 1)` of a lift
(`placeSlice_liftPairAct_junction`) have the Gram of the action of the object: `Σ_l υ_l υ_l^* = Σ_x a(x) a(x)^*`
(`liftPairAct_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- A sum over the one-letter string `Vᵛ` is a sum over its coordinates. -/
theorem sum_strType_single (q : ℕ) (b : Bool) (f : strType q [b] → ℂ) : ∑ p, f p = ∑ i : Fin q, f (i, ()) := by
  let e : Fin q ≃ strType q [b] :=
    { toFun := fun i => (i, ()), invFun := fun p => p.1, left_inv := fun _ => rfl, right_inv := fun ⟨_, ()⟩ => rfl }
  exact (Fintype.sum_equiv e (fun i => f (i, ())) f fun _ => rfl).symm

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

/-- **The Gram of the lift carried past `Vᵛ`** (Lemma 15.43(iv)): `ψ̃ ψ̃^* = Q_H ⊗ 1`, the free reading landing in the
product over `𝒪`, on which `ψ` is read, and `ψ ψ^* = Q_H ⊗ 1`. -/
theorem liftPastDual_gram (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    liftPastDual Y * (liftPastDual Y)ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  unfold liftPastDual
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (freeR _ _),
    freeR_range hM Y.Λ.bim.isRightActionOf (bimod_r_point_herm hM Y.Λ.bim), ← Matrix.mul_assoc,
    psi_balance hpc Y, Y.Λ.ψ_range]

/-- **The block of the lift carried past `Vᵛ` at an object coordinate, read by `𝟙^*` on the lists**:
`N_(l, x)(c, i) = Σ_g ψ̃((g, c), x; l, i)`. -/
def liftJunctionBlock (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (l : Y.Λ.L) (x : Xo) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun c i => ∑ g : G, liftPastDual Y ((g, (c, ())), x) (l, (i, ()))

/-- **The blocks of the lift read by `𝟙^*` are orthonormal over the lift**: `Σ_l N_(l, x) N_(l, x')^* = [x = x'] 1`. -/
theorem sum_liftJunctionBlock_gram (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (x x' : Xo) :
    ∑ l, liftJunctionBlock Y l x * (liftJunctionBlock Y l x')ᴴ = if x = x' then 1 else 0 := by
  have hF := liftPastDual_gram hpc Y
  have hE : ∀ (g g' : G) (c c' : Fin q), ∑ l, ∑ i : Fin q, liftPastDual Y ((g, (c, ())), x) (l, (i, ())) *
      star (liftPastDual Y ((g', (c', ())), x') (l, (i, ()))) =
      Qh (g, (c, ())) (g', (c', ())) * (if x = x' then 1 else 0) := by
    intro g g' c c'
    have k := congrFun (congrFun hF ((g, (c, ())), x)) ((g', (c', ())), x')
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at k
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at k
    rw [← k]
    exact Finset.sum_congr rfl fun l _ => (sum_strType_single q false fun p =>
      liftPastDual Y ((g, (c, ())), x) (l, p) * star (liftPastDual Y ((g', (c', ())), x') (l, p))).symm
  ext c c'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, liftJunctionBlock, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum,
    Finset.sum_mul, Finset.mul_sum]
  calc ∑ l, ∑ i : Fin q, ∑ g' : G, ∑ g : G, liftPastDual Y ((g, (c, ())), x) (l, (i, ())) *
        star (liftPastDual Y ((g', (c', ())), x') (l, (i, ())))
      = ∑ g' : G, ∑ g : G, ∑ l, ∑ i : Fin q, liftPastDual Y ((g, (c, ())), x) (l, (i, ())) *
        star (liftPastDual Y ((g', (c', ())), x') (l, (i, ()))) :=
        SymPlGH.Evaluation.Odd.Codes.sum_comm₄ _
    _ = ∑ g : G, ∑ g' : G, ∑ l, ∑ i : Fin q, liftPastDual Y ((g, (c, ())), x) (l, (i, ())) *
        star (liftPastDual Y ((g', (c', ())), x') (l, (i, ()))) := Finset.sum_comm
    _ = (∑ g : G, ∑ g' : G, Qh (g, (c, ())) (g', (c', ()))) * (if x = x' then 1 else 0) := by
        simp only [hE, Finset.sum_mul]
    _ = _ := by
        rw [sum_legHs hpc]
        by_cases hx : x = x'
        · rw [if_pos hx, if_pos hx, mul_one]
          by_cases hc : c = c'
          · subst hc
            rw [if_pos rfl, Matrix.one_apply_eq]
          · have : ((c', ()) : strType q [false]) ≠ (c, ()) := fun h => hc (congrArg Prod.fst h).symm
            rw [if_neg this, Matrix.one_apply_ne hc]
        · rw [if_neg hx, if_neg hx, mul_zero, Matrix.zero_apply]

/-- **The slice of the action of a lift**: `υ_l = Σ_x a(x) (N_(l, x) ⊗ 1)`. -/
theorem placeSlice_liftPairAct_junction (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (l : Y.Λ.L) :
    placeSlice (liftPairAct Y a) l =
      ∑ x, a x * (liftJunctionBlock Y l x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext o i
  simp only [placeSlice, Matrix.submatrix_apply, id, liftPairAct, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, liftJunctionBlock,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  calc ∑ g : G, ∑ c : Fin q, ∑ x, liftPastDual Y ((g, (c, ())), x) (l, (i.1, ())) * a x o (c, i.2)
      = ∑ c : Fin q, ∑ x, ∑ g : G, liftPastDual Y ((g, (c, ())), x) (l, (i.1, ())) * a x o (c, i.2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ x, ∑ c : Fin q, ∑ g : G, a x o (c, i.2) * liftPastDual Y ((g, (c, ())), x) (l, (i.1, ())) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- **The slices of the action of a lift have the Gram of the action of the object** (Lemma 15.68):
`Σ_l υ_l υ_l^* = Σ_x a(x) a(x)^*`. -/
theorem liftPairAct_gram (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    ∑ l, placeSlice (liftPairAct Y a) l * (placeSlice (liftPairAct Y a) l)ᴴ = ∑ x, a x * (a x)ᴴ := by
  set N := liftJunctionBlock Y with hN
  have hG := sum_liftJunctionBlock_gram hpc Y
  calc ∑ l, placeSlice (liftPairAct Y a) l * (placeSlice (liftPairAct Y a) l)ᴴ
      = ∑ l, ∑ x, ∑ x', a x * ((N l x * (N l x')ᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (a x')ᴴ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [placeSlice_liftPairAct_junction, Matrix.conjTranspose_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.mul_assoc, ← Matrix.mul_assoc (N l x ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          ← Matrix.mul_assoc]
    _ = ∑ x, ∑ x', a x * ((∑ l, N l x * (N l x')ᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (a x')ᴴ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place, Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ x, a x * (a x)ᴴ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · rw [hG, if_pos rfl, Matrix.one_kronecker_one, Matrix.mul_one]
        · intro x' _ hx
          rw [hG, if_neg (Ne.symm hx), Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
        · simp

end Lift

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Problem.CubePairCoordinates
public import SymPlGH.Problem.Ordinary.OrdinaryCubeSymmetricLog

@[expose] public section

attribute [local simp] Function.swap

/-!
# Isolate one physical pair in a matched log block

Clearing the selected bits leaves every other bit in its
original place. It separates both the tied disagreement
matrix and the matched skew matrix into a two-bit part and
a function of just the remaining bits.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube)
open SymPlGH.SheetSelector (bitSign)
open scoped Classical Matrix BigOperators

private theorem sum_split_at_pair {ι : Type*} [Fintype ι] (a b : ι) (distinct : a ≠ b)
    (f g : ι → ℝ) (agree : ∀ k, k ≠ a → k ≠ b → f k = g k) :
    ∑ k, f k = (∑ k, g k) + (f a - g a) + (f b - g b) := by
  calc
    _ = ∑ k, (g k + (if k = a then f a - g a else 0) + (if k = b then f b - g b else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases eq_or_ne k a with rfl | offA
      · simp [distinct]
      · rcases eq_or_ne k b with rfl | offB
        · simp [offA]
        · simp [offA,offB,agree k offA offB]
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable {d groups : ℕ} (group : Fin d → Fin groups) (g : Fin groups)

local notation "J" => {k : Fin d // group k = g}

private theorem clear_pair_value {a b : Fin d} (distinct : a ≠ b) (x : Cube d) {k : Fin d}
    (offA : k ≠ a) (offB : k ≠ b) :
    (splitPhysicalBitPair a b distinct).symm ((false,false),(splitPhysicalBitPair a b distinct x).2) k = x k :=
  splitPhysicalBitPair_symm_rest a b distinct ((false,false),(splitPhysicalBitPair a b distinct x).2) ⟨k,offA,offB⟩

/-- The tied disagreement in the selected group splits as
its two selected bit errors and the original disagreement
with both selected bits cleared. -/
theorem tiedDisagreementLog_split_matchedPair (a b : J) (distinct : a.val ≠ b.val)
    (x y : Cube d) :
    let e := splitPhysicalBitPair a.val b.val distinct
    let clear (x : Cube d) := e.symm ((false,false),(e x).2)
    let H := cubeDisagreementLog 0 (fun k : Fin d => if group k = g then 1 else 0)
    H x y = ((if x a.val = y a.val then 0 else 1) + (if x b.val = y b.val then 0 else 1)) +
      H (clear x) (clear y) := by
  intro e clear H
  let term (x y : Cube d) (k : Fin d) : ℝ :=
    if x k = y k then 0 else if group k = g then 1 else 0
  have same (k : Fin d) (offA : k ≠ a.val) (offB : k ≠ b.val) :
      term x y k = term (clear x) (clear y) k := by
    simp only [term,clear,e,clear_pair_value distinct x offA offB,clear_pair_value distinct y offA offB]
  have atA (x : Cube d) : clear x a.val = false := splitPhysicalBitPair_symm_first _ _ distinct _
  have atB (x : Cube d) : clear x b.val = false := splitPhysicalBitPair_symm_second _ _ distinct _
  change 0 + (∑ k, term x y k) = _ + (0 + ∑ k, term (clear x) (clear y) k)
  rw [sum_split_at_pair a.val b.val distinct _ _ same]
  simp only [term,atA,atB,a.property,b.property,ite_true,sub_zero,zero_add]
  ring

/-- The matched skew block splits at one physical pair. The
coefficient is that pair's actual matrix entry and the rest
of the block retains its original spectator coordinates. -/
theorem matchedSkewLog_split_matchedPair
    (α : Matrix J J ℝ) (skew : αᵀ = -α) (matching : J ≃ J)
    (involutive : Function.Involutive matching)
    (support : ∀ i j, α i j ≠ 0 ↔ i = matching j)
    (a : J) (distinct : a.val ≠ (matching a).val) (x y : Cube d) :
    let b := matching a
    let e := splitPhysicalBitPair a.val b.val distinct
    let clear (x : Cube d) := e.symm ((false,false),(e x).2)
    let sign (x : Cube d) (k : J) := bitSign (x k.val)
    (sign x) ⬝ᵥ α *ᵥ (sign y) =
      α a b * (sign x a * sign y b - sign x b * sign y a) +
        (sign (clear x)) ⬝ᵥ α *ᵥ (sign (clear y)) := by
  intro b e clear sign
  have off : a ≠ b := fun eq => distinct (congrArg Subtype.val eq)
  have back : matching b = a := involutive a
  let term (x y : Cube d) (k : J) := sign x k * (α k (matching k) * sign y (matching k))
  have read (x y : Cube d) : (sign x) ⬝ᵥ α *ᵥ (sign y) = ∑ k, term x y k := by
    apply Finset.sum_congr rfl
    intro k _
    change sign x k * (∑ h, α k h * sign y h) = term x y k
    rw [Finset.sum_eq_single (matching k)]
    · intro h _ aside
      have z : α k h = 0 := by
        by_contra live
        exact aside (((congrArg matching ((support k h).mp live)).trans (involutive h)).symm)
      simp [z]
    · simp
  have same (k : J) (offA : k ≠ a) (offB : k ≠ b) : term x y k = term (clear x) (clear y) k := by
    have offA' : matching k ≠ a := fun same => offB ((involutive k).symm.trans (congrArg matching same))
    have offB' : matching k ≠ b := fun same => offA (matching.injective same)
    have h (v : Cube d) (k : J) (offA : k ≠ a) (offB : k ≠ b) : clear v k.val = v k.val :=
      clear_pair_value distinct v (fun eq => offA (Subtype.ext eq)) (fun eq => offB (Subtype.ext eq))
    simp only [term,sign,h x k offA offB,h y (matching k) offA' offB']
  have atA (x : Cube d) : clear x a.val = false := splitPhysicalBitPair_symm_first _ _ distinct _
  have atB (x : Cube d) : clear x b.val = false := splitPhysicalBitPair_symm_second _ _ distinct _
  have reverse : α b a = -α a b := congrFun (congrFun skew a) b
  rw [read,read,sum_split_at_pair a b off _ _ same]
  change _ + (term x y a - term (clear x) (clear y) a) +
    (term x y b - term (clear x) (clear y) b) = _
  have ahead : matching a = b := rfl
  simp only [term,ahead,back,sign,atA,atB,bitSign,reverse]
  ring

end SymPlGH.GHStatement

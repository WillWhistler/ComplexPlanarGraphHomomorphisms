module

public import PlanarHom.MainStructuralSupportTransport

/-!
# Nonnegative structure on the distinct rows of a sampled return

The literal twin quotient of a pullback table is the base table
when the base rows are distinct and every colour has a fibre.
Forgetting the weight constraints in the quotient classification and
removing a positive common entry scale recovers the base structure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.Structures
open scoped Classical

private theorem nonnegativeClass_relabel {V W : Type} {M : Matrix V V ℝ}
    (h : NonnegativeClass M) (e : W ≃ V) :
    NonnegativeClass (fun x y => M (e x) (e y)) := by
  obtain ⟨n, block, covers, off, blocks⟩ := h
  refine ⟨n, block ∘ e, covers.comp e.surjective, fun x y h => off (e x) (e y) h, ?_⟩
  intro r
  exact (blocks r).equiv (e.subtypeEquiv (fun _ => Iff.rfl))

private theorem nonnegativeClass_positiveScale {V : Type} {M : Matrix V V ℝ}
    (h : NonnegativeClass M) (c : ℝ) (positive : 0 < c) :
    NonnegativeClass (fun i j => c * M i j) := by
  obtain ⟨n, block, covers, off, blocks⟩ := h
  refine ⟨n, block, covers, fun i j h => by
    change c * M i j = 0
    rw [off i j h, mul_zero], ?_⟩
  intro s
  let a := Real.sqrt c
  have hpos : 0 < a := Real.sqrt_pos.mpr positive
  have sq : a * a = c := Real.mul_self_sqrt positive.le
  cases blocks s with
  | zero e hz => exact .zero e (fun i j => by
      change c * M i.val j.val = 0
      rw [hz i j, mul_zero])
  | positive k d hk b ρ hb hρ e hM =>
    refine .positive k d hk (fun i => a * b i) ρ (fun i => mul_pos hpos (hb i)) hρ e ?_
    intro i j
    change c * M i.val j.val = _
    rw [hM i j, ← sq]
    ring
  | bipartite k l d hk hl b f ρ hb hf hρ e hM =>
    refine .bipartite k l d hk hl (fun i => a * b i) (fun j => a * f j) ρ
      (fun i => mul_pos hpos (hb i)) (fun j => mul_pos hpos (hf j)) hρ e ?_
    intro i j
    change c * M i.val j.val = _
    rw [hM i j]
    cases (e i).1 <;> cases (e j).1 <;> simp only [bipartiteAmplitude, zero_mul, mul_zero] <;>
      rw [← sq] <;> ring

/-- The realized base gains the full unweighted structural class
from a scaled pullback of it with classified positive vertex weights. -/
theorem nonnegativeClass_of_scaledRowPullback
    {V W : Type} [Fintype V] (M : Matrix V V ℝ) (Q : Matrix W W ℝ) (w : V → ℝ)
    (symmetric : ∀ x y, M x y = M y x)
    (classified : PositiveVertexWeightClass M w symmetric)
    (f : V → W) (covers : Function.Surjective f) (distinct : Function.Injective Q)
    (c : ℝ) (positive : 0 < c) (pullback : ∀ i j, M i j = c * Q (f i) (f j)) :
    NonnegativeClass Q := by
  have same (i j : V) : (Twins.rowSetoid M) i j ↔ f i = f j := by
    constructor
    · intro rows
      apply distinct
      funext y
      obtain ⟨v, rfl⟩ := covers y
      have eq := rows v
      rw [pullback i v, pullback j v] at eq
      exact mul_left_cancel₀ positive.ne' eq
    · intro eq y
      rw [pullback i y, pullback j y, eq]
  let g : Quotient (Twins.rowSetoid M) → W := Quotient.lift f (fun i j h => (same i j).mp h)
  have gi : Function.Injective g := by
    intro i j h
    induction i using Quotient.inductionOn with
    | h a =>
      induction j using Quotient.inductionOn with
      | h b => exact Quotient.sound ((same a b).mpr h)
  have gs : Function.Surjective g := by
    intro j
    obtain ⟨i, hi⟩ := covers j
    exact ⟨Quotient.mk _ i, hi⟩
  let e := Equiv.ofBijective g ⟨gi, gs⟩
  have read (i j : Quotient (Twins.rowSetoid M)) :
      Twins.quotientMatrix M symmetric i j = c * Q (e i) (e j) := by
    induction i using Quotient.inductionOn with
    | h a =>
      induction j using Quotient.inductionOn with
      | h b => exact pullback a b
  have structureClass := nonnegativeClass_relabel classified.unweighted e.symm
  have matrix :
      (fun i j => Twins.quotientMatrix M symmetric (e.symm i) (e.symm j)) =
        (fun i j => c * Q i j) := by
    funext i j
    rw [read, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [matrix] at structureClass
  have dropScale := nonnegativeClass_positiveScale structureClass c⁻¹ (inv_pos.mpr positive)
  have unscaled : (fun i j => c⁻¹ * (c * Q i j)) = Q := by
    funext i j
    rw [← mul_assoc, inv_mul_cancel₀ positive.ne', one_mul]
  rwa [unscaled] at dropScale

end SymPlGH.TwoSorted

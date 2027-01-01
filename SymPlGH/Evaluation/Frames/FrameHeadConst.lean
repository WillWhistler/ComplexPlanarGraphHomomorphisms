module

public import SymPlGH.Evaluation.Frames.Frame

/-!
# Elements of the frame constant in a slot multiply like their restrictions (Section 13)

Lemma 13.19 (the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors) and Lemma 15.17 (the old codes inside the regular opening of the extended family of
codes).

The frame product interleaves the factors through the crossings of the codes. An element of the
frame on the slots `0, …, N` that does not depend on the label at slot `0` is the unit of the code
at slot `0` tensored with an element of the frame on the slots `1, …, N`. Products of such elements
are again such elements, and the product is the frame product on the slots `1, …, N`
(`frameProd_headConst`): the second factor passes the code at slot `0` only through its unit,
which every crossing fixes (`CodeFamily.unitFlip`, cabled by `cableBlocks_unitFlip`). So the frame
on fewer slots is a unital subalgebra of the frame on more slots
(`headConst_frameUnit`, `frameProd_headConst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The frame product of two elements, as functions on the tuples. -/
def frameProd {N : ℕ} (sort : Fin N → σ) (v w : F.Tup sort → ℂ) : F.Tup sort → ℂ :=
  fun z => ∑ x, ∑ y, F.frameMul sort z (x, y) * v x * w y

/-- An element of the frame on the slots `1, …, N`, as an element on the slots `0, …, N` constant
in slot `0`. -/
def headConst {N : ℕ} (sort : Fin (N + 1) → σ) (v : F.Tup (fun i : Fin N => sort i.succ) → ℂ) :
    F.Tup sort → ℂ :=
  fun x => v (Fin.tail x)

/-- Summing the head crossing over the output head colour gives the indicator of `a = c`. -/
theorem headCross_rowSum {N : ℕ} (sort : Fin (N + 1) → σ) (a c : F.Tup (fun i : Fin N => sort i.succ))
    (z₀ : F.X (sort 0)) :
    ∑ y₀, F.headCross sort a c z₀ y₀ = if a = c then 1 else 0 := by
  have h := congrFun (cableBlocks_unitFlip (Y := F.X (sort 0))
    (fun i : Fin N => F.cross (sort i.succ) (sort 0)) (fun i a b => F.unitFlip _ _ a b) a c) z₀
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  rw [headCross, h]
  split_ifs <;> simp

/-- **Elements constant in the first slot multiply like their restrictions.** -/
theorem frameProd_headConst {N : ℕ} (sort : Fin (N + 1) → σ)
    (v w : F.Tup (fun i : Fin N => sort i.succ) → ℂ) :
    F.frameProd sort (F.headConst sort v) (F.headConst sort w) =
      F.headConst sort (F.frameProd (fun i : Fin N => sort i.succ) v w) := by
  funext z
  simp only [frameProd, headConst]
  rw [F.sum_tup_succ sort]
  calc ∑ x₀ : F.X (sort 0), ∑ x' : F.Tup (fun i : Fin N => sort i.succ), ∑ y : F.Tup sort,
        F.frameMul sort z (Fin.cons x₀ x', y) * v (Fin.tail (Fin.cons x₀ x' : F.Tup sort)) * w (Fin.tail y)
      = ∑ x₀ : F.X (sort 0), ∑ x' : F.Tup (fun i : Fin N => sort i.succ), ∑ y₀ : F.X (sort 0),
          ∑ y' : F.Tup (fun i : Fin N => sort i.succ),
          F.frameMul sort z (Fin.cons x₀ x', Fin.cons y₀ y') * v x' * w y' := by
        refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [F.sum_tup_succ sort]
        simp only [Fin.tail_cons]
    _ = ∑ x' : F.Tup (fun i : Fin N => sort i.succ), ∑ y₀ : F.X (sort 0),
          ∑ y' : F.Tup (fun i : Fin N => sort i.succ),
          (∑ a, F.headCross sort a x' (z 0) y₀ *
            F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, y')) * v x' * w y' := by
        rw [Finset.sum_eq_single (z 0)]
        · simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons, ite_true]
        · intro b _ hb
          simp only [frameMul_succ, Fin.cons_zero, hb, ite_false, zero_mul, Finset.sum_const_zero]
        · simp
    _ = ∑ x' : F.Tup (fun i : Fin N => sort i.succ), ∑ y' : F.Tup (fun i : Fin N => sort i.succ),
          F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (x', y') * v x' * w y' := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        have e : ∀ y₀, (∑ a, F.headCross sort a x' (z 0) y₀ *
            F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, y')) * v x' * w y' =
            ∑ a, F.headCross sort a x' (z 0) y₀ *
              (F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, y') * v x' * w y') := by
          intro y₀
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp only [e]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, headCross_rowSum, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The unit of the frame is constant in every slot. -/
theorem headConst_frameUnit {N : ℕ} (sort : Fin (N + 1) → σ) :
    F.headConst sort (F.frameUnit (fun i : Fin N => sort i.succ)) = F.frameUnit sort := rfl

end SymPlGH.Evaluation.Frames.CodeFamily

module

public import SymPlGH.Evaluation.Odd.Record.FrameDatum
public import SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotentAlgebraic
public import SymPlGH.Evaluation.Frames.SlotResolutionAlgebraic

/-!
# The odd record datum at an algebraic root

See Section 14. When the compressed product and
unit of the regular range have algebraic entries, the minimal central idempotent `e` taken as the
root of the odd datum can be chosen with algebraic entries
(`exists_minimal_central_idem_algebraic`); the datum at `e` has all its laws
(`exists_oddFrameDatum_laws_algebraic`). For a family with algebraic crossings the frame product is
algebraic (`frameMul_algebraic`), so with the algebraic slot resolution
(`slotResolution_exists_algebraic`) the compressed product and unit are algebraic and some slot
resolution and root give the datum with all its laws (`exists_oddFrameDatum_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record OddFrame

private theorem alg_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun i hi =>
    mem_algebraicClosure_iff.mpr (h i hi))

private theorem alg_ite (p : Prop) [Decidable p] {z : ℂ} (h : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (if p then z else 0) := by
  split
  · exact h
  · exact isAlgebraic_zero

private theorem alg_list_prod {X : Type} [Fintype X] [DecidableEq X] :
    ∀ L : List (Matrix X X ℂ), (∀ M ∈ L, ∀ i j, IsAlgebraic ℚ (M i j)) →
      ∀ i j, IsAlgebraic ℚ (L.prod i j)
  | [], _ => fun i j => by
    rw [List.prod_nil, Matrix.one_apply]
    exact alg_ite _ isAlgebraic_one
  | M :: L, h => fun i j => by
    rw [List.prod_cons, Matrix.mul_apply]
    exact alg_sum _ _ fun t _ => (h M (List.mem_cons_self ..) i t).mul
      (alg_list_prod L (fun N hN => h N (List.mem_cons_of_mem _ hN)) t j)

/-- **The frame product of a family with algebraic crossings is algebraic.** -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.frameMul_algebraic {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
    (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) :
    ∀ {N : ℕ} (sort : Fin N → σ) z xy, IsAlgebraic ℚ (F.frameMul sort z xy)
  | 0, _, _, _ => isAlgebraic_one
  | N + 1, sort, z, xy => by
    change IsAlgebraic ℚ (if xy.1 0 = z 0 then
      ∑ a : F.Tup (fun i : Fin N => sort i.succ), F.headCross sort a (Fin.tail xy.1) (z 0) (xy.2 0) *
        F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, Fin.tail xy.2) else 0)
    refine alg_ite _ (alg_sum _ _ fun a _ => IsAlgebraic.mul ?_
      (SymPlGH.Evaluation.Frames.CodeFamily.frameMul_algebraic F alg _ _ _))
    refine alg_list_prod _ ?_ _ _
    intro M hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    intro u v
    exact alg _ _ _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {q : ℕ} (V Vd W Wd : F.Carrier (Fin q))
  {nf : Bool → ℕ} (fields : ∀ s, Fin (nf s) → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin 4 → σ)
  (rd : ∀ a, F.Reader (oddCarrier V Vd W Wd a) (letterSort a))

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Problem.Marked.MarkedUniformOperators
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Even.Direct.Route.RouteCouponBank
public import SymPlGH.Even.Direct.Even.EvenRouteBankFrame

/-!
# The placed identity of a word of placed letters

Theorem 14.1 (a word of letters is placed on the concatenation of the
physical words of its letters, with the ordered product of their charts).

For placed letters (`BankLetters`), the identity of every word is a bank member at the chart of the word
(`BankLetters.tupleChart_wire`): the empty gadget for the empty word, the placed identity of a letter, the parallel
join for a tensor. With `chart_mem_of_projection` this gives the two chart memberships that `compress_mem` takes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {L : Type} {A : Alphabet L}

namespace BankLetters

variable (B : BankLetters A R)

/-- **The placed identity of a word of placed letters** (Theorem 14.1). -/
theorem tupleChart_wire : ∀ W : Word L,
    (1 : Matrix (Index A.dim W) (Index A.dim W) ℂ) ∈ R.currentCodeMapBank (shores (B.realization.realize W))
      (shores (B.realization.realize W)) (currents (B.realization.realize W)) (currents (B.realization.realize W))
      (B.tupleChart W) (B.tupleChart W)
  | .empty => by
    obtain ⟨G', hG'⟩ : ∃ G' : MarkedRectangularOperator R (shores (B.realization.realize .empty))
        (shores (B.realization.realize .empty)) (currents (B.realization.realize .empty))
        (currents (B.realization.realize .empty)), ∀ y x, G'.table y x = 1 :=
      ⟨(UniformNeutralMarkedOperator.empty R false).castWordsAndCurrents (funext fun i => i.elim0)
        (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0),
        fun y x => (congrFun (congrFun (MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _) y) x).trans
          (UniformNeutralMarkedOperator.table_empty R false y x)⟩
    refine ⟨G', 1, one_ne_zero, ?_⟩
    ext y x
    simp only [Matrix.map_apply, hG', Matrix.smul_apply, Matrix.mul_one, map_one, one_smul]
    simp only [tupleChart]
    show (1 : ℂ) = ∑ j : Index A.dim (Word.empty : Word L), (1 : ℂ) * star (1 : ℂ)
    simp
  | .letter a => B.wire a
  | .tensor X Y => by
    have h := R.currentCodeMapBank_parallel (tupleChart_wire X) (tupleChart_wire Y)
    rw [Matrix.one_kronecker_one] at h
    have e1 : shores (B.realization.realize (.tensor X Y)) =
        Fin.append (shores (B.realization.realize X)) (shores (B.realization.realize Y)) := shores_tensor _ _
    have e2 : currents (B.realization.realize (.tensor X Y)) =
        Fin.append (currents (B.realization.realize X)) (currents (B.realization.realize Y)) := currents_tensor _ _
    rw [e1, e2]
    exact h


/-- **The chart of a word is a bank member from the chart to the colourings, and its adjoint back** (Theorem 14.1):
the range projection of the chart of a word is the table of a gadget up to a nonzero scalar. -/
theorem tupleChart_mem (W : Word L) :
    B.tupleChart W ∈ R.currentCodeMapBank (shores (B.realization.realize W)) (shores (B.realization.realize W))
      (currents (B.realization.realize W)) (currents (B.realization.realize W)) (B.tupleChart W) 1 ∧
    (B.tupleChart W)ᴴ ∈ R.currentCodeMapBank (shores (B.realization.realize W)) (shores (B.realization.realize W))
      (currents (B.realization.realize W)) (currents (B.realization.realize W)) 1 (B.tupleChart W) := by
  obtain ⟨G, s, hs, read⟩ := B.tupleChart_wire W
  rw [Matrix.mul_one] at read
  exact R.chart_mem_of_projection G s hs read

end BankLetters

end SymPlGH.Evaluation.Odd

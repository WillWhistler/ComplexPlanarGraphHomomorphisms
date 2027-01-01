module

public import SymPlGH.Evaluation.Odd.Selection.SuperComparison

/-!
# The trivial parity: the graded theory is the ungraded one

For the trivial parity (`MatchingCutAlgebra.trivialParity`, all coordinates even, on one common unit
component) the graded
commutant of the vacuum is its commutant (`gComm_trivial`), every graded block unit is an ungraded
block unit (`superBlock_eq_blockUnit`), and the loops of the graded blocks are the loops of
`Loops.lean` (`gloop_trivial`). So the ungraded block code, loops and comparison code are the case
`γ = 1` of the graded ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra) (hfac : A.Factor)

/-- For the trivial parity the grading operator is the identity. -/
theorem gradingOp_trivial : gradingOp (A.trivialParity hfac).par = 1 := by
  change gradingOp (0 : A.ι → ZMod 2) = 1
  simp [gradingOp, sgn_zero]

/-- For the trivial parity every element is even. -/
theorem evenPart_trivial (x : Matrix (A.trivialParity hfac).ι (A.trivialParity hfac).ι ℂ) :
    evenPart (A.trivialParity hfac).par x = x := by
  unfold evenPart
  rw [gradingOp_trivial, Matrix.one_mul, Matrix.mul_one, ← two_smul ℂ x, smul_smul]
  norm_num

/-- For the trivial parity the odd part of every element is zero. -/
theorem oddPart_trivial (x : Matrix (A.trivialParity hfac).ι (A.trivialParity hfac).ι ℂ) :
    oddPart (A.trivialParity hfac).par x = 0 := by
  unfold oddPart
  rw [gradingOp_trivial, Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero]

variable {A}

/-- **For the trivial parity the graded commutant of the vacuum is its commutant.** -/
theorem gComm_trivial {x : Matrix (A.trivialParity hfac).ι (A.trivialParity hfac).ι ℂ} :
    x ∈ (A.trivialParity hfac).gComm ↔ A.Commutes x := by
  constructor
  · intro hx c hc
    have := (hx c hc).1
    rw [evenPart_trivial] at this
    exact this
  · intro hx y hy
    refine ⟨?_, ?_, ?_⟩
    · rw [evenPart_trivial]; exact hx y hy
    · rw [oddPart_trivial, Matrix.zero_mul, Matrix.mul_zero]
    · rw [oddPart_trivial, Matrix.zero_mul, Matrix.mul_zero, neg_zero]

/-- For the trivial parity, even central means central for the grading. -/
theorem evenCentral_trivial {x : Matrix (A.trivialParity hfac).ι (A.trivialParity hfac).ι ℂ} :
    (A.trivialParity hfac).EvenCentral x ↔ A.grading.Central x := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change gradingOp (A.trivialParity hfac).par * x * gradingOp (A.trivialParity hfac).par = x
  rw [gradingOp_trivial, Matrix.one_mul, Matrix.mul_one]

/-- **Every graded block unit of the trivial parity is an ungraded block unit.** -/
theorem superBlock_eq_blockUnit (a : Fin (A.trivialParity hfac).superBlocks.r) :
    ∃ b : Fin A.vacuumChart.r, (A.trivialParity hfac).superBlocks.p a = A.blockUnit b := by
  have hz : A.grading.Central ((A.trivialParity hfac).superBlocks.p a) := (A.trivialParity hfac).superBlocks.central a
  let bu : Fin A.vacuumChart.r → Matrix (A.trivialParity hfac).ι (A.trivialParity hfac).ι ℂ := A.blockUnit
  obtain ⟨b, hb⟩ : ∃ b, (A.trivialParity hfac).superBlocks.p a * bu b = bu b := by
    by_contra hno
    push Not at hno
    apply (A.trivialParity hfac).superBlocks.ne_zero a
    rw [A.eq_sum_mul_blockUnit ((A.trivialParity hfac).superBlocks.p a)]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases A.central_idem_mul_blockUnit hz ((A.trivialParity hfac).superBlocks.idem a) b with h | h
    · exact h
    · exact absurd h (hno b)
  refine ⟨b, ((A.trivialParity hfac).superBlocks.eq_of_le ((evenCentral_trivial hfac).mpr (A.blockUnit_central b))
    (A.blockUnit_idem b) (A.blockUnit_ne_zero b) hb).symm⟩

/-- **The loops of the graded blocks of the trivial parity are the loops of `Loops.lean`.** -/
theorem gloop_trivial {a : Fin (A.trivialParity hfac).superBlocks.r} {b : Fin A.vacuumChart.r}
    (hab : (A.trivialParity hfac).superBlocks.p a = A.blockUnit b) (g : A.G) :
    (A.trivialParity hfac).gloop a g = A.loop b g := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, (gComm_trivial hfac).mp h3⟩
    have := h2
    rw [show (A.trivialParity hfac).z a = A.blockUnit b from hab] at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, (gComm_trivial hfac).mpr h3⟩
    change (A.trivialParity hfac).superBlocks.p a * x * (A.trivialParity hfac).superBlocks.p a = x
    rw [hab]
    exact h2

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection

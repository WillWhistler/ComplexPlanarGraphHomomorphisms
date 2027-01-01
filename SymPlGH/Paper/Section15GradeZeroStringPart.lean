module

public import SymPlGH.Paper.Section15GradeZeroRealisableActual

/-!
# Lemma 15.30 (Step 5 of Section 15.11): the part of grade zero of a string

For every string `X` of copies of `F_L`, `F_R` and their duals, the projection `P_X = P_X^{F_L} P_X^{F_R}`
(`gradeZeroProj`, defined before any numbering is adjoined) is a realisable orthogonal projection on `X`. With the
numbering adjoined, on every component of the unit (a cut `c`, compressed by its coordinates `V`), the sum of the
products of the numbered parts `Π_γ` of the letters of one side whose grades add up to zero, a dual letter counting
with the negative of its grade, is `1 ⊗ P_X^{b}` (`numPartsOn`, the later letters on the left, each read on the
string); and the product of these sums for the two sides is `1 ⊗ P_X`.

* `gradeZeroPart_string`: **Lemma 15.30**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **Lemma 15.30 (Step 5: the part of grade zero of a string).** For every string `L` of copies of `F_L`, `F_R` and
their duals, `P_X` is a realisable orthogonal projection on `X`, and with the numbering adjoined it is, on every
component `c` of the unit, the sum of the products of the `Π_γ` whose grades add up to zero on each side: for each
side `b` the numbered sum of total grade zero over the letters of the side, compressed to the component, is
`1 ⊗ P_X^{b}`, and the product of the two is `1 ⊗ P_X`. -/
theorem gradeZeroPart_string (L : List FineLetter) :
    gradeZeroProj d L ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L)
        (stringChart d L) ∧
      (gradeZeroProj d L)ᴴ = gradeZeroProj d L ∧ gradeZeroProj d L * gradeZeroProj d L = gradeZeroProj d L ∧
      ∀ c : FineCut d,
        (∀ b : Bool, compressY c.V (numPartsOn c b L 0) =
          (1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ sideZeroProj d b L) ∧
        compressY c.V (numPartsOn c false L 0 * numPartsOn c true L 0) =
          (1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ gradeZeroProj d L := by
  refine ⟨gradeZeroProj_actual d L, gradeZeroProj_herm d L, gradeZeroProj_idem d L, fun c =>
    ⟨fun b => numPartsOn_compress c b L, ?_⟩⟩
  rw [compressY_mul c.V c.hV.iso _ _ ((numPartsOn_cutParts c true L).comm 0), numPartsOn_compress c false L,
    numPartsOn_compress c true L, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rfl

end SymPlGH.Paper.Section15Steps

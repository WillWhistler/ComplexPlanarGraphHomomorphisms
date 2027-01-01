module

public import SymPlGH.Paper.Section15StepsSymmetryKeepsNumbering
public import SymPlGH.Paper.Section15StepsSymmetryCPassagesFamily

/-!
# Lemma 15.44(iii): the numberings of the grade labels as a factor of the numberings

At a component `c` of the fine opening, the numberings of the grade labels (`cutNumAlg c`) act from the right on
`𝒩 ⊗ X` for every string `X` of one side through the passages of the numbering wire (`cutNumR`), and this action
commutes with the part of grade zero (15.keeps, `cutNumR_gradeZeroProj`). So they are a factor of the numberings of
the letters of the calculus (`cutNumFactor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- **The numberings of the grade labels, a factor of the numberings of the letters.** -/
def cutNumFactor : NumFactor (famX d) (famProj d) where
  G := Fin c.k
  m := cutNumM c
  one := cutNumOne c
  alg := cutNumAlg c
  rAct a n := cutNumR c (sideString a.1 a.2) n
  rAct_isRAct a := cutNumR_isRAct c (sideString a.1 a.2)
  proj_rAct a n := cutNumR_gradeZeroProj c (sideString a.1 a.2) n

end SymPlGH.Paper.Section15Steps

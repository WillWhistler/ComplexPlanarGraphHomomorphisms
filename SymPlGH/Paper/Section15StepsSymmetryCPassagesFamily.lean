module

public import SymPlGH.Paper.Section15StepsSymmetryPassages
public import SymPlGH.Paper.Section15StepsSymmetryCNumberingTensor
public import SymPlGH.Paper.Section15StepsSymmetryCalculusIdentity
public import SymPlGH.Paper.Section15StepsSymmetryCSideCups
public import SymPlGH.Paper.Section15GradeZeroRealisableActual

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the passages of the parts of grade zero of the strings of one side

The letters of the calculus are the parts of grade zero `P_X` of the strings `X` of copies of one fine class and their
duals, indexed by the side and the dual flags (`famX`, `famProj`). The passage of `X` through `X'` cut to the parts
of grade zero (`xcross`) is the inverse of the passage of `X'` through `X` (Lemma 15.44(ii), `xcross_inv`) and its
adjoint (`xcross_adj`). With a numbering adjoined (a factor of the numberings `F`, `famData`), the passages
`1_𝒩 ⊗ c_{X,X'}` cut by `e` (`famCross`) are inverse to each other and adjoint to each other on the identities of the
words (`famCross_inv`, `famCross_adj`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps.NumberedCalculus
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The part of grade zero of a string, as a realisable orthogonal projection. -/
def gzString (L : List FineLetter) : GradeZeroString d L :=
  ⟨gradeZeroProj d L, rfl, gradeZeroProj_herm d L, gradeZeroProj_idem d L, gradeZeroProj_actual d L⟩

/-- **The passage of `L` through `L'` cut to the parts of grade zero.** -/
def xcross (L L' : List FineLetter) :
    Matrix (stringWire d L' × stringWire d L) (stringWire d L × stringWire d L') ℂ :=
  stringCross d L L' * (gradeZeroProj d L ⊗ₖ gradeZeroProj d L')

variable {d}

theorem xcross_eq (L L' : List FineLetter) :
    xcross d L L' = (gradeZeroProj d L' ⊗ₖ gradeZeroProj d L) * stringCross d L L' :=
  stringCross_intertwine L' L (gzString d L') (gzString d L)

/-- **The passage cut to the parts of grade zero is inverted by the reverse passage** (Lemma 15.44(ii)). -/
theorem xcross_inv (L L' : List FineLetter) :
    xcross d L' L * xcross d L L' = gradeZeroProj d L ⊗ₖ gradeZeroProj d L' := by
  have hs := stringCross_symm L' L (gzString d L') (gzString d L)
  change stringCross d L' L * stringCross d L L' * (gradeZeroProj d L ⊗ₖ gradeZeroProj d L') =
    gradeZeroProj d L ⊗ₖ gradeZeroProj d L' at hs
  have hP : (gradeZeroProj d L' ⊗ₖ gradeZeroProj d L) * (gradeZeroProj d L' ⊗ₖ gradeZeroProj d L) =
      gradeZeroProj d L' ⊗ₖ gradeZeroProj d L := by
    rw [← Matrix.mul_kronecker_mul, gradeZeroProj_idem, gradeZeroProj_idem]
  calc xcross d L' L * xcross d L L'
      = stringCross d L' L * ((gradeZeroProj d L' ⊗ₖ gradeZeroProj d L) *
          (gradeZeroProj d L' ⊗ₖ gradeZeroProj d L)) * stringCross d L L' := by
        rw [xcross, xcross_eq]; simp only [Matrix.mul_assoc]
    _ = stringCross d L' L * xcross d L L' := by
        rw [hP, xcross_eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [xcross, ← Matrix.mul_assoc, hs]

/-- **The adjoint of the passage cut to the parts of grade zero is the reverse passage.** -/
theorem xcross_adj (L L' : List FineLetter) : (xcross d L L')ᴴ = xcross d L' L := by
  have hU := ((stringWireA d L').string_unitary L)
  change (stringCross d L L')ᴴ * stringCross d L L' = 1 ∧ stringCross d L L' * (stringCross d L L')ᴴ = 1 at hU
  have hs := stringCross_symm L' L (gzString d L') (gzString d L)
  change stringCross d L' L * stringCross d L L' * (gradeZeroProj d L ⊗ₖ gradeZeroProj d L') =
    gradeZeroProj d L ⊗ₖ gradeZeroProj d L' at hs
  have hherm : (gradeZeroProj d L ⊗ₖ gradeZeroProj d L')ᴴ = gradeZeroProj d L ⊗ₖ gradeZeroProj d L' := by
    rw [Matrix.conjTranspose_kronecker, gradeZeroProj_herm, gradeZeroProj_herm]
  calc (xcross d L L')ᴴ = (gradeZeroProj d L ⊗ₖ gradeZeroProj d L') * (stringCross d L L')ᴴ := by
        rw [xcross, Matrix.conjTranspose_mul, hherm]
    _ = stringCross d L' L * stringCross d L L' * (gradeZeroProj d L ⊗ₖ gradeZeroProj d L') *
          (stringCross d L L')ᴴ := by rw [hs]
    _ = stringCross d L' L * ((gradeZeroProj d L' ⊗ₖ gradeZeroProj d L) * (stringCross d L L' *
          (stringCross d L L')ᴴ)) := by
        rw [Matrix.mul_assoc (stringCross d L' L), ← xcross, xcross_eq]; simp only [Matrix.mul_assoc]
    _ = xcross d L' L := by rw [hU.2, Matrix.mul_one]; rfl

/-! ### The letters of the calculus -/

variable (d)

/-- **The strings of the letters**: the strings of one side with their dual flags. -/
abbrev famX (a : Bool × List Bool) : Type := stringWire d (sideString a.1 a.2)

/-- **The projections of the letters**: the parts of grade zero. -/
abbrev famProj (a : Bool × List Bool) : Matrix (famX d a) (famX d a) ℂ := gradeZeroProj d (sideString a.1 a.2)

variable {d}

/-- **The objects of grade zero with a numbering adjoined**, for a factor of the numberings. -/
abbrev famData (F : NumFactor (famX d) (famProj d)) (E : NumCut F) : Data :=
  F.toData (fun a => gradeZeroProj_herm d _) (fun a => gradeZeroProj_idem d _) E

variable (F : NumFactor (famX d) (famProj d)) (E : NumCut F)

/-- The coordinates of a word of two letters. -/
def pairE (a b : Bool × List Bool) : wordOf (famData F E).X [a, b] ≃ famX d a × famX d b :=
  Equiv.prodCongr (Equiv.refl (famX d a)) (Equiv.prodPUnit (famX d b))

/-- **The passage of a letter through a letter**: `1_𝒩 ⊗ c_{X,X'}`, cut by `e` and the parts of grade zero. -/
def famCross (a b : Bool × List Bool) : Matrix (wordSpace (famData F E) [b, a]) (wordSpace (famData F E) [a, b]) ℂ :=
  ecut (famData F E) ⊗ₖ (xcross d (sideString a.1 a.2) (sideString b.1 b.2)).submatrix (pairE F E b a) (pairE F E a b)

theorem projW_pair (a b : Bool × List Bool) :
    projW (famData F E) [a, b] = (famProj d a ⊗ₖ famProj d b).submatrix (pairE F E a b) (pairE F E a b) := by
  ext ⟨x, y, u⟩ ⟨x', y', u'⟩
  show famProj d a x x' * (famProj d b y y' * (1 : Matrix Unit Unit ℂ) u u') = famProj d a x x' * famProj d b y y'
  rw [show (1 : Matrix Unit Unit ℂ) u u' = 1 from Matrix.one_apply_eq (), mul_one]

/-- **The passage of `X'` through `X` inverts that of `X` through `X'`**, on the identity of the word. -/
theorem famCross_inv (a b : Bool × List Bool) : famCross F E b a * famCross F E a b = idw (famData F E) [a, b] := by
  rw [famCross, famCross, ← Matrix.mul_kronecker_mul, ecut_idem, Matrix.submatrix_mul_equiv, xcross_inv, idw,
    projW_pair]

/-- **The adjoint of the passage of `X` through `X'` is the passage of `X'` through `X`.** -/
theorem famCross_adj (a b : Bool × List Bool) : (famCross F E a b)ᴴ = famCross F E b a := by
  rw [famCross, famCross, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_submatrix, xcross_adj]
  congr 1
  exact E.e_herm

end SymPlGH.Paper.Section15Steps

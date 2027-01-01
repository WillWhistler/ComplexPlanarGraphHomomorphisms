module

public import SymPlGH.Evaluation.Odd.Codes.CutCopy
public import SymPlGH.Evaluation.Odd.Selection.SuperComparison
public import SymPlGH.Evaluation.Odd.Selection.GradeCode

/-!
# The matching cut as a point of the block reading, and the codes read there (Section 15)

Section 15 (the position codes grade `C` on every common unit component, and every structural map at
the matching cut lifts to the transported objects over the chains), Lemma 15.17.

The cut `e = z_(i,j)` is a set `E` of points of the block reading (the minimal central projections
of the reference under `e`); every `α ∈ E` is one common unit component, with its graded matching
cut `A : SuperCutAlgebra`.

* `CutModel N B α A`: an object `Cobj` carrying the transported `C`, coordinates of its `(α, α)`
  block by `C = Matrix ι ι` (`coord`), actual grade projections read there as `gradeProj`
  (`grade_read`, the grading by positions), the passages of `Cobj` through the letters, and the grade projections
  natural for them (`grade_letter`, the checking rule).
* `CutReads L M Q`: the points of the three lifted codes at `α` are the grades `G`, the graded
  block units and the points of `J`; the code `Z` sits in `Cobj` by its normalised block units
  (`inclZ_read`), the code `J` in `Cobj ⊗ Cobj` by its normalised points (`inclJ_read`), and the
  grade code controls `Cobj` by the grade projections (`ctrlG_read`); the controls are natural for
  the passages through the letters (`ctrlG_letter`, `inclZ_letter`, `inclJ_letter`, Section 15), as the
  action of Section 15 uses.
* `LiftedCuts`: a COPY reading at the cut (`CutCopyReading`) with its `CutReads`; its lifted code
  family (`LiftedCuts.family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Selection
  SymPlGH.Algebra.Super
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type} {letter : Λ → C}

section Coordinates

variable (A : SuperCutAlgebra)

/-- The matrix of a linear map of `C = Matrix ι ι` in the matrix units. -/
def flatMat (T : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix A.ι A.ι ℂ) : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ :=
  Matrix.of fun p q => T (single q.1 q.2 1) p.1 p.2

/-- The coordinates of an element of `C`. -/
def flatVec (x : Matrix A.ι A.ι ℂ) : A.ι × A.ι → ℂ := fun p => x p.1 p.2

/-- The coordinates in `C ⊗ C` of an operator `∑ xᵀ ⊗ y` on `S^v ⊗ S`. -/
def pairVec (P : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) : (A.ι × A.ι) × (A.ι × A.ι) → ℂ :=
  fun q => P (q.1.2, q.2.1) (q.1.1, q.2.2)

end Coordinates

namespace BlockReading

variable (B : BlockReading d)

/-- The column of a map out of `X` at a point `λ` of `X` at `α`. -/
def colAt {X Y : C} (f : X ⟶ Y) (α : B.Pt) (l : B.idx X α α) : B.idx Y α α → ℂ :=
  fun y => B.read f α α y l

/-- The action of a control `X ⊗ Y ⟶ Y` of the point `λ` of `X` at `α`. -/
def ctrlAt {X Y : C} (c : X ⊗ Y ⟶ Y) (α : B.Pt) (l : B.idx X α α) :
    Matrix (B.idx Y α α) (B.idx Y α α) ℂ :=
  Matrix.of fun y y' => (B.read c α α * B.cmpL X Y α α) y (l, y')

end BlockReading

/-- **The matching cut at a point of the block reading** (Section 15). -/
structure CutModel (N : SymmetricNeutralFamily act letter) (B : BlockReading d)
    (α : B.Pt) (A : SuperCutAlgebra) where
  /-- The object carrying the transported `C`. -/
  Cobj : C
  coord : B.idx Cobj α α ≃ A.ι × A.ι
  grade : A.G → (Cobj ⟶ Cobj)
  grade_actual : ∀ g, grade g ∈ act.actual
  /-- The grading by positions: the grade projections read at the cut. -/
  grade_read : ∀ g, (B.read (grade g) α α).submatrix coord.symm coord.symm = flatMat A (A.gradeProj g)
  /-- The passages of the transported `C` through the letters. -/
  letterPassage : ∀ b, Passage d Cobj (letter b)
  /-- The checking rule: the grade projections are natural for the passages through the letters. -/
  grade_letter : ∀ g b, Intertwines (letterPassage b) (letterPassage b) (grade g)

/-- **The three lifted codes read at the cut as `A`'s grade code, `Z` and `J`.** The codes are
`0` (grades), `1` (`Z`) and `2` (`J`). -/
structure CutReads {N : SymmetricNeutralFamily act letter} {B : BlockReading d}
    {α : B.Pt} {A : SuperCutAlgebra} (L : LiftedCodeFamily N (Fin 3)) (M : CutModel N B α A)
    (Q : A.superLoops.Points) where
  ptGrade : B.idx (N.obj (L.mem 0)) α α ≃ A.G
  ptZ : B.idx (N.obj (L.mem 1)) α α ≃ Fin A.superBlocks.r
  ptJ : B.idx (N.obj (L.mem 2)) α α ≃ Fin Q.k
  /-- The grade code controls `C` by the grade projections. -/
  ctrlG : N.obj (L.mem 0) ⊗ M.Cobj ⟶ M.Cobj
  ctrlG_actual : ctrlG ∈ act.actual
  ctrlG_read : ∀ g, (B.ctrlAt ctrlG α (ptGrade.symm g)).submatrix M.coord.symm M.coord.symm =
    flatMat A (A.gradeProj g)
  /-- `Z` sits in `C` by its normalised block units `ρ^{-1/2} z_a`. -/
  inclZ : N.obj (L.mem 1) ⟶ M.Cobj
  inclZ_actual : inclZ ∈ act.actual
  cZ : ℂ
  inclZ_read : ∀ a, (fun p => B.colAt inclZ α (ptZ.symm a) (M.coord.symm p)) =
    flatVec A (cZ • A.superBlocks.p a)
  /-- `J` sits in `C ⊗ C` by its normalised points `ρ^{-1/2} P_λ`. -/
  inclJ : N.obj (L.mem 2) ⟶ M.Cobj ⊗ M.Cobj
  inclJ_actual : inclJ ∈ act.actual
  cJ : ℂ
  inclJ_read : ∀ l, (fun q => ((B.cmpL (M.Cobj) (M.Cobj) α α)ᴴ *
      B.read inclJ α α) (M.coord.symm q.1, M.coord.symm q.2) (ptJ.symm l)) =
    pairVec A (cJ • Q.P l)
  /-- The checking rule: the control of the grade code is natural for the passages through the letters. -/
  ctrlG_letter : ∀ b, Intertwines ((N.letterPassage (L.mem 0) b).tensorLeft (M.letterPassage b))
    (M.letterPassage b) ctrlG
  /-- The checking rule: the inclusion of `Z` is natural for the passages through the letters. -/
  inclZ_letter : ∀ b, Intertwines (N.letterPassage (L.mem 1) b) (M.letterPassage b) inclZ
  /-- The checking rule: the inclusion of `J` is natural for the passages through the letters. -/
  inclJ_letter : ∀ b, Intertwines (N.letterPassage (L.mem 2) b)
    ((M.letterPassage b).tensorLeft (M.letterPassage b)) inclJ

/-- **Lifted cuts**: lifted structural maps read at the cut as COPY codes with literal crossings,
identified at a cut point with the codes of the graded matching cut. -/
structure LiftedCuts (N : SymmetricNeutralFamily act letter) (B : BlockReading d)
    (E : Set B.Pt) (α : B.Pt) (A : SuperCutAlgebra) (M : CutModel N B α A)
    (Q : A.superLoops.Points) where
  reading : CutCopyReading N B (Fin 3) E
  mem_cut : α ∈ E
  reads : CutReads reading.family M Q

end SymPlGH.Evaluation.Odd.Codes

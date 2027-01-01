module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeContractionChart
public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireScale

/-!
# Read the fine face words at their original visit positions

Each black contour keeps its own matrix word. A selected visit
has the original external boundary index, and every other visit
retains its face and index within that face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical BigOperators

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

abbrev BlackFaceFineFaceFactors.Face := CheckerboardNativeFace input seed
open BlackFaceFineFaceFactors
abbrev BlackFaceFineFaceFactors.width := checkerboardNativeFaceWidth input seed
abbrev BlackFaceFineFaceFactors.Leaf := PublicCheckerboardLeaf input success seed
abbrev BlackFaceFineFaceFactors.idx : PublicCheckerboardBoundary input success seed ≃ Fin (width input seed none) :=
  publicCheckerboardBoundaryIndex input success seed

attribute [local irreducible] publicCheckerboardBoundaryIndex publicExteriorRawShapeProgram
  MapCode.orbitPortList otherBlackFaceRoots numberedCheckerboardProgram

/-- The leaf visited at a position of a face. -/
def checkerboardFineFaceVisit : (f : Face input seed) → Fin (width input seed f) → Leaf input success seed
  | none,j => .inl ((idx input success seed).symm j)
  | some f,j => .inr ⟨f,j⟩

/-- Distinct visits are retained even if their underlying site is repeated. -/
def checkerboardFineFaceVisits : ((f : Face input seed) × Fin (width input seed f)) ≃ Leaf input success seed where
  toFun a := checkerboardFineFaceVisit input success seed a.1 a.2
  invFun
    | .inl b => ⟨none,idx input success seed b⟩
    | .inr ⟨f,j⟩ => ⟨some f,j⟩
  left_inv := by
    rintro ⟨(_ | f),j⟩
    · change (⟨none,idx input success seed ((idx input success seed).symm j)⟩ :
        (f : Face input seed) × Fin (width input seed f)) = ⟨none,j⟩
      exact congrArg (fun i : Fin (width input seed none) =>
        (⟨none,i⟩ : (f : Face input seed) × Fin (width input seed f))) ((idx input success seed).apply_symm_apply j)
    · rfl
  right_inv := by
    rintro (b | ⟨f,j⟩)
    · change Sum.inl ((idx input success seed).symm (idx input success seed b)) = .inl b
      rw [Equiv.symm_apply_apply]
    · rfl

/-- The boundary and unopened leaf indices enumerate all old
black darts once. -/
def checkerboardFineLeafCorners : Leaf input success seed ≃ PublicBlackDart input :=
  ((idx input success seed).sumCongr (Equiv.refl _)).trans (publicCheckerboardContourSlots input success seed)

variable {K : Type} [Field K] {l d : ℕ} (basis : Domain d ≃ Fin l × Fin l)
    (leaf : Leaf input success seed → Domain d → K) (scale : K)

end SymPlGH.Record

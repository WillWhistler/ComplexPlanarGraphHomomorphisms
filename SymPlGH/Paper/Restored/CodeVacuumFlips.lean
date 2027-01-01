module

public import SymPlGH.Evaluation.Frames.CodeStrandReader
public import SymPlGH.Evaluation.Frames.KinWords
public import SymPlGH.Evaluation.Odd.Fine.FineVacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.VacuumPointPass
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Structural.FlatAtoms
public import SymPlGH.Paper.Restored.CodeVacuumPass
public import SymPlGH.Paper.Restored.AtomStrandRows

/-!
# Every code crosses the vacuum block literally (Lemma 17.6)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

/-- The block of the self-passage of the code at the vacuum input. -/
theorem selfPassage_vacuumBlock {a₀ : Fin B.k} (h₀ : Kin.point = B.e a₀) (a : Fin B.k) :
    passageBlock B.selfPassage a a₀ = if a = a₀ then 1 else 0 := by
  rw [← B.restrict_codePass, restrictProbePassage_block]
  have hb : passageBlock B.codePass a a₀ = if a = a₀ then 1 else 0 :=
    B.wordPass_vacuumBlock pair h₀ a
  rw [hb]
  split_ifs
  · rw [Matrix.mul_one, B.iota_isometry]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- The entries of the self-passage at the vacuum input. -/
theorem selfPassage_vacuumEntry {a₀ : Fin B.k} (h₀ : Kin.point = B.e a₀) (x b a : Fin B.k) :
    B.selfPassage (b, x) (a₀, a) = if x = a₀ ∧ b = a then 1 else 0 := by
  have h := congrFun (congrFun (B.selfPassage_vacuumBlock h₀ x) b) a
  change B.selfPassage (b, x) (a₀, a) = _ at h
  rw [h]
  by_cases hx : x = a₀ <;> by_cases hb : b = a <;> simp [hx, hb, Matrix.one_apply]

/-- The row of the self-passage at the vacuum output. -/
theorem selfPassage_vacuumRow {a₀ : Fin B.k} (h₀ : Kin.point = B.e a₀) (a b x : Fin B.k) :
    B.selfPassage (a₀, a) (b, x) = if (b, x) = (a, a₀) then 1 else 0 := by
  rw [← B.selfPassage_adjoint, Matrix.conjTranspose_apply, B.selfPassage_vacuumEntry h₀]
  by_cases hx : x = a₀ <;> by_cases hb : b = a <;> simp [hx, hb]

/-- **The point flips of the vacuum**: the self-passage has the literal row at the
output `(a₀, a)`. -/
theorem selfPassage_vacuumFlips {a₀ : Fin B.k} (h₀ : Kin.point = B.e a₀) :
    B.codeFamily.PointFlips () a₀ :=
  fun _ a i => B.selfPassage_vacuumRow h₀ a i.1 i.2

end CopyCoordinates

end CodeOpeningCoordinates

section Atoms

open CodeOpeningCoordinates CodeOpeningCoordinates.CopyCoordinates SymPlGH.Evaluation.Parity

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
  (T : Passage (codeAlphabet D (codePK C))) (laws : CodeSelfLaws D C T)

/-- The vacuum of the code of the atoms is the basis point of the vacuum atom. -/
theorem atom_point_eq :
    (codeOpeningInput_of D C T laws).point = (atomCopyCoordinates D C T laws).e (atomVac D C T laws) := by
  have h := isoCol_eq (F := codeAlphabet D (codePK C)) (U := codeIso C) (Fintype.equivFin C.A C.vac)
  refine Eq.trans ?_ h.symm
  rw [Equiv.symm_apply_apply]
  show basisPoint (codeIso C) C.vac = _
  unfold basisPoint
  congr 1
  ext i u
  simp [Matrix.single_apply, eq_comm]

end Atoms

end SymPlGH.Evaluation.Frames

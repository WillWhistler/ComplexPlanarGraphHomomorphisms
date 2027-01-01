module

public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# Successive paid carrier passages

Two crossings with the same probe make one cable. The ordered
current words and the original charts are retained at each join.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {D I J : Type} [Fintype D] [Fintype I] [Fintype J] [DecidableEq D] [DecidableEq I] [DecidableEq J]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {F : Matrix (Fin a → Fin l ⊕ Fin r) D ℂ} {G : Matrix (Fin b → Fin l ⊕ Fin r) I ℂ}
  {H : Matrix (Fin c → Fin l ⊕ Fin r) J ℂ}

/-- Carry the same probe through two consecutive occupied words,
using the paid spectator wires at the two steps. -/
theorem currentCodeMapBank_successiveCarrierPassage
    (fIso : Fᴴ * F = 1) (gIso : Gᴴ * G = 1) (hIso : Hᴴ * H = 1)
    {A : Matrix (I × D) (D × I) ℂ} {B : Matrix (J × D) (D × J) ℂ}
    (first : A ∈ R.currentCodeMapBank (Fin.append u v) (Fin.append v u) (Fin.append p q) (Fin.append q p)
      (orderedProductChart F G) (orderedProductChart G F))
    (second : B ∈ R.currentCodeMapBank (Fin.append u w) (Fin.append w u) (Fin.append p s) (Fin.append s p)
      (orderedProductChart F H) (orderedProductChart H F))
    (leftWire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank v v q q G G)
    (rightWire : (1 : Matrix J J ℂ) ∈ R.currentCodeMapBank w w s s H H) :
    successiveCarrierPassage A B ∈ R.currentCodeMapBank
      (Fin.append u (Fin.append v w)) (Fin.append (Fin.append v w) u)
      (Fin.append p (Fin.append q s)) (Fin.append (Fin.append q s) p)
      (orderedProductChart F (orderedProductChart G H))
      (orderedProductChart (orderedProductChart G H) F) := by
  let start := (A ⊗ₖ (1 : Matrix J J ℂ)).submatrix
    (Equiv.prodAssoc I D J).symm (Equiv.prodAssoc D I J).symm
  let finish := ((1 : Matrix I I ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc I J D) id
  let cut := orderedProductChart G (orderedProductChart F H)
  have placedStart : start ∈ R.currentCodeMapBank
      (Fin.append u (Fin.append v w)) (Fin.append v (Fin.append u w))
      (Fin.append p (Fin.append q s)) (Fin.append q (Fin.append p s))
      (orderedProductChart F (orderedProductChart G H)) cut := by
    simpa only [start,Matrix.submatrix_submatrix,Function.comp_id,Function.id_comp]
      using R.currentCodeMapBank_assocInputRight
        (R.currentCodeMapBank_assocOutputRight (R.currentCodeMapBank_parallel first rightWire))
  have placedFinish : finish ∈ R.currentCodeMapBank
      (Fin.append v (Fin.append u w)) (Fin.append (Fin.append v w) u)
      (Fin.append q (Fin.append p s)) (Fin.append (Fin.append q s) p)
      cut (orderedProductChart (orderedProductChart G H) F) :=
    R.currentCodeMapBank_assocOutputLeft (R.currentCodeMapBank_parallel leftWire second)
  have product : successiveCarrierPassage A B = finish * start := by
    simp only [successiveCarrierPassage,successiveCablePassage_adjoint_eq_placements,
      Matrix.conjTranspose_conjTranspose,start,finish]
  rw [product]
  have cutIso := orderedProductChart_isometry G (orderedProductChart F H) gIso
    (orderedProductChart_isometry F H fIso hIso)
  exact R.currentCodeMapBank_series (B := cut) (by convert cutIso) placedStart placedFinish

end SymPlGH.TwoSorted.ResiduePalette

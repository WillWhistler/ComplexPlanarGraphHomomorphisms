module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Problem.CurrentCodeMapBankAssociator

/-!
# Pay an ordered probe cable on a fixed host word

The host meets the right probe and then the left probe. Each
unused probe stays at its original currents and the two chart
reassociations preserve the order of the physical ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r a b n : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {u : Fin a → R.PortCurrent} {v : Fin b → R.PortCurrent} {w : Fin n → R.PortCurrent}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}

local notation "Id[" A "]" => (1 : Matrix A A ℂ)

omit [DecidableEq X] in
private theorem orderedCable_matrix (L : Matrix (X × A) (A × X) ℂ) (S : Matrix (X × B) (B × X) ℂ) :
    (((L ⊗ₖ Id[B]).submatrix (Equiv.prodAssoc X A B).symm (Equiv.prodAssoc A X B).symm) *
      (Id[A] ⊗ₖ S)).submatrix id (Equiv.prodAssoc A B X) = successiveCablePassage L S := by
  ext ⟨y,i,j⟩ ⟨⟨a,b⟩,z⟩
  simp only [Matrix.submatrix_apply,id_eq,Equiv.prodAssoc_apply,Equiv.prodAssoc_symm_apply,
    Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,successiveCablePassage,passageBlock]
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ off
      simp [off.symm]
    · simp
  · intro c _ off
    simp [off]
  · simp

/-- Two paid passages and their idle probe wires supply the
ordered product of the two logical probes through the same host. -/
theorem currentCodeMapBank_orderedCable (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1) (hIso : Hᴴ * H = 1)
    (L : Matrix (X × A) (A × X) ℂ) (S : Matrix (X × B) (B × X) ℂ)
    (wireL : Id[A] ∈ R.currentCodeMapBank p p u u J J)
    (wireR : Id[B] ∈ R.currentCodeMapBank q q v v K K)
    (left : L ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p) (Fin.append u w) (Fin.append w u)
      (orderedProductChart J H) (orderedProductChart H J))
    (right : S ∈ R.currentCodeMapBank (Fin.append q x) (Fin.append x q) (Fin.append v w) (Fin.append w v)
      (orderedProductChart K H) (orderedProductChart H K)) :
    successiveCablePassage L S ∈ R.currentCodeMapBank (Fin.append (Fin.append p q) x) (Fin.append x (Fin.append p q))
      (Fin.append (Fin.append u v) w) (Fin.append w (Fin.append u v))
      (orderedProductChart (orderedProductChart J K) H) (orderedProductChart H (orderedProductChart J K)) := by
  have first := R.currentCodeMapBank_parallel wireL right
  have second := R.currentCodeMapBank_assocOutputRight
    (R.currentCodeMapBank_assocInputRight (R.currentCodeMapBank_parallel left wireR))
  have middle := orderedProductChart_isometry J (orderedProductChart H K) jIso
    (orderedProductChart_isometry H K hIso kIso)
  have two := R.currentCodeMapBank_series (by convert middle) first second
  have fold := R.currentCodeMapBank_recastCuts two (Nat.add_assoc a b n) rfl
    (Fin.append_assoc p q x).symm rfl (Fin.append_assoc u v w).symm rfl
    (Equiv.prodAssoc A B X) (Equiv.refl (X × (A × B))) (orderedProductChart_assocLeft J K H) rfl
  simp only [Fin.cast_refl,Function.comp_id,Equiv.coe_refl,
    Matrix.submatrix_submatrix,Function.id_comp,orderedCable_matrix] at fold
  rw [show (orderedProductChart H (orderedProductChart J K)).submatrix (fun pins => pins) id =
    orderedProductChart H (orderedProductChart J K) from Matrix.submatrix_id_id _] at fold
  exact fold

end SymPlGH.TwoSorted.ResiduePalette

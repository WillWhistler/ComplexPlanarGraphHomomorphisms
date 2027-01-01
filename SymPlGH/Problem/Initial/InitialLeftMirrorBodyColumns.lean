module

public import SymPlGH.Problem.Initial.InitialLeftMirrorBodyWord

/-!
# Read the complete original left state's consecutive output columns

Each recursive split multiplies the columns on its two ordered
output words. The product reads all numbered original arms and
both physical host slots in the original fine order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.RightCarryLabel SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData Q)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a) (m : ℕ)

local notation "pal" => D.transpose.residuePalette
local notation "Label" => RightCarryLabel period phasePeriod
local notation "Body" => LeftMirrorBody ML MR C base
local notation "enc[" t "]" => ((C.carryRosterAt ML MR base).encoding t)
local notation "split[" i "]" => tailSplitNode divides twoPower base m i

local notation "Colour" => Fin q ⊕ Fin q

private theorem first_rank {m : ℕ} (width : Fin (m+1) → ℕ) (i : Fin (width 0)) :
    (finSigmaFinEquiv ⟨(0 : Fin (m+1)),i⟩).val = i.val := by
  rw [finSigmaFinEquiv_apply]
  change (∑ j : Fin 0, width (Fin.castLE (Nat.zero_le _) j)) + i.val = i.val
  rw [Finset.sum_of_isEmpty,zero_add]

private theorem nextRank {m : ℕ} (width : Fin (m+1) → ℕ) (j : Fin m) (i : Fin (width j.succ)) :
    (finSigmaFinEquiv ⟨j.succ,i⟩).val =
      width 0 + (finSigmaFinEquiv (n := fun k : Fin m => width k.succ) ⟨j,i⟩).val := by
  rw [finSigmaFinEquiv_apply,finSigmaFinEquiv_apply]
  change (∑ k : Fin (j.val+1), width (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt j.isLt)) k)) + i.val =
    width 0 + ((∑ k : Fin j.val, width (Fin.castLE (Nat.le_of_lt j.isLt) k).succ) + i.val)
  rw [Fin.sum_univ_succ]
  exact (Nat.add_assoc _ _ _).trans rfl

private def block {tag : Label} (B : Body tag) (colour : Fin q) : Σ n, (Fin n → Colour) → ℂ :=
  ⟨B.arity,B.column colour⟩

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

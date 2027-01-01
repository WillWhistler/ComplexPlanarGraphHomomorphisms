module

public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor

/-!
# The naturality of a realized map is decided on the range of the column chain (Lemma 15.16)

Lemma 15.16 (the structural maps lift to the transported objects naturally for the passages),
Lemmas 15.17 and 13.19 (the opened right action through a passage).

An opened right action of the target reference through a unitary passage natural for the product commutes with the
left multiplications (`leftLin_openedRight`). So the difference of the two sides of the naturality of a realized map
is left linear, and it vanishes when it vanishes on the range of the column chain tensored with the identity
(`RefChain.natural_of_wire`): it suffices that the right action of each element of the target reference, restricted
to the range of the chain, carries the realized map to the old map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section OpenedRight

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {m : Matrix X (X × X) ℂ}
  {η : Matrix X Unit ℂ}

/-- **An opened right action through a unitary passage natural for the product commutes with the left
multiplications.** -/
theorem leftLin_openedRight (laws : SpecialDaggerFrobeniusMatrix m η 1) {c : Matrix (Y × X) (X × Y) ℂ}
    (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (T : Matrix X X ℂ) : LeftLin m (openedRight m η c T) := by
  intro a
  have hS : frobeniusLeftAction m a ∈ regularAlg m laws := frobeniusLeftAction_intertwines _ _ laws.assoc
  rw [openedRight_eq_rightActM cu cu' passMul]
  exact (kron_comm_rightActM laws hS _ _).symm

end OpenedRight

namespace RefChain

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

end RefChain

end SymPlGH.Evaluation.Odd.Fine

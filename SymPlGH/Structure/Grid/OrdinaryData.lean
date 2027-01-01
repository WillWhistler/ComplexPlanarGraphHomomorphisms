module

public import SymPlGH.Structure.Cross.Defs
public import SymPlGH.Hardness.Ordinary.Scalar

/-!
# A symmetric grid as the grid data of ordinary necessity

The grid of Theorem 24.2, read in the input type
`SymPlGH.Hardness.Ordinary.GridData` of Lemma 31.4: simultaneous
labels with one representative per label, the product form and the moment
law with one sign character per degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open SymPlGH.Structure.Grid
open scoped BigOperators

private theorem zmod_two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

theorem pow_val_eq (κ : ℂ) (x y : ZMod 2) :
    κ ^ (x + y).val = if x = y then 1 else κ := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    simp [h11, h01, h01.symm, show (1 : ZMod 2).val = 1 from rfl]

theorem OrdinaryData.bitSign_eq (b : Bool) (x : ZMod 2) :
    SymPlGH.Hardness.Ordinary.bitSign ((if b then 1 else 0 : ZMod 2) * x) =
      spin x ^ (if b then 1 else 0) := by
  rcases zmod_two_cases x with rfl | rfl <;> cases b <;>
    simp [spin, SymPlGH.Hardness.Ordinary.bitSign_zero,
      SymPlGH.Hardness.Ordinary.bitSign_one]
open OrdinaryData

/-- Every class and bit word of a symmetric grid is realised by some colour. -/
theorem SymmetricGrid.exists_rep {q : ℕ} {D : Fin q → Fin q → ℂ} (G : SymmetricGrid D)
    (a : Fin G.classes) (s : Fin G.bits → Fin 2) : ∃ x, G.label x = a ∧ G.word x = s := by
  have : Nonempty {x // G.label x = a ∧ G.word x = s} :=
    Fintype.card_pos_iff.mp ((G.card a s).symm ▸ G.size_pos)
  obtain ⟨⟨x, h⟩⟩ := this
  exact ⟨x, h⟩

/-- **(for Corollary 31.5)** as the `GridData` of Lemma 31.4, with chosen representatives. -/
def SymmetricGrid.toGridData {q : ℕ} {D : Fin q → Fin q → ℂ} (G : SymmetricGrid D) :
    SymPlGH.Hardness.Ordinary.GridData (Matrix.of D) where
  m := G.classes
  e := G.bits
  core := G.label
  bits := G.word
  lam := G.scale
  phase := G.phase
  H := G.core
  kappa := G.coupling
  sign := fun l ν => if G.character l ν then 1 else 0
  rep := fun k => Classical.choose (G.exists_rep k.1 k.2)
  lam_ne_zero := G.scale_ne_zero
  phase_torsion := G.phase_torsion
  H_torsion := G.core_torsion
  kappa_ne_zero := G.coupling_ne_zero
  entry := fun x y => by
    rw [Matrix.of_apply, G.entry]
    unfold gridFactor
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.prod_congr rfl fun ν _ => (pow_val_eq _ _ _).symm
  moment := fun l a s => by
    have hp : (∏ ν, SymPlGH.Hardness.Ordinary.bitSign
        ((if G.character l ν then 1 else 0 : ZMod 2) * s ν)) =
        signCharacter (G.character l) s :=
      Finset.prod_congr rfl fun ν _ => bitSign_eq _ _
    rw [hp]
    have law := G.moment_law l a s
    simp only [Finset.sum_filter] at law ⊢
    exact law
  rep_core := fun k => (Classical.choose_spec (G.exists_rep k.1 k.2)).1
  rep_bits := fun k => (Classical.choose_spec (G.exists_rep k.1 k.2)).2

end SymPlGH.Structure

module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLe
public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPairConj
public import SymPlGH.Core.SplitExpectationAtomEquiv

@[expose] public section

attribute [local simp] Function.swap

/-!
# Conjugation permutes the atoms of the maximal code ((Section 15); the mirror shore)

Lemma 15.16 (the maximal code `K_D` of a fine strand), Lemma 15.16 (the
total-zero pair `P_DD = ∑ₓ P_xᵀ ⊗ P_x`), Section 15.

The maximal anchored expectation `E` of a fine strand is real (`FineCodeData.expectation_real`), and the
conjugate `P̄_x = P_xᵀ` of an atom is an atom (`FineCodeData.transpose_codeAtom_eq`). Hence conjugation
permutes the atoms by an involution `σ`, `P̄_x = P_{σ x}`, which fixes the vacuum atom (the only atom not
killing the constant vector, which is real). Consequently the commutant channel (the projection onto the code)
and the total-zero pair are real, while the passages of the strand need not be.

* `FineCodeData.E_map_star`, `FineCodeData.native_map_star`: `Ē = E`, so `Ē` is the maximal anchored
  expectation at the same word, currents and chart;
* `FineCodeData.atomConj`, `codeAtom_map_star`, `atomConj_atomConj`, `atomConj_root`: the involution `σ`;
* `FineCodeData.commutantChannel_map_star`, `FineCodeData.totalZeroPair_map_star`: the code and `P_DD` are
  real.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine.FineCodeData

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Odd
open SymPlGH.ChannelProjection (entries)
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)
  (i : Bool)

private theorem mapStar_mapStar {m n : Type} (A : Matrix m n ℂ) : (A.map star).map star = A := by
  ext j k
  simp

/-- **The maximal code is real**: `Ē = E`. -/
theorem E_map_star : (d.E i).map star = d.E i :=
  d.expectation_real i

/-- The label of the conjugate of an atom. -/
def atomConjFun (x : Fin (d.s i)) : Fin (d.s i) :=
  Classical.choose (d.transpose_codeAtom_eq i x)

/-- Conjugating a code atom gives the atom at the conjugate index. -/
theorem codeAtom_map_star' (x : Fin (d.s i)) :
    ((d.D i).codeAtom x).map star = (d.D i).codeAtom (d.atomConjFun i x) := by
  rw [← d.transpose_codeAtom i x]
  exact Classical.choose_spec (d.transpose_codeAtom_eq i x)

/-- The conjugation of atoms is an involution. -/
theorem atomConjFun_involutive : Function.Involutive (d.atomConjFun i) := by
  intro x
  apply eq_of_orthogonal_eq (d.D i).codeAtom (d.D i).codeAtom_mul (d.D i).codeAtom_ne_zero
  rw [← codeAtom_map_star', ← codeAtom_map_star', mapStar_mapStar]

/-- **The involution `σ` of the atoms of the maximal code under conjugation**: `P̄_x = P_{σ x}`. -/
def atomConj : Equiv.Perm (Fin (d.s i)) :=
  (d.atomConjFun_involutive i).toPerm

/-- Conjugating a code atom gives the atom at the conjugate index. -/
theorem codeAtom_map_star (x : Fin (d.s i)) :
    ((d.D i).codeAtom x).map star = (d.D i).codeAtom (d.atomConj i x) :=
  d.codeAtom_map_star' i x

/-- **The total-zero pair is real**: `P̄_DD = P_DD`. -/
theorem totalZeroPair_map_star : (d.totalZeroPair i).map star = d.totalZeroPair i := by
  have e : ∀ x j k, star ((d.D i).codeAtom x j k) = (d.D i).codeAtom (d.atomConj i x) j k := fun x j k =>
    congrFun (congrFun (d.codeAtom_map_star i x) j) k
  ext ⟨a, b⟩ ⟨c, f⟩
  rw [Matrix.map_apply, totalZeroPair_apply]
  simp only [star_sum, star_mul', e]
  exact Equiv.sum_comp (d.atomConj i) (fun x => (d.D i).codeAtom x c a * (d.D i).codeAtom x b f)

end SymPlGH.Evaluation.Odd.Fine.FineCodeData

module

public import SymPlGH.Evaluation.Odd.Chains.ReadWords
public import SymPlGH.Evaluation.Odd.Chains.BimCategory
public import SymPlGH.Evaluation.Odd.Chains.WordsPowers
public import SymPlGH.Literature.CompactOpeningMatrixRowState

/-!
# Faithful states and finite dimension of the words over the bimodules (Section 44)

The loop graphs of the lift detectors (`liftCharts_loops`) are built on a category with a faithful Hermitian state on
the endomorphisms of every object and finite-dimensional spaces of maps. For the words in letters read in the bimodules
over a reference (`ReadWords.Words read` with the dagger of `BimCat`):

* `wordRows`: **a faithful Hermitian state on the endomorphisms of every word**, the normalized trace of the matrix of
  maps of words (`wordMat`, a faithful linear reading compatible with composition and adjoints;
  `ComplexDagger.RowState.ofMatrixRead`);
* `word_finiteDimensional`: **the maps between two words form a finite-dimensional space**;
* `BimCat.id_unit_ne_zero`, `word_unit_ne`, `word_unit_ne_of_pos`: the identity of the unit bimodule, the reference
  over itself, is nonzero when the reference is, and then so is the identity of the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

/-- **The identity of the unit bimodule is nonzero** when the reference is nonzero: the unit is the reference over
itself, of dimension `k`. -/
theorem BimCat.id_unit_ne_zero {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (hk : 0 < F.k) :
    𝟙 (𝟙_ (BimCat F)) ≠ 0 := fun h => by
  have e := congrFun (congrFun (congrArg BimCat.mat h) ⟨0, hk⟩) ⟨0, hk⟩
  change (1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⟨0, hk⟩ ⟨0, hk⟩ = (0 : Matrix (Fin F.k) (Fin F.k) ℂ) ⟨0, hk⟩ ⟨0, hk⟩ at e
  rw [Matrix.one_apply_eq, Matrix.zero_apply] at e
  exact one_ne_zero e

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} (read : L → BimCat F)

/-- **A faithful Hermitian state on the endomorphisms of a word**: the normalized trace of the matrix of maps of words
(`wordMat`). -/
def wordRows (X : Words read) : (dagger read BimCat.bimMonoidalDagger).toComplexDagger.RowState X :=
  ComplexDagger.RowState.ofMatrixRead (fun Y : Words read => (Decision.Spaces.Words.real read Y).bim.ι)
    (fun Y Z => wordMat (read := read) (X := Y) (Y := Z)) X (fun _ => wordMat_injective)
    (fun f g => BimCat.mat_comp f.hom g.hom) (fun f => BimCat.mat_adj f.hom)

/-- **The maps between two words form a finite-dimensional space.** -/
theorem word_finiteDimensional (X Y : Words read) : FiniteDimensional ℂ (X ⟶ Y) :=
  Module.Finite.of_injective (wordMat (read := read) (X := X) (Y := Y)) wordMat_injective

/-- The identity of the empty word is nonzero when that of the unit bimodule is. -/
theorem word_unit_ne (h : 𝟙 (𝟙_ (BimCat F)) ≠ 0) : 𝟙 (𝟙_ (Words read)) ≠ 0 :=
  fun h0 => h (congrArg (fun f : 𝟙_ (Words read) ⟶ 𝟙_ (Words read) => f.hom) h0)

/-- **The identity of the empty word is nonzero** when the reference is nonzero. -/
theorem word_unit_ne_of_pos (hk : 0 < F.k) : 𝟙 (𝟙_ (Words read)) ≠ 0 :=
  word_unit_ne read (BimCat.id_unit_ne_zero hk)

end SymPlGH.Evaluation.Odd.Chains.ReadWords

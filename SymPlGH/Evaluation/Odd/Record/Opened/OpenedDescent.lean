module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimodOfHom
public import SymPlGH.Evaluation.Odd.Record.RecordRealizeL

/-!
# Maps of opened words defined over the field of the record

See Lemma 15.17.

A map `g : F(u) → F(v)` of bimodules over the reference whose matrix has its entries in the image of the complex
embedding is the reading of an opened bimodule map over the field: the left extension of the entrywise preimage of
its matrix (`openedDescent`, `obimod_openedDescent`, `openedHom_openedDescent`). That opened map is the only one
reading as `g` (`eq_openedDescent`), and every reading of an opened bimodule map has its entries in that image
(`matOverL_openedHom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {u v : List (Fin R.letters)}

/-- **The opened map over the field reading as a map of opened words defined over the field**: the left extension of
the entrywise preimage of its matrix under the complex embedding. -/
def openedDescent (g : R.openedObj laws u ⟶ R.openedObj laws v) (hg : MatOverL L (Chains.BimCat.mat g)) :
    R.OMap u v :=
  leftExtend (R.regAlgebra laws) (Matrix.of fun i j => (RingHom.mem_range.mp (hg i j)).choose)

/-- The value at the unit of the descended map, read in `ℂ`, is the matrix of the map. -/
theorem unitValC_openedDescent (g : R.openedObj laws u ⟶ R.openedObj laws v) (hg : MatOverL L (Chains.BimCat.mat g)) :
    R.unitValC laws (openedDescent laws g hg) = Chains.BimCat.mat g := by
  ext i j
  simp only [unitValC, openedDescent, atUnit_leftExtend, Matrix.map_apply, Matrix.of_apply]
  exact (RingHom.mem_range.mp (hg i j)).choose_spec

/-- **The descended map is an opened bimodule map.** -/
theorem obimod_openedDescent (g : R.openedObj laws u ⟶ R.openedObj laws v) (hg : MatOverL L (Chains.BimCat.mat g)) :
    R.OBimod laws (openedDescent laws g hg) :=
  obimod_of_hom laws _ (R.leftLinear_leftExtend laws _) g (unitValC_openedDescent laws g hg).symm

/-- **The descended map reads as the map.** -/
theorem openedHom_openedDescent (g : R.openedObj laws u ⟶ R.openedObj laws v)
    (hg : MatOverL L (Chains.BimCat.mat g)) :
    R.openedHom laws (openedDescent laws g hg) (obimod_openedDescent laws g hg) = g :=
  Chains.BimCat.mat_injective (by rw [openedHom_mat, unitValC_openedDescent])

/-- **The descended map is the only opened bimodule map reading as the map.** -/
theorem eq_openedDescent (g : R.openedObj laws u ⟶ R.openedObj laws v) (hg : MatOverL L (Chains.BimCat.mat g))
    {f : R.OMap u v} (hf : R.OBimod laws f) (h : R.openedHom laws f hf = g) : f = openedDescent laws g hg :=
  R.openedHom_injective laws hf (obimod_openedDescent laws g hg) (h.trans (openedHom_openedDescent laws g hg).symm)

/-- **The reading of an opened bimodule map is defined over the field.** -/
theorem matOverL_openedHom (f : R.OMap u v) (hf : R.OBimod laws f) :
    MatOverL L (Chains.BimCat.mat (R.openedHom laws f hf)) :=
  fun i j => ⟨atUnit (R.regAlgebra laws) f i j, rfl⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

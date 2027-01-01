module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

/-!
# Opened bimodule maps as maps of bimodules over the reference

Lemma 13.25 (an opened map `E F(u) → F(v)` is determined by its bimodule map `F(u) → F(v)`,
its value at the unit), Section 43.

An opened bimodule map `f : E F(u) → F(v)` (`RecordDatum.OBimod`) gives, by its value at the unit read in
`ℂ`, a map of bimodules over the reference `F(u) → F(v)` (`RecordDatum.openedHom`). The reading is
injective (`openedHom_injective`), carries the opened composition to composition (`openedHom_ocomp`), the
opened adjoint to the adjoint of `BimCat` (`openedHom_oadj`), the opened identity to the identity
(`openedHom_oid`), and the cut by `z` to the left action of `L_z` (`unitValC_ocut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite CategoryTheory
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The value at the unit of an opened map, read in `ℂ`. -/
abbrev unitValC {u v : List (Fin R.letters)} (f : R.OMap u v) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) ℂ :=
  (atUnit (R.regAlgebra laws) f).map L.complexEmbedding

omit laws in
/-- Mapping into `ℂ` commutes with the Kronecker product with the identity on the right. -/
theorem kron_one_map {Y : Type} [Fintype Y] [DecidableEq Y] (M : Matrix R.Reg R.Reg L.K) :
    (M.map L.complexEmbedding ⊗ₖ (1 : Matrix Y Y ℂ)) = (M ⊗ₖ (1 : Matrix Y Y L.K)).map L.complexEmbedding := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply, map_mul]
  split_ifs <;> simp

/-- The unit value of a bimodule map commutes with the left action of the reference algebra. -/
theorem unitValC_left_comm {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f)
    {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    R.unitValC laws f * (a ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) =
      (a ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) * R.unitValC laws f := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [leftMulC, kron_one_map, kron_one_map, unitValC, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (Matrix.map · L.complexEmbedding) (hf.2.1 x).symm
  | zero => rw [Matrix.zero_kronecker, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  | add y z _ _ h1 h2 => rw [Matrix.add_kronecker, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, h1, h2]
  | smul c y _ h1 => rw [Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, h1]

/-- The unit value of a bimodule map intertwines the opened right actions of the reference algebra.
-/
theorem unitValC_right_comm {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f)
    {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    R.unitValC laws f * R.openedRight laws u a = R.openedRight laws v a * R.unitValC laws f := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [openedRight_leftMulC, openedRight_leftMulC, unitValC, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (Matrix.map · L.complexEmbedding) (hf.2.2 x)
  | zero => rw [openedRight_zero, openedRight_zero, Matrix.mul_zero, Matrix.zero_mul]
  | add y z _ _ h1 h2 => rw [openedRight_add, openedRight_add, Matrix.mul_add, Matrix.add_mul, h1, h2]
  | smul c y _ h1 => rw [openedRight_smul, openedRight_smul, Matrix.mul_smul, Matrix.smul_mul, h1]

/-- **An opened bimodule map as a map of bimodules over the reference**: its value at the unit, read in
`ℂ`. -/
def openedHom {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.OBimod laws f) :
    R.openedObj laws u ⟶ R.openedObj laws v :=
  ⟨R.unitValC laws f, fun a => R.unitValC_left_comm laws hf a.2,
    fun b => R.unitValC_right_comm laws hf (unop b).2⟩

/-- The matrix of the bimodule morphism of an opened bimodule map is its unit value. -/
theorem openedHom_mat {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.OBimod laws f) :
    Chains.BimCat.mat (R.openedHom laws f hf) = R.unitValC laws f := rfl

/-- **The reading is injective** on left-linear opened maps. -/
theorem openedHom_injective {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (h : R.openedHom laws f hf = R.openedHom laws g hg) : f = g := by
  have h1 : R.unitValC laws f = R.unitValC laws g := congrArg Chains.BimCat.mat h
  have h2 : atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) g := by
    ext p q
    exact L.complexEmbedding.injective (congrFun (congrFun h1 p) q)
  rw [R.eq_leftExtend_atUnit laws hf.1, R.eq_leftExtend_atUnit laws hg.1, h2]

/-- **The reading carries the opened composition to composition.** -/
theorem openedHom_ocomp {u v w : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap v w}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    R.openedHom laws (ocomp laws g f) (obimod_ocomp hg hf) = R.openedHom laws f hf ≫ R.openedHom laws g hg := by
  apply Chains.BimHom.ext
  change R.unitValC laws (ocomp laws g f) = R.unitValC laws g * R.unitValC laws f
  rw [unitValC, unitValC, unitValC, ocomp, atUnit_compNode, Matrix.map_mul]

/-- **The reading carries the opened adjoint to the adjoint.** -/
theorem openedHom_oadj {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    R.openedHom laws (oadj laws f) (obimod_oadj laws hf) = Chains.BimCat.adj (R.openedHom laws f hf) := by
  apply Chains.BimHom.ext
  change R.unitValC laws (oadj laws f) = (R.unitValC laws f)ᴴ
  rw [unitValC, unitValC, atUnit_oadj, laws.map_adj]

/-- **The reading carries the opened identity to the identity.** -/
theorem openedHom_oid (u : List (Fin R.letters)) :
    R.openedHom laws (oid laws u) (obimod_oid laws u) = 𝟙 (R.openedObj laws u) := by
  apply Chains.BimHom.ext
  change R.unitValC laws (oid laws u) = 1
  rw [unitValC, oid_eq_leftExtend, atUnit_leftExtend, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **The cut by a central element is the left action of its multiplication.** -/
theorem unitValC_ocut {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u v) :
    R.unitValC laws (ocut R z f) =
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) * R.unitValC laws f := by
  rw [unitValC, unitValC, atUnit_ocut, Matrix.map_mul, leftMulC, kron_one_map]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

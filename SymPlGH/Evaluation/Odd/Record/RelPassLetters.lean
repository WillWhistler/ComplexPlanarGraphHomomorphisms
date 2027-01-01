module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMats
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.HadamardClassIncidencePassage
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightRelationsY

/-!
# The relative unit of a bundle passes the letters as the points of the pair (Lemma 15.17)

Lemma 15.17 (the bundle over the one-slot algebra `A`, its relative unit `a : A → K`, and the
passage equation on the common slot; the half-passages of the bundles through `V` and `Vᵛ`),
Lemma 13.19 (the passage through a word is the successive passage through its letters).

The relative unit of a code is natural for its half-passage through a letter and the passage of the points of the
pair past the letter (`letterMat_rel`). The same holds for the passage read in orthonormal coordinates of the range of
the code (`compress_rel`), and through a tensor product of carriers by the successive passages (`relPass_tensor`,
`relPass_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily.Carrier
open scoped Kronecker

/-! ### The relative unit at a letter -/

section LetterRel

variable {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The relative unit is natural for the compressed half-passage** (the code on its range): a passage keeping the
range of the code and natural for a map `M` gives the compressed passage natural for `vᴴ M`. -/
theorem compress_rel {K : FrobCode} {k : ℕ} {v : Matrix K.H (Fin k) ℂ} (iso : vᴴ * v = 1) (range : v * vᴴ = K.P)
    {c : Matrix (Y × A) (A × Y) ℂ} {T : Matrix (Y × K.H) (K.H × Y) ℂ} {M : Matrix K.H A ℂ}
    (support : T * (K.P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ K.P) * T)
    (h : MatrixPassNatural c T M) : MatrixPassNatural c (K.compressPass v T) (vᴴ * M) :=
  (K.compressPass_natural_adj v iso range support).mul h

end LetterRel

/-! ### Through a tensor product of carriers -/

section Cable

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The pair of slots passes a tensor product of carriers by the successive passage** (Lemma 13.19). -/
theorem slotPairPass_tensor (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂) :
    slotPairPass (P₁.tensor P₂) = successiveCarrierPassage (slotPairPass P₁) (slotPairPass P₂) :=
  (successiveCarrierPassage_successiveCablePassage (P₁.pass false) (P₁.pass true) (P₂.pass false)
    (P₂.pass true)).symm

/-- The pair of slots passes the unit carrier literally. -/
theorem slotPairPass_unitC :
    slotPairPass (CodeFamily.Carrier.unitC F) = coordinateCodeExchange (D := F.X false × F.X true) (X := Unit) := by
  ext ⟨u, a, b⟩ ⟨⟨a', b'⟩, u'⟩
  simp only [slotPairPass, successiveCablePassage, CodeFamily.Carrier.unitC, coordinateCodeExchange_block,
    Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [ha, hb, coordinateCodeExchange, Matrix.one_apply, Prod.ext_iff]

/-- **Every map passes the literal passages through the empty word.** -/
theorem literal_passNatural {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (N : Matrix V U ℂ) :
    MatrixPassNatural (coordinateCodeExchange (D := U) (X := Unit))
      (coordinateCodeExchange (D := V) (X := Unit)) N := by
  unfold MatrixPassNatural
  ext ⟨⟨⟩, v⟩ ⟨u, ⟨⟩⟩
  simp [Matrix.mul_apply, coordinateCodeExchange, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **The relative unit passes the unit carrier.** -/
theorem relPass_unit {t : τ} (rel : Matrix (G.code t).H (F.X false × F.X true) ℂ) :
    MatrixPassNatural (slotPairPass (CodeFamily.Carrier.unitC F))
      ((FrobCodeFamily.Carrier.unitC (F.toFrob.sum G M)).pass (Sum.inr t)) rel := by
  rw [slotPairPass_unitC]
  exact literal_passNatural rel

end Cable

end SymPlGH.Evaluation.Odd.Record

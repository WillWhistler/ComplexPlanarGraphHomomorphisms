module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitCopyRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePairRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading at the cell fixes the reading there of the isometry of a code on its range (Lemma 15.17)

Lemma 15.17 (the code realized in the opened word of the letters of its realization).

* `embR_keptPair_apply`: the isometry `embR` of a code on its range, read through the coordinates `keptPairCoords`, is
  the range vectors of the code at the tuple of the pair;
* `cellLastRead_id_fix_embR`: **the reading at the cell of the identity of the word of a code fixes the reading there
  of the isometry of the code on its range** (`cellLastRead_fix_of_cols` with the range vectors,
  `cellLastRead_mul_rangeIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY Notation.PTE

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The isometry of a code on its range, read through the coordinates `keptPairCoords`**, is the range vectors of
the code at the tuple of the pair. -/
theorem embR_keptPair_apply (f₀ : S.outer.X false × S.outer.X true) (w : Fine.wordTy (YB) ((CBaseY) U))
    (h : K.codeR.H) :
    (ofEquiv (CellWordCode.keptPairCoords (Y := Y) (U := U)) * K.embR) (f₀, w) h = K.rangeIso ((PTE) f₀, w) h := by
  rw [ofEquiv_mul, Matrix.submatrix_apply]
  unfold CellWordCode.embR CellWordCode.emb
  rw [ofEquiv_mul, Matrix.submatrix_apply]
  simp only [id, keptIdxEquiv, CellWordCode.keptPairCoords, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_symm, Equiv.refl_apply]
  exact congrArg (fun q => K.rangeIso q h) (Prod.ext rfl (Equiv.apply_symm_apply (Y.cellKeptEquiv U) w))

/-- **The reading at the cell of the identity of the word of a code fixes the reading there of the isometry of the
code on its range** (Lemma 15.17). -/
theorem cellLastRead_id_fix_embR :
    (CRY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ U) *
        FrameChain.cellPairRead S.outer Y.O (ofEquiv (CellWordCode.keptPairCoords (Y := Y) (U := U)) * K.embR) =
      FrameChain.cellPairRead S.outer Y.O (ofEquiv (CellWordCode.keptPairCoords (Y := Y) (U := U)) * K.embR) := by
  have hR := cellLastRead_mul_rangeIso Y K ((EActY).id_mem _) (Category.comp_id e)
  refine cellLastRead_fix_of_cols Y _ _ hR _ (1 : Matrix (Fin K.code.P.rank) (Fin K.code.P.rank) ℂ) ?_
  intro f₀ w h
  rw [embR_keptPair_apply]
  have e1 := congrFun (congrFun (Matrix.mul_one (Matrix.of fun q a => K.rangeIso q a :
    Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) U)) (Fin K.code.P.rank) ℂ))
    ((PTE) f₀, w)) h
  rw [Matrix.mul_apply] at e1
  exact e1.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record

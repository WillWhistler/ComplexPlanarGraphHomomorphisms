module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushDiag
public import SymPlGH.Evaluation.Odd.Record.PassRowBlocks
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCentreColumns
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The first marginal of the centre is natural for the first carriers, with its adjoint (Lemma 15.17)

Lemma 15.17 (the first position map natural for the code passages), Lemma 15.17 (the sub-code on an
isometry of the range kept by the passages).

The push-forward `M = cellJZCutPushD` of the first position map on the cut range, read on a diagonal sub-code, is
natural from the half-passages of the sub-code `S^J` (the compression of the half-passage of the cut range on the
isometry `v` of the sub-code) to those of the code of the centre `S^Z` (`cellJZCutPushD_passW`). Its adjoint
`Mᴴ = vᴴ f`, `f` the compressed reading of the first position map, is natural back
(`cellJZCutPushD_passW_adj`): `f` is natural from `S^Z` to the half-passage of the cut range, and `vᴴ` from it to its
compression since the range of `v` is kept. So the first marginal `f(h, z) = c · conj(M(z, h))` carries the passage
of the centre to the passage of the comparison code, `S^J (f ⊗ 1) = (1 ⊗ f) S^Z`, with its adjoint natural back
(`marginal_passNatural`, `marginal_adj_passNatural`); in blocks this is the square
`Σ_ℓ f(h, ℓ) S^Z(ℓ, z) = Σ_y f(y, z) S^J(h, y)` of `plain_of_factor` (`marginal_codeBlock`). No unitarity of the
passages is used. The Gram matrix `f fᴴ` on the whole code commutes with the blocks of `S^J`
(`marginal_gram_codeBlock`); for the columns `g = f w` of vectors `w_i` of the centre the Gram
`g gᴴ` commutes with them when `Σ_i w_i w_iᴴ` is natural for `S^Z` (`marginal_columns_gram_codeBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CoY Notation.SZm_SJm

set_option quotPrecheck false in
set_option hygiene false in
local notation "MD" => Y.cellJZCutPushD Dm n h hs hE Dd

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm) {k : ℕ} (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) k)

/-- **The adjoint of the push-forward is natural from the half-passages of the centre to those of the sub-code**
(Lemma 15.17): `Mᴴ = vᴴ f` for the compressed reading `f` of the first position map, natural from the half-passage of
the centre to that of the cut range, and `vᴴ` natural from it to its compression on the kept range. -/
theorem cellJZCutPushD_passW_adj (m : Charged.KeptGrade period) :
    MatrixPassNatural (SZm m) (SJm m) (MD)ᴴ := by
  kernel_exact push_adj_natural (passWc Y (zWordCode Y) (centreLetterPasses Y) m)
    (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) Dd.v Dd.v_iso
    (Y.jCutPassWc_keep Dm n h hs hE Dd m) (Y.jzCutPos_passWc Dm n h hs hE m) (MD) rfl

/-- **The first marginal is natural for the first carriers** (Lemma 15.17):
`S^J (f ⊗ 1) = (1 ⊗ f) S^Z` for `f = c Mᴴ`, `f(h, z) = c · conj(M(z, h))`. -/
theorem marginal_passNatural (c : ℂ) (m : Charged.KeptGrade period) :
    MatrixPassNatural (SZm m) (SJm m) (c • (MD)ᴴ) :=
  (Y.cellJZCutPushD_passW_adj Dm n h hs hE Dd m).smul c

/-- **The adjoint of the first marginal is natural back** (Lemma 15.17): `fᴴ = conj(c) M`. -/
theorem marginal_adj_passNatural (c : ℂ) (m : Charged.KeptGrade period) :
    MatrixPassNatural (SJm m) (SZm m) (c • (MD)ᴴ)ᴴ :=
  smul_adj_natural _ _ _ (Y.cellJZCutPushD_passW Dm n h hs hE Dd m) c

/-- **The square of the first marginal in blocks** (the input `hsq` of `plain_of_factor`):
`Σ_ℓ f(h, ℓ) S^Z(ℓ, z) = Σ_y f(y, z) S^J(h, y)` for `f(h, z) = c · conj(M(z, h))`. -/
theorem marginal_codeBlock (c : ℂ) (m : Charged.KeptGrade period) (hJ : Fin k) (z : (zWordCode Y).codeR.H) :
    ∑ l, (c * star ((MD) l hJ)) • codeBlock (SZm m) l z = ∑ y, (c * star ((MD) z y)) • codeBlock (SJm m) hJ y :=
  smul_adj_codeBlock _ _ _ c (Y.marginal_passNatural Dm n h hs hE Dd c m) hJ z

end RNatCell

end SymPlGH.Evaluation.Odd.Record

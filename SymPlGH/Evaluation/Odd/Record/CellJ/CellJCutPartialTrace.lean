module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutRange
public import SymPlGH.Evaluation.Odd.Record.FineCutPartialTrace
public import SymPlGH.Evaluation.Odd.Fine.PresentedPartialTrace
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The positive partial trace of the range `J` of the comparison code at the cell (Lemma 15.17)

Lemma 15.17,
Section 15 (equations between lifted maps hold at the matching cut).

* `cJCutRange_partialTrace_gram_cell`: **at the cell the partial trace of the cut range `J` through two host cups
  `η_C μ_C^*` is the Gram of the product on `J` applied to the pair of host units**, read from the carriers of a
  fine cut (`FineCut.cJCutRange_partialTrace`) through the padding presentations;
* `cJCutRange_partialTrace_cell`: with the laws of the comparison code on the cut range (`CellJCutLaws`, Gram `n J`),
  **the partial trace of `J` is `n t²` times the pair of host units**, `t = k⁻² d_B⁻¹` the scale of the unit of `J`
  (`n / (d_B k²)²`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Symm

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QC2

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JRaw" p:max => cJCutMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz p

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JCR_2

without_info_trees
open scoped Notation.JCM_2

without_info_trees
open scoped Notation.JUnitC

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

section GramUnit

open CategoryTheory MonoidalCategory

without_info_trees
variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞]

/-- **A Gram law and a unit in the range give the Gram on the unit**: if `L(s v) (s v) = n J` for a semilinear adjoint
`L`, a real scale `s` with `s t = 1`, and `t u` is fixed by `J`, then `u L(v) v = n t² u`. -/
theorem gram_unit_smul (dg : MonoidalDagger 𝒞) {U A B : 𝒞} (v : B ⟶ A) (J : A ⟶ A) (u : U ⟶ A)
    (s t n : ℂ) (hg : dg.adjoint (s • v) ≫ (s • v) = n • J) (hu : (t • u) ≫ J = t • u) (hst : s * t = 1)
    (hs : starRingEnd ℂ s = s) : u ≫ dg.adjoint v ≫ v = (n * t ^ 2) • u := by
  rw [LinearMap.map_smulₛₗ, hs, Linear.smul_comp, Linear.comp_smul, smul_smul] at hg
  rw [Linear.smul_comp] at hu
  have ht : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hst; exact zero_ne_one hst
  have hv : dg.adjoint v ≫ v = (n * t ^ 2) • J := by
    have e := congrArg (fun x => (t * t) • x) hg
    simp only [smul_smul] at e
    rw [show t * t * (s * s) = (s * t) * (s * t) by ring, hst, one_mul, one_smul] at e
    rw [e, show t * t * n = n * t ^ 2 by ring]
  have huJ : u ≫ J = u := smul_right_injective _ ht hu
  rw [hv, Linear.comp_smul, huJ]

end GramUnit

open SymPlGH.Decision.Spaces.Pair

without_info_trees
variable {ι : Type} [Fintype ι] [DecidableEq ι]

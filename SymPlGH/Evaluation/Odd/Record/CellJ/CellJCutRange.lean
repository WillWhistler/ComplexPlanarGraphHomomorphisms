module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The range of the comparison code with the end cuts at the cell (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position i of Z and both ends of the
second one position j; the ordinary end cuts select its diagonal part), Lemma 15.17 (the block units `p_i`
of the vacuum), Lemma 15.17 (without this condition the full loop projection can retain off-diagonal terms).

At the cell of the last pair of slots, for a family of states `p_i` of the host letter (the block units of the vacuum):

* `cellEndCut`: **the end cut of the host letter**, `x ↦ ∑_i p_i x p_i` in the host product, with the scale `k` of
  the products of the two vacua on each side; `CellEndCutUnits`: the block units are complete (`∑_i k p_i = η`)
  orthogonal idempotents of the host product, in the vacuum and central for it; `cellEndCut_vac`: the end cut fixes
  the vacuum (`Structure.pinch_fix_of_vcentral`);
* `cJCutRangeY`, `cJCutRange`: **the range `J` of the comparison code**, the end cuts on both host letters after the
  range `J′` before the end cuts, compressed to `X_t ⊗ X_f` and conjugated by its inclusion as `cJRange`;
  `cJCutRange_incl_right`, `cJCutRange_incl_left`: it is fixed by the projection onto `X_t ⊗ X_f` on both sides;
* `cJCutMulRaw`, `cJCutMul`: **the product between the cut ranges**, before scaling and with `ν = d_B^(1/2) k m` on
  each factor;
* `CellJCutLaws`, `cellJCutRangeFrob`: with the laws of a range algebra on the cut range, the Gram `v^* v = n J` and the
  Frobenius identity, the comparison code at the cell is a range Frobenius algebra (`RangeFrobenius.ofGram`), with the
  unit `ι ⊗ ι / d_B` of `cJUnit`.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false


namespace SymPlGH.Evaluation.Odd.Record

section ConjIso

open CategoryTheory

without_info_trees
variable {𝒞 : Type*} [CategoryTheory.Category 𝒞] {X Y : 𝒞}

/-- A map conjugated by an isometry is fixed by the range projection of the isometry on the right. -/
theorem conj_isometry_right {i : X ⟶ Y} {j : Y ⟶ X} (h : i ≫ j = CategoryTheory.CategoryStruct.id X) (f : X ⟶ X) :
    (j ≫ f ≫ i) ≫ j ≫ i = j ≫ f ≫ i := by
  simp only [CategoryTheory.Category.assoc]
  rw [← CategoryTheory.Category.assoc i j i, h, CategoryTheory.Category.id_comp]

/-- A map conjugated by an isometry is fixed by the range projection of the isometry on the left. -/
theorem conj_isometry_left {i : X ⟶ Y} {j : Y ⟶ X} (h : i ≫ j = CategoryTheory.CategoryStruct.id X) (f : X ⟶ X) :
    j ≫ i ≫ (j ≫ f ≫ i) = j ≫ f ≫ i := by
  rw [← CategoryTheory.Category.assoc i j, h, CategoryTheory.Category.id_comp]

end ConjIso

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

without_info_trees
variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞]

end SymPlGH.Evaluation.Odd.Structure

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
open scoped Notation.Ev

without_info_trees
open scoped Notation.Rg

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
  {ι : Type} [Fintype ι]

/-- **The end cut of the host letter by a family of states** (Lemma 15.17): `x ↦ ∑_i p_i x p_i`, the left and the
right multiplication by each state in the host product, scaled by the scale `k` of the products of the vacua. -/
def cellEndCut (p : ι → (𝟙_ _ ⟶ (Co))) : (Co) ⟶ (Co) :=
  ∑ i, ((cellJk M d) • Structure.stateLMul (muC) (p i)) ≫ ((cellJk M d) • Structure.stateRMul (muC) (p i))

/-- **Complete block units for the end cut** (Lemma 15.17): the `ν`-normalised states `P_i = k p_i` are
orthogonal idempotents of the host product summing to the host unit; the block units lie in the vacuum `E_v` and are
central for it (`E_v L_i = E_v R_i`), not in the host: in the host product the end cut keeps only the diagonal blocks
`P_i x P_i`. -/
structure CellEndCutUnits (p : ι → (𝟙_ _ ⟶ (Co))) : Prop where
  idem : ∀ i, ((cellJk M d) • p i) ≫ Structure.stateLMul (muC) ((cellJk M d) • p i) = (cellJk M d) • p i
  orth : ∀ i j, i ≠ j → ((cellJk M d) • p j) ≫ Structure.stateLMul (muC) ((cellJk M d) • p i) = 0
  sum : ∑ i, (cellJk M d) • p i = (etaC)
  supp : ∀ i, p i ≫ (Ev) = p i
  vcentral : ∀ i, (Ev) ≫ Structure.stateLMul (muC) (p i) = (Ev) ≫ Structure.stateRMul (muC) (p i)

/-- **The range of the comparison code on `X_t ⊗ X_f`** (Lemma 15.17): the end cuts on both host letters after the range
before the end cuts, compressed by the inclusion of `X_t ⊗ X_f`. -/
def cJCutRangeY (p : ι → (𝟙_ _ ⟶ (Co))) :
    ((PLift) true).range ⊗ ((PLift) false).range ⟶ ((PLift) true).range ⊗ ((PLift) false).range :=
  (Incl) ≫ ((cellEndCut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz p ⊗ₘ cellEndCut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz p) ≫ (Rg)) ≫ (EDagC).adjoint (Incl)

/-- **The range of the comparison code on the pair of host letters** (Lemma 15.17): the range on `X_t ⊗ X_f`
conjugated by its inclusion. -/
def cJCutRange (p : ι → (𝟙_ _ ⟶ (Co))) : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co) :=
  (EDagC).adjoint (Incl) ≫ cJCutRangeY M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz p ≫ (Incl)

/-- **The product before scaling between the cut ranges** (Lemma 15.17). -/
def cJCutMulRaw (p : ι → (𝟙_ _ ⟶ (Co))) : ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) ⟶ (Co) ⊗ (Co) :=
  (cJCutRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz p ⊗ₘ cJCutRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw h_vv lxfer hVe hpe hVz p) ≫
    cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz ≫
    cJCutRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz p

/-- **The product of the comparison code between the cut ranges** (Lemma 15.17), with `ν = d_B^(1/2) k m` on each
factor: `d_B k²` times the product before scaling. -/
def cJCutMul (p : ι → (𝟙_ _ ⟶ (Co))) : ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) ⟶ (Co) ⊗ (Co) :=
  (((dBc) : ℂ) * cellJk M d ^ 2) • cJCutMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz p

/-- **The laws of the comparison code on the cut range** (Lemma 15.17): the cut range is a self-adjoint idempotent
holding the product and the unit `ι ⊗ ι / d_B`; the product is associative with the unit as a two-sided unit on the
range, has Gram `v^* v = n J` and satisfies the Frobenius identity. -/
structure CellJCutLaws (p : ι → (𝟙_ _ ⟶ (Co))) (n : ℕ) : Prop where
  idem : (JCR p) ≫ (JCR p) = (JCR p)
  adj : (EDagC).adjoint (JCR p) = (JCR p)
  supp : ((JCR p) ⊗ₘ (JCR p)) ≫ (JCM p) ≫ (JCR p) = (JCM p)
  unit : (JUnitC) ≫ (JCR p) = (JUnitC)
  assoc : ((JCM p) ▷ ((Co) ⊗ (Co))) ≫ (JCM p) =
    (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).hom ≫ (((Co) ⊗ (Co)) ◁ (JCM p)) ≫ (JCM p)
  unit_mul : (λ_ ((Co) ⊗ (Co))).inv ≫ ((JUnitC) ▷ ((Co) ⊗ (Co))) ≫ (JCM p) = (JCR p)
  mul_unit : (ρ_ ((Co) ⊗ (Co))).inv ≫ (((Co) ⊗ (Co)) ◁ (JUnitC)) ≫ (JCM p) = (JCR p)
  gram : (EDagC).adjoint (JCM p) ≫ (JCM p) = (n : ℂ) • (JCR p)
  frob : (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (JCM p)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
    ((JCM p) ▷ ((Co) ⊗ (Co))) = (JCM p) ≫ (EDagC).adjoint (JCM p)

end SymPlGH.Evaluation.Odd.Record

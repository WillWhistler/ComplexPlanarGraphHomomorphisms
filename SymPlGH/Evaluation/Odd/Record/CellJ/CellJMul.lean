module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHost
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCentre
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The product of the comparison code at the cell of the last pair of slots (Lemma 15.17)

Lemma 15.17 (J is an algebra for the product
`(x_1, y_1)(x_2, y_2) := the sum of (nu(x_2' (x) x_1'), nu(y_1' (x) y_2))`, where
`r_(J,C)(x_1 (x) y_1 (x) x_2) = the sum of x_2' (x) x_1' (x) y_1'` and `r_(J,C)` is the passage of the pair
through the third letter, with the unscaled unit `iota (x) iota / d_B`; of the passages, only that of a pair
through the third letter enters), at the cell whose shores are kept last, on the pair of host letters `C ⊗ C`.

* `cellJPass`: **the passage of `X_t ⊗ X_f` through the host**, the cable of the passages of the two total-zero lifts
  through the two probes (Section 15, the lifts of `cellPDDLaws`);
* `cellJPair3`: **`r_(J,C)` written on the pair of host letters**: the passage of `X_t ⊗ X_f` through the third letter,
  conjugated by the inclusion of `X_t ⊗ X_f`;
* `cJMulRaw`: the product before scaling on two pairs of host letters: the first pair passes the first letter of the
  second, then the products `x_2' x_1'` and `y_1' y_2` of the host;
* `cJRange`: the range of the comparison code before the end cuts on the pair of host letters; `cJMul`, `cJUnit`:
  **the product and the unscaled unit `ι ⊗ ι / d_B`**, with `ν = d_B^(1/2) k m` on each factor, `k = k_t k_f` the
  scale of the products of the two vacua and `d_B` the block dimension of the host of the cell (`cellHostRange`).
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
open scoped Kronecker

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

open scoped Notation.Shc Notation.actc Notation.ExtC Notation.EDagC Notation.UReal_cellJ Notation.Real_cellJ Notation.Retr
  Notation.URet Notation.Hut_cellJ Notation.PLift Notation.PFam Notation.Co Notation.CrossE Notation.muC Notation.etaC
  Notation.Incl_cellJ Notation.Law Notation.Symm

/-- **The passage of `X_t ⊗ X_f` through the host** (for Lemma 15.17): the cable of the passages of the two
total-zero lifts through the two probes, the lift of the left probe passing first. -/
def cellJPass : Passage (EDagC) (((PLift) true).range ⊗ ((PLift) false).range) (Co) :=
  Passage.tensorLeft
    (Passage.cable ((PFam).letters true (.inr (.inl true))) ((PFam).letters true (.inr (.inl false))))
    (Passage.cable ((PFam).letters false (.inr (.inl true))) ((PFam).letters false (.inr (.inl false))))

/-- **`r_(J,C)` on the pair of host letters** (Lemma 15.17: the passage of the pair through the third letter): the
passage of `X_t ⊗ X_f` through the host, conjugated by the inclusion of `X_t ⊗ X_f`. -/
abbrev cellJPair3 : ((Co) ⊗ (Co)) ⊗ (Co) ⟶ (Co) ⊗ ((Co) ⊗ (Co)) :=
  ((EDagC).adjoint (Incl) ▷ (Co)) ≫
    (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer).map ≫ ((Co) ◁ (Incl))

/-- **The product before scaling on two pairs of host letters** (Lemma 15.17): the first pair passes the first
letter of the second pair, `x_2' ⊗ x_1' ⊗ y_1'`, then the products `x_2' x_1'` and `y_1' y_2` of the host. -/
def cJMulRaw : ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) ⟶ (Co) ⊗ (Co) :=
  (α_ ((Co) ⊗ (Co)) (Co) (Co)).inv ≫
    (cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz ▷ (Co)) ≫
    (α_ (Co) ((Co) ⊗ (Co)) (Co)).hom ≫ ((Co) ◁ (α_ (Co) (Co) (Co)).hom) ≫
    (α_ (Co) (Co) ((Co) ⊗ (Co))).inv ≫ ((muC) ⊗ₘ (muC))

/-- **The range of the comparison code before the end cuts on the pair of host letters** (Lemma 15.17). -/
abbrev cJRange : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co) :=
  (EDagC).adjoint (Incl) ≫ cJRangeY M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz ≫ (Incl)

/-- **The block dimension of the host of the cell** (Lemma 15.17), `d_B` of `cellHostRange`. -/
abbrev cellJdB : ℝ :=
  (cellHostRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (Law)
    (Symm)).dB

open scoped Notation.Rg Notation.dBc

/-- **The product of the comparison code at the cell** (Lemma 15.17), with `ν = d_B^(1/2) k m` on each factor:
`d_B k²` times the product before scaling, between the projections onto the range. -/
def cJMul : ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) ⟶ (Co) ⊗ (Co) :=
  (((dBc) : ℂ) * cellJk M d ^ 2) • (((Rg) ⊗ₘ (Rg)) ≫
    cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz ≫ (Rg))

/-- **The unscaled unit of the comparison code at the cell** (Lemma 15.17): `ι ⊗ ι / d_B` with `ι = k⁻¹ η`. -/
def cJUnit : 𝟙_ _ ⟶ (Co) ⊗ (Co) :=
  ((cellJk M d)⁻¹ ^ 2 * ((dBc) : ℂ)⁻¹) • ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)))

end SymPlGH.Evaluation.Odd.Record

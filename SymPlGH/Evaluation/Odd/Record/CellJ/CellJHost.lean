module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLaws
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host and the range of the comparison code at the cell of the last pair of slots

Lemma 15.16 (the twisted host `C = D ⊗_τ A` at the matching cut), Lemma 15.17 and its proof
(the projection `Λ` onto the crossed commutant on C, made of the separability tensor, the two actions
and the passage; on the pair C (x) C one imposes simultaneously that the two grades add to zero
(Lemma 15.16) and the projection onto the crossed commutants L on each letter, and the range J is an
actual neutral object), at the cell whose shores are kept last (Section 15),
on the chains of the cell with the projection letters (`cellExt`).

* `cellJHost`: **the host** `C = P_t ⊗_τ P_f`, the twisted product of the probes of the two shores through the joint
  crossing (`cellLastCross_twist`);
* `cellJMid`: the middle crossing `(Q P)(Q P) → (Q Q)(P P)` of two host letters, unitary (`cellJMid_iso`,
  `cellJMid_coiso`);
* `cellJSq`, `cellJIncl`: the total-zero lifts of the two probes on their squares, and the inclusion of
  `X_t ⊗ X_f` into `C ⊗ C` through the middle crossing, an isometry (`cellJIncl_iso`); `cellT0`: **the total-zero
  projection on the pair of host letters**, its range projection (`cellT0_eq`: the conjugate of `P_DD^t ⊗ P_DD^f` by
  the middle crossing);
* `cellJVacE`, `cellJVacIncl`, `cellJVacCable`, `cellJVacPass`: the vacuum `e = E_t ⊗ E_f` of the host, the letters
  of the two vacuum lifts in the host, and the passage of the vacuum through the host (the cable of the passages of
  the vacuum lifts through the probes, written on the host);
* `cellLambda`: **the projection `Λ` onto the crossed commutant** (Lemma 15.17): the separability tensor of the
  vacuum written on the host, passing the host, acting on both sides; `cJRangeY`: **the range of `J` before the end
  cuts** on `X_t ⊗ X_f`, the conjugate of `Λ ⊗ Λ` by the inclusion.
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
open SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open scoped Kronecker

universe u v

/-! ### Isometries and twists in a monoidal dagger category -/

section Generic

without_info_trees
variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] (d₀ : MonoidalDagger C₀)

/-- An isometry into `Y ⊗ (Y ⊗ 𝟙)`, read on `Y ⊗ Y` through the right unitor, is an isometry. -/
theorem iso_whiskerLeft_rightUnitor {R Y : C₀} (i : R ⟶ Y ⊗ (Y ⊗ 𝟙_ C₀)) (h : i ≫ d₀.adjoint i = 𝟙 R) :
    (i ≫ (Y ◁ (ρ_ Y).hom)) ≫ d₀.adjoint (i ≫ (Y ◁ (ρ_ Y).hom)) = 𝟙 R := by
  rw [d₀.adjoint_comp, d₀.adjoint_whiskerLeft, d₀.adjoint_rightUnitor, Category.assoc,
    ← Category.assoc (Y ◁ (ρ_ Y).hom), ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, h]

/-- The middle exchange through a unitary is an isometry. -/
theorem twist_iso_of_unitary {A B X Y X' Y' : C₀} {τ : X ⊗ Y ⟶ Y' ⊗ X'} (h : τ ≫ d₀.adjoint τ = 𝟙 _) :
    Fine.twist A B τ ≫ d₀.adjoint (Fine.twist A B τ) = 𝟙 _ := by
  rw [Fine.twist_adjoint (D := d₀), Fine.twist_comp, h, Fine.twist_id]

/-- The middle exchange through a unitary is a coisometry. -/
theorem twist_coiso_of_unitary {A B X Y X' Y' : C₀} {τ : X ⊗ Y ⟶ Y' ⊗ X'} (h : d₀.adjoint τ ≫ τ = 𝟙 _) :
    d₀.adjoint (Fine.twist A B τ) ≫ Fine.twist A B τ = 𝟙 _ := by
  rw [Fine.twist_adjoint (D := d₀), Fine.twist_comp, h, Fine.twist_id]

/-- Two isometries, tensored and followed by the adjoint of a coisometry, give an isometry. -/
theorem pairIncl_iso {R₁ R₂ X₁ X₂ Z : C₀} {a : R₁ ⟶ X₁} {b : R₂ ⟶ X₂} {m : Z ⟶ X₁ ⊗ X₂}
    (ha : a ≫ d₀.adjoint a = 𝟙 _) (hb : b ≫ d₀.adjoint b = 𝟙 _) (hm : d₀.adjoint m ≫ m = 𝟙 _) :
    ((a ⊗ₘ b) ≫ d₀.adjoint m) ≫ d₀.adjoint ((a ⊗ₘ b) ≫ d₀.adjoint m) = 𝟙 _ := by
  rw [d₀.adjoint_comp, d₀.adjoint_adjoint, Category.assoc, reassoc_of% hm, Fine.adjoint_tensorHom' (D := d₀),
    tensorHom_comp_tensorHom, ha, hb, MonoidalCategory.id_tensorHom_id]

end Generic


without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.EActC_3

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped RNatCell.Notation.VacE

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Fam

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped RNatCell.Notation.XC_2

without_info_trees
open scoped Notation.Qo

without_info_trees
open scoped Notation.Po_cellJ

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Mid

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sq" => cellJSq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
  hw

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped RNatCell.Notation.Vp

without_info_trees
open scoped RNatCell.Notation.Lam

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

/-! ### The host and the middle crossing -/

/-- **The host of the comparison code at the cell** (Lemma 15.17): the twisted product `C = P_t ⊗_τ P_f`
of the probe of the mirror shore and the probe of the left shore through the joint crossing. -/
abbrev cellJHost : FrobeniusAlgebra (EDagC) :=
  Chains.twistAlgebra (ExtC).Q (ExtC).P
    (cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)

/-- **The middle crossing of two host letters** `(Q P)(Q P) → (Q Q)(P P)`: the joint crossing of the second letter of
the first host past the first letter of the second, the twist of the product of the host. -/
def cellJMid : (Co) ⊗ (Co) ⟶ (Qo ⊗ Qo) ⊗ (Po ⊗ Po) :=
  Fine.twist Qo Po (CrossE)

/-- The middle crossing is an isometry. -/
theorem cellJMid_iso : (Mid) ≫ (EDagC).adjoint (Mid) = 𝟙 _ :=
  twist_iso_of_unitary (EDagC) (cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz).unitary'

/-- The middle crossing is a coisometry. -/
theorem cellJMid_coiso : (EDagC).adjoint (Mid) ≫ (Mid) = 𝟙 _ :=
  twist_coiso_of_unitary (EDagC) (cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz).unitary

/-! ### The total-zero projection on two host letters -/

/-- **The total-zero lift of a probe on the square of the probe**, through the right unitor of the second letter. -/
def cellJSq (b : Bool) : ((PLift) b).range ⟶ ((ExtC).side b).probe.obj ⊗ ((ExtC).side b).probe.obj :=
  ((PLift) b).incl ≫ (((ExtC).side b).probe.obj ◁ (ρ_ ((ExtC).side b).probe.obj).hom)

/-- The total-zero lift is an isometry into the square of its probe. -/
theorem cellJSq_iso (b : Bool) : (Sq) b ≫ (EDagC).adjoint ((Sq) b) = 𝟙 _ :=
  iso_whiskerLeft_rightUnitor (EDagC) ((PLift) b).incl ((PLift) b).incl_iso

/-- **The inclusion of `X_t ⊗ X_f` into the pair of host letters**: the total-zero lifts of the two probes, gathered
by the inverse of the middle crossing. -/
def cellJIncl : ((PLift) true).range ⊗ ((PLift) false).range ⟶ (Co) ⊗ (Co) :=
  ((Sq) true ⊗ₘ (Sq) false) ≫ (EDagC).adjoint (Mid)

/-- The inclusion of `X_t ⊗ X_f` into the pair of host letters is an isometry. -/
theorem cellJIncl_iso : (Incl) ≫ (EDagC).adjoint (Incl) = 𝟙 _ :=
  pairIncl_iso (EDagC)
    (cellJSq_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
    (cellJSq_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
    (cellJMid_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

/-- **The total-zero projection on the pair of host letters** (Lemma 15.17): the range projection of
the inclusion of `X_t ⊗ X_f`. -/
abbrev cellT0 : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co) := (EDagC).adjoint (Incl) ≫ (Incl)

/-! ### The vacuum of the host and its passage -/

/-- **The vacuum of the host** `e = E_t ⊗ E_f` (Lemma 15.17). -/
abbrev cellJVacE : (Co) ⟶ (Co) := (VacE) true ⊗ₘ (VacE) false

/-- The letters of the two vacuum lifts in the host. -/
abbrev cellJVacIncl : ((Lifts) true).range ⊗ ((Lifts) false).range ⟶ (Co) := (IncC) true ⊗ₘ (IncC) false

/-- **The passage of the vacuum through the host**: the cable of the passages of the two vacuum lifts through the two
probes (Section 15), the lift of the left probe passing first. -/
def cellJVacCable : Passage (EDagC) (((Lifts) true).range ⊗ ((Lifts) false).range) (Co) :=
  Passage.tensorLeft
    (Passage.cable ((Fam).letters true (.inr (.inl true))) ((Fam).letters true (.inr (.inl false))))
    (Passage.cable ((Fam).letters false (.inr (.inl true))) ((Fam).letters false (.inr (.inl false))))

/-- **The passage of the vacuum through the host written on the host** (Lemma 15.17, its crossings). -/
abbrev cellJVacPass : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co) :=
  ((EDagC).adjoint (cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw) ▷ (Co)) ≫
    (cellJVacCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer).map ≫
    ((Co) ◁ cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- **The scale of the actions of the vacuum on the host**: the product `k_t k_f` of the scales of the products of the
two vacua (Lemma 15.17: the products `s^(1/2) m`). -/
abbrev cellJk : ℂ := RangeClosure.k ((cellVacScale M d true : ℝ)⁻¹) * RangeClosure.k ((cellVacScale M d false : ℝ)⁻¹)

/-- **The projection `Λ` onto the crossed commutant of the host** (Lemma 15.17): the separability tensor
`η m^* (e ⊗ e)` of the vacuum written on the host, its second leg passing the host, followed by the right and the left
action of the vacuum by the product of the host, `k² (e ⊗ 1) m (1 ⊗ (c (1 ⊗ e) m))`. -/
def cellLambda : (Co) ⟶ (Co) :=
  (cellJk M d * cellJk M d) • ((λ_ (Co)).inv ≫
    (((etaC) ≫ (Ev) ≫ (EDagC).adjoint (muC) ≫ ((Ev) ⊗ₘ (Ev))) ▷ (Co)) ≫ (α_ (Co) (Co) (Co)).hom ≫
    ((Co) ◁ ((Vp) ≫ ((Co) ◁ (Ev)) ≫ (muC))) ≫ ((Ev) ▷ (Co)) ≫ (muC))

/-- **The range of the comparison code before the end cuts** on `X_t ⊗ X_f` (Lemma 15.17): the projection onto the
crossed commutants on both host letters, conjugated by the inclusion of `X_t ⊗ X_f`. -/
def cJRangeY : ((PLift) true).range ⊗ ((PLift) false).range ⟶ ((PLift) true).range ⊗ ((PLift) false).range :=
  (Incl) ≫ ((Lam) ⊗ₘ (Lam)) ≫ (EDagC).adjoint (Incl)

end SymPlGH.Evaluation.Odd.Record

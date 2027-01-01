module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellCharts
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers
public import SymPlGH.Evaluation.Odd.Chains.ChainActual
public import SymPlGH.Evaluation.Odd.Chains.BimRange
public import SymPlGH.Evaluation.Odd.Chains.DescentChainNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum of the cut host at the cell and its realizations in the pair words (Lemma 15.16)

Lemma 15.16 (`P_B` passes the S-host and the seed cables, so in the
representative of the chain it induces a projection by acting on the probe in the middle; the vacuum
`C_0 = D_0 ⊗_τ A_0` of the cut; in its proof, the realization of a lift at a pair of slots; the chart of the cut
host).

At an outer opening `O` whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the actual class `cellOpenedAct` of
the
members opened by the slots before the last two:

* `EndAlgebra.FrobeniusProbe.descend_actual`: the descent of an actual endomorphism of the probe algebra is actual (the
  contraction rule for one letter, Lemma 15.16);
* `JointBase.rangeActual_vacOpenL`, `JointBase.rangeActual_vacOpenR`: the opened vacua `F(P₀)` of the fine carriers
  `D_L`, `D_R` are actual over every class with the base memberships, `P₀` being a member of the fine palette;
* `cellRangeActual_vacCutL`, `cellRangeActual_vacCutR`, `cellRangeActual_vacL`, `cellRangeActual_vacR`: the cuts of
  the opened vacua to the positions, and **the vacua of the two probes at the cell**, are supported actual maps;
* `cellPosC_idem`, `cellPosC_adjoint`: the position `z^L_{l₀} z^R_{r₀}` of the cell is a projection;
* `cellHostVac`, `cellHostVac_idem`, `cellHostVac_adjoint`, `cellRangeActual_hostVac`: the vacuum of the host `P ⊗ Q`
  cut by the position of the cell, a supported actual orthogonal projection;
* `cellVacObj`, `cellVacι`, `cellVacι_cut`, `cellVacRange`: its range, the cut host vacuum `C_0` at the cell, as a range
  letter;
* `cellChart_iso_left`, `cellVacιChart`, `cellVacιChart_iso`, `cellRangeActual_vacιW`, `cellRangeActual_vacιD`: **the
  realizations of the cut host vacuum in the pair words** `W Wᵛ` and `Wᵛ W` through the corner chart of the cell,
  isometric and supported actual.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {A : EndAlgebra d} {hl : A.Laws}
  {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (act : ActualClass d)

/-- **The descent of an actual endomorphism of the probe algebra is actual** (Lemma 15.16, with
the contraction rule for one letter): the Morita factor, the cancellation by `M` and the endomorphism are
actual. -/
theorem descend_actual (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual) (hι : X.ι ∈ act.actual)
    {g : X.DF.obj ⟶ X.DF.obj} (hg : g ∈ act.actual) : X.descend g ∈ act.actual := by
  have hχ := chiL_actual act hc hev hι
  unfold descend cancel
  actual_close act

end SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act' : ActualClass d} {τ : Type}

end SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section CutProjections

universe u'' v''

end CutProjections

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section ChainsOf

universe u₃ v₃

variable {Cc : Type u₃} [Category.{v₃} Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc]
  [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] {d : MonoidalDagger Cc} {L₀ : Type} {read₀ : L₀ → Cc}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)} {act' : ActualClass d} {τ : Type} {Sh : ReadWords.Shores act' τ}

/-- **The chain of a shore is a supported actual map** whenever the shore is actual in a word category of range letters
over a class (Lemma 15.16): the chain `R : P W → W P` is actual there and transports to the ranges of its letters. -/
theorem rangeActual_chain_of (rl : ∀ a, ReadWords.RangeLetterData act₀ (Sh.read a)) (s : τ)
    (ha : Sh.ShoreActual s (Sh.rangeAct act₀ rl)) :
    RangeActual act₀ (rangeTensor act₀ (rl (.P s)) (rl .W)) (rangeTensor act₀ (rl .W) (rl (.P s)))
      (Sh.sh s).S.chainPassage.map :=
  transport_mem_of_rangeLetterAct ((Sh.liftSquares s).chain_actual (Sh.rangeAct act₀ rl) ha.c ha.ev ha.ι ha.v ha.r
    ha.φ ha.Nunit ha.W)

/-- **The genuine mate of the chain of a shore is a supported actual map** whenever the shore and the cup and the cap
of the wire are actual in a word category of range letters over a class (Lemma 15.16). -/
theorem rangeActual_mate_of (rl : ∀ a, ReadWords.RangeLetterData act₀ (Sh.read a)) (s : τ)
    (ha : Sh.ShoreActual s (Sh.rangeAct act₀ rl)) (hcup : Sh.liftWire.cup ∈ (Sh.rangeAct act₀ rl).actual)
    (hcap : Sh.liftWire.cap ∈ (Sh.rangeAct act₀ rl).actual) :
    RangeActual act₀ (rangeTensor act₀ (rl (.P s)) (rl .Wd)) (rangeTensor act₀ (rl .Wd) (rl (.P s)))
      (Sh.sh s).S.matePassage.map :=
  transport_mem_of_rangeLetterAct ((Sh.liftSquares s).chainMate_actual (Sh.rangeAct act₀ rl) ha.c ha.ev ha.ι ha.v
    ha.r ha.φ ha.Nunit ha.W hcup hcap)

end ChainsOf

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

section Base

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

/-- **The opened vacuum `F(P₀)` of `D_L` is actual** over every class with the base memberships (Lemma 15.16): the
vacuum atom `P₀` of the maximal code of `D_L` is a member of the fine palette at the chart of the strand. -/
theorem JointBase.rangeActual_vacOpenL
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act) :
    RangeActual act (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false)))
      (M.leftSide.vacOpen (M.leftVacuum d) O hV hp pDL) := by
  have mem := M.vacuumProj_actual_at d false
  rw [← M.family_chart_eq d false, M.family_chart] at mem
  have h := hb.of_fine (u := .letter (Sum.inr false)) (v := .letter (Sum.inr false)) ⟨false, rfl⟩ ⟨false, rfl⟩
    (M.leftVacuum d).hom mem
  refine RangeActual.ofBase (baseHom_mem_of_eq _ ?_ h)
  show carrierHom O.res hV hp (M.leftVacuum d).hom pDL pDL =
    𝟙 _ ≫ carrierHom O.res hV hp (M.leftVacuum d).hom pDL pDL ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- **The opened vacuum `F(P₀)` of `D_R` is actual** over every class with the base memberships. -/
theorem JointBase.rangeActual_vacOpenR
    (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots act) :
    RangeActual act (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true)))
      (M.rightSide.vacOpen (M.rightVacuum d) O hV hp pDR) := by
  have mem := M.vacuumProj_actual_at d true
  rw [← M.family_chart_eq d true, M.family_chartR] at mem
  have h := hb.of_fine (u := .letter (Sum.inr true)) (v := .letter (Sum.inr true)) ⟨true, rfl⟩ ⟨true, rfl⟩
    (M.rightVacuum d).hom mem
  refine RangeActual.ofBase (baseHom_mem_of_eq _ ?_ h)
  show carrierHom O.res hV hp (M.rightVacuum d).hom pDR pDR =
    𝟙 _ ≫ carrierHom O.res hV hp (M.rightVacuum d).hom pDR pDR ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end Base

variable (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- **The cut of the opened vacuum of `D_L` to the position of the left shore at the cell is a supported actual map**
(Lemma 15.16): `k F(P₀) k^*` on the descended probe algebra `p calA`. -/
theorem cellRangeActual_vacCutL :
    RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeD
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeD
      (M.leftSide.vacCut (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) :=
  ((cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).j_d.comp
    (((jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots).rangeActual_vacOpenL d).comp
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀
        hw).j_d.adjoint)).congr rfl

/-- **The cut of the opened vacuum of `D_R` to the position of the mirror shore at the cell is a supported actual
map.** -/
theorem cellRangeActual_vacCutR :
    RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeD
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeD
      (M.rightSide.vacCut (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) :=
  ((cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).j_d.comp
    (((jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots).rangeActual_vacOpenR d).comp
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        hw).j_d.adjoint)).congr rfl

set_option maxHeartbeats 400000 in
include l₀ hl₀ in
/-- **The vacuum of the probe of the left shore at the cell is a supported actual map** (Lemma 15.16): the descent of
the cut opened vacuum, actual in the word category of the letters of the cell by the contraction rule and transported to
the ranges. -/
theorem cellRangeActual_vacL :
    RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeP
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeP
      (M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) := by
  have hg : (InducedCategory.homMk
      (M.leftSide.vacCut (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) :
      @Quiver.Hom (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) _
        (.letter (.D false)) (.letter (.D false))) ∈
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).actual :=
    mem_rangeLetterAct_of_transport _
      (cellRangeActual_vacCutL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d r₀ hr₀ hw)
  have ht := transport_mem_of_rangeLetterAct (EndAlgebra.FrobeniusProbe.descend_actual
    (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).c
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).ev
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).ι hg)
  exact ht

set_option maxHeartbeats 400000 in
include r₀ hr₀ in
/-- **The vacuum of the probe of the mirror shore at the cell is a supported actual map.** -/
theorem cellRangeActual_vacR :
    RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeP
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeP
      (M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) := by
  have hg : (InducedCategory.homMk
      (M.rightSide.vacCut (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) :
      @Quiver.Hom (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) _
        (.letter (.D true)) (.letter (.D true))) ∈
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).actual :=
    mem_rangeLetterAct_of_transport _
      (cellRangeActual_vacCutR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ hw)
  have ht := transport_mem_of_rangeLetterAct (EndAlgebra.FrobeniusProbe.descend_actual
    (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).c
    (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).ev
    (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).ι hg)
  exact ht

/-- **The position of the cell is idempotent**: the product `z^L_{l₀} z^R_{r₀}` of two commuting idempotent positions.
-/
theorem cellPosC_idem :
    (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀) ≫ (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀) =
      M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀ := by
  have hl := M.leftPosS_comp O hV l₀ l₀
  have hr := M.rightPosS_comp O hV r₀ r₀
  simp only [↓reduceIte] at hl hr
  rw [Category.assoc, ← Category.assoc (M.rightPosS O hV r₀),
    ChainData.unit_scalar_comm (M.rightPosS O hV r₀) (M.leftPosS O hV l₀), Category.assoc, hr, ← Category.assoc, hl]

/-- **The position of the cell is self-adjoint.** -/
theorem cellPosC_adjoint :
    BimCat.adj (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀) = M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀ := by
  rw [BimCat.adj_comp_bim', M.leftPosS_sa, M.rightPosS_sa]
  exact ChainData.unit_scalar_comm _ _

variable (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
  (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)))

/-- **The vacuum of the probe of the left shore at the cell is natural for its chain** (Lemma 15.16). -/
theorem cellVacL_chain :
    (M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀) ▷
        ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.W)) ≫
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.chainPassage.map =
    ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.chainPassage.map ≫
      (((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.W) ◁
        M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) :=
  ShoreData.chain_descend ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S
    (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀))

/-- **The vacuum of the probe of the left shore at the cell is natural for the genuine mate of its chain.** -/
theorem cellVacL_mate :
    (M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀) ▷
        ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.Wd)) ≫
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.matePassage.map =
    ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.matePassage.map ≫
      (((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.Wd) ◁
        M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) :=
  ShoreData.mate_descend ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S
    (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀))

/-- **The vacuum of the probe of the mirror shore at the cell is natural for its chain.** -/
theorem cellVacR_chain :
    (M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ▷
        ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.W)) ≫
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S.chainPassage.map =
    ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S.chainPassage.map ≫
      (((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.W) ◁
        M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) :=
  ShoreData.chain_descend ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S
    (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀))

/-- **The vacuum of the probe of the mirror shore at the cell is natural for the genuine mate of its chain.** -/
theorem cellVacR_mate :
    (M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) ▷
        ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.Wd)) ≫
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S.matePassage.map =
    ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S.matePassage.map ≫
      (((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.Wi.Wd) ◁
        M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)) :=
  ShoreData.mate_descend ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh true).S
    (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀))

end SymPlGH.Evaluation.Odd.Record

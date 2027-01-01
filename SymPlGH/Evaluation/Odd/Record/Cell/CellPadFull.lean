module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacProjRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The projection rule of the vacuum lifts at the cell over the whole frame bank (Section 15)

Lemma 15.16 (the projection rule of the word passages of a lift at the idempotent multiples of
actual maps; the padded densities pass; for every lift `X` and
every actual `R`-bimodule projection `J` on `F_R(T)` the passage of `X` satisfies `r_T(1_X (x) J) = (J (x) 1_X) r_T`;
a supported actual map is the restriction of an actual map to the ranges of actual
orthogonal projections).

The chains of the cell are built over the members opened by the slots before the last two (`cellOpenedAct`). The
vacuum reads of the bent densities at the two probes of the cell hold for every map whose padded transport is actual
over the whole frame bank (`cell_vacReads`, `cell_vacReadsR`), so the projection rule of the vacuum lifts holds for the
supported maps over the whole bank:

* `ReadWords.RangeLetterData.mono`, `rangeLetterAct_mono`: the range letters and the supported actual maps of an actual
  class are those of every larger class;
* `extActLe`, `extPlain_actual_le`: the supported maps of the words with the projection letters over a larger base
  class, and their images on the words of the chains;
* `cellExtFullAct`: the supported maps of the words of the cell with the projection letters over the whole frame bank;
* `cellExtL_vacReads_full`, `cellExtR_vacReads_full`, `cellExtL_vacuumReadsOne_full`, `cellExtR_vacuumReadsOne_full`:
  the vacuum reads of the bent densities at the two probes for these maps;
* `cellVacLift_projRule_full`: **the projection rule of the word passages of the vacuum lifts of the two probes at the
  cell for the idempotent multiples of the supported maps over the whole frame bank**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords SymPlGH.Decision.Spaces

section Mono

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L₀ : Type} {read₀ : L₀ → C} {act₀ act₁ : ActualClass (dagger read₀ d)}
  (le : ∀ {u v : Words read₀} {f : u ⟶ v}, f ∈ act₀.actual → f ∈ act₁.actual)

/-- **A range letter for an actual class is a range letter for every larger class.** -/
def ReadWords.RangeLetterData.mono {X : C} (r : RangeLetterData act₀ X) : RangeLetterData act₁ X where
  base := r.base
  j := r.j
  iso := r.iso
  proj := le r.proj

/-- **The supported actual maps of an actual class are supported actual maps of every larger class.** -/
theorem rangeLetterAct_mono {Lx : Type} {B : Lx → C} {β : Lx → Word L₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)}
    (hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual)
    {u w : Words B} {f : u ⟶ w} (hf : f ∈ (rangeLetterAct act₀ B β j hj hp).actual) :
    f ∈ (rangeLetterAct act₁ B β j hj (fun a => le (hp a))).actual := by
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨g, le hg, e⟩

end Mono

section ExtLe

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₀ : Type} {read₀ : L₀ → BimCat F} (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F))))
  {act'' : ActualClass (BimCat.bimMonoidalDagger (F := F))} {σ : Type} (Sh : Shores act'' σ)
  (rl : ∀ a, RangeLetterData act₀ (Sh.read a)) (h₀ : ActualFiniteRays act₀)
  (Co : ChainCore (dagger Sh.read (BimCat.bimMonoidalDagger (F := F))) (Sh.rangeAct act₀ rl))
  (act₁ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F))))
  (le : ∀ {u v : Words read₀} {f : u ⟶ v}, f ∈ act₀.actual → f ∈ act₁.actual)

/-- **The supported maps of the words with the projection letters over a larger base class**: those whose transport
to the base words is actual in the larger class. -/
abbrev extActLe : ActualClass (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := F))) :=
  rangeLetterAct act₁ (Sum.elim Sh.read projRead) (Sum.elim (fun a => (rl a).base) ProjLetter.base)
    (jSum (fun a => (rl a).j) projJ) (jSum_iso (fun a => (rl a).iso) projJ_iso)
    (fun a => le (jSum_proj (fun a => (rl a).proj) projJ_proj a))

/-- **A supported map of the words with the projection letters over a larger base class is a supported map of the
words of the chains over that class** through the identifications of the words. -/
theorem extPlain_actual_le {T T' : List Bool}
    {f : (Co.unitPositions.ext rl h₀).wordObj T ⟶ (Co.unitPositions.ext rl h₀).wordObj T'}
    (hf : f ∈ (extActLe act₀ Sh rl act₁ le).actual) :
    extPlain act₀ Sh rl h₀ Co f ∈ (Sh.rangeAct act₁ (fun a => (rl a).mono le)).actual := by
  obtain ⟨g, hg, ef⟩ := hf
  refine ⟨eqToHom (ext_baseWord act₀ Sh rl h₀ Co T).symm ≫ g ≫ eqToHom (ext_baseWord act₀ Sh rl h₀ Co T'),
    eqToHom_conj_mem act₁ (ext_baseWord act₀ Sh rl h₀ Co T).symm (ext_baseWord act₀ Sh rl h₀ Co T').symm g hg, ?_⟩
  show BimCat.adj (extWordTwist act₀ Sh rl h₀ Co T).toHom ≫ f.hom ≫ (extWordTwist act₀ Sh rl h₀ Co T').toHom = _
  rw [ef]
  exact conj_liftJ _ _ (BimCat.TwistIso.toHom_coiso _) (BimCat.TwistIso.toHom_coiso _) _ _ _ _
    (ext_baseWord act₀ Sh rl h₀ Co T) (ext_baseWord act₀ Sh rl h₀ Co T') (ext_liftJ act₀ Sh rl h₀ Co T)
    (ext_liftJ act₀ Sh rl h₀ Co T') g

end ExtLe

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' vecOf)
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
  (h_vv : V * Vᴴ = 1)

open scoped Notation.Pre Notation.actc Notation.rlc RNatCell.Notation.Corec Notation.ExtC RNatCell.Notation.h₀c
  RNatCell.Notation.Pc RNatCell.Notation.passc RNatCell.Notation.Bc_2 RNatCell.Notation.fullc RNatCell.Notation.hostc
  RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR Notation.Lifts_cellJ

/-- **The supported maps of the words of the cell with the projection letters over the whole frame bank**: those whose
transport to the base words is the compression of a member of the whole bank (not only of a member opened by the slots
before the last two). -/
abbrev cellExtFullAct :=
  Chains.extActLe (actc) (Pre).toShores (rlc) (fullc) (fun h => Fine.pairOpenedAct_le _ h)

/-! ### The left probe -/

set_option maxHeartbeats 400000 in
include h_vv in
/-- **One letter passes the bent densities at the padding of the left probe for the supported maps over the whole
bank** on the vacuum range `P_0 D_L` (Lemma 15.16, at the padded passage; `cell_vacReads` at the image of `f`). -/
theorem cellExtL_vacReads_full (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T')
    (hf : f ∈ (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport false → ℂ) :
    Detectors.PaddingPresentations.bentMat (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw) (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) T T' *ᵥ
        tens (d.vacuumProj false *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
              conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
              positive conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f)))))
        (d.vacuumProj false *ᵥ x) := by
  have hfull := RangeActual.whiskerRight (RangeActual.whiskerLeft ((rlc (.M false)).mono (Fine.pairOpenedAct_le _))
    (rangeActual_of_rangeLetterAct (extPlain_actual_le (actc) (Pre).toShores (rlc) (h₀c) (Corec) (fullc)
      (Fine.pairOpenedAct_le _) hf))) ((rlc (.Md false)).mono (Fine.pairOpenedAct_le _))
  have h := cell_vacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f) hfull x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.bentMat_reads_of_frame
    (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (cellExtJL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T)
    (cellExtJL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T')
    (cellExtL_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellExtL_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (conj_mat_of_comm
      (ext_padMap O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D false)).base)
        ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) f)
      (extPadJ_iso O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D false)).base)
        ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) T'))
    h

include h_vv in
/-- **The vacuum reads of the bent densities at the left probe for the supported maps over the whole bank** on
`P_0 D_L`. -/
theorem cellExtL_vacuumReadsOne_full (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads
      (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T)
      (Coord.ofMat (X := (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw).toPaddingData.Xo)
        (Y := (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw).toPaddingData.Xo) (d.vacuumProj false))
      (fun f => f ∈ (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw).actual) :=
  Detectors.PaddingPresentations.vacuumReads_of_mulVec
    (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtL_vacReads_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
      l₀ hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

include h_vv in
/-- **The projection rule of the word passages of the vacuum lift of the left probe at the cell for the supported maps
over the whole bank** (Section 15). -/
theorem cellVacLift_projRule_full_false (lxfer : LocalToFine D period M.X hl hr) {T : List Bool}
    {A : (ExtC).wordObj T ⟶ (ExtC).wordObj T}
    (hA : A ∈ (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    WordNatural ((Lifts) false).wordPassage (t • A) :=
  Detectors.PaddingPresentations.projRule_of_reads (s := (ExtC).side false)
    (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    ((Lifts) false)
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc))
    (cellExtL_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (Φ := cellVacΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian false).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem false).eq))
    (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).1
    (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).2
    (Detectors.PaddingPresentations.vacuumReads_power_one ((ExtC).side false)
      (cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T)
      (cellExtL_vacuumReadsOne_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer))
    hA t idem

/-! ### The mirror probe -/

set_option maxHeartbeats 400000 in
include h_vv in
/-- **One letter passes the bent densities at the padding of the mirror probe for the supported maps over the whole
bank** on the vacuum range `P_0 D_R` (`cell_vacReadsR` at the image of `f`). -/
theorem cellExtR_vacReads_full (lxfer : LocalToFine D period M.X hl hr) {T T' : List Bool}
    (f : (ExtC).wordObj T ⟶ (ExtC).wordObj T')
    (hf : f ∈ (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ) :
    Detectors.PaddingPresentations.bentMat (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw) (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) T T' *ᵥ
        tens (d.vacuumProj true *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
              conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
              positive conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f)))))
        (d.vacuumProj true *ᵥ x) := by
  have hfull := RangeActual.whiskerRight (RangeActual.whiskerLeft ((rlc (.M true)).mono (Fine.pairOpenedAct_le _))
    (rangeActual_of_rangeLetterAct (extPlain_actual_le (actc) (Pre).toShores (rlc) (h₀c) (Corec) (fullc)
      (Fine.pairOpenedAct_le _) hf))) ((rlc (.Md true)).mono (Fine.pairOpenedAct_le _))
  have h := cell_vacReadsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (f := extPlain (actc) (Pre).toShores (rlc) (h₀c) (Corec) f) hfull x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.bentMat_reads_of_frame
    (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (cellExtJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T)
    (cellExtJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T')
    (cellExtR_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellExtR_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (conj_mat_of_comm
      (ext_padMap O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D true)).base)
        ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) f)
      (extPadJ_iso O.res hV hp (actc) (Pre).toShores (rlc) (h₀c) (Corec) (Fine.wordCar (Pc) (rlc (.D true)).base)
        ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) T'))
    h

include h_vv in
/-- **The vacuum reads of the bent densities at the mirror probe for the supported maps over the whole bank** on
`P_0 D_R`. -/
theorem cellExtR_vacuumReadsOne_full (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.PaddingPresentations.VacuumReads
      (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T)
      (Coord.ofMat (X := (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw).toPaddingData.Xo)
        (Y := (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw).toPaddingData.Xo) (d.vacuumProj true))
      (fun f => f ∈ (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw).actual) :=
  Detectors.PaddingPresentations.vacuumReads_of_mulVec
    (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T) (fun _ hf => ActualClass.adjoint_mem _ hf)
    (fun _ _ f hf x => cellExtR_vacReads_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
      l₀ hl₀ r₀ hr₀ hw h_vv lxfer f hf x)

include h_vv in
/-- **The projection rule of the word passages of the vacuum lift of the mirror probe at the cell for the supported
maps over the whole bank** (Lemma 15.16, the mirror statement). -/
theorem cellVacLift_projRule_full_true (lxfer : LocalToFine D period M.X hl hr) {T : List Bool}
    {A : (ExtC).wordObj T ⟶ (ExtC).wordObj T}
    (hA : A ∈ (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    WordNatural ((Lifts) true).wordPassage (t • A) :=
  Detectors.PaddingPresentations.projRule_of_reads (s := (ExtC).side true)
    (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    ((Lifts) true)
    ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR))
    (cellExtR_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (Φ := cellVacΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian true).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem true).eq))
    (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).1
    (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).2
    (Detectors.PaddingPresentations.vacuumReads_power_one ((ExtC).side true)
      (cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T)
      (cellExtR_vacuumReadsOne_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer))
    hA t idem

include h_vv in
/-- **The projection rule of the word passages of the vacuum lifts of the two probes at the cell for the idempotent
multiples of the supported maps over the whole frame bank** (Section 15). -/
theorem cellVacLift_projRule_full (lxfer : LocalToFine D period M.X hl hr) (x : Bool) {T : List Bool}
    {A : (ExtC).wordObj T ⟶ (ExtC).wordObj T}
    (hA : A ∈ (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    WordNatural ((Lifts) x).wordPassage (t • A) := by
  cases x
  · exact cellVacLift_projRule_full_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer hA t idem
  · exact cellVacLift_projRule_full_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer hA t idem

end SymPlGH.Evaluation.Odd.Record

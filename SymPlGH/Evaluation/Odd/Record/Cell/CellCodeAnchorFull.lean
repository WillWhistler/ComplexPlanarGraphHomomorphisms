module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDFull
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The anchor law over the whole bank for the lifts at the cell (Section 15)

Lemma 15.16 (the anchor rule of the word passages of a lift; the padded
densities pass for every map whose bent densities are read on the range of the lift); Lemma 15.17
(the supported maps over the whole bank).

The density law of the proof of Lemma 15.16 holds for every map of a class whose padded densities pass, so the anchor
rule holds for the maps of that class. At the cell the bent densities of the vacuum lifts and of the
total-zero lifts are
read for the supported maps over the whole frame bank (`cellExtL_vacuumReadsOne_full`, `cellExtL_vacuumReadsTwo_full`
and their mirrors), whence:

* `Alpha.AnchorLawOn`: the anchor rule for the maps of a class of maps of words; `AnchorLawOn.of_retraction`;
* `anchorLawOn_of_paddedDensity`: the anchor rule for the maps of a class from the padded densities of that class;
* `PaddingPresentations.anchorLawOn_of_reads`: **the anchor rule of the word passages of a lift for the maps of a
  class** whose bent densities are read on the coordinate projection of the lift;
* `cellVacLift_anchorLaw_full`, `cellPDDLift_anchorLaw_full`: the anchor rule of the vacuum lifts and of the
  total-zero lifts `P_DD` at the cell for the supported maps over the whole frame bank;
* `RNatCell.codeLifts_anchorLawOn_full`, `RNatCell.codeLifts_anchorLaw_full`: **the anchor rule of the four lifts of
  the cell for the supported maps over the whole frame bank**, and its form with an anchor with a left inverse.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Spaces.Pair (ract)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

namespace Alpha

/-- **The anchor rule for the maps of a class** (Lemma 15.16 on the block of each position): `AnchorLaw` with the maps
of the class `S` in place of the actual maps of the chain. -/
def AnchorLawOn {D : ChainData d act} {X : C} (S : ∀ {T T' : List Bool}, (D.wordObj T ⟶ D.wordObj T') → Prop)
    (r : ∀ T, Passage d X (D.wordObj T)) : Prop :=
  ∀ (T T' : List Bool) (f : D.wordObj T ⟶ D.wordObj T'), S f →
    ∀ (g : D.wordObj [] ⟶ D.wordObj T) (h : D.wordObj [] ⟶ D.wordObj T') (z : 𝟙_ C ⟶ 𝟙_ C)
      (ρ : D.wordObj T' ⟶ 𝟙_ C), g ≫ f = h → WordNatural r g → WordNatural r h → h ≫ ρ = z →
      f ≫ ract z (D.wordObj T') = f → WordNatural r f

/-- **The anchor rule for the maps of a class with an anchor with a left inverse** (Lemma 15.16 at the unit
position). -/
theorem AnchorLawOn.of_retraction {D : ChainData d act} {X : C}
    {S : ∀ {T T' : List Bool}, (D.wordObj T ⟶ D.wordObj T') → Prop} {r : ∀ T, Passage d X (D.wordObj T)}
    (law : AnchorLawOn S r) {T T' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'} (hf : S f)
    {g : D.wordObj [] ⟶ D.wordObj T} {h : D.wordObj [] ⟶ D.wordObj T'} (e : g ≫ f = h) (hg : WordNatural r g)
    (hh : WordNatural r h) {ρ : D.wordObj T' ⟶ 𝟙_ C} (hρ : h ≫ ρ = 𝟙 _) : WordNatural r f :=
  law T T' f hf g h (𝟙 _) ρ e hg hh hρ (by rw [ract_one, Category.comp_id])

end Alpha

/-- **The anchor rule for the maps of a class from the padded densities of that class** (Lemma 15.16 of (o)):
a map supported on the block of the zero position is zero; otherwise the anchor is nonzero and the padded anchor rule
applies. -/
theorem anchorLawOn_of_paddedDensity {D : ChainData d act} {X : C} {r : ∀ T, Passage d X (D.wordObj T)}
    (Pd : PaddedReading X D.wordObj r) (E : Pd.PaddedDuality)
    {S : ∀ {T T' : List Bool}, (D.wordObj T ⟶ D.wordObj T') → Prop} (dens : Pd.DensityPasses E S) :
    Alpha.AnchorLawOn S r := by
  intro T T' f hf g h z ρ e hg hh hρ hs
  by_cases hz : z = 0
  · have hf0 : f = 0 := by
      rw [← hs, hz]
      simp [SymPlGH.Decision.Spaces.Pair.ract]
    unfold WordNatural
    rw [hf0]
    simp
  · have h0 : h ≠ 0 := by
      rintro rfl
      exact hz (hρ.symm.trans Limits.zero_comp)
    exact Pd.anchorRule_of_density E dens hf e h0 hg hh

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C} {D : ChainData d act} {s : D.ProbeSide}

/-- **The anchor rule of the word passages of a lift for the maps of a class** (Lemma 15.16 of (o)): with the
hypotheses of `anchorLaw_of_reads`, and the bent densities of `Pⁿ` read on the coordinate projection `Φ` of the lift
for the maps of a class `S`, the word passages satisfy the anchor rule for the maps of `S`. -/
theorem anchorLawOn_of_reads (Pr : PaddingPresentations κ M H s.probe.obj) (X : TotalZeroLift s)
    (hPP : PresCommute Pr Pr)
    (hm : ∀ T, MateUnitary (Pr.toPaddingData.ordinaryPassage (D.cablePassage s.letterPassage T)))
    {Φ : (power s Pr X.n).Xo ⟶ (power s Pr X.n).Xo} (hΦ : Coord.dagger.adjoint Φ = Φ) (hΦ2 : Φ ≫ Φ = Φ)
    (hL : (power s Pr X.n).ReadsL X.proj Φ) (hR : (power s Pr X.n).ReadsR X.proj Φ)
    {S : ∀ {T T' : List Bool}, (D.wordObj T ⟶ D.wordObj T') → Prop}
    (hV : VacuumReads (power s Pr X.n) (fun T => s.powerThrough (D.cablePassage s.letterPassage T) X.n) Φ S) :
    Alpha.AnchorLawOn S X.wordPassage := by
  obtain ⟨r, v, hv1, hv2⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (Coord.mat Φ)
    (congrArg Coord.mat hΦ) (congrArg Coord.mat hΦ2)
  have uiso : Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v ≫
      Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) = 𝟙 _ :=
    Coord.hom_ext hv1
  have uproj : Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v = Φ :=
    Coord.hom_ext hv2
  have hL' : (power s Pr X.n).ReadsL X.proj (Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) := by
    rw [uproj]
    exact hL
  have hR' : (power s Pr X.n).ReadsR X.proj (Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) := by
    rw [uproj]
    exact hR
  have hm' := lift_mate_unitary (s := s) Pr X _ uiso hL' hR' hPP hm
  exact anchorLawOn_of_paddedDensity _ _ (lift_densityPasses_of_vacuum (s := s) Pr X _ uiso hL' hR'
    (fun T => (hm' T).1) (fun T => (hm' T).2) (coord_comp_proj uiso uproj) hV)

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors

/-! ### The lifts at the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Detectors (WordNatural)

section Cell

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

open scoped Notation.Pre Notation.actc Notation.rlc Notation.ExtC RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR RNatCell.Notation.PadL
  RNatCell.Notation.PadR
set_option hygiene false in
local notation "VLift" => cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw
open scoped Notation.PLift RNatCell.Notation.FullC

include h_vv lxfer in
/-- **The anchor rule of the word passages of the vacuum lifts of the two probes at the cell for the supported maps
over the whole frame bank** (Section 15). -/
theorem cellVacLift_anchorLaw_full (b : Bool) :
    Detectors.Alpha.AnchorLawOn (fun f => f ∈ (FullC).actual) ((VLift) b).wordPassage := by
  cases b
  · exact Detectors.PaddingPresentations.anchorLawOn_of_reads (s := (ExtC).side false) (PadL) ((VLift) false)
      ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
        ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc))
      (cellExtL_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv)
      (Φ := cellVacΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian false).eq))
      (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem false).eq))
      (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (Detectors.PaddingPresentations.vacuumReads_power_one ((ExtC).side false) (PadL)
        (fun T => (ExtC).cablePassage ((ExtC).side false).letterPassage T)
        (cellExtL_vacuumReadsOne_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
          r₀ hr₀ hw h_vv lxfer))
  · exact Detectors.PaddingPresentations.anchorLawOn_of_reads (s := (ExtC).side true) (PadR) ((VLift) true)
      ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
        ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR))
      (cellExtR_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv)
      (Φ := cellVacΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian true).eq))
      (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem true).eq))
      (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (Detectors.PaddingPresentations.vacuumReads_power_one ((ExtC).side true) (PadR)
        (fun T => (ExtC).cablePassage ((ExtC).side true).letterPassage T)
        (cellExtR_vacuumReadsOne_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
          r₀ hr₀ hw h_vv lxfer))

include h_vv lxfer in
/-- **The anchor rule of the word passages of the total-zero lifts of the two probes at the cell for the supported
maps over the whole frame bank** (Section 15). -/
theorem cellPDDLift_anchorLaw_full (b : Bool) :
    Detectors.Alpha.AnchorLawOn (fun f => f ∈ (FullC).actual) ((PLift) b).wordPassage := by
  cases b
  · exact Detectors.PaddingPresentations.anchorLawOn_of_reads (s := (ExtC).side false) (PadL) ((PLift) false)
      ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
        ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc))
      (cellExtL_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv)
      (Φ := cellPDDΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (rightUnitorConj_adjoint (Coord.hom_ext (M.leftPDD d).conjTranspose))
      (rightUnitorConj_idem (Coord.hom_ext (M.leftPDD d).idem))
      (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (cellExtL_vacuumReadsTwo_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer)
  · exact Detectors.PaddingPresentations.anchorLawOn_of_reads (s := (ExtC).side true) (PadR) ((PLift) true)
      ((Pre).toShores.extPadding_presCommute O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
        ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR))
      (cellExtR_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv)
      (Φ := cellPDDΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (rightUnitorConj_adjoint (Coord.hom_ext (M.rightPDD d).conjTranspose))
      (rightUnitorConj_idem (Coord.hom_ext (M.rightPDD d).idem))
      (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).1
      (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw).2
      (cellExtR_vacuumReadsTwo_full M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer)

end Cell

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.FullCY

/-- **The anchor rule of the four lifts at the cell for the supported maps over the whole frame
bank** (Section 15): the vacuum lifts (`cellVacLift_anchorLaw_full`) and the total-zero lifts `P_DD`
(`cellPDDLift_anchorLaw_full`). -/
theorem codeLifts_anchorLawOn_full (x : Bool ⊕ Bool) :
    Detectors.Alpha.AnchorLawOn (fun f => f ∈ (FullCY).actual) (Y.codeLifts x).wordPassage :=
  match x with
  | .inl b => cellVacLift_anchorLaw_full Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer b
  | .inr b => cellPDDLift_anchorLaw_full Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer b

end RNatCell

end SymPlGH.Evaluation.Odd.Record

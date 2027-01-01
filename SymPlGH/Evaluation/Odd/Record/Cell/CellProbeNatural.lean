module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRangeCopyComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJT0Reads
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the maps of the host on the word of the two probes (Lemma 15.16)

Lemma 15.16 (the structural maps lift naturally for the passages through `W`, `Wᵛ` and the
other neutral lifts), Lemma 15.16 (the projection rule), Lemma 15.16 (the anchors).

For new codes realized on words of the wire with their bridges (`RealizedBridge`):

* `cellNatural_idem_of_bridges`: **every actual idempotent is natural** for the passages of the extra words, by the
  projection rule;
* at the word of the two probes: the projection `1`, the vacuum `e`, the total-zero projection `T₀` of the host
  (`cellNatural_probeE`, `cellNatural_probeVac`, `cellNatural_probeT0`), and the product and the unit of the host code
  (`cellNatural_probeMul`, `cellNatural_probeUnit`, B2 at the unit `η_C`, a cut state of Gram `|S_t| |S_f|`);
* `cellNatural_hostIncl`: **the inclusion of the vacuum letters into the probes is natural**, by B2 with the anchors
  `η₀ ↦ η_C` (the unscaled unit of the twisted vacuum lands on the unit of the host).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EDagY Notation.EActY

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (hbr : ∀ t, RealizedBridge Y (Xr t))

open scoped Notation.NN_2

/-- The Gram of a tensor of two states of scalar Grams is the product of the scalars. -/
theorem tensorUnit_gram_of {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] (d₀ : MonoidalDagger 𝒞) {A B : 𝒞} (a : 𝟙_ 𝒞 ⟶ A) (b : 𝟙_ 𝒞 ⟶ B)
    {ca cb : ℂ} (ha : a ≫ d₀.adjoint a = ca • 𝟙 _) (hb : b ≫ d₀.adjoint b = cb • 𝟙 _) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (a ⊗ₘ b)) ≫ d₀.adjoint ((λ_ (𝟙_ 𝒞)).inv ≫ (a ⊗ₘ b)) = (ca * cb) • 𝟙 _ := by
  have hl : d₀.adjoint (λ_ (𝟙_ 𝒞)).inv = (λ_ (𝟙_ 𝒞)).hom := by
    rw [← d₀.adjoint_leftUnitor, d₀.adjoint_adjoint]
  rw [d₀.adjoint_comp, Fine.adjoint_tensorHom' (D := d₀), Category.assoc, ← Category.assoc (a ⊗ₘ b),
    tensorHom_comp_tensorHom, ha, hb, smul_tensorHom_smul, MonoidalCategory.id_tensorHom_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, hl, Iso.inv_hom_id]

/-- **The unit of the host on the word of the two probes is a cut state** (Section 15): the tensor of the units of the
two probes. -/
theorem cutState_probeHostUnit : CutState (Y := Y)
    (InducedCategory.homMk (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).unit : 𝟙_
          (Detectors.Alpha.AWords (LObjY)) ⟶ Y.probeWord) := by
  have h := (cutState_probeUnit (Y := Y) true).tensor (cutState_probeUnit (Y := Y) false)
  exact h

/-- **The unit of the host on the word of the two probes has the Gram `|S_t| |S_f|`.** -/
theorem probeHostUnit_gram :
    (InducedCategory.homMk (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).unit : 𝟙_
          (Detectors.Alpha.AWords (LObjY)) ⟶ Y.probeWord).hom ≫
        (EDagY).adjoint (InducedCategory.homMk (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).unit :
          𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.probeWord).hom =
      ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ)) • 𝟙 _ := by
  have ht := cellProbeUnit_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw true
  have hf := cellProbeUnit_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw false
  have h := tensorUnit_gram_of (EDagY) _ _ ht hf
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record

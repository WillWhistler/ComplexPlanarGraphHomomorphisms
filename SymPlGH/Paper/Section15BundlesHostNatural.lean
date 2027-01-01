module

public import SymPlGH.Paper.Section15BundlesHostExtraBundles
public import SymPlGH.Paper.Section15BundlesHostPairBundles
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole

/-!
# The host of the cell is natural for the passages of the bundles (Lemmas 15.16, 15.17, 15.57 and 15.67)

At the new codes of the bundles (`bundleNewCodes`), the realized transport of an actual map over the alphabet of the
cell is natural for the passages of the extra words (`RNatCell.CellNatural`) as soon as its map of strings is anchored
for the lifts of the bundles (`bundleCodes_cellNatural_of_anchored`): the new codes pass the old letters as the
carriers of the bundles, the extra words by the passages of the bundles through the strings of legs
(`bundleNewCodes_extraPass`), and the successive passage through the place and the legs is natural for anchored maps
(`bundleHost_successiveNatural`). In particular the projection of the uncut host, an idempotent, is natural
(`bundleCodes_cellNatural_hostE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  (xfer : FineToLocal D period Y.M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData Y.M.X S.charts.right S.charts.left)
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} (hpc : IsPlace Y.M bundleSort pc)
  (lxfer : LocalToFine D period Y.M.X hl hr) (hper : 2 < period)
  {Cd : (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).charged)
    (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY
  RNatCell.Notation.HostY

/-- **The host maps with anchored maps of strings are natural for the passages of the bundles** (Lemmas 15.16, 15.17,
15.57 and 15.67): the realized transport of an actual map whose map of strings is anchored, with the anchor passed
unchanged by the lift of every bundle at the first numbers, is natural for the passages of the extra words at the new
codes of the bundles. -/
theorem bundleCodes_cellNatural_of_anchored {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual)
    {o : Option (Matrix ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword U)))
      ((shoreFamily Y.M).Tup bundleSort) ℂ)}
    (hf : AnchoredStringMap Y.M (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword W)) (cellHost_stringMap Y g) o)
    (hp : ∀ t : PartCIndex, ∀ g₀, o = some g₀ →
      ∃ gh : Matrix ((shoreFamily Y.M).Tup bundleSort4 × strType q (cellLegs ((AlphY).rword U)))
        ((shoreFamily Y.M).Tup bundleSort4) ℂ,
      (∀ η, gh * listLeft (shoreFamily Y.M) bundleSort4 η = adjLeft (shoreFamily Y.M) bundleSort4 η * gh) ∧
      (∀ η, gh * listRight (shoreFamily Y.M) bundleSort4 η =
        adjRight (shoreFamily Y.M) bundleSort4 ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword U))) η * gh) ∧
      pairHat bundleSort (cellHost_stringMap Y g) * gh ≠ 0 ∧
      LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword U)) gh ∧
      LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword W))
        (pairHat bundleSort (cellHost_stringMap Y g) * gh)) :
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E g :=
  RNatCell.cellNatural_of_mixCarriers Y _ R' X E hg
    (fun t => bundleCodeCarrier Y.M xfer roots conj keep positive d (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
    (fun _ _ => rfl)
    (pairNatural_of_successive Y _ R' X E
      (fun t => bundleCodeCarrier Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
      (fun t T => bundlePassB Y.M xfer roots conj keep positive d (partCFamily Y.M xfer roots conj keep positive d hpc t).B T)
      (fun t U' => bundleNewCodes_extraPass Y xfer roots conj keep positive d hpc lxfer hper R' X E t U') g
      (fun t => bundleHost_successiveNatural Y lxfer (partCFamily Y.M xfer roots conj keep positive d hpc t).B hg hf
        (hp t)))

/-- **The projection of the uncut host is natural for the passages of the bundles** (Lemmas 15.16, 15.17 and 15.57). -/
theorem bundleCodes_cellNatural_hostE :
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.CellWordCode.eOf (RNatCell.wholeHostCode Y)) :=
  bundleCodes_cellNatural_of_anchored Y xfer roots conj keep positive d hpc lxfer hper R' X E
    (RNatCell.wholeHostCode Y).he (cellHost_stringMap_e Y) (fun _ _ h => absurd h (by simp))

/-- **A host map whose extension the lifts of the bundles carry is natural for the passages of the bundles**
(Lemmas 15.16, 15.17, 15.57 and 15.67): if the lift at the first numbers of every bundle carries `1 ⊗ f_g`, the
realized transport of the actual map `g` is natural for the passages of the extra words at the new codes of the
bundles. -/
theorem bundleCodes_cellNatural_of_anchorRule {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual)
    (ha : ∀ t : PartCIndex, anchorRule (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword U))
      (cellLegs ((AlphY).rword W)) (pairHat bundleSort (cellHost_stringMap Y g))) :
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E g :=
  RNatCell.cellNatural_of_mixCarriers Y _ R' X E hg
    (fun t => bundleCodeCarrier Y.M xfer roots conj keep positive d (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
    (fun _ _ => rfl)
    (pairNatural_of_successive Y _ R' X E
      (fun t => bundleCodeCarrier Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
      (fun t T => bundlePassB Y.M xfer roots conj keep positive d (partCFamily Y.M xfer roots conj keep positive d hpc t).B T)
      (fun t U' => bundleNewCodes_extraPass Y xfer roots conj keep positive d hpc lxfer hper R' X E t U') g
      (fun t => by
        rw [← bundlePairLegsPass_successive, ← bundlePairLegsPass_successive]
        exact bundlePairLegs_natural Y.M xfer roots conj keep positive d _ _ (ha t)))

/-- The unit of the uncut host read as a map of strings is not zero on the insertion. -/
theorem cellHostUnit_stringMap_ne_zero :
    cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) * cellUnitIns Y ≠ 0 := fun h0 =>
  cellHostUnit_ne_zero Y (eq_zero_of_cellHost_stringMap Y (RNatCell.wholeHostCode Y).hu
    (eq_zero_of_mul_cellUnitIns Y h0))

/-- **The unit of the uncut host is natural for the passages of the bundles** (Lemmas 15.16, 15.17 and 15.57), given
that the lift of every bundle at the first numbers passes the padded unit `1 ⊗ ū` unchanged. -/
theorem bundleCodes_cellNatural_hostUnit
    (hū : ∀ t : PartCIndex, LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword (HostY).obj))
      (pairHat bundleSort (cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y))) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q)))) :
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) :=
  bundleCodes_cellNatural_of_anchored Y xfer roots conj keep positive d hpc lxfer hper R' X E
    (RNatCell.wholeHostCode Y).hu (cellHost_stringMap_u Y) fun t g₀ hg₀ => by
      obtain rfl := Option.some.inj hg₀
      refine ⟨emptyIns (M := Y.M) (sort := bundleSort4) (q := q), fun η => emptyIns_listLeft η,
        fun η => nilIns_listRight (K := shoreKindCharts Y.M) (sort := bundleSort4) η, ?_,
        liftPassage_empty_of_place (pairPlace₁ Y.M hpc) _, ?_⟩
      · exact padAnchor_ne_zero (M := Y.M) (cellHostUnit_stringMap_ne_zero Y)
      · exact hū t

/-- **The product of the uncut host is natural for the passages of the bundles** (Lemmas 15.16, 15.17 and 15.57),
given that the lift of every bundle at the first numbers passes the padded unit beside the unit `1 ⊗ (ū ⊗ ū)` and
the padded unit `1 ⊗ ū` unchanged. -/
theorem bundleCodes_cellNatural_hostMul
    (hū : ∀ t : PartCIndex, LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword (HostY).obj))
      (pairHat bundleSort (cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y))) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q))))
    (hūū : ∀ t : PartCIndex, LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y (hostUnitPair Y)) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q)))) :
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.CellWordCode.muOf (RNatCell.wholeHostCode Y)) :=
  bundleCodes_cellNatural_of_anchored Y xfer roots conj keep positive d hpc lxfer hper R' X E
    (RNatCell.wholeHostCode Y).hmu (cellHost_stringMap_mu Y) fun t g₀ hg₀ => by
      obtain rfl := Option.some.inj hg₀
      have hc := padAnchor_comm (M := Y.M) (cellHost_stringMap_acts Y (hostUnitPair_actual Y))
        (cellHost_stringMap_hom Y (hostUnitPair_actual Y))
      have himg : cellHost_stringMap Y (RNatCell.CellWordCode.muOf (RNatCell.wholeHostCode Y)) *
          cellHost_stringMap Y (hostUnitPair Y) =
          cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) := by
        rw [← cellHost_stringMap_comp Y (hostUnitPair_actual Y) (RNatCell.wholeHostCode Y).hmu, hostUnitPair_mul]
      refine ⟨pairHat bundleSort (cellHost_stringMap Y (hostUnitPair Y)) *
          (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q)),
        hc.1, hc.2, ?_, hūū t, ?_⟩
      · rw [← Matrix.mul_assoc, pairHat_mul, himg]
        exact padAnchor_ne_zero (M := Y.M) (cellHostUnit_stringMap_ne_zero Y)
      · rw [← Matrix.mul_assoc, pairHat_mul, himg]
        exact hū t

/-- **The passages of the uncut host through the letters are natural for the passages of the bundles** (Lemmas 15.16,
15.17 and 15.57), given that the lift of every bundle at the first numbers carries the extension of the map of
strings of each passage. -/
theorem bundleCodes_cellNatural_hostPass (b : Bool)
    (hpass : ∀ t : PartCIndex, anchorRule (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
      (cellLegs ((AlphY).rword ((HostY).obj ⊗ RNatCell.wireLetterWord Y b)))
      (cellLegs ((AlphY).rword (RNatCell.wireLetterWord Y b ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y
        (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b)))) :
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b) :=
  bundleCodes_cellNatural_of_anchorRule Y xfer roots conj keep positive d hpc lxfer hper R' X E
    (RNatCell.cellPassMap_actual Y (RNatCell.wholeHostCode Y) (RNatCell.hostLetterPassesWhole Y) b) hpass

/-- **The host of the cell is natural for the passages of the bundles** (Lemmas 15.16, 15.17, 15.57 and 15.67): the
passages, the projection, the product and the unit of the uncut host, the four naturality fields of the data of the
host of the cell at the new codes of the bundles. -/
theorem bundleCodes_cellNatural_host
    (hū : ∀ t : PartCIndex, LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword (HostY).obj))
      (pairHat bundleSort (cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y))) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q))))
    (hūū : ∀ t : PartCIndex, LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y (hostUnitPair Y)) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q))))
    (hpass : ∀ (b : Bool) (t : PartCIndex), anchorRule (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
      (cellLegs ((AlphY).rword ((HostY).obj ⊗ RNatCell.wireLetterWord Y b)))
      (cellLegs ((AlphY).rword (RNatCell.wireLetterWord Y b ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y
        (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b)))) :
    (∀ b, RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b)) ∧
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.CellWordCode.eOf (RNatCell.wholeHostCode Y)) ∧
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.CellWordCode.muOf (RNatCell.wholeHostCode Y)) ∧
    RNatCell.CellNatural Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
      (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) :=
  ⟨fun b => bundleCodes_cellNatural_hostPass Y xfer roots conj keep positive d hpc lxfer hper R' X E b (hpass b),
    bundleCodes_cellNatural_hostE Y xfer roots conj keep positive d hpc lxfer hper R' X E,
    bundleCodes_cellNatural_hostMul Y xfer roots conj keep positive d hpc lxfer hper R' X E hū hūū,
    bundleCodes_cellNatural_hostUnit Y xfer roots conj keep positive d hpc lxfer hper R' X E hū⟩

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders
public import SymPlGH.Evaluation.Odd.Record.FrobFramePlacement
public import SymPlGH.Evaluation.Odd.Record.FrameStateAct
public import SymPlGH.Evaluation.Odd.Record.ChargedAvailableRoot
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpenedField

/-!
# The actual elements at the frame of codes placed by ranges, and the fused record rooted there

Lemma 15.17 (a projection of the unit `R` is available when it is a realisable `R`-bimodule projection; these are
central in `R`, closed under products, finitely many), Theorem 15.1 (a minimal nonzero available projection `h` is
chosen), Theorem 13.16 and Lemmas 13.19 and 13.28 (algebraic entries).

For a family of codes of Theorem 13.16 and Lemma 13.19 placed by ranges on the local palette and a
resolution of its regular frame, the
actual elements of the compressed frame algebra are the compressions of the frame states that are members up to a
nonzero factor at the chart of the ambient word of the frame word (`CodeRanges.rangeFrameAct`). They satisfy the
hypotheses of the choice of the root: the compressed unit is actual (`rangeFrameAct_unit`, the unit of the full frame
is a member), the compressed product of two actual elements is zero or actual (`rangeFrameAct_prod`), nonzero
multiples of actual elements are actual (`rangeFrameAct_smul`), the actual elements lie on finitely many rays when
the local palette has finite raw type (`rangeFrameAct_finite`), and every actual element is a nonzero multiple of one
with algebraic entries when the coordinates of the resolution are algebraic (`rangeFrameAct_algebraic`).

At a placement of the new codes of Theorem 13.16 and Lemma 13.19 (`FrobNewCodes.Placement`), the
data of the odd record on the charged
letters over the regular frame of the extended family exist rooted at a minimal nonzero available projection for
these actual elements, at the extended family placed by ranges (`FrobNewCodes.Placement.exists_fusedRecord_available`),
and, at a family realized in opened words, with the values of the opened readers of the action `J` of the
comparison codes on the pair words in the record field (`exists_fusedRecord_readers`; at a given resolution of the
frame and rooted below a given nonzero available projection, `exists_fusedRecord_readers_le`), so that the readers of
the fused letters are those of `J` (`ResolvedChargedData.extendedReadersOfOpened`, with their right linearity
`OpenedCompReaders.PairRight`). The action reads the same at every resolution of the frame
(`OpenedCompReaders.atFrame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

namespace CodeRanges

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k)

/-- **The actual elements of the compressed frame algebra at a family placed by ranges**
(Theorem 13.16 and Lemmas 13.19, 13.28 and 15.17): the compressions by the coordinates of a
resolution of the frame states that are members up to
a nonzero factor at the chart of the ambient word of the frame word. -/
abbrev rangeFrameAct (z : Fin k → ℂ) : Prop :=
  frameStateActOf (Cr.wordAmb Cd.frameWord) (Cr.wordChart Cd.frameWord) R.ι z
/-- **`act_unit`**: the compressed frame unit is actual (Theorem 13.16 and Lemma 13.19: the unit of
the full frame is a member). -/
theorem rangeFrameAct_unit (ew : EmptyWire D period) : Cr.rangeFrameAct Cd R R.toSlotFrame.unit := by
  have e : R.toSlotFrame.unit = R.ιᴴ *ᵥ fun t => Cd.fullUnit t () := R.toMergedFrame.unit_eq
  rw [e]
  exact frameStateActOf_unit _ _ _ _ (Cr.fullUnit_mem ew Cd)


/-- **`act_algebraic`**: every actual element is a nonzero multiple of one with algebraic entries, when the
coordinates of the resolution have algebraic entries. -/
theorem rangeFrameAct_algebraic (hι : ∀ t i, IsAlgebraic ℚ (R.ι t i)) (z : Fin k → ℂ)
    (hz : Cr.rangeFrameAct Cd R z) : ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i) :=
  frameStateActOf_algebraic _ _ _ (Cr.wordChart_iso _) (Cr.wordChart_algebraic _) hι z hz

/-- **`act_smul`**: nonzero multiples of actual elements are actual. -/
theorem rangeFrameAct_smul (c : ℂ) (z : Fin k → ℂ) (hc : c ≠ 0) (hz : Cr.rangeFrameAct Cd R z) :
    Cr.rangeFrameAct Cd R (c • z) :=
  frameStateActOf_smul _ _ _ c z hc hz

/-- **`act_prod`**: the compressed product of two actual elements is zero or actual (Theorem 13.16
and Lemma 13.19: the slotwise product
of the full frame is a member, and the regular projection is central for it). -/
theorem rangeFrameAct_prod (ew : EmptyWire D period) (z z' : Fin k → ℂ) (hz : Cr.rangeFrameAct Cd R z)
    (hz' : Cr.rangeFrameAct Cd R z') :
    vecProd R.toSlotFrame.mul z z' = 0 ∨ Cr.rangeFrameAct Cd R (vecProd R.toSlotFrame.mul z z') := by
  have e : R.toSlotFrame.mul = R.ιᴴ * Cd.fullMul * (R.ι ⊗ₖ R.ι) := R.toMergedFrame.mul_eq
  rw [e]
  exact frameStateActOf_prod _ _ _ (Cr.wordChart_iso _) Cd.fullMul (Cr.fullMul_mem ew Cd) R.iso
    R.toMergedFrame.regular_left R.toMergedFrame.regular_right z z' hz hz'

/-- **`act_finite`**: the actual elements lie on finitely many rays when the local palette has finite raw type
(Lemma 15.8). -/
theorem rangeFrameAct_finite {C : FramedCyclicPresentation D period} (finite : C.HasFiniteRawType) :
    (projectiveRay ℂ '' {z : Fin k → ℂ | Cr.rangeFrameAct Cd R z}).Finite :=
  frameStateActOf_finite _ _ _ (Cr.wordChart_iso _) (C.finite_markedRays_of_rawType finite _)

end CodeRanges

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes.Placement

variable {N : FrobNewCodes S} (Np : N.Placement)

variable {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The fused record over the regular frame of the extended family rooted at a minimal nonzero available projection
for the actual elements of the family placed by ranges** (Theorem 15.1, Lemmas 15.16 and 15.17 and Section 13): the
data of `FrobNewCodes.exists_fusedRecord` at an opening `O` of the old codes, the root a minimal nonzero available
projection for the compressions of the frame states that are members up to a nonzero factor at the extended family
placed by ranges. -/
theorem exists_fusedRecord_available (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws := by
  obtain ⟨Cd⟩ := N.family.nonempty_coords
  obtain ⟨k', R', hι⟩ := Cd.exists_frameResolution_algebraic N.family_algebraic
  have hFr := R'.toSlotFrame_algebraic N.family_algebraic hι
  have hLt := R'.carrierLetters_algebraic hι N.charged N.charged_algebraic
  have hpts : ∀ a, (N.points R' a).Algebraic := fun a => R'.copyPoints_algebraic N.family_algebraic hι _ _
  have mates : (R'.carrierLetters N.charged).Mates (Charged.dual period) (fun _ => rfl) :=
    R'.carrierLetters_mates N.charged (Charged.dual period) (fun _ => rfl) (N.charged_mates C finite)
  obtain ⟨m, e, he, hsum⟩ := exists_resolvedAtomFamily hFr.mul hFr.unit
    ((R'.carrierLetters N.charged).pullback (Charged.chargeOf period))
    (chargedResolvedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) (recordFields₀ D)
      (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  let T : Finset ℂ := (Finset.univ.image (fun p : Cd.frameCode.H × Fin k' => R'.ι p.1 p.2) ∪
      Finset.univ.image (fun p : S.outer.Tup O.sort × Fin O.k => O.res.ι p.1 p.2)) ∪
    Finset.univ.image (fun p : Fin m × Fin k' => e p.1 p.2)
  have hT : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hι p.1 p.2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hO p.1 p.2
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact (he p.1).1 p.2
  obtain ⟨X, h1, h2, h3, h4, h5, h6, hav, -⟩ := exists_resolvedChargedData_available D period
    (R'.carrierLetters N.charged) N.letterSort (N.points R') (N.readers R') R'.pos hFr hLt hpts (N.readers_algebraic R')
    mates (N.readers_right R') 1 one_ne_zero isAlgebraic_one (supportSeed D period pair)
    (supportSeed_norm D period pair) (supportSeed_algebraic D period pair) T hT
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R')
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct_unit Cd R'
      (local_emptyWire xfer S.charts roots C conj keep))
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct_algebraic Cd R' hι)
  have hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range := fun j i =>
    h6 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩))
  have hsum' : ∑ j, e j = fun i => X.L.complexEmbedding (X.baseK.unit i) :=
    hsum.trans (funext fun i => X.unitVecCK_eq i)
  refine ⟨Cd, k', R', X, fun t i => h6 _ ?_, fun x i => h6 _ ?_, h1, h2, h3, h4, h5, hav,
    X.minimalCentral_of_baseK (RecordDatum.minimalCentral_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsum' hrange),
    fun _ hp hpc hpp => RecordDatum.exists_centralIdem_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsum' hrange hp hpc hpp⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))

end FrobNewCodes.Placement

namespace OpenedCompReaders

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R : Cd.FrameResolution k}

/-- **The action of the comparison codes read at another resolution of the frame**: the action, its algebraic
entries, its actual coaction and its laws as a natural dagger action do not involve the resolution. -/
def atFrame (J : OpenedCompReaders Dt L R) {Cd₂ : (openedNewCodes Dt L).family.Coords} {k₂ : ℕ}
    (R₂ : Cd₂.FrameResolution k₂) : OpenedCompReaders Dt L R₂ :=
  { J with }

/-- **The opened readers of the action are right linear at the pair words** (Lemmas 13.23, 13.19 and 15.17): at
all charged data on the charged letters of the resolved frame of the resolution, the opened readers of the action of
the comparison codes commute with the right action of the reference through the inverse passage of the pair words
(`ResolvedChargedData.ActionReadersRight`). -/
def PairRight (J : OpenedCompReaders Dt L R) : Prop :=
  ∀ {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X ((openedNewCodes Dt L).letterSort a))) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort lrd),
    X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L)) X.imgJ (X.actJ J)

end OpenedCompReaders

namespace FrobNewCodes.Placement

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} (Np : (openedNewCodes Dt L).Placement)

variable {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The fused record over a given resolution of the regular frame of the extended family with the readers of the
comparison codes, rooted below a given available projection** (Section 15): the data of
`exists_fusedRecord_readers` at the coordinates `Cd` and the resolution `R'` with algebraic coordinates and the action
`J` of the comparison codes on the pair words, the root a minimal nonzero available projection below a nonzero
available projection `e` of the frame with algebraic entries;
the record field contains the entries of `e` and a given finite set `Z` of algebraic numbers. -/
theorem exists_fusedRecord_readers_le_extra (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ}
    (R' : Cd.FrameResolution k') (J : OpenedCompReaders Dt L R') (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i))
    {e₀ : Fin k' → ℂ}
    (hEv : frameAvailable R'.toSlotFrame.mul ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') e₀)
    (hE0 : e₀ ≠ 0) (hEa : ∀ i, IsAlgebraic ℚ (e₀ i)) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, IsAlgebraic ℚ z) :
    ∃ X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
        (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      (∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
        X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range) ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧
      X.complexData.prod X.h e₀ = X.h ∧ (∀ i, e₀ i ∈ X.L.complexEmbedding.range) ∧
      (∀ z ∈ Z, z ∈ X.L.complexEmbedding.range) := by
  have hFr := R'.toSlotFrame_algebraic (openedNewCodes Dt L).family_algebraic hι
  have hLt := R'.carrierLetters_algebraic hι (openedNewCodes Dt L).charged (openedNewCodes Dt L).charged_algebraic
  have hpts : ∀ a, ((openedNewCodes Dt L).points R' a).Algebraic := fun a => R'.copyPoints_algebraic
      (openedNewCodes Dt L).family_algebraic hι _ _
  have mates : (R'.carrierLetters (openedNewCodes Dt L).charged).Mates (Charged.dual period) (fun _ => rfl) :=
    R'.carrierLetters_mates (openedNewCodes Dt L).charged (Charged.dual period) (fun _ => rfl)
        ((openedNewCodes Dt L).charged_mates C finite)
  obtain ⟨m, e, he, hsum⟩ := exists_resolvedAtomFamily hFr.mul hFr.unit
    ((R'.carrierLetters (openedNewCodes Dt L).charged).pullback (Charged.chargeOf period))
    (chargedResolvedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) (recordFields₀ D)
      (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair) (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  let TJ : Finset ℂ := openedReaderEntriesAt R' J
  have hTJ : ∀ z ∈ TJ, IsAlgebraic ℚ z := openedReaderEntriesAt_algebraic R' J (openedNewCodes Dt L).family_algebraic hι
  let T : Finset ℂ := ((((Finset.univ.image (fun p : Cd.frameCode.H × Fin k' => R'.ι p.1 p.2) ∪
      Finset.univ.image (fun p : S.outer.Tup O.sort × Fin O.k => O.res.ι p.1 p.2)) ∪ TJ) ∪
    Finset.univ.image (fun p : Fin m × Fin k' => e p.1 p.2)) ∪ (Finset.range (q + 1)).image balancedCopyScale) ∪
    Finset.univ.image e₀
  have hT : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · rcases Finset.mem_union.mp hz with hz | hz
          · rcases Finset.mem_union.mp hz with hz | hz
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hι p.1 p.2
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hO p.1 p.2
          · exact hTJ z hz
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact (he p.1).1 p.2
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨root, hroot⟩ := roots n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        rw [← hroot]
        have : FiniteDimensional ℚ D.presentation.field.K :=
          LinearEquiv.finiteDimensional D.presentation.field.coordinates.symm
        exact (Algebra.IsAlgebraic.isAlgebraic root).algHom D.presentation.field.complexEmbedding.toRatAlgHom
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hEa i
  obtain ⟨X, h1, h2, h3, h4, h5, h6₀, hav, hle, -⟩ := exists_resolvedChargedData_available_le D period
    (R'.carrierLetters (openedNewCodes Dt L).charged) (openedNewCodes Dt L).letterSort
        ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R') hFr hLt hpts
        ((openedNewCodes Dt L).readers_algebraic R')
    mates ((openedNewCodes Dt L).readers_right R') 1 one_ne_zero isAlgebraic_one (supportSeed D period pair)
    (supportSeed_norm D period pair) (supportSeed_algebraic D period pair) (T ∪ Z)
    (fun z hz => (Finset.mem_union.mp hz).elim (hT z) (hZ z))
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R')
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct_algebraic Cd R' hι) hEv hE0
  have h6 : ∀ z ∈ T, z ∈ X.L.complexEmbedding.range := fun z hz => h6₀ z (Finset.mem_union_left _ hz)
  have hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range := fun j i =>
    h6 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩))))
  have hsum' : ∑ j, e j = fun i => X.L.complexEmbedding (X.baseK.unit i) :=
    hsum.trans (funext fun i => X.unitVecCK_eq i)
  have hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range :=
    X.openedReaderJ_mem_range_of_at J fun z hz =>
      h6 z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz))))
  have hroots : ∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n := fun n hn =>
    h6 _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)))
  refine ⟨X, fun t i => h6 _ ?_, fun x i => h6 _ ?_, h1, h2, h3, h4, h5, hav,
    X.minimalCentral_of_baseK (RecordDatum.minimalCentral_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsum' hrange),
    fun _ hp hpc hpp => RecordDatum.exists_centralIdem_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsum' hrange hp hpc hpp, hmem, hroots, hle,
    fun i => h6 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)),
    fun z hz => h6₀ z (Finset.mem_union_right _ hz)⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ _, rfl⟩)))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩)))))

/-- **The fused record over a given resolution of the regular frame of the extended family with the readers of the
comparison codes, rooted below a given available projection** (Section 15): the data of
`exists_fusedRecord_readers` at the coordinates `Cd` and the resolution `R'` with algebraic coordinates and the action
`J` of the comparison codes on the pair words, the root a minimal nonzero available projection below a nonzero
available projection `e` of the frame with algebraic entries;
the record field contains the entries of `e`. -/
theorem exists_fusedRecord_readers_le (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ}
    (R' : Cd.FrameResolution k') (J : OpenedCompReaders Dt L R') (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i))
    {e₀ : Fin k' → ℂ}
    (hEv : frameAvailable R'.toSlotFrame.mul ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') e₀)
    (hE0 : e₀ ≠ 0) (hEa : ∀ i, IsAlgebraic ℚ (e₀ i)) :
    ∃ X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
        (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      (∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
        X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range) ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧
      X.complexData.prod X.h e₀ = X.h ∧ (∀ i, e₀ i ∈ X.L.complexEmbedding.range) := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ :=
    Np.exists_fusedRecord_readers_le_extra xfer roots C conj keep finite O hO Cd R' J hι hEv hE0 hEa ∅
      (fun _ h => absurd h (Finset.notMem_empty _))
  exact ⟨X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **The fused record over the regular frame of the extended family with the readers of the comparison codes**
(Section 15): the data of `exists_fusedRecord_available`, whose field moreover contains the values
of the opened readers of the action `J` of the comparison codes on the pair words at the places of the frame (so that
the readers of the fused letters are those of `J`, `ResolvedChargedData.extendedReadersOfOpened`) and the square
roots `√n`, `n ≤ q`, of the conjugation roots (Section 15). -/
theorem exists_fusedRecord_readers (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) {Cd₀ : (openedNewCodes Dt L).family.Coords} {k₀ : ℕ}
    {R₀ : Cd₀.FrameResolution k₀} (J₀ : OpenedCompReaders Dt L R₀) :
    ∃ (Cd : (openedNewCodes Dt L).family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
          (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      (∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
        X.openedReaderJ (J₀.atFrame R') j i p q ∈ X.L.complexEmbedding.range) ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) := by
  obtain ⟨Cd⟩ := (openedNewCodes Dt L).family.nonempty_coords
  obtain ⟨k', R', hι⟩ := Cd.exists_frameResolution_algebraic (openedNewCodes Dt L).family_algebraic
  have hFr := R'.toSlotFrame_algebraic (openedNewCodes Dt L).family_algebraic hι
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -, -⟩ := Np.exists_fusedRecord_readers_le xfer roots C
    conj keep finite O hO Cd R' (J₀.atFrame R') hι (frameAvailable_unit R'.toSlotFrame
      ((Np.familyRanges xfer roots C conj keep).rangeFrameAct_unit Cd R'
        (local_emptyWire xfer S.charts roots C conj keep))) (R'.toSlotFrame.unit_ne_zero R'.pos) hFr.unit
  exact ⟨Cd, k', R', X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end FrobNewCodes.Placement

end SymPlGH.Evaluation.Odd.Record

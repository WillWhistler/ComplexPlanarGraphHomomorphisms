module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSeedClasses
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.AlgebraAtomSplit
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The class corners of the slot translates of the root: scalars, and the atoms they cover

Lemma 15.17 (available projections act equally on both sides of the vacua), Lemma 15.17 (`e = h c_*`), Theorem 15.1.

Generic (`RecordDatum.WholeLifts`): a finite sum of scalars of the whole lifts is a scalar (`scalar_finsum`).

At the cell, for the class corners `c = ∑_{h} h c₀` of the slot translates `s = α_g h₀` of the root below a reading
atom `c₀` (`CellBentData.SeedClass`):

* every member `h c₀` passes every vacuum of the cell, so it is a scalar of the whole lifts of the cell
  (`CellBentData.cutMember_scalar`), and so is every class corner (`CellBentData.seedClass_scalar`);
* the class corner of a seed lies above its member `s c₀` (`CellBentData.prod_seedClassCorner_of_le`): every atom below
  `s c₀` lies below it (`CellBentData.seedClass_cover_seed`), in particular every atom below the cut `h₀ c₀` of the
  corner by the root (`CellBentData.seedClass_cover_root`);
* an atom `e ≤ c₀` whose translate `α_{g⁻¹} e` reads `1` lies below the member `(α_g h₀) c₀`: the product `e (α_g h₀)`
  is the scalar `e ((α_g h₀) c₀)`, a self-adjoint idempotent below the atom `e`, and it is not zero since its translate
  `(α_{g⁻¹} e) h₀` reads `1` (`CellBentData.atom_le_seedMember`); hence it lies below the class corner of `α_g h₀`
  (`CellBentData.seedClass_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws)

/-- **A finite sum of scalars of the whole lifts is a scalar.** -/
theorem scalar_finsum {ι : Type} (s : Finset ι) (z : ι → R.Reg → L.K) (h : ∀ i ∈ s, W.Scalar (z i)) :
    W.Scalar (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hc : R.IsCentral (0 : R.Reg → L.K) := by
      have h0 := R.isCentral_smul (0 : L.K) laws.root_central
      rwa [zero_smul] at h0
    exact ⟨hc, fun t => by rw [ocut_zero_left, rcut_zero_left]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact W.scalar_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **An atom below a corner whose translate reads `1` lies below the cut of the corner by the translated root**
(Theorem 15.1 and Lemma 15.17): for `e ≤ c₀` with `ζ(α_{g⁻¹} e) = 1` and `(α_g h₀) c₀` a scalar,
`e ≤ (α_g h₀) c₀`. The product `e ((α_g h₀) c₀) = e (α_g h₀)` is a self-adjoint idempotent scalar below the atom `e`,
and it is not zero since its translate `(α_{g⁻¹} e) h₀` reads `1`. -/
theorem atom_le_slotRootCut (hl : R.Laws) {W : R.WholeLifts laws} (e : W.Atom) {c₀ : R.Reg → L.K}
    (hc₀ : R.IsCentral c₀) (hcc : R.prod c₀ c₀ = c₀) (he : R.prod e.1 c₀ = e.1) (g : R.Perms)
    (hmS : W.Scalar (R.prod (R.slotAction g *ᵥ R.root) c₀))
    (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ e.1) i = 1) :
    R.prod e.1 (R.prod (R.slotAction g *ᵥ R.root) c₀) = e.1 := by
  have hsc : R.IsCentral (R.slotAction g *ᵥ R.root) := PhaseMember.isCentral_slotAction hl g hl.root_central
  have hss : R.prod (R.slotAction g *ᵥ R.root) (R.slotAction g *ᵥ R.root) = R.slotAction g *ᵥ R.root := by
    rw [← R.slotAction_prod hl, hl.root_idem]
  have hmI := prod_central_idem hl (e := R.slotAction g *ᵥ R.root) (f := c₀) ⟨hsc, hss⟩ ⟨hc₀, hcc⟩
  have heI : R.IsCentralIdem e.1 := ⟨e.2.1.1, e.2.2.2.1⟩
  have hxI := prod_central_idem hl heI hmI
  have hxS := W.scalar_prod e.2.1 hmS
  have hle : R.prod e.1 (R.prod e.1 (R.prod (R.slotAction g *ᵥ R.root) c₀)) =
      R.prod e.1 (R.prod (R.slotAction g *ᵥ R.root) c₀) := by
    rw [← R.prod_assoc hl, e.2.2.2.1]
  refine (e.2.2.2.2.2 _ hxS (star_eq_of_centralIdem hl hxI.1 hxI.2) hxI.2 hle).resolve_left ?_
  intro h0
  have hx : R.prod e.1 (R.prod (R.slotAction g *ᵥ R.root) c₀) = R.prod e.1 (R.slotAction g *ᵥ R.root) := by
    rw [R.prod_comm_of_central hsc c₀, ← R.prod_assoc hl, he]
  rw [hx] at h0
  have h1 := congrArg (fun z => R.slotAction g⁻¹ *ᵥ z) h0
  simp only [Matrix.mulVec_zero] at h1
  rw [R.slotAction_prod hl, PhaseMember.slotAction_cancel_inv hl] at h1
  have h2 := hl.reading_mul _ _ (PhaseMember.isCentral_slotAction hl g⁻¹ e.2.1.1) hl.root_central
  rw [h1, hread, hl.reading_root, one_mul] at h2
  simp at h2

end RecordDatum.WholeLifts

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- What lies below `m` lies below `c` when `m` lies below `c`. -/
theorem prod_eq_of_le_of_le (hl : R.Laws) {z m c : R.Reg → L.K} (hm : R.prod m c = m) (hz : R.prod z m = z) :
    R.prod z c = z := by
  calc R.prod z c = R.prod (R.prod z m) c := by rw [hz]
    _ = R.prod z m := by rw [R.prod_assoc hl, hm]
    _ = z := hz

end RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb RNatCell.Notation.Rb
  RNatCell.Notation.lawsb_4 RNatCell.Notation.AtI_2 RNatCell.Notation.WFPB_3 Notation.SAB

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

/-- **The members are scalars of the whole lifts of the cell** (Section 15): a member `h c₀` of
the class of a minimal available seed passes every vacuum of the cell (`cutMember_vacua`), and a central element
acting equally on both sides of every vacuum is a scalar of the whole lifts (`WireCell.lifts_scalar_of_available`). -/
theorem CellBentData.cutMember_scalar (I : CellBentData Y Np R' X E) {s : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) {c₀ m : (Rb).Reg → X.L.K} (hm : I.CutMember s c₀ m) :
    (RecordDatum.WireCell.lifts B.Cw).Scalar m := by
  have hv := I.cutMember_vacua hs rd B hat hw hRP c₀ m hm
  obtain ⟨h, -, hc, -, rfl⟩ := I.cutMember_root hs hm
  have hc₀ := RecordDatum.LetterAlgebra.IsAtom.isCentral hm.1
  have hA : RecordDatum.RecordVacua.AvailableCuts B.Cw.vacua (· = (Rb).prod h c₀) := by
    rintro v z rfl
    exact hv v
  exact RecordDatum.WireCell.lifts_scalar_of_available B.hC hA rfl ((Rb).isCentral_prod (lawsb) hc hc₀)

/-- **The class corners are scalars of the whole lifts of the cell** (Section 15): sums of members. -/
theorem CellBentData.seedClass_scalar (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) :
    ∀ {c₀ c : (Rb).Reg → X.L.K}, I.SeedClass c₀ c → (RecordDatum.WireCell.lifts B.Cw).Scalar c := by
  rintro c₀ c ⟨hc, g, rfl⟩
  refine RecordDatum.WholeLifts.scalar_finsum _ _ _ fun h hh => ?_
  exact I.cutMember_scalar (hseed g) rd B hat hw hRP ⟨hc, h, I.cutRoot_of_mem hh, rfl⟩

set_option maxHeartbeats 300000
/-- **The class corner of a seed lies above its member** `s c₀` (Section 15): whatever lies below `s c₀` lies below
the sum of the cuts of `c₀` by the roots of the class of `s`. -/
theorem CellBentData.prod_seedClassCorner_of_le (I : CellBentData Y Np R' X E) {c₀ s z : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) (hc : AtI c₀)
    (hz : (Rb).prod z ((Rb).prod s c₀) = z) :
    (Rb).prod z (∑ h ∈ I.classRoots c₀ s, (Rb).prod h c₀) = z := by
  have hl : (Rb).Laws := lawsb
  have hAv := fun z (hz : cellAvail Y Np R' X E z) => cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hz
  have hmul := fun a b (ha : cellAvail Y Np R' X E a) (hb : cellAvail Y Np R' X E b) =>
    cellAvail_prod (Y := Y) (Np := Np) (R' := R') ha hb
  have hmin : ∀ h ∈ I.classRoots c₀ s, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h :=
    fun h hh => I.cutRoot_minimalAvail hs (I.cutRoot_of_mem hh)
  have hsm : s ∈ I.classRoots c₀ s := I.mem_classRoots hs CellBentData.CutRoot.seed
  have hk := RecordDatum.prod_cut_sum_self hl hAv hmul _ hmin (RecordDatum.LetterAlgebra.IsAtom.isCentral hc)
    (RecordDatum.LetterAlgebra.IsAtom.idem hc) hsm
  have r := RecordDatum.prod_eq_of_le_of_le hl hk hz
  kernel_exact r

set_option maxHeartbeats 200000
/-- **The class corner of a seed covers what lies below its member** (Section 15). -/
theorem CellBentData.seedClass_cover_seed (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    {c₀ : (Rb).Reg → X.L.K} (hc : AtI c₀) (g : (Rb).Perms) {z : (Rb).Reg → X.L.K}
    (hz : (Rb).prod z ((Rb).prod ((Rb).slotAction g *ᵥ (Rb).root) c₀) = z) :
    ∃ c, I.SeedClass c₀ c ∧ (Rb).prod z c = z :=
  ⟨_, ⟨hc, g, rfl⟩, I.prod_seedClassCorner_of_le (hseed g) hc hz⟩

/-- **The class corners cover the atoms below the cut of the corner by the root** (Section 15): the
class of the root itself. -/
theorem CellBentData.seedClass_cover_root (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (B : BentCellPremises Y Np R' X E) (hta : ∀ c₀, (SAB).IsAtom c₀ → AtI c₀) :
    ∀ c₀ : (Rb).Reg → (Ib).L.K, (SAB).IsAtom c₀ → ∑ i, (Rb).reading i * c₀ i = 1 →
      ∀ e : (RecordDatum.WireCell.lifts B.Cw).Atom, (Rb).prod e.1 ((Rb).prod (Rb).root c₀) = e.1 →
        ∃ c, I.SeedClass c₀ c ∧ (Rb).prod e.1 c = e.1 := by
  intro c₀ hc₀ _ e he
  have he' : (Rb).prod e.1 ((Rb).prod ((Rb).slotAction 1 *ᵥ (Rb).root) c₀) = e.1 := by
    rw [(lawsb).slotAction_one, Matrix.one_mulVec]
    exact he
  exact I.seedClass_cover_seed hseed (hta c₀ hc₀) 1 he'

set_option maxHeartbeats 300000
/-- **An atom below the corner whose translate reads `1` lies below the member of the translated root**
(Theorem 15.1 and Lemma 15.17): for `e ≤ c₀` with `ζ(α_{g⁻¹} e) = 1`, `e ≤ (α_g h₀) c₀`, the member being a scalar
(`cutMember_scalar`, `WholeLifts.atom_le_slotRootCut`). -/
theorem CellBentData.atom_le_seedMember (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) {c₀ : (Rb).Reg → (Ib).L.K} (hc : AtI c₀)
    (e : (RecordDatum.WireCell.lifts B.Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1) (g : (Rb).Perms)
    (hread : ∑ i, (Rb).reading i * ((Rb).slotAction g⁻¹ *ᵥ e.1) i = 1) :
    (Rb).prod e.1 ((Rb).prod ((Rb).slotAction g *ᵥ (Rb).root) c₀) = e.1 := by
  have hmS := I.cutMember_scalar (hseed g) rd B hat hw hRP (I.cutMember_seed hc)
  exact RecordDatum.WholeLifts.atom_le_slotRootCut (lawsb) e (RecordDatum.LetterAlgebra.IsAtom.isCentral hc)
    (RecordDatum.LetterAlgebra.IsAtom.idem hc) he g hmS hread

set_option maxHeartbeats 200000
/-- **The class corners cover every atom below the corner at its translated reading** (Theorem 15.1 and Lemma 15.17;
the cover of the top labels): an atom `e ≤ c₀` with `ζ(α_{g⁻¹} e) = 1` lies below the class corner of `α_g h₀`. -/
theorem CellBentData.seedClass_cover (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀) (hta : ∀ c₀, (SAB).IsAtom c₀ → AtI c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) :
    ∀ c₀ : (Rb).Reg → (Ib).L.K, (SAB).IsAtom c₀ → ∑ i, (Rb).reading i * c₀ i = 1 →
      ∀ e : (RecordDatum.WireCell.lifts B.Cw).Atom, (Rb).prod e.1 c₀ = e.1 → ∀ g : (Ib).datum.Perms,
        ∑ i, (Rb).reading i * ((Rb).slotAction g⁻¹ *ᵥ e.1) i = 1 →
          ∃ c, I.SeedClass c₀ c ∧ (Rb).prod e.1 c = e.1 := by
  intro c₀ hc₀ _ e he g hread
  exact I.seedClass_cover_seed hseed (hta c₀ hc₀) g
    (I.atom_le_seedMember hseed rd B hat hw hRP (hta c₀ hc₀) e he g hread)

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record

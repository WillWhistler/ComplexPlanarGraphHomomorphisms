module

public import SymPlGH.Paper.Section15CutsTwoLetterTestsPass
public import SymPlGH.Paper.Section15SlotAtoms
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab

/-!
# Clause (CU): the cuts of `𝒞` form one slot orbit

When the slot twists permute the tests, the slot automorphisms of the whole lifts carry `𝒞` to itself
(`testScalar_slot`) and its cuts to cuts (`isPrintedCut_slot`). Every atom of the whole lifts is a slot translate of the
atom of the base point, and a cut is determined by any atom below it; so every cut of `𝒞` is the slot translate of the
cut `E₀` over the atom of the base point (`printedCut_eq_slot_of_reads`). At the cell the tests of the cuts at the
positions of the base orbit are permuted by the slot twists (`RNatCell.twoLetterTests_stab`).

* `testScalar_slot`, `isPrintedCut_slot`: the slot automorphisms preserve `𝒞` and its cuts;
* `printedCut_eq_slot_of_reads`: **every cut of `𝒞` is a slot translate of one base cut**;
* `atom_prod_root_of_reads`, `printedCut_slot_inv_under`: the pull-back `α_{g⁻¹} E` of a cut over `α_g a'`, with `a'`
  read as one, is a cut under `h c₀`;
* `RNatCell.twoLetterTests_otwist`, `RNatCell.twoLetterTests_stable`: the slot twists permute the tests at the cell;
* `RNatCell.printedCut_eq_slot_twoLetterTests`: every cut of `𝒞` at the cell is a slot translate of one base cut;
* `RNatCell.printedCut_slot_inv_under_twoLetterTests`: the pull-back of a cut at the cell lies under `h c₀`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws}

variable (T) in
/-- **The slot twists permute the tests**: the twist of a test by a slot permutation is a test on the same word. -/
def LiftTests.SlotStable : Prop :=
  ∀ (g : R.Perms) (i : T.ι), ∃ j, T.word j = T.word i ∧ HEq (otwist laws g (T.proj j)) (T.proj i)

theorem ocut_eq_rcut_of_heq {z : R.Reg → L.K} {w w' : List (Fin R.letters)} (h : w = w') {f : R.OMap w w}
    {f' : R.OMap w' w'} (hf : HEq f f') (H : ocut R z f = rcut laws z f) : ocut R z f' = rcut laws z f' := by
  subst h
  rw [← eq_of_heq hf]
  exact H

/-- **The slot automorphisms of the whole lifts carry `𝒞` to itself** when the slot twists permute the tests. -/
theorem testScalar_slot (hW : W.Laws) (hT : T.SlotStable) (g : R.Perms) (hg : g ∈ W.slotGroup) {z : R.Reg → L.K}
    (hz : TestScalar W T z) : TestScalar W T (R.slotAction g *ᵥ z) := by
  refine ⟨W.scalar_slot hW g hg z hz.1, fun i => ?_⟩
  obtain ⟨j, hw, hj⟩ := hT g i
  have h := congrArg (otwist laws g) (hz.2 j)
  rw [otwist_ocut laws g hz.1.1, otwist_rcut laws g hz.1.1] at h
  exact ocut_eq_rcut_of_heq hw hj h

/-- **The slot automorphisms of the whole lifts carry the cuts of `𝒞` to cuts** when the slot twists permute the
tests. -/
theorem isPrintedCut_slot (hW : W.Laws) (hT : T.SlotStable) (g : R.Perms) (hg : g ∈ W.slotGroup) {e : R.Reg → L.K}
    (he : IsPrintedCut W T e) : IsPrintedCut W T (R.slotAction g *ᵥ e) := by
  refine ⟨testScalar_slot hW hT g hg he.1, ?_, ?_, ?_, fun z hz hs hi hle => ?_⟩
  · rw [← R.slotAction_star laws, he.2.1]
  · rw [← R.slotAction_prod laws, he.2.2.1]
  · intro h0
    apply he.2.2.2.1
    rw [← PhaseMember.slotAction_cancel_inv laws g e, h0, Matrix.mulVec_zero]
  · have hz' := testScalar_slot hW hT g⁻¹ (W.slotGroup.inv_mem hg) hz
    have hs' : R.star (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by rw [← R.slotAction_star laws, hs]
    have hi' : R.prod (R.slotAction g⁻¹ *ᵥ z) (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by
      rw [← R.slotAction_prod laws, hi]
    have hle' : R.prod e (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by
      have h : R.slotAction g⁻¹ *ᵥ R.prod (R.slotAction g *ᵥ e) z = R.slotAction g⁻¹ *ᵥ z := by rw [hle]
      rwa [R.slotAction_prod laws, PhaseMember.slotAction_cancel_inv laws] at h
    rcases he.2.2.2.2 _ hz' hs' hi' hle' with h | h
    · left
      rw [← PhaseMember.slotAction_inv_cancel laws g z, h, Matrix.mulVec_zero]
    · right
      rw [← PhaseMember.slotAction_inv_cancel laws g z, h]

/-- **Every cut of `𝒞` is a slot translate of the cut over the atom of the base point** (clause (CU)), for whole lifts
with all slot permutations and tests permuted by the slot twists: an atom below the cut is a slot translate of the atom
`a₀` of the base point, and the translate of the cut `E₀ ≥ a₀` is a cut above it, hence the cut itself. -/
theorem printedCut_eq_slot_of_reads (hW : W.Laws) (hslot : W.slotGroup = ⊤) [Fintype W.Atom] (hT : T.SlotStable)
    {a₀ : W.Atom} (ha₀ : ∑ i, R.reading i * a₀.1 i = 1) {E₀ : R.Reg → L.K} (hE₀ : IsPrintedCut W T E₀)
    (haE₀ : R.prod a₀.1 E₀ = a₀.1) {E : R.Reg → L.K} (hE : IsPrintedCut W T E) :
    ∃ (g : R.Perms) (_ : g ∈ W.slotGroup), E = R.slotAction g *ᵥ E₀ := by
  obtain ⟨a, ha⟩ := exists_atom_le_printedCut hE
  obtain ⟨g, hg, hga⟩ := exists_slotAtom_eq_of_reads hW hslot ha₀ a
  have hga' : a.1 = R.slotAction g *ᵥ a₀.1 := (congrArg Subtype.val hga).symm
  have haE : R.prod a.1 (R.slotAction g *ᵥ E₀) = a.1 := by
    rw [hga', ← R.slotAction_prod laws, haE₀]
  exact ⟨g, hg, printedCut_unique_ge_atom a hE (isPrintedCut_slot hW hT g hg hE₀) ha haE⟩

/-- **An atom of the whole lifts read as one lies below the root**, when the root is a scalar. -/
theorem atom_prod_root_of_reads (hroot : W.Scalar R.root) (e : W.Atom) (he : ∑ i, R.reading i * e.1 i = 1) :
    R.prod e.1 R.root = e.1 := by
  rcases atom_prod_cases e hroot (star_root_of_laws laws) laws.root_idem with h | h
  · exact h
  · exfalso
    have hr := laws.reading_mul e.1 R.root e.2.1.1 laws.root_central
    rw [h, he, laws.reading_root, mul_one] at hr
    simp at hr

/-- **The pull-back of a cut of `𝒞` lies under `h c₀`** (clause (CU) with Theorem 15.20 at the cuts under `h`): for a cut `E`
of `𝒞` over the translate `α_g a'` of an atom `a'` read as one, below a self-adjoint idempotent `c₀` of `𝒞`, and for
the root `h` in `𝒞`, the translate `α_{g⁻¹} E` is a cut of `𝒞` under `h c₀`. -/
theorem printedCut_slot_inv_under (hW : W.Laws) (hT : T.SlotStable) (g : R.Perms) (hg : g ∈ W.slotGroup)
    {E : R.Reg → L.K} (hE : IsPrintedCut W T E) (a' : W.Atom) (ha' : ∑ i, R.reading i * a'.1 i = 1)
    (haE : R.prod (R.slotAction g *ᵥ a'.1) E = R.slotAction g *ᵥ a'.1) (hh : TestScalar W T R.root)
    {c₀ : R.Reg → L.K} (hc : TestScalar W T c₀) (hcs : R.star c₀ = c₀) (hcc : R.prod c₀ c₀ = c₀)
    (hac : R.prod a'.1 c₀ = a'.1) :
    IsPrintedCutUnder W T (R.prod R.root c₀) (R.slotAction g⁻¹ *ᵥ E) := by
  have hE' := isPrintedCut_slot hW hT g⁻¹ (W.slotGroup.inv_mem hg) hE
  have hcC : R.IsCentral c₀ := hc.1.1
  have hz : TestScalar W T (R.prod R.root c₀) := testScalar_prod hh hc
  have hzs : R.star (R.prod R.root c₀) = R.prod R.root c₀ := by
    rw [star_prod laws, star_root_of_laws laws, hcs, prod_comm_of_central hcC]
  have hzz : R.prod (R.prod R.root c₀) (R.prod R.root c₀) = R.prod R.root c₀ := by
    rw [R.prod_assoc laws, ← R.prod_assoc laws c₀, prod_comm_of_central hcC R.root, R.prod_assoc laws R.root, hcc,
      ← R.prod_assoc laws, laws.root_idem]
  have haE' : R.prod a'.1 (R.slotAction g⁻¹ *ᵥ E) = a'.1 := by
    have h : R.slotAction g⁻¹ *ᵥ R.prod (R.slotAction g *ᵥ a'.1) E = R.slotAction g⁻¹ *ᵥ (R.slotAction g *ᵥ a'.1) := by
      rw [haE]
    rw [R.slotAction_prod laws, PhaseMember.slotAction_cancel_inv laws] at h
    exact h
  have haz : R.prod a'.1 (R.prod R.root c₀) = a'.1 := by
    rw [← R.prod_assoc laws, atom_prod_root_of_reads hh.1 a' ha', hac]
  have hle := cut_le_corner hE' hz hzs hzz a' haE' haz
  exact ⟨hE', by rw [prod_comm_of_central hz.1.1]; exact hle⟩

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "Ob" => bentCellOrbit Y (openedNewCodes Dt L) R' X E

/-- **The slot twists move the tests of the cuts at the cell with their positions**: at the positions of the base
orbit of the cell, the twist by `g` of the test at `(v, b)` is the test at `(g v, b)` (the stabiliser of the base fixes
the realization of the total-zero pair, `otwist_realNat_stab`). -/
theorem twoLetterTests_otwist (hbr : ∀ t, RealizedBridge Y (Xr t)) (g : (Rb).Perms)
    (i : (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)).ι) :
    RecordDatum.otwist (lawsb) g ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)).proj i) =
      (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)).proj ((Ob).act g i.1, i.2) := by
  show RecordDatum.otwist (lawsb) g (RecordDatum.SlotOrbit.mapAt (lawsb) (Ob)
      (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1) =
    RecordDatum.SlotOrbit.mapAt (lawsb) (Ob) (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2)
      ((Ob).act g i.1)
  refine RecordDatum.SlotOrbit.otwist_mapAt_stab (Ob) (fun k hk => ?_) g i.1
  obtain ⟨kl, kr⟩ := bentCellOrbit_fix Y (openedNewCodes Dt L) R' X E hk
  exact (X.bend_otwist E false k _).trans
    (otwist_realNat_stab Y (openedNewCodes Dt L) R' X E hK hO (Y.twoLetterPartHom i.2)
      (Y.twoLetterPartHom_actual i.2) k kl kr)

/-- **The slot twists permute the tests of the cuts at the cell** (`LiftTests.SlotStable`). -/
theorem twoLetterTests_stable (hbr : ∀ t, RealizedBridge Y (Xr t)) :
    (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)).SlotStable := by
  intro g i
  refine ⟨((Ob).act g⁻¹ i.1, i.2), rfl, heq_of_eq ?_⟩
  have h := Y.twoLetterTests_otwist Dt L R' X E Xr hK hO hbr g ((Ob).act g⁻¹ i.1, i.2)
  change _ = RecordDatum.SlotOrbit.mapAt (lawsb) (Ob)
      (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) ((Ob).act g ((Ob).act g⁻¹ i.1)) at h
  rw [RecordDatum.SlotOrbit.act_act_inv] at h
  exact h

/-- **Every cut of `𝒞` at the cell is a slot translate of one base cut** (clause (CU)): for whole lifts with all slot
permutations, the cut `E₀` over the atom `a₀` of the base point. -/
theorem printedCut_eq_slot_twoLetterTests (hbr : ∀ t, RealizedBridge Y (Xr t)) {W : (Rb).WholeLifts (lawsb)}
    (hW : W.Laws) (hslot : W.slotGroup = ⊤) [Fintype W.Atom] {a₀ : W.Atom}
    (ha₀ : ∑ i, (Rb).reading i * a₀.1 i = 1) {E₀ : (Rb).Reg → X.L.K}
    (hE₀ : IsPrintedCut W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) E₀) (haE₀ : (Rb).prod a₀.1 E₀ = a₀.1)
    {e : (Rb).Reg → X.L.K} (he : IsPrintedCut W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) e) :
    ∃ (g : (Rb).Perms) (_ : g ∈ W.slotGroup), e = (Rb).slotAction g *ᵥ E₀ :=
  printedCut_eq_slot_of_reads hW hslot (Y.twoLetterTests_stable Dt L R' X E Xr hK hO hbr) ha₀ hE₀ haE₀ he

/-- **The pull-back of a cut of `𝒞` at the cell lies under `h c₀`**: for a cut `e` over `α_g a'`, `a'` read as one
below an atom `c₀` of the scalars passing the embedded letters, and the root in `𝒞`, `α_{g⁻¹} e` is a cut under
`h c₀`. -/
theorem printedCut_slot_inv_under_twoLetterTests (hbr : ∀ t, RealizedBridge Y (Xr t)) {W : (Rb).WholeLifts (lawsb)}
    (hW : W.Laws) (g : (Rb).Perms) (hg : g ∈ W.slotGroup) {e : (Rb).Reg → X.L.K}
    (he : IsPrintedCut W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) e) (a' : W.Atom)
    (ha' : ∑ i, (Rb).reading i * a'.1 i = 1) (hae : (Rb).prod ((Rb).slotAction g *ᵥ a'.1) e = (Rb).slotAction g *ᵥ a'.1)
    (hh : TestScalar W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) (Rb).root) {c₀ : (Rb).Reg → X.L.K}
    (hc₀ : (W.scalarLetterAlgebra hW (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)))).IsAtom c₀)
    (hac : (Rb).prod a'.1 c₀ = a'.1) :
    IsPrintedCutUnder W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) ((Rb).prod (Rb).root c₀)
      ((Rb).slotAction g⁻¹ *ᵥ e) :=
  printedCut_slot_inv_under hW (Y.twoLetterTests_stable Dt L R' X E Xr hK hO hbr) g hg he a' ha' hae hh
    (Y.testScalar_twoLetterTests Dt L R' X E Xr hK hO hbr (Ob) hc₀.1.1 hc₀.1.2)
    (RecordDatum.LetterAlgebra.IsAtom.star hc₀) (RecordDatum.LetterAlgebra.IsAtom.idem hc₀) hac

end RNatCell

end SymPlGH.Evaluation.Odd.Record

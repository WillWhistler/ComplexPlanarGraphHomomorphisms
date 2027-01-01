module

public import SymPlGH.Paper.Section15PiecesDim
public import SymPlGH.Evaluation.Odd.Record.BlockCutAgree
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyAtSum
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyHostSum
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftDensity
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Util.KernelRefl

/-!
# Lemma 15.17(b): the centre acts through its own product

The matrices `A_a` of the first count of Lemma 15.17(b) (`RNatCell.pieces_b_grades`) are those of the head action of
the centre at the scale `κ = a / s` (`centreKappa`): on the head letter of the left shore the turned action of the
centre, on that of the right shore its conjugate by the unitary of the kept grade. At this scale the centre acts
through its own product, so that its unit acts as the identity (`centreTurnAct_mul_kappa`,
`centreTurnAct_unit_kappa`, `conjAct_centreTurnAct_mul`, `conjAct_centreTurnAct_unit`).

* `RNatCell.centreHead_ownProduct`: the head action of the first count, on either shore, is multiplicative for the
  product of the centre and unital.
* `RNatCell.pieces_b_ownProduct`: **Lemma 15.17(b)**, the grades and the first count, with `A_a` the action of the
  centre through its own product.
* `lemma_15_13_ownProduct`: **Lemma 15.17**, every part, with (b) as printed.

The cuts of clause (CU) of Part C: at the host of a cell, a central element is a scalar of the whole lifts (its two
actions agree on the lift of every piece at every position) exactly when its two actions agree on the projection of
the host at every position (`wireCell_scalar_iff`, `cellLifts_scalar_iff`); a cut under `k` is a minimal projection
of the scalars below `k` (`IsCutUnder`), that is an atom of the scalars below `k` (`isCutUnder_iff`), and every atom
is below a scalar projection or orthogonal to it (`atom_prod_eq_or`).

Paper: Lemma 15.17(b); Section 15.12, Step 6.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open SymPlGH.TwoSorted

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option maxHeartbeats 4000000 in
/-- **The centre acts through its own product, so that its unit acts as the identity**: at every cell, for every
choice of the codes of the sorts, the head action of the centre at the scale `κ` (the action of the first count of
Lemma 15.17(b)) is, on the head letter of the left shore, the turned action `T` of the centre, and on that of the right
shore its conjugate by the unitary of the kept grade; `T` and every conjugate of `T` by the unitary of a kept grade are
multiplicative for the product of the centre and send its unit to the identity. -/
theorem centreHead_ownProduct (Dt : RNatSort → OpenedCode S₀)
    (hw : (Dt RNatSort.centre).word = keptWord Yc (cellLastHostN Yc.M Yc.xfer Yc.O (corner_one Yc.O.res)
      (one_mem_refAlg' Yc.O.res) (cpass_whole Yc.O.res Yc.M.DL) (cpass_whole Yc.O.res Yc.M.AR)
      (cpass_whole Yc.O.res Yc.M.L1) (cpass_whole Yc.O.res Yc.M.Lv) (cpass_whole Yc.O.res Yc.M.AL)
      (cpass_whole Yc.O.res Yc.M.R1) (cpass_whole Yc.O.res Yc.M.Rv) (cpass_whole Yc.O.res Yc.M.DR) Yc.positive
      Yc.conj Yc.keep Yc.roots Yc.d Yc.lastSlotL Yc.lastSlotL_spec Yc.lastSlotR Yc.lastSlotR_spec Yc.hw Yc.vacLaw
      Yc.symm).obj) :
    centreHeadAct hw (centreKappa Yc) (zWordCode Yc).eOf 0 =
      (fun w => centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf (wordCastAt Yc hw w)) ∧
    centreHeadAct hw (centreKappa Yc) (zWordCode Yc).eOf 1 =
      Codes.conjAct (rightHeadSrc (D := D) (period := period))
        (fun w => centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf (wordCastAt Yc hw w)) ∧
    (∀ w w', centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf w *
        centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf w' =
      ∑ v, (zWordCode Yc).mulW v (w, w') • centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf v) ∧
    (∑ w, (zWordCode Yc).unitW w () • centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf w = 1) ∧
    ∀ m : Charged.KeptGrade period,
      (∀ w w', Codes.conjAct (srcMat D m) (centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf) w *
          Codes.conjAct (srcMat D m) (centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf) w' =
        ∑ v, (zWordCode Yc).mulW v (w, w') •
          Codes.conjAct (srcMat D m) (centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf) v) ∧
      ∑ w, (zWordCode Yc).unitW w () •
        Codes.conjAct (srcMat D m) (centreTurnAct Yc (centreKappa Yc) (zWordCode Yc).eOf) w = 1 :=
  ⟨centreHeadAct_zero hw _ _ |> funext, centreHeadAct_one hw _ _, centreTurnAct_mul_kappa Yc,
    centreTurnAct_unit_kappa Yc, fun m => ⟨conjAct_centreTurnAct_mul Yc m, conjAct_centreTurnAct_unit Yc m⟩⟩

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17(b), the grades and the first count, with the centre acting through its own product**: the grades,
the group `Γ₀` and the first count (`pieces_b_grades`), where the matrices `A_a` are those of the head action of the
centre at the scale `κ`, through which the centre acts by its own product with its unit acting as the identity
(`centreHead_ownProduct`). -/
theorem pieces_b_ownProduct : type_of% @pieces_b_grades ∧ type_of% @centreHead_ownProduct :=
  ⟨@pieces_b_grades, @centreHead_ownProduct⟩

end RNatCell

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17**, every part as printed: `lemma_15_13_cells`, with (b) for the centre acting through its own
product (`RNatCell.pieces_b_ownProduct`). -/
theorem lemma_15_13_ownProduct : type_of% lemma_15_13_cells ∧ type_of% @RNatCell.pieces_b_ownProduct :=
  ⟨lemma_15_13_cells, @RNatCell.pieces_b_ownProduct⟩

/-! ### The cuts -/

section Cuts

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum SymPlGH.Decision.Spaces.Pair
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A cut by `z` commutes with finite sums of maps. -/
theorem ocut_fsum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : ι → R.OMap u v) :
    ocut R z (∑ i ∈ s, f i) = ∑ i ∈ s, ocut R z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [ocut]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ocut_add, ih]

theorem ocast_fsum {ι : Type} (s : Finset ι) {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (f : ι → R.OMap u v) : ocast R hu hv (∑ i ∈ s, f i) = ∑ i ∈ s, ocast R hu hv (f i) := by
  subst hu hv
  simp only [ocast_self]

/-- A right cut by `k` commutes with finite sums of maps. -/
theorem rcut_fsum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} (k : R.Reg → L.K) (f : ι → R.OMap u v) :
    rcut laws k (∑ i ∈ s, f i) = ∑ i ∈ s, rcut laws k (f i) := by
  unfold rcut
  rw [otensor_sum_left, ocast_fsum]

/-- **A unit action agreeing on `E ⊗ E` agrees on `E`**, for a special supported vacuum: `E = μ^† (E ⊗ E) μ E`. -/
theorem lact_vac_of_tensor {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {Dg : SymPlGH.MonoidalDagger 𝒞} {H : 𝒞}
    {s : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞} {E : H ⟶ H} {M : H ⊗ H ⟶ H} {U : 𝟙_ 𝒞 ⟶ H} {X : H ⊗ H ⟶ H ⊗ H} {ι : Type}
    {Q : ι → (H ⟶ H)} {b : ℕ} {sQ : ι → (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞)} (S : SuppVacLaws Dg H s E M U X Q b sQ)
    (o : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) (h3 : lact o (H ⊗ H) ≫ (E ⊗ₘ E) = ract o (H ⊗ H) ≫ (E ⊗ₘ E)) :
    lact o H ≫ E = ract o H ≫ E := by
  have hm : lact o (H ⊗ H) ≫ M = ract o (H ⊗ H) ≫ M := by
    rw [← S.mul_supp, ← Category.assoc, h3, Category.assoc]
  rw [← S.special, ← Category.assoc, lact_natural, Category.assoc, hm, ← Category.assoc, ← ract_natural,
    Category.assoc]

/-- **The test of the scalars is the test on the hosts** (clause (CU) of Part C at the host): for the host of a cell
with an incidence `d` whose central projection is the unit and block cuts summing to the projection of the host at
every position, a central element is a scalar of the whole lifts exactly when its two actions agree on the
projection `e_v` of the host at every position `v`. From left to right: the block pairs `Q_(v,i) ⊗ Q_(v,j)` at the
incidence `d` sum to `e_v ⊗ e_v`, and `e_v = μ_v^† (e_v ⊗ e_v) μ_v` (the special law and the support of the
product); from right to left `RecordVacua.wholeLifts_scalar`. -/
theorem wireCell_scalar_iff (C : R.WireCell laws) (hC : C.Laws) [Fintype C.ι] (d : C.Inc) (hd : C.z d = R.unit)
    (hQ : ∀ v, ∑ i, C.Q v i = C.e v) (h : R.Reg → L.K) :
    (RecordDatum.WireCell.lifts C).Scalar h ↔ R.IsCentral h ∧ ∀ v, ocut R h (C.e v) = rcut laws h (C.e v) := by
  refine ⟨fun hs => ⟨hs.1, fun v => ?_⟩, fun ⟨hc, hA⟩ =>
    RecordDatum.RecordVacua.wholeLifts_scalar (RecordDatum.WireCell.vacuaOf_laws laws hC) hc hA⟩
  have hc : R.IsCentral h := hs.1
  have h1 : ∀ i j, ocut R h (otensor laws (C.Q v i) (C.Q v j)) = rcut laws h (otensor laws (C.Q v i) (C.Q v j)) := by
    intro i j
    have e := hs.2 ⟨v, i, j, d⟩
    change ocut R h (ocut R (C.z d) (otensor laws (C.Q v i) (C.Q v j))) =
      rcut laws h (ocut R (C.z d) (otensor laws (C.Q v i) (C.Q v j))) at e
    rwa [hd, ocut_unit laws] at e
  have h2 : ocut R h (otensor laws (C.e v) (C.e v)) = rcut laws h (otensor laws (C.e v) (C.e v)) := by
    rw [← hQ v, otensor_sum_left, ocut_fsum, rcut_fsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [otensor_sum_right, ocut_fsum, rcut_fsum]
    exact Finset.sum_congr rfl fun j _ => h1 i j
  have hb : R.OBimod laws (otensor laws (C.e v) (C.e v)) := obimod_otensor (C.obimod_e v) (C.obimod_e v)
  have h3 : lact (wordCentral laws hc) (⟨C.host ++ C.host⟩ : WordCat laws) ≫
      (wordRd laws (C.e v) ⊗ₘ wordRd laws (C.e v)) =
      ract (wordCentral laws hc) (⟨C.host ++ C.host⟩ : WordCat laws) ≫
        (wordRd laws (C.e v) ⊗ₘ wordRd laws (C.e v)) := by
    have e := congrArg (wordRd laws) h2
    rw [wordRd_ocut laws hc hb, wordRd_rcut hc hb, wordRd_otensor laws (C.obimod_e v) (C.obimod_e v)] at e
    exact e.trans (ract_natural _ _).symm
  refine wordRd_injective laws (obimod_ocut hc (C.obimod_e v)) (obimod_rcut hc (C.obimod_e v)) ?_
  rw [wordRd_ocut laws hc (C.obimod_e v), wordRd_rcut hc (C.obimod_e v), ← ract_natural]
  show lact (wordCentral laws hc) (⟨C.host⟩ : WordCat laws) ≫ wordRd laws (C.e v) =
    ract (wordCentral laws hc) (⟨C.host⟩ : WordCat laws) ≫ wordRd laws (C.e v)
  exact lact_vac_of_tensor (hC.vac v) (wordCentral laws hc) h3

/-- **A cut under `k`** (clause (CU) of Part C, the printed form): a minimal projection of the scalars of the whole
lifts below `k`: a nonzero self-adjoint idempotent scalar below `k` with no nonzero self-adjoint idempotent scalar
strictly below it. -/
def IsCutUnder (W : R.WholeLifts laws) (k c : R.Reg → L.K) : Prop :=
  W.Scalar c ∧ R.star c = c ∧ R.prod c c = c ∧ c ≠ 0 ∧ R.prod k c = c ∧
    ∀ z, W.Scalar z → R.star z = z → R.prod z z = z → R.prod c z = z → z = 0 ∨ z = c

/-- **The cuts under `k` are the atoms of the scalars below `k`.** -/
theorem isCutUnder_iff (W : R.WholeLifts laws) (k c : R.Reg → L.K) :
    IsCutUnder W k c ↔ W.IsAtom c ∧ R.prod k c = c :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h4, h6⟩, h5⟩,
    fun ⟨⟨h1, h2, h3, h4, h6⟩, h5⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- **Every atom of the scalars is below a scalar projection `k` or orthogonal to it**: `k c = c` or `k c = 0`. -/
theorem atom_prod_eq_or {W : R.WholeLifts laws} {k c : R.Reg → L.K} (hk : W.Scalar k) (hks : R.star k = k)
    (hkk : R.prod k k = k) (hc : W.IsAtom c) : R.prod k c = c ∨ R.prod k c = 0 := by
  have hcc : R.IsCentral c := hc.1.1
  have hcomm : R.prod c k = R.prod k c := prod_comm_of_central hcc k
  have hz1 : W.Scalar (R.prod c k) := W.scalar_prod hc.1 hk
  have hz2 : R.star (R.prod c k) = R.prod c k := by
    rw [star_prod laws, hks, hc.2.1, ← hcomm]
  have hz3 : R.prod (R.prod c k) (R.prod c k) = R.prod c k := by
    rw [prod_assoc R laws, ← prod_assoc R laws k, ← hcomm, prod_assoc R laws c, hkk, ← prod_assoc R laws,
      hc.2.2.1]
  have hz4 : R.prod c (R.prod c k) = R.prod c k := by rw [← prod_assoc R laws, hc.2.2.1]
  rcases hc.2.2.2.2 _ hz1 hz2 hz3 hz4 with h | h
  · exact Or.inr (hcomm ▸ h)
  · exact Or.inl (hcomm ▸ h)

end Cuts

section CellCuts

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {Dp : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette Dp period)}
  {S : ChargedSupportInputs Dp period pair} {C : FramedCyclicPresentation Dp period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders} {hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K}
  {hO : MatOverL X.L Y.O.res.ι}

set_option maxHeartbeats 4000000 in
/-- **The block cuts of the host of the cell sum to its projection at every position**, when the copies of the centre
at the base pair sum to the realized unit of the host. -/
theorem cellBentData_sum_Q_eq_e (I : RNatCell.CellBentData Y Np R' X E)
    (hc : ∑ i, I.c₀ i = RNatCell.cellHostUnit Y N R' X E I.hK I.hO I.K) (v : I.cw.V) :
    ∑ i : I.ι, I.cw.Q v i = I.cw.e v := by
  kernel_exact kapp% @RecordDatum.WireCell.sum_Q_eq_e X.L (X.bendWireDatum E false) (X.bendWireDatum_laws E false)
    I.cw I.laws I.hι (fun v i => RecordDatum.SlotOrbit.copyAt (X.bendWireDatum_laws E false) I.O I.A I.c₀ v i)
    (fun v i => (rfl : I.cw.Q v i = I.cw.Q v i))
    (fun v => RecordDatum.SlotOrbit.sum_copyAt (X.bendWireDatum_laws E false) I.O I.A hc v) v

set_option maxHeartbeats 4000000 in
/-- **The block cuts of the host of the cell from its inputs sum to its projection at every position**: the copies of
the centre sum to the realized unit of the uncut host. -/
theorem cellBentInputs_sum_Q_eq_e (B : RNatCell.CellBentInputs Y Np R' X E hK hO) (v : B.data.cw.V) :
    ∑ i : B.data.ι, B.data.cw.Q v i = B.data.cw.e v := by
  exact cellBentData_sum_Q_eq_e B.data
    (by kernel_exact RNatCell.sum_centreCopy_eq_hostUnit Y N R' X E hK hO B.hF) v

set_option maxHeartbeats 4000000 in
/-- **The scalars of the pieces of the host of a cell are tested on the host** (clause (CU) of Part C at the cell): a
central element is a scalar of the whole lifts of the host of the cell exactly when its two actions agree on the
projection of the host at every position of the slot orbit. -/
theorem cellLifts_scalar_iff (B : RNatCell.CellBentInputs Y Np R' X E hK hO) (h : (X.bendWireDatum E false).Reg → X.L.K) :
    (RecordDatum.WireCell.lifts B.data.cw).Scalar h ↔ (X.bendWireDatum E false).IsCentral h ∧
      ∀ v, RecordDatum.ocut (X.bendWireDatum E false) h (B.data.cw.e v) =
        RecordDatum.rcut (X.bendWireDatum_laws E false) h (B.data.cw.e v) :=
  letI : Fintype B.data.cw.ι := B.data.hι
  wireCell_scalar_iff B.data.cw B.data.laws () rfl (cellBentInputs_sum_Q_eq_e B) h

end CellCuts

end SymPlGH.Paper.Section15

module

public import SymPlGH.Paper.Section15CutsTwoLetterTestsCell
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinChartBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPinImages
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRColumns
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameSlot
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum

/-!
# Lemma 15.72(iii): the generators of `𝒞` are the lifts at the places, and every place is a position

A place of the print is a pair `c = (𝔩, 𝔯)` of a number of the left side and a number of the right side
(Theorem 15.11, *Places*), and `γ_𝔩(e_x)` is the element "the class `x` has the number `𝔩`". The positions
of the slot orbit of the cell at the bent datum (`bentCellOrbit`) are exactly these pairs of numbers.

* `unitValC_mapAt_realNat_pinned`: **the lift at a place**: for every actual map `g` of the alphabet of the cell
  and every place `c`, the twist to `c` of the realization of `g`, read at the unit, is
  `∑_t R(γ_𝔩(e_{t_L})) R(γ_𝔯(e_{t_R})) ⊗ P_t(g)`, the sum over the pairs `t` of classes of the right
  multiplications by the elements "the two classes of `t` have the numbers of `c`", beside the reading `P_t(g)`
  of `g` at `t`.
* `unitValC_twoLetterTests_pinned`: **the tests are the lifts of `(F_b F_b)₀`**: the test at the position `c` of
  the side `b` is the lift at `c` of the projection of the part of grade zero of the two-letter string of that side.
* `unitValC_cellWireCell_e_pinned`: **the hosts are the lifts of the host**: the projection of the host of the cell
  at the position `c` is the lift at `c` of the projection of the code.
* `cellFrameSlot_surjective`, `exists_cellFrameSlot_place`, `places_twoLetterTests`: **every place is a position**:
  every number is the number of a slot of the opening, and for every place `c` the test at the position `c` is the
  lift at `c`.

Paper: Theorem 15.11 (places); Lemma 13.19 (b); paragraph after Lemma 15.67 (the lift at a place);
Lemma 15.72(iii); step 15.p.9.cuts; Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-! ### Every number is the number of a slot of the opening -/

section Slots

variable (N : FrobNewCodes S) (Cd : N.family.Coords)

/-- **Every number of a side is the frame slot of a slot of the opening of that side.** -/
theorem cellFrameSlot_surjective (b : Bool) : Function.Surjective (cellFrameSlot Y N Cd b) := by
  intro i
  set x := Fintype.equivOfCardEq (FrameChain.card_old S.outer N.G N.mixed Cd Y.O b)
    ((Fintype.equivFin (Cd.X (Sum.inl b))).symm i) with hx
  obtain ⟨j, hj⟩ := CodeFamily.exists_slotAt_eq Y.M.outerFamily Y.O.sort x.1 x.2
  refine ⟨j, ?_⟩
  have e : (⟨Y.M.outerFamily.slotAt Y.O.sort b j, Y.M.outerFamily.sort_slotAt b j⟩ :
      {j' // Y.O.sort j' = b}) = x := Subtype.ext hj
  unfold cellFrameSlot
  rw [e, hx, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- **Every place is the pair of the frame slots of a pair of slots of the opening.** -/
theorem exists_cellFrameSlot_place
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    ∃ (j : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (j' : Fin (Y.M.outerFamily.slotCount Y.O.sort true)),
      (cellFrameSlot Y N Cd false j, cellFrameSlot Y N Cd true j') = c := by
  obtain ⟨j, hj⟩ := cellFrameSlot_surjective Y N Cd false c.1
  obtain ⟨j', hj'⟩ := cellFrameSlot_surjective Y N Cd true c.2
  exact ⟨j, j', Prod.ext hj hj'⟩

end Slots

/-! ### The lift at a place of a realized map -/

section Lift

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY

/-- **The lift at a place of a realized map** (paragraph after Lemma 15.67; Theorem 15.11, *Places*;
Lemma 15.17): the twist to the place `c = (𝔩, 𝔯)` of the realization of an actual map `g`, read at the unit, is
`∑_t R(γ_𝔩(e_{t_L})) R(γ_𝔯(e_{t_R})) ⊗ P_t(g)`: over the pairs `t` of classes, the right multiplication by the element
"the two classes of `t` have the numbers `𝔩` and `𝔯`" beside the reading of `g` at `t`. -/
theorem unitValC_mapAt_realNat_pinned {U : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U}
    (hg : g.hom ∈ (EActY).actual)
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
        (RecordDatum.SlotOrbit.mapAt (X.bendWireDatum_laws E false) (bentCellOrbit Y N R' X E)
          (realNat Y N R' X E hK hO g hg) c) =
      ∑ t : oneSlotPt S,
        ((rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 t.1) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) *
          (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 t.2) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)) ⊗ₖ
        (Matrix.of fun z y => pairReadAll Y g (t, z) (t, y)).submatrix (cellWordEquiv Y N R' X E U)
          (cellWordEquiv Y N R' X E U) := by
  have h := RecordDatum.unitValC_otwist_kron (R := X.bendWireDatum E false) (laws := X.bendWireDatum_laws E false)
    ((bentCellOrbit Y N R' X E).shift c) (realNat Y N R' X E hK hO g hg)
    (fun t : oneSlotPt S => (frobRight (Cd.compMul R'.ι)
      ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K * Fine.pairPinCol Y.O.res (cellPairEquiv Y t)) :
        Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ))
    (fun t => (Matrix.of fun z y => pairReadAll Y g (t, z) (t, y)).submatrix (cellWordEquiv Y N R' X E U)
      (cellWordEquiv Y N R' X E U))
    (unitValC_realNat_eq_sum_pairReadAll Y N R' X E hK hO hg)
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [cellBent_twistedPin_images Y N R' X E c t]

/-- **The hosts are the lifts at the places of the projection of the code** (paragraph after Lemma 15.67;
Lemma 15.72(iii); Lemma 15.17): at the place `c = (𝔩, 𝔯)`, the twist of the realized projection of a code of the
cell (the projection of the host of the wire cell of the cell at the position `c`, `cellWireCell`), read at the unit,
is `∑_t R(γ_𝔩(e_{t_L})) R(γ_𝔯(e_{t_R})) ⊗ P_t(e)`. -/
theorem unitValC_cellHostE_pinned {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
        (RecordDatum.SlotOrbit.mapAt (X.bendWireDatum_laws E false) (bentCellOrbit Y N R' X E)
          (cellHostE Y N R' X E hK hO K) c) =
      ∑ t : oneSlotPt S,
        ((rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 t.1) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) *
          (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 t.2) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)) ⊗ₖ
        (Matrix.of fun z y => pairReadAll Y e (t, z) (t, y)).submatrix (cellWordEquiv Y N R' X E U)
          (cellWordEquiv Y N R' X E U) :=
  unitValC_mapAt_realNat_pinned Y N R' X E hK hO (CellWordCode.he K) c

end Lift

/-! ### The tests and the hosts are the lifts at the places -/

section Tests

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι) (hbr : ∀ t, RealizedBridge Y (Xr t))

/-- **The tests of `𝒞` are the lifts at the places of the projections of the parts of grade zero of the two-letter
strings** (step 15.p.9.cuts; paragraph after Lemma 15.67; Lemma 15.72(iii)): at the position `c = (𝔩, 𝔯)` of the
slot orbit of the cell, the test of the side `b`, read at the unit, is `∑_t R(γ_𝔩(e_{t_L})) R(γ_𝔯(e_{t_R})) ⊗ P_t`,
with `P_t` the reading at the pair of classes `t` of the projection of `(F_b F_b)₀` (the total-zero pair of the
square of the probe of the side). -/
theorem unitValC_twoLetterTests_pinned
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) (b : Bool) :
    (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
        ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).proj (c, b)) =
      ∑ t : oneSlotPt S,
        ((rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 t.1) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) *
          (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 t.2) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)) ⊗ₖ
        (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (t, z) (t, y)).submatrix
          (cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b))
          (cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b)) :=
  unitValC_mapAt_realNat_pinned Y (openedNewCodes Dt L) R' X E hK hO (Y.twoLetterPartHom_actual b) c

/-- **Every place is a position, and the test there is the lift at the place** (Theorem 15.11, *Places*;
step 15.p.9.cuts; Lemma 15.72(iii)): for every place `c = (𝔩, 𝔯)` of the print there are slots `j`, `j'` of the
opening whose frame slots are `c`, and the position `c` of the slot orbit carries, for each side `b`, the test whose
value at the unit is the lift at `c` of the projection of `(F_b F_b)₀`. -/
theorem places_twoLetterTests
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    ∃ (j : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (j' : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
      (v : (bentCellOrbit Y (openedNewCodes Dt L) R' X E).V),
      (cellFrameSlot Y (openedNewCodes Dt L) Cd false j, cellFrameSlot Y (openedNewCodes Dt L) Cd true j') = c ∧
      v = c ∧ ∀ b : Bool,
        (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
          ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).proj (v, b)) =
        ∑ t : oneSlotPt S,
          ((rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 t.1) :
              Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) *
            (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 t.2) :
              Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)) ⊗ₖ
          (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (t, z) (t, y)).submatrix
            (cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b))
            (cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b)) := by
  obtain ⟨j, j', h⟩ := exists_cellFrameSlot_place Y (openedNewCodes Dt L) Cd c
  exact ⟨j, j', c, h, rfl, fun b => unitValC_twoLetterTests_pinned Y Dt L R' X E Xr hK hO hbr c b⟩

end Tests

end RNatCell

end SymPlGH.Evaluation.Odd.Record

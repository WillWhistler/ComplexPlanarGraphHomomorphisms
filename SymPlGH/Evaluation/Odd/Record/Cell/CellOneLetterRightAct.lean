module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRule
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinChartBridge
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.RightTurnedPassed
public import SymPlGH.Evaluation.Odd.Record.LetterCableState
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.Cut.CutUnitTurnedPinned
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right action of the host on the dual wire after the cable through it, realized and pinned (Lemma 15.17)

Lemma 15.17 (the right action on `dᵛ`; reading the diagonal at
the common reference, the copies pass the letters, `r_(B̂,Sᵛ)(ĵ_i ⊗ 1_(Sᵛ)) = 1_(Sᵛ) ⊗ j_i`).

The cable of the host through the single letter `dᵛ` followed by the right action of the host on `dᵛ` is, up to its
words, the realization of `g₁ = cab ≫ cellSideLU` on `Host ⊗ dᵛ` (`RNatCell.heq_oneLetterAct_realNat`), so its value
at the unit is the sum over the pins of `F_s` beside the pinned readings of `g₁`
(`RNatCell.unitValC_oneLetterAct_pinned`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.HostY Notation.LObjY Notation.AlphY
  Notation.CTY Notation.KW Notation.PW Notation.eH Notation.Rn_2 Notation.W0 Notation.UL₀ Notation.p₀

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.EActY Notation.cw Notation.dW_3 Notation.HB Notation.YB Notation.CBaseY Notation.cab1

/-- A realization in the coordinates transported along identifications of words is the realization, up to the
words. -/
theorem heq_realNatAt_cast_trans_one {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {x x' y y' : List (Fin (Rn).letters)} (hx : x = x') (hy : y = y')
    (ex : WordIdx (Rn).letterDim x' ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y' ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    HEq (realNatAt Y N R' X (Eb) hK hO g hg ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx)).trans ex)
      ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy)).trans ey))
      (realNatAt Y N R' X (Eb) hK hO g hg ex ey) := by
  subst hx hy
  exact HEq.rfl

/-- A realization in the coordinates of the juxtaposed words is the realization, up to the words. -/
theorem heq_realNatAt_jSrc_one {U V V' W' : Detectors.Alpha.AWords (LObjY)} (g : U ⊗ V ⟶ V' ⊗ W')
    (hg : g.hom ∈ (EActY).actual) :
    HEq (realNatAt Y N R' X (Eb) hK hO g hg (jSrc Y N R' X (Eb) U V) (jSrc Y N R' X (Eb) V' W'))
      (realNat Y N R' X (Eb) hK hO g hg) := by
  have h1 := appendIdx_cellWordEquiv Y N R' X (Eb) U V
  have h2 := appendIdx_cellWordEquiv Y N R' X (Eb) V' W'
  have e : realNatAt Y N R' X (Eb) hK hO g hg (jSrc Y N R' X (Eb) U V) (jSrc Y N R' X (Eb) V' W') =
      realNatAt Y N R' X (Eb) hK hO g hg
        ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw)
          (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword V)).symm)).trans (cellWordEquiv Y N R' X (Eb) (U ⊗ V)))
        ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw)
          (l₁ := (AlphY).rword V') (l₂ := (AlphY).rword W')).symm)).trans
            (cellWordEquiv Y N R' X (Eb) (V' ⊗ W'))) :=
    congrArg₂ (fun a b => realNatAt Y N R' X (Eb) hK hO g hg a b) h1 h2
  exact (heq_of_eq e).trans (heq_realNatAt_cast_trans_one (Y := Y) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO)
    g hg (List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword V)).symm
    (List.map_append (f := cw) (l₁ := (AlphY).rword V') (l₂ := (AlphY).rword W')).symm
    (cellWordEquiv Y N R' X (Eb) (U ⊗ V)) (cellWordEquiv Y N R' X (Eb) (V' ⊗ W')))

/-- **The cable of the host through `dᵛ` followed by its right action on `dᵛ` is the realization of `cab ≫ cellSideLU`**
(Lemma 15.17), up to its words. -/
theorem heq_oneLetterAct_realNat (hcup : cupWire Y ∈ (EActY).actual)
    (hu : cellHostWord Y N R' X (Eb) (HostY).obj ++ [cw false] =
      cellWord Y N R' X (Eb) ((HostY).obj ⊗ wireListWord Y [false]))
    (hv : [cw false] ++ cellHostWord Y N R' X (Eb) (HostY).obj =
      cellWord Y N R' X (Eb) (wireListWord Y [false] ⊗ (HostY).obj)) :
    HEq (RecordDatum.ocomp (X.adjoinWireDatum_laws (Eb) false)
        (realNat Y N R' X (Eb) hK hO (cellSideLU Y) (cellSideLU_actual Y hcup))
        (RecordDatum.letterCable (X.adjoinWireDatum_laws (Eb) false) (eH) (p₀) [cw false]))
      (realNat Y N R' X (Eb) hK hO (cab1 ≫ cellSideLU Y)
        ((EActY).comp_mem (hostCable_actual Y (KW) (PW) [false]) (cellSideLU_actual Y hcup))) := by
  have hT := hostCable_actual Y (KW) (PW) [false]
  have hLU := cellSideLU_actual Y hcup
  have s1 := ocomp_realNat Y N R' X (Eb) hK hO hT hLU
  have hL := letterCable_hostCable Y N R' X (Eb) hK hO (KW) (PW) (p₀)
    (fun b => cellWirePass₀_cellWireLetter Y N R' X (Eb) hK hO (KW) (PW) (UL₀) b) [false]
  have hf : HEq (RecordDatum.letterCable (X.adjoinWireDatum_laws (Eb) false) (eH) (p₀) [cw false])
      (realNat Y N R' X (Eb) hK hO (cab1) hT) :=
    (heq_of_eq hL).trans (heq_realNatAt_jSrc_one Y R' X E hK hO (cab1) hT)
  exact (RecordDatum.heq_ocomp hu hv rfl HEq.rfl hf).trans (heq_of_eq s1)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record

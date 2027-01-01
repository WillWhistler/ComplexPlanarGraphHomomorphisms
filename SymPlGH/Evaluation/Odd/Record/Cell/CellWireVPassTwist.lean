module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCrossLawsWire
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairVPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Every vacuum of the host of the cell passes the slot twists of a map natural for the base cable (Section 15)

Lemmas 15.16 and 15.17 (the passages of the vacua through the letters, their crossings,
the braid relation), Section 15 (the slot arrows act on the maps by conjugation).

The host of the cell at the positions of a slot orbit has at each position the slot twists of the projection and the
passages at the base. So a vacuum `w` passes the twist of a map `f` to a position `p` as soon as the base cable at the
datum with the wire is natural for the twist of `f` by `(g_w)⁻¹ g_p` (`RNatCell.cellWireCell_vpasses_mapAt`): the
naturality at the datum with the wire holds at the bent datum, and the naturality at `w` is the naturality at the
base for the twist back.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.hW_2

variable (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)


variable (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X E U)) (s₀ : ι → (Rb).Reg → X.L.K) (Inc : Type)
  (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
    (cellHostUnit Y N R' X E hK hO K) (cellWireCross₀ Y N R' X E hK hO K Pp UL) dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X E hK hO K) =
    cellHostMul Y N R' X E hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

open scoped Notation.Cc_2 Notation.CV Notation.wL Notation.TPk Notation.W0_2 Notation.NatW

set_option maxHeartbeats 400000 in
/-- **Every vacuum of the host of the cell passes the twist of a map to every position** (Section 15): for a bimodule
map `f` at the datum with the wire whose slot twists are all natural for the base cable, the vacuum `w` passes the twist
`f_p` of `f` to the position `p`. -/
theorem cellWireCell_vpasses_mapAt {u v : List (Fin (Rn).letters)} {f : (Rn).OMap u v}
    (hf : (Rn).OBimod (RLaws) f) (hn : ∀ k, NatW (RecordDatum.otwist (RLaws) k f)) (w p : O.V) :
    (CV).VPasses w (RecordDatum.wordRd (lawsb) (RecordDatum.SlotOrbit.mapAt (lawsb) O f p)) := by
  have he := obimod_cellHostE Y N R' X E hK hO K hNe
  have hp : ∀ c, (Rn).OBimod (RLaws) (cellWirePass₀ Y N R' X E hK hO K Pp UL c) := fun c =>
    X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL c)
  have hfb : (Rb).OBimod (lawsb) f := obimod_bendDatum N R' X E hf
  have hφ : (Rb).OBimod (lawsb) (RecordDatum.SlotOrbit.mapAt (lawsb) O f p) :=
    RecordDatum.obimod_otwist (lawsb) _ hfb
  have hk := X.bend_cabNat E false he hp (RecordDatum.obimod_otwist (RLaws) ((O.shift w)⁻¹ * O.shift p) hf)
    (hn ((O.shift w)⁻¹ * O.shift p))
  have e1 : RecordDatum.otwist (lawsb) (O.shift w)⁻¹ (RecordDatum.SlotOrbit.mapAt (lawsb) O f p) =
      RecordDatum.otwist (lawsb) ((O.shift w)⁻¹ * O.shift p) f :=
    (RecordDatum.otwist_mul (lawsb) _ _ f).symm
  have n : RecordDatum.WireCell.BaseNat (C := Cc) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL)
      (RecordDatum.otwist (lawsb) (O.shift w)⁻¹ (RecordDatum.SlotOrbit.mapAt (lawsb) O f p)) := by
    rw [e1]
    exact hk
  exact RecordDatum.WireCell.cabNat_of_base (C := Cc) (sh := O.shift)
    (obimod_bendDatum N R' X E he)
    (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL) (fun _ => rfl) (fun _ _ => rfl) w hφ n

end RNatCell

end SymPlGH.Evaluation.Odd.Record

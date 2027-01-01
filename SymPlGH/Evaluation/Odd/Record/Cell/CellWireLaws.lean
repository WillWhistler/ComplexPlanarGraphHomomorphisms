module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCell
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPassMul
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws
public import SymPlGH.Evaluation.Odd.Record.BendWireFused
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the host of the cell through every letter of the bent datum, and its laws

Lemmas 15.16 and 15.17.

At the bent datum with the wire the realized host of the code passes the two wire letters by its realized cut passages
(`cellHostWirePass`), and each fused letter by the cable of its passages through the wire word of the letter,
transported along the identification of the letter with that word: the matching of coordinates for the left shore, the
source for the right shore (`cellWirePass₀`). Its crossing with itself at the base pair is the cable of its passages
through its own word cut by the projection (`cellWireCross₀`). At the base the passages through the wire letters
satisfy the laws of passages of a host of opened maps (`cellHostWirePass_openedPassLaws`); with the identifications
of the fused letters fixed by the slot twists, the passages of the host of the cell through all letters satisfy the
letter laws (`cellWireCell_letterLaws`), the letters are read on words of wire letters (`cellWireFusedLetters`), and
with the laws of the crossings, the centre and the cups and caps at the base the host of the cell satisfies its laws
(`cellWireCell_laws`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.Rb_3

without_info_trees
open scoped Notation.lawsb_3

without_info_trees
open scoped Notation.hW_2

without_info_trees
open scoped Notation.Cc_2

without_info_trees
open scoped Notation.CV

without_info_trees
open scoped Notation.wL

without_info_trees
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


attribute [local irreducible] RecordDatum.bendDatum

without_info_trees
variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

/-- **The passage of the realized host through a letter of the bent datum** (Lemma 15.17): through
the wire letters `W` (`wire`) and `Wᵛ` (`wireDual`) the realized cut passages; through the fused letter of each
shore the cable of the passages through `[wireDual, wire]` transported along the matching of coordinates (left
shore) or the source (right shore). -/
abbrev cellWirePass₀ : ∀ c : Fin (Rn).letters, (Rb).OMap (hW ++ [c]) ([c] ++ hW) :=
  X.bendWirePass R' E UL (cellHostWirePass Y N R' X E hK hO K Pp false) (cellHostWirePass Y N R' X E hK hO K Pp true)

without_info_trees
variable (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)

/-- **The passage of the realized host through a letter of the cell is the realization of the cut passage** along the
identifications of the juxtaposed record words. -/
theorem cellWirePass₀_cellWireLetter (b : Bool) :
    cellWirePass₀ Y N R' X E hK hO K Pp UL (X.cellWireLetter R' E b) =
      realNatAt Y N R' X E hK hO (cellPassMap Y Pp b) (cellPassMap_actual Y K Pp b) (passSrcIdx Y N R' X E U b)
        (passTgtIdx Y N R' X E U b) := by
  cases b
  · exact X.bendWirePass_wire R' E UL
  · exact X.bendWirePass_wireDual R' E UL

include hN hper h₁ h₂ hUL in
/-- **The passages of the realized host through the letters of the bent datum are bimodule maps.** -/
theorem obimod_cellWirePass₀ (c : Fin (Rn).letters) :
    (Rb).OBimod (lawsb) (cellWirePass₀ Y N R' X E hK hO K Pp UL c) :=
  X.obimod_bendWirePass R' E UL hper h₁ h₂ hUL
    (obimod_bendDatum N R' X E (obimod_cellHostWirePass Y N R' X E hK hO K Pp false (hN false)))
    (obimod_bendDatum N R' X E (obimod_cellHostWirePass Y N R' X E hK hO K Pp true (hN true))) c

/-- **The crossing of the realized host with itself at the base pair**: the cable of its passages through its own word,
cut by the projection on both sides (Lemma 15.16). -/
abbrev cellWireCross₀ : (Rb).OMap (hW ++ hW) (hW ++ hW) :=
  RecordDatum.vcrossOf (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K)
    (cellWirePass₀ Y N R' X E hK hO K Pp UL)

include hN hper h₁ h₂ hUL in
/-- The crossing of the host of the cell with a natural map is a bimodule map. -/
theorem obimod_cellWireCross₀ (hNe : CellNatural Y N R' X E e) :
    (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL) := by
  have he := obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe)
  exact RecordDatum.obimod_ocomp (RecordDatum.obimod_otensor he he)
    (RecordDatum.obimod_ocomp (RecordDatum.obimod_letterCable (lawsb) he
      (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL) _) (RecordDatum.obimod_otensor he he))

include hN in
/-- **The realized cut passage through a wire letter satisfies the laws of a passage of the realized host**
(Lemma 15.17), at the bent datum. -/
theorem cellHostWirePass_openedPassLaws (b : Bool) :
    RecordDatum.OpenedPassLaws (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
      (cellHostUnit Y N R' X E hK hO K) (c := X.cellWireLetter R' E b) (cellHostWirePass Y N R' X E hK hO K Pp b) where
  obimod := obimod_bendDatum N R' X E (obimod_cellHostWirePass Y N R' X E hK hO K Pp b (hN b))
  supp := cellHostWirePass_supp Y N R' X E hK hO K Pp b
  unitary := cellHostWirePass_unitary Y N R' X E hK hO K Pp b
  unitary' := cellHostWirePass_unitary' Y N R' X E hK hO K Pp b
  mul := cellHostWirePass_mul Y N R' X E hK hO K Pp b
  unit := cellHostWirePass_unit Y N R' X E hK hO K Pp b

/-- **The wire letters of the bent datum**: `wire` and `wireDual`. -/
abbrev CellWireLetters (c : Fin (Rn).letters) : Prop := X.WireLetter R' E c

include hN in
/-- **At the base the passages through the wire letters satisfy the laws of passages of the realized host.** -/
theorem cellWirePass₀_openedPassLaws (c : Fin (Rn).letters) (hc : CellWireLetters N R' X E c) :
    RecordDatum.OpenedPassLaws (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
      (cellHostUnit Y N R' X E hK hO K) (cellWirePass₀ Y N R' X E hK hO K Pp UL c) := by
  rcases hc with rfl | rfl
  · exact cellHostWirePass_openedPassLaws Y N R' X E hK hO K Pp hN false
  · exact cellHostWirePass_openedPassLaws Y N R' X E hK hO K Pp hN true

include hper h₁ h₂ hU hUL in
/-- **Every other letter of the bent datum is read on two wire letters by a slot fixed unitary bimodule map**, its
passage at the base being the transported cable of the passages through the two (Section 15). -/
theorem cellWirePass₀_fused (c : Fin (Rn).letters) (hc : ¬ CellWireLetters N R' X E c) :
    ∃ (x y : Fin (Rn).letters) (φ : (Rb).OMap [c] [x, y]), CellWireLetters N R' X E x ∧
      CellWireLetters N R' X E y ∧ (Rb).OBimod (lawsb) φ ∧
      RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) φ) φ = RecordDatum.oid (lawsb) [c] ∧
      RecordDatum.ocomp (lawsb) φ (RecordDatum.oadj (lawsb) φ) = RecordDatum.oid (lawsb) [x, y] ∧
      (∀ g, RecordDatum.otwist (lawsb) g φ = φ) ∧
      cellWirePass₀ Y N R' X E hK hO K Pp UL c = RecordDatum.fusedPassO (lawsb)
        (cellWirePass₀ Y N R' X E hK hO K Pp UL x) (cellWirePass₀ Y N R' X E hK hO K Pp UL y) φ :=
  X.bendWirePass_fused R' E UL hper h₁ h₂ hU hUL c hc

without_info_trees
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

/-- The passage of the host of the cell through the fused letter of the left shore at every position. -/
theorem cellWireFused_pass0 (v : (Cc).vacua.V) :
    (Cc).vacua.pass v (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) ((Cc).vacua.pass v RecordDatum.wireDual) ((Cc).vacua.pass v RecordDatum.wire)
        (X.fusedWireIso E (RLaws)) :=
  RecordDatum.otwist_fusedPassO (lawsb) _ (X.bendWire_otwist_fusedWireIso R' E _)

/-- The passage of the host of the cell through the fused letter of the right shore at every position. -/
theorem cellWireFused_pass1 (v : (Cc).vacua.V) :
    (Cc).vacua.pass v (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) ((Cc).vacua.pass v RecordDatum.wireDual) ((Cc).vacua.pass v RecordDatum.wire)
        (X.fusedSourceIso R' E (RLaws) UL) :=
  RecordDatum.otwist_fusedPassO (lawsb) _ (X.bendWire_otwist_fusedSourceIso R' E UL _)

/-- **The letters of the bent datum read on words of wire letters at the host of the cell** (Lemma 15.17 and
Section 15): the wire letters on themselves, the fused letter of the left shore on `[wireDual, wire]` by the matching of
coordinates, the fused letter of the right shore on `[wireDual, wire]` through the source; at every position the
passage through a fused letter is the transported cable of the passages through its wire word. -/
def cellWireFusedLetters : (Cc).vacua.FusedLetters :=
  X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL (Cc).vacua
    (cellWireFused_pass0 Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z dB root slotInc
      slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj)
    (cellWireFused_pass1 Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z dB root slotInc
      slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj)

include hU in
/-- **The laws of the host of the cell at the bent datum** (Lemmas 15.16 and 15.17): from the laws of the
realized host and of its passages through the wire letters, given the laws of the crossings of the vacua and of the
centre column, the passage of the centre copies through the wire letters as the unit passes, the crossings passing the
passages through the wire letters, and the passages through the cups and caps at the base pair. -/
theorem cellWireCell_laws (hne : cellHostWord Y N R' X E U ≠ []) (hb : 0 < dB) (hcross : (CV).CrossLaws)
    (hca : ∀ v, (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb)) ((CV).rM v)
      ((CV).rU v) ((CV).rX v v)) = sepMorW (RecordDatum.wordDagger (lawsb)) ((CV).rM v) ((CV).rU v) ((CV).rX v v))
    (hcc : ∀ v, (RecordDatum.wordDagger (lawsb)).adjoint ((CV).rM v) ≫ ((CV).rH v ◁ sepMorW
      (RecordDatum.wordDagger (lawsb)) ((CV).rM v) ((CV).rU v) ((CV).rX v v)) ≫ (CV).rM v =
        (((dB : ℝ) : ℂ))⁻¹ • (CV).rE v)
    (hcpass : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL c) (RecordDatum.otensor (lawsb) (c₀ i) (RecordDatum.oid (lawsb) [c])) =
        RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (c₀ i))
    (hbraid : ∀ c, CellWireLetters N R' X E c → ∀ v w, ((CV).rX v w ▷ (wL)) ≫
      ((α_ ((CV).rH w) ((CV).rH v) (wL)).hom ≫ ((CV).rH w ◁ (CV).rP v c) ≫
        (α_ ((CV).rH w) (wL) ((CV).rH v)).inv ≫ ((CV).rP w c ▷ (CV).rH v) ≫
          (α_ (wL) ((CV).rH w) ((CV).rH v)).hom) =
      ((α_ ((CV).rH v) ((CV).rH w) (wL)).hom ≫ ((CV).rH v ◁ (CV).rP w c) ≫
        (α_ ((CV).rH v) (wL) ((CV).rH w)).inv ≫ ((CV).rP v c ▷ (CV).rH w) ≫
          (α_ (wL) ((CV).rH v) ((CV).rH w)).hom) ≫ ((wL) ◁ (CV).rX v w))
    (hcup : ∀ c, RecordDatum.ocomp (lawsb) (RecordDatum.letterCable (lawsb) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL) [c, (Rb).dual c])
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E U))
          (RecordDatum.ocup (lawsb) c)) =
      RecordDatum.ocast (Rb) (List.append_nil _).symm rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) c) (cellHostE Y N R' X E hK hO K)))
    (hcap : ∀ c, RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.ocap (lawsb) c)
      (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E U))) (RecordDatum.letterCable (lawsb)
        (cellHostE Y N R' X E hK hO K) (cellWirePass₀ Y N R' X E hK hO K Pp UL) [(Rb).dual c, c]) =
      RecordDatum.ocast (Rb) rfl (List.append_nil _)
        (RecordDatum.otensor (lawsb) (cellHostE Y N R' X E hK hO K) (RecordDatum.ocap (lawsb) c))) :
    (Cc).Laws := by
  have hH := cellHost_openedHostLaws_bend Y N R' X E hK hO K hNe hNm hNu
  exact RecordDatum.ofOrbit_laws (lawsb) O A (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
      (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
      (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu))
      (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
      (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
      root_spec hstabm hstabc hstabs slot_z inc_surj hne hH hb hcross hca hcc
    (RecordDatum.ofOrbit_letterLaws (lawsb) O A (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
      (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
      (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu))
      (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
      (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
      root_spec hstabm hstabc hstabs slot_z inc_surj hH (CellWireLetters N R' X E)
      (fun c hc => cellWirePass₀_openedPassLaws Y N R' X E hK hO K Pp UL hN c hc) hcpass hbraid
      (fun c hc => cellWirePass₀_fused Y N R' X E hK hO K Pp UL hper h₁ h₂ hU hUL c hc))
    (RecordDatum.ofOrbit_cupCap (lawsb) O A (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
      (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
      (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu))
      (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
      (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
      root_spec hstabm hstabc hstabs slot_z inc_surj hcup hcap)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

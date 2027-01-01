module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFusedCupPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSourceCarry
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPassUnitary
public import SymPlGH.Evaluation.Odd.Record.BendAdjoinBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The passages of the host of the cell through the cups and caps of every letter (Lemmas 15.16 and 15.17)

Lemmas 13.25, 15.16 and 15.17.

At the bent datum, the passages of the realized host through the letters (`cellWirePass₀`) are cut by the projection
(`cellWirePass₀_supp`), and the passages through the fused letters are unitary on its range
(`cellWirePass₀_fused0_unitary`, `cellWirePass₀_fused1_unitary`). So the host passes the cup and the cap of every
letter (`cellWirePass₀_hcup`, `cellWirePass₀_hcap`): the wire letters by the mate of the passages and the snake
identities, the fused letters by the nested cups of their wire words. These are the fields `hcup`, `hcap` of
`cellWireCellUnit_laws`.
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker



namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (n : ℕ)
  (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K)

/-- A map is a bimodule map with other coupons exactly when it is one of the datum. -/
theorem obimod_withCoupons_iff {u v : List (Fin R.letters)} (f : R.OMap u v) :
    (R.withCoupons n cin cout cp).OBimod (withCoupons_laws R n cin cout cp laws) f ↔ R.OBimod laws f := Iff.rfl

/-- The transported cable of two passages does not involve the coupons. -/
theorem fusedPassO_withCoupons {h : List (Fin R.letters)} {x y c : Fin R.letters} (px : R.OMap (h ++ [x]) ([x] ++ h))
    (py : R.OMap (h ++ [y]) ([y] ++ h)) (φ : R.OMap [c] [x, y]) :
    fusedPassO (withCoupons_laws R n cin cout cp laws) px py φ = fusedPassO laws px py φ := rfl

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.crWord

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)



open scoped Notation.fw

set_option hygiene false in
local notation "p₀" => cellWirePass₀ Y N R' X E hK hO K Pp UL

set_option hygiene false in
local notation "SI" => X.fusedSourceIso (V := N.V') (W := N.W') R' E (RLaws) UL

set_option hygiene false in
local notation "eH" => cellHostE Y N R' X E hK hO K

variable (UL : Matrix (Fin q) (Fin q) X.L.K) (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b))
  (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hNe : CellNatural Y N R' X E e)

include hN hper h₁ h₂ hUL in
/-- The passages of the realized host through the letters are bimodule maps of the datum with the wire. -/
theorem cellWirePass₀_obimod_wire (c : Fin (Rn).letters) : (Rn).OBimod (RLaws) (p₀ c) :=
  (RecordDatum.obimod_withCoupons_iff (RLaws) (X.bendWireDatum E false).coupons (X.bendWireDatum E false).couponIn
    (X.bendWireDatum E false).couponOut (X.bendWireDatum E false).coupon _).1
    (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL c)

/-- The passage of the realized host through the fused letter of the left shore. -/
theorem cellWirePass₀_fused0 :
    p₀ (fw (0 : Fin 2)) = RecordDatum.fusedPassO (RLaws) (p₀ RecordDatum.wireDual) (p₀ RecordDatum.wire)
      (X.fusedWireIso E (RLaws)) :=
  (X.bendWirePass_fused0 R' E UL).trans
    (RecordDatum.fusedPassO_withCoupons (RLaws) (X.bendWireDatum E false).coupons (X.bendWireDatum E false).couponIn
      (X.bendWireDatum E false).couponOut (X.bendWireDatum E false).coupon _ _ _)

/-- The passage of the realized host through the fused letter of the right shore. -/
theorem cellWirePass₀_fused1 :
    p₀ (fw (1 : Fin 2)) = RecordDatum.fusedPassO (RLaws) (p₀ RecordDatum.wireDual) (p₀ RecordDatum.wire)
      (SI) :=
  (X.bendWirePass_fused1 R' E UL).trans
    (RecordDatum.fusedPassO_withCoupons (RLaws) (X.bendWireDatum E false).coupons (X.bendWireDatum E false).couponIn
      (X.bendWireDatum E false).couponOut (X.bendWireDatum E false).coupon _ _ _)

/-- The passage of the realized host through a wire letter is cut by its projection on both sides. -/
theorem cellWirePass₀_supp_wire (b : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw b]) (eH))
      (RecordDatum.ocomp (RLaws) (p₀ (cw b)) (RecordDatum.otensor (RLaws) (eH) (RecordDatum.oid (RLaws) [cw b]))) =
        p₀ (cw b) := by
  rw [cellWirePass₀_cellWireLetter]
  exact cellHostWirePass_supp Y N R' X E hK hO K Pp b

include hN hper h₁ h₂ hUL hNe in
/-- **The passages of the realized host through every letter are cut by its projection on both sides.** -/
theorem cellWirePass₀_supp (c : Fin (Rn).letters) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [c]) (eH))
      (RecordDatum.ocomp (RLaws) (p₀ c) (RecordDatum.otensor (RLaws) (eH) (RecordDatum.oid (RLaws) [c]))) = p₀ c := by
  have hp := cellWirePass₀_obimod_wire Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL
  rcases X.wireDatum_letters_cases R' E c with rfl | rfl | rfl | rfl
  · exact cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL false
  · exact cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL true
  · rw [cellWirePass₀_fused0]
    exact RecordDatum.fusedPassO_supp (obimod_cellHostE Y N R' X E hK hO K hNe) (cellHostE_idem Y N R' X E hK hO K)
      hp (cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL true)
      (cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL false)
      (X.obimod_fusedWireIso E (RLaws))
  · rw [cellWirePass₀_fused1]
    exact RecordDatum.fusedPassO_supp (obimod_cellHostE Y N R' X E hK hO K hNe) (cellHostE_idem Y N R' X E hK hO K)
      hp (cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL true)
      (cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL false)
      (X.obimod_fusedSourceIso (V := N.V') (W := N.W') R' E (RLaws) hper h₁ h₂ hUL)

/-- The passage of the realized host through a wire letter is an isometry up to the projection. -/
theorem cellWirePass₀_unitary_wire (b : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (p₀ (cw b))) (p₀ (cw b)) =
      RecordDatum.otensor (RLaws) (eH) (RecordDatum.oid (RLaws) [cw b]) := by
  rw [cellWirePass₀_cellWireLetter]
  exact cellHostWirePass_unitary Y N R' X E hK hO K Pp b

/-- The passage of the realized host through a wire letter is a coisometry up to the projection. -/
theorem cellWirePass₀_unitary'_wire (b : Bool) :
    RecordDatum.ocomp (RLaws) (p₀ (cw b)) (RecordDatum.oadj (RLaws) (p₀ (cw b))) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw b]) (eH) := by
  rw [cellWirePass₀_cellWireLetter]
  exact cellHostWirePass_unitary' Y N R' X E hK hO K Pp b

include hN hper h₁ h₂ hUL hNe in
/-- **The passage of the realized host through the fused letter of the left shore is an isometry up to the
projection.** -/
theorem cellWirePass₀_fused0_unitary :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (p₀ (fw (0 : Fin 2)))) (p₀ (fw (0 : Fin 2))) =
      RecordDatum.otensor (RLaws) (eH) (RecordDatum.oid (RLaws) [fw (0 : Fin 2)]) := by
  rw [cellWirePass₀_fused0]
  exact RecordDatum.fusedPassO_unitary (obimod_cellHostE Y N R' X E hK hO K hNe) (cellHostE_idem Y N R' X E hK hO K)
    (cellWirePass₀_obimod_wire Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
    (cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL true) (cellWirePass₀_unitary_wire Y N R' X E hK hO K Pp UL true)
    (cellWirePass₀_unitary'_wire Y N R' X E hK hO K Pp UL true)
    (cellWirePass₀_unitary_wire Y N R' X E hK hO K Pp UL false) (X.obimod_fusedWireIso E (RLaws))
    (X.fusedWireIso_adj_comp E (RLaws)) (X.fusedWireIso_comp_adj E (RLaws))

set_option maxHeartbeats 1040000

include hN hper h₁ h₂ hU hUL hNe in
/-- **The passage of the realized host through the fused letter of the right shore is an isometry up to the
projection.** -/
theorem cellWirePass₀_fused1_unitary :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (p₀ (fw (1 : Fin 2)))) (p₀ (fw (1 : Fin 2))) =
      RecordDatum.otensor (RLaws) (eH) (RecordDatum.oid (RLaws) [fw (1 : Fin 2)]) := by
  have hA : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (SI))
      (SI) = RecordDatum.oid (RLaws) [fw (1 : Fin 2)] :=
    X.fusedSourceIso_adj_comp (V := N.V') (W := N.W') R' E (RLaws) hU hUL
  have hA' : RecordDatum.ocomp (RLaws) (SI)
      (RecordDatum.oadj (RLaws) (SI)) =
        RecordDatum.oid (RLaws) [RecordDatum.wireDual, RecordDatum.wire] :=
    X.fusedSourceIso_comp_adj (V := N.V') (W := N.W') R' E (RLaws) hU hUL
  rw [cellWirePass₀_fused1]
  exact RecordDatum.fusedPassO_unitary (obimod_cellHostE Y N R' X E hK hO K hNe) (cellHostE_idem Y N R' X E hK hO K)
    (x := RecordDatum.wireDual) (y := RecordDatum.wire) (c := fw (1 : Fin 2))
    (φ := X.fusedSourceIso (V := N.V') (W := N.W') R' E (RLaws) UL)
    (cellWirePass₀_obimod_wire Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
    (cellWirePass₀_supp_wire Y N R' X E hK hO K Pp UL true) (cellWirePass₀_unitary_wire Y N R' X E hK hO K Pp UL true)
    (cellWirePass₀_unitary'_wire Y N R' X E hK hO K Pp UL true)
    (cellWirePass₀_unitary_wire Y N R' X E hK hO K Pp UL false)
    (X.obimod_fusedSourceIso (V := N.V') (W := N.W') R' E (RLaws) hper h₁ h₂ hUL) hA hA'

set_option maxHeartbeats 200000

variable (hsn : (Rn).Snake)
  (hpiv : RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) = RecordDatum.ocap (RLaws) (cw true))

set_option maxHeartbeats 1340000

include hN hper h₁ h₂ hU hUL hNe hsn hpiv in
/-- **The realized host passes the cup of every letter** (Lemmas 15.16 and 15.17): the field `hcup` of
`cellWireCellUnit_laws`. -/
theorem cellWirePass₀_hcup (c : Fin (Rn).letters) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (eH) (p₀) [c, (Rn).dual c])
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))
          (RecordDatum.ocup (RLaws) c)) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) c) (eH)) := by
  have hp := cellWirePass₀_obimod_wire Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL
  have hpass := cellWirePass₀_cellWireLetter Y N R' X E hK hO K Pp UL
  have hs := cellWirePass₀_supp Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe
  have hA : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (SI))
      (SI) = RecordDatum.oid (RLaws) [fw (1 : Fin 2)] :=
    X.fusedSourceIso_adj_comp (V := N.V') (W := N.W') R' E (RLaws) hU hUL
  rcases X.wireDatum_letters_cases R' E c with rfl | rfl | rfl | rfl
  · exact letterCable_wireDual_cup Y N R' X E hK hO K Pp hNe hsn p₀ hp hpass hpiv
  · exact letterCable_wire_cup Y N R' X E hK hO K Pp hNe p₀ hp hpass
  · exact letterCable_fused0_cup Y N R' X E hK hO K Pp hNe hsn p₀ hp hpass hs hpiv
      (cellWirePass₀_fused0 Y N R' X E hK hO K Pp UL)
  · exact letterCable_fused1_cup Y N R' X E hK hO K Pp hNe hsn p₀ hp hpass hs hpiv
      (X.obimod_fusedSourceIso (V := N.V') (W := N.W') R' E (RLaws) hper h₁ h₂ hUL) hA
      (cellWirePass₀_fused1 Y N R' X E hK hO K Pp UL)
      (X.fusedSourceIso_carry (V := N.V') (W := N.W') R' E hU hUL)

set_option maxHeartbeats 200000

include hN hper h₁ h₂ hU hUL hNe hsn hpiv in
/-- **The realized host passes the cap of every letter** (Lemma 13.25): the field `hcap` of `cellWireCellUnit_laws`. -/
theorem cellWirePass₀_hcap (c : Fin (Rn).letters) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.ocap (RLaws) c)
        (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U)))
      (RecordDatum.letterCable (RLaws) (eH) (p₀) [(Rn).dual c, c]) =
      RecordDatum.ocast (Rn) rfl (List.append_nil _)
        (RecordDatum.otensor (RLaws) (eH) (RecordDatum.ocap (RLaws) c)) := by
  have hp := cellWirePass₀_obimod_wire Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL
  have hpass := cellWirePass₀_cellWireLetter Y N R' X E hK hO K Pp UL
  have hs := cellWirePass₀_supp Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe
  rcases X.wireDatum_letters_cases R' E c with rfl | rfl | rfl | rfl
  · exact letterCable_wireDual_cap Y N R' X E hK hO K Pp hNe hsn p₀ hp hpass hpiv
  · exact letterCable_wire_cap Y N R' X E hK hO K Pp hNe hsn p₀ hp hpass
  · exact letterCable_fused_cap Y N R' X E hK hO K hNe hsn p₀ hp hs (0 : Fin 2)
      (cellWirePass₀_fused0_unitary Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe)
      (cellWirePass₀_hcup Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hU hUL hNe hsn hpiv _)
  · exact letterCable_fused_cap Y N R' X E hK hO K hNe hsn p₀ hp hs (1 : Fin 2)
      (cellWirePass₀_fused1_unitary Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hU hUL hNe)
      (cellWirePass₀_hcup Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hU hUL hNe hsn hpiv _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.EncVecStates
public import SymPlGH.Evaluation.Odd.Record.FamLeafStates
public import SymPlGH.Evaluation.Odd.Fine.DualEncodings
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The encoded literal states of a support pair in the coordinates of the record (Section 44)

See Section 44.

On a chain over the words of a frame bank:

* `henc_of_carrierEnc`: **an encoding read on the opening of its record letter as the encoding of a literal coordinate
  of the carrier is `η ⊗ e_y` in the coordinates of the record**, at a full corner (`W_carrierEnc`): the hypothesis of
  `recVec_encVec`;
* `stateMem_refUnit_kron`: the unit of the reference tensored with a realized state is a realized state.

At a support pair, for the encodings `famEnc` of the literal coordinates on the wire `W = F(V)` and its genuine dual:

* `famOpenedLetterVec_false`, `famOpenedLetterVec_true`: **the encodings read on the openings of the record letters of
  `V` and `Vᵛ`**: `j_V(e_y)` on `W`, and on `Wᵛ` the image of `j_V(e_y)ᵛ` under the unitary comparison of the genuine
  dual with `F(Vᵛ)`, which is `j_{Vᵛ}(e_y)` (`dualCarrierHom_carrierEnc`);
* `famRecVec_encVec`: **the encoded literal state of a word of the wires, in the coordinates of the record, is
  `η ⊗ σ̃`**, `σ̃` the literal state read at the literal indices of the coordinates (`recVec_encVec`);
* `famEncState_mem`: the encoded literal state is a realized state of the record placement when `σ̃` is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Compile (FM)
open SymPlGH.Decision.Compile.Bal.OddCol (encVec)
open scoped Kronecker

section Generic

variable {L : ExactFieldPresentation} {D : RecordDatum L}
  {F : CodeFamily D.sorts} {n : ℕ} {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim}
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {S : SlotPlacementData D F (Rp := Rp)}
  {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ} {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} (m : PlacementMatch S B)
  {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))

open scoped Notation.GE

/-- **An encoding read on the opening of its record letter as the encoding of a literal coordinate of the carrier is
`η ⊗ e_y` in the coordinates of the record** (Section 44, `j(p) = η ⊗ p`), at a full corner: the hypothesis of
`recVec_encVec`, at the numbering of the literal coordinates through the coordinates of the record letters. -/
theorem henc_of_carrierEnc (h_vv : V * Vᴴ = 1) {k : ℕ} (c : ∀ b, Fin k ≃ Y (m.letter (recLetter b)))
    (enc : ∀ b, Fin k → ((GE).obj ((Dc.ext rl h₀).letter b)).bim.ι → ℂ)
    (hc : ∀ b i, openedLetterVec m recLetter hletter b (enc b i) =
      Fine.carrierEnc R hV hp (P (m.letter (recLetter b))) (pass (.letter (m.letter (recLetter b)))) (c b i))
    (b : Bool) (i : Fin k) (p : Fin D.rdim) (y : Fin (D.letterDim (recLetter b))) :
    ((Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).W *ᵥ
      openedLetterVec m recLetter hletter b (enc b i)) (p, m.coord (recLetter b) y) =
        R.unitCol p () * if y = ((c b).trans (m.coord (recLetter b)).symm) i then 1 else 0 := by
  refine (congrArg (fun v => ((Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).W *ᵥ v)
    (p, m.coord (recLetter b) y)) (hc b i)).trans ?_
  refine (congrFun (Fine.W_carrierEnc R hV hp (P (m.letter (recLetter b)))
    (pass (.letter (m.letter (recLetter b)))) h_vv (c b i)) (p, m.coord (recLetter b) y)).trans ?_
  have e : (m.coord (recLetter b) y = c b i) ↔ y = ((c b).trans (m.coord (recLetter b)).symm) i := by
    rw [Equiv.trans_apply, Equiv.eq_symm_apply]
  show R.unitCol p () * (if m.coord (recLetter b) y = c b i then (1 : ℂ) else 0) =
    R.unitCol p () * (if y = ((c b).trans (m.coord (recLetter b)).symm) i then (1 : ℂ) else 0)
  by_cases h : m.coord (recLetter b) y = c b i
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt e.mpr h)]

end Generic

section RefUnit

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} {S : SlotPlacementData D F (Rp := Rp)}
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))

include unitC in
/-- **The unit of the reference tensored with a realized state is a realized state.** -/
theorem stateMem_refUnit_kron {u : List (Fin D.letters)}
    {v : Matrix (RIdx (D := D) (.word u)) (WordIdx D.letterDim []) ℂ}
    (hv : S.StateMem sort R (.word u) v) :
    S.StateMem sort R (.prod .ref (.word u)) (Matrix.of fun p q => R.unitCol p.1 () * v p.2 q) :=
  (stateMem_refUnit unitC).kron hv

end RefUnit

section Pair

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine

variable (L : ExactFieldPresentation) {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  {k : ℕ} (ey : Fin k ≃ Fin q)

open scoped Notation.mN Notation.hN Notation.SN Notation.GW Notation.ExtN

set_option hygiene false in
local notation "Enc" => famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey

/-- **The numbering of the literal coordinates of the wire as the coordinates of the carriers** `V`, `Vᵛ` of the
record letters of `W`, `Wᵛ`. -/
def famCoordOf : ∀ b : Bool,
    Fin k ≃ baseY ShoreCharged (shoreFine M xfer (rightFine M xfer)) (rnatLetter (rnatRecLetter b))
  | false => ey
  | true => ey

/-- The numbering of the coordinates of the record letters of `W`, `Wᵛ` by the literal coordinates. -/
abbrev famEps (b : Bool) : Fin k ≃ Fin ((rnatDatum L M xfer O).letterDim (rnatRecLetter b)) :=
  (famCoordOf M xfer ey b).trans ((mN).coord (rnatRecLetter b)).symm

/-- **The encodings read on the opening of the record letter of `V`** are the encodings `j_V(e_y)`: the projection
letter of `W` is read by the identity. -/
theorem famOpenedLetterVec_false (i : Fin k) :
    openedLetterVec (mN) rnatRecLetter (hN) false ((Enc) false i) = carrierEnc O.res hV hp M.L1 pL1 (ey i) := by
  have h : openedLetterVec (mN) rnatRecLetter (hN) false ((Enc) false i) =
      ((1 : Matrix (FO O.res hV hp M.L1 pL1).bim.ι (FO O.res hV hp M.L1 pL1).bim.ι ℂ) *
        ((1 : Matrix (FO O.res hV hp M.L1 pL1).bim.ι (FO O.res hV hp M.L1 pL1).bim.ι ℂ) *
          (1 : Matrix (FO O.res hV hp M.L1 pL1).bim.ι (FO O.res hV hp M.L1 pL1).bim.ι ℂ))) *ᵥ
        carrierEnc O.res hV hp M.L1 pL1 (ey i) := rfl
  rw [h, Matrix.one_mul, Matrix.one_mul, Matrix.one_mulVec]

/-- **The encodings read on the opening of the record letter of `Vᵛ`** are the encodings `j_{Vᵛ}(e_y)` Lemma 13.19 and
Section 44: the projection letter of `Wᵛ` is read by the unitary comparison of the genuine dual of `F(V)` with `F(Vᵛ)`,
which carries the conjugate encodings to the encodings (`dualCarrierHom_carrierEnc`). -/
theorem famOpenedLetterVec_true (i : Fin k) :
    openedLetterVec (mN) rnatRecLetter (hN) true ((Enc) true i) = carrierEnc O.res hV hp M.Lv pLv (ey i) := by
  have h : openedLetterVec (mN) rnatRecLetter (hN) true ((Enc) true i) =
      ((1 : Matrix (FO O.res hV hp M.Lv pLv).bim.ι (FO O.res hV hp M.Lv pLv).bim.ι ℂ) *
        ((1 : Matrix (FO O.res hV hp M.Lv pLv).bim.ι (FO O.res hV hp M.Lv pLv).bim.ι ℂ) *
          ((1 : Matrix (FO O.res hV hp M.Lv pLv).bim.ι (FO O.res hV hp M.Lv pLv).bim.ι ℂ) *
            BimCat.mat (sideDualW M.leftSide O hV hp pL1 pLv)))) *ᵥ
        star (carrierEnc O.res hV hp M.L1 pL1 (ey i)) := rfl
  rw [h, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul]
  exact dualCarrierHom_carrierEnc O.res hV hp M.L1 M.Lv _ _ pL1 pLv _ _ _ _ _ _ _ _ _ _ _ _ _ (ey i)

include h_vv in
/-- **The encoded literal state of a word of the wires, in the coordinates of the record, is `η ⊗ σ̃`** (Section 44,
`j(p) ⋆ j(q) = j(p ⊗ q)`): at a full corner, at the coordinates `(p, y)` of the record, the unit of the reference at
`p` times the entry of the literal state at the literal index of `y` (`recVec_encVec`). -/
theorem famRecVec_encVec (w : List Bool) (s : FM) :
    recVec (mN) rnatRecLetter (hN) w (encVec (GW) (ExtN) (Enc) w s) =
      Matrix.of fun p _ => O.res.unitCol p.1 () *
        s (litIndex (D := rnatDatum L M xfer O) rnatRecLetter (famEps L M xfer O positive conj keep roots ey) w p.2)
          0 :=
  recVec_encVec (mN) rnatRecLetter (hN) h_vv (famEps L M xfer O positive conj keep roots ey) (Enc)
    (henc_of_carrierEnc (mN) rnatRecLetter (hN) h_vv (famCoordOf M xfer ey) (Enc) (fun b i => by
      cases b
      · exact famOpenedLetterVec_false L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          c₀ ey i
      · exact famOpenedLetterVec_true L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          c₀ ey i)) w s

include h_vv in
/-- **The encoded literal state of a word of the wires is a realized state of the record placement** when the
literal state, read at the literal indices of the coordinates of the record word, is one (Section 44, with the unit of
the reference: `stateMem_refUnit_kron`). -/
theorem famEncState_mem (w : List Bool) (s : FM)
    (hs : (SN).StateMem O.sort O.res (.word (recWord rnatRecLetter w))
      (Matrix.of fun y (_ : WordIdx (rnatDatum L M xfer O).letterDim []) =>
        s (litIndex (D := rnatDatum L M xfer O) rnatRecLetter (famEps L M xfer O positive conj keep roots ey) w y)
          0)) :
    (SN).StateMem O.sort O.res (.prod .ref (.word (recWord rnatRecLetter w)))
      (recVec (mN) rnatRecLetter (hN) w (encVec (GW) (ExtN) (Enc) w s)) := by
  have h1 := stateMem_refUnit_kron (S := SN) (R := O.res) (sort := O.sort) (outerCode_unit xfer S.charts roots) hs
  rw [famRecVec_encVec L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ ey w s]
  exact h1

end Pair

end SymPlGH.Evaluation.Odd.Record

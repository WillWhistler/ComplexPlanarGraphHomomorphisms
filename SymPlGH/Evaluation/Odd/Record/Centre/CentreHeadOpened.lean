module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadBlocks
public import SymPlGH.Evaluation.Odd.Record.CompJPointAction
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The blocks of the centre on the head letter from the opened coordinates of the centre word (Lemma 15.17)

Lemma 15.17 (the left block action `λ_C(p_h)` of the centre point `h`; the inclusion from the
whole centre code into the vacuum is natural by Section 15), Lemma 15.17 (the action is natural for the code passages
by the action squares; the reader and its adjoint are actual), Lemmas 15.17 and 13.19.

The block of the vector `h` of the code of the centre on the head letter is `B_h = Σ_w emb(w, h) A_w`, `A_w` the left
action of the opened coordinate `w` of the centre word on the head letter and `emb` the isometry of the code into the
opened coordinates.

* `passReaderNatural_embSum`: from the action square of the coordinates for a passage through the head letter (natural
  for the passage through the opened word), a passage keeping the range of the code and restricting to the crossing of
  the code, the blocks `B_h` are natural for the crossing into the code. At the centre with the cable of the opened
  centre word: `centreEmbBlocks_natural`, the `hnatB` of `CentreHeadBlocks`.
* `embSumCoactionAdj_mem`: when the coaction of the adjoint actions `A_wᴴ` on the head letter is a member to the chart
  of the opened word, the coaction of the adjoint blocks `B_hᴴ` is a member to the range chart of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record
open scoped Kronecker

variable {U X H Y : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype Y] [DecidableEq Y]

/-- **The blocks of the vectors of a code from the actions of its opened coordinates are natural** (Lemma 15.17, the
action square): the actions `A_w` natural for the passage `Ct` through the coordinates, `Ct` keeping the range of the
isometry `emb` of the code and restricting to the crossing `Lc` of the code, give blocks `Σ_w emb(w, h) A_w` natural
for `Lc`. -/
theorem passReaderNatural_embSum {R : Matrix (Y × U) (U × Y) ℂ} {Ct : Matrix (X × U) (U × X) ℂ}
    {Lc : Matrix (H × U) (U × H) ℂ} (emb : Matrix X H ℂ) (embIso : embᴴ * emb = 1) {Act : X → Matrix Y Y ℂ}
    (hAct : PassReaderNatural R Ct Act)
    (hrng : ∀ u i, passageBlock Ct u i * (emb * embᴴ) = (emb * embᴴ) * passageBlock Ct u i)
    (hL : ∀ u i, passageBlock Lc u i = embᴴ * passageBlock Ct u i * emb) :
    PassReaderNatural R Lc (fun h => ∑ w, emb w h • Act w) := by
  have key : ∀ b c w' h, ∑ w, Ct (w', b) (c, w) * emb w h = ∑ h', emb w' h' * Lc (h', b) (c, h) := by
    intro b c w' h
    have hB : passageBlock Ct b c * emb = emb * passageBlock Lc b c := by
      calc passageBlock Ct b c * emb = passageBlock Ct b c * (emb * embᴴ) * emb := by
            rw [Matrix.mul_assoc (passageBlock Ct b c), Matrix.mul_assoc emb, embIso, Matrix.mul_one]
        _ = emb * embᴴ * passageBlock Ct b c * emb := by rw [hrng]
        _ = emb * passageBlock Lc b c := by rw [hL]; simp only [Matrix.mul_assoc]
    have e := congrFun (congrFun hB w') h
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    exact e
  intro a c h
  calc passageBlock R a c * ∑ w, emb w h • Act w
      = ∑ w, ∑ b, ∑ w', (emb w h * Ct (w', b) (c, w)) • (Act w' * passageBlock R a b) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.mul_smul, hAct a c w, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun w' _ => by rw [smul_smul]; rfl
    _ = ∑ b, ∑ w', (∑ w, Ct (w', b) (c, w) * emb w h) • (Act w' * passageBlock R a b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun w _ => by rw [mul_comm]
    _ = ∑ b, ∑ h', passageBlock Lc b c h' h • ((∑ w', emb w' h' • Act w') * passageBlock R a b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [key, Finset.sum_smul, Finset.sum_mul, Finset.smul_sum, Matrix.smul_mul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun w' _ => ?_
        rw [mul_comm]
        rfl

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.Lp

/-- **The blocks of the centre on the head letter are natural for the passage of every code**
(Lemma 15.17): from the action square of the opened coordinates of the centre word on the head letter, for the passage
of the code through the head letter and through the opened word. -/
theorem centreEmbBlocks_natural (j : Fin 2)
    (ActZ : openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hActZ : ∀ t, PassReaderNatural
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t) ActZ)
    (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr RNatSort.centre))
      (fun h => ∑ w, (openedCodeOpening Dt L RNatSort.centre).emb w h • ActZ w) :=
  passReaderNatural_embSum (openedCodeOpening Dt L RNatSort.centre).emb
    (openedCodeOpening Dt L RNatSort.centre).embIso (hActZ t) ((openedCodeOpening Dt L RNatSort.centre).cable_range t)
    ((openedCodeOpening Dt L RNatSort.centre).cable_restrict t)

/-- **The adjoint blocks of the vectors of a code from the actions of its opened coordinates are actual**
(Lemma 15.17): for a word with an isometric chart `K` and an isometry `emb` of the code whose range projection is a
member, when the coaction `(w, y) y' ↦ (A_w)ᴴ (y, y')` of the adjoint actions on a charged letter is a member from the
pin chart of the letter to the chart `K` and the pin chart, the coaction of the adjoint blocks
`(Σ_w emb(w, h) A_w)ᴴ` is a member to the range chart `K emb` and the pin chart. -/
theorem embSumCoactionAdj_mem (Cp : FramedCyclicPresentation D period) (positive : 0 < q)
    (x : Fin (Charged.dLetters period)) {a : ℕ} {u : Fin a → Bool} {pc : Fin a → (Lp).PortCurrent} {Xw H : Type}
    [Fintype Xw] [DecidableEq Xw] [Fintype H] [DecidableEq H] {K : Matrix (Fin a → Fin q ⊕ Fin q) Xw ℂ}
    (isoK : Kᴴ * K = 1) (emb : Matrix Xw H ℂ)
    (full : emb * embᴴ ∈ (Lp).currentCodeMapBank u u pc pc K K) (Act : Xw → Matrix (Fin q) (Fin q) ℂ)
    (hA : (fun (wy : Xw × Fin q) y => (Act wy.1)ᴴ wy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period x)) (Fin.append u (shores (chargedLetterWord D period x)))
      (currents (chargedLetterWord D period x)) (Fin.append pc (currents (chargedLetterWord D period x)))
      (wordPinChart (chargedLetterWord D period x))
      (orderedProductChart K (wordPinChart (chargedLetterWord D period x)))) :
    (fun (cy : H × Fin q) y => (∑ w, emb w cy.1 • Act w)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period x)) (Fin.append u (shores (chargedLetterWord D period x)))
      (currents (chargedLetterWord D period x)) (Fin.append pc (currents (chargedLetterWord D period x)))
      (wordPinChart (chargedLetterWord D period x))
      (orderedProductChart (K * emb) (wordPinChart (chargedLetterWord D period x))) := by
  have h := (Lp).currentCodeMapBank_rangeOut_fst isoK (CodeRanges.letter_iso x) full
    (CodeRanges.letter_wire Cp positive x) hA
  refine (congrArg (· ∈ _) ?_).mp h
  ext ⟨c, y⟩ y'
  refine Matrix.mul_apply.trans ?_
  rw [Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz])
    (fun hy => absurd (Finset.mem_univ y) hy)]
  simp [Matrix.conjTranspose_apply]

end SymPlGH.Evaluation.Odd.Record

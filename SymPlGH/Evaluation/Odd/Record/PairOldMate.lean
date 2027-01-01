module

public import SymPlGH.Evaluation.Odd.Record.CompositeCarriedJoint
public import SymPlGH.Evaluation.Odd.Record.OuterChargedInputs
public import SymPlGH.Evaluation.Odd.Record.ChargedLetters
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The passage of an old code through the second letter of a pair is the mate of its passage through the first
(Theorem 15.11)

Theorem 15.11 (the pairs
`V^v ⊗ V`).

The outer carriers of a charged datum pass the old codes by powers of the charged passages, so the carriers at grades
of sum `≡ 0` modulo the period are mates (`passageBlock_mate_of_add`), and the charged carriers at dual letters are
mates (`ChargedSupportInputs.outer_chargedMates`). The two letters `l(s, e)`, `l(s, −e)` of the pair of a fused letter
have dual charges, and the carriers of the new codes pass the old codes as the outer carriers; so every block of the
passage of an old code through the second letter is the transpose of the opposite block of its passage through the
first (`openedNewCodes_pair_oldMate`), the premise `hmateOld` of `compositeCarried_traces_of_mates`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-- **The charged outer carriers at dual letters are mates** (Theorem 15.11). -/
theorem ChargedSupportInputs.outer_chargedMates (S : ChargedSupportInputs D period pair)
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    MateCarriers (2 * period) (fun _ => q) (chargedCarrier period S.V S.W) (Charged.dual period)
      (fun _ => rfl) := by
  have hN : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  obtain ⟨lawsPR, lawsQL, lawsPL, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite S.charts
  have sumMul : ∀ n m : ℕ, (n + m) % period = 0 → ((period - 1) * n + (period - 1) * m) % period = 0 := by
    intro n m h
    rw [← Nat.mul_add, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
  refine chargedMates period S.V S.W ?_ ?_
  · intro n m h s j l
    cases s
    · rw [(S.passV m).2, (S.passV n).2]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsQR (sumMul n m h) j l) u) w
    · rw [(S.passV m).1, (S.passV n).1]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsPR h j l) u) w
  · intro n m h s j l
    cases s
    · rw [(S.passW m).2, (S.passW n).2]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsQL (sumMul n m h) j l) u) w
    · rw [(S.passW m).1, (S.passW n).1]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsPL h j l) u) w

/-- The second letter of the pair of a fused letter has the dual charge of the first. -/
theorem chargeOf_pairDegV (b : Bool) :
    Charged.chargeOf period (Charged.dletter period b (ExpansionTable.pairDegV period b)) =
      Charged.dual period (Charged.chargeOf period (Charged.dletter period b (ExpansionTable.pairDeg period b))) := by
  rw [← Charged.chargeOf_ddual, Charged.ddual_dletter, ExpansionTable.neg_pairDeg]

variable {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

/-- **The passage of an old code through the second letter of the pair is the mate of its passage through the first**
(Section 15): `B_(x' r) = (A_(r x'))ᵀ`, the premise `hmateOld` of `compositeCarried_traces_of_mates`. -/
theorem openedNewCodes_pair_oldMate (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (o : Bool) (j : Fin 2) (x' r : S.outer.X o) :
    passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period (Charged.dletter period (decide (j = 1))
          (ExpansionTable.pairDegV period (decide (j = 1)))))).pass (Sum.inl o)) x' r =
      (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl o)) r x')ᵀ := by
  set b := decide (j = 1)
  rw [(openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_pairDegV period b) o]
  change passageBlock ((chargedSel period (fun m => (S.V m).toFrob) (fun m => (S.W m).toFrob)
      (Charged.chargeOf period (Charged.dletter period b (ExpansionTable.pairDegV period b)))).pass o) x' r =
    (passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period b (ExpansionTable.pairDeg period b)))).pass (Sum.inl o)) r x')ᵀ
  rw [(openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_pairDeg period b) o,
    chargedSel_toFrob_pass, chargedSel_toFrob_pass, chargeOf_pairDegV]
  have h := S.outer_chargedMates C finite
    (Charged.chargeOf period (Charged.dletter period b (ExpansionTable.pairDeg period b))) o x' r
  exact h

open scoped Notation.JI Notation.PW

end SymPlGH.Evaluation.Odd.Record

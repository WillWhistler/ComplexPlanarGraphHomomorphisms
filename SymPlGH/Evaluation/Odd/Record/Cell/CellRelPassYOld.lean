module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassY
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old codes pass the extra word of the cell as its base word (Lemmas 13.19 and 15.17)

Lemma 15.17 (the old codes and the lifted codes form one family; the old reference sits inside
the extended one), Lemma 15.17 (the physical legs are words on `W_1` and `W_{N−1}`), Lemma 13.19 (the passage
through a word is the successive passage through its letters).

An old code passes a letter `W` or `Wᵛ` of the cell, read in the datum with the wire (`cellWireCarrier`), as it passes
the charged carrier `W_1` or `W_{N−1}` of the letter, which is the carrier of the letter at the cell
(`cellWireCarrier_pass_old`). By successive passages through the letters, an old code passes the extra word of a list
of letters as it passes its base word (`oldPass_wireWord`): this is the relation `RelPassYOld` of the adjoined frame
(`relPassYOld_cell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **An old code passes a letter of the cell in the datum with the wire as it passes the carrier of the letter at the
cell** (Lemma 15.17): both are the passage through the charged carrier `W_1` or `W_{N−1}`. -/
theorem cellWireCarrier_pass_old (b : Bool) (s : Bool) :
    (X.cellWireCarrier R' E b).pass (Sum.inl s) = ((PcY) (Sum.inl (wireLetter b))).pass s := by
  rw [ResolvedChargedData.cellWireCarrier_pass_eq (V := N.V') (W := N.W') R' X E b (Sum.inl s),
    ← keptGrade_wire_val (period := period) b, N.W'_pass_inl, wireLetter_car Y b]
  cases b
  · show (S.W (1 % period)).pass s = _
    rw [← S.W_mod C finite 1]
    exact congrArg (fun P => CodeFamily.Carrier.pass P s) (chargedDCarrier_dletter_false_one S C finite).symm
  · show (S.W (Charged.KeptGrade.last period).1).pass s = _
    rw [show (Charged.KeptGrade.last period).1 = period - 1 from
      (keptGrade_wire_val (period := period) true).trans (Charged.negOne_val period)]
    exact congrArg (fun P => CodeFamily.Carrier.pass P s) (chargedDCarrier_dletter_false_negOne S).symm

/-- **An old code passes the extra word of a list of letters of the cell as it passes the word of its base letters**,
on the coordinates of the base word, by successive passages through the letters. -/
theorem oldPass_wireWord : ∀ (l : List Bool) (s : Bool),
    reindexCarrierPassage (wireWordEquiv Y N R' X E l).symm
        ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).pass (Sum.inl s)) =
      (wordCar (PcY) (wireWord l)).pass s
  | [], _ => rfl
  | false :: l, s => by
    have ih := oldPass_wireWord l s
    have hb := cellWireCarrier_pass_old Y N R' X E false s
    show reindexCarrierPassage ((X.cellWireCoord R' E false).symm.prodCongr (wireWordEquiv Y N R' X E l).symm)
        (successiveCarrierPassage
          ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E false)).pass (Sum.inl s))
          ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).pass (Sum.inl s))) =
      successiveCarrierPassage (((PcY) (Sum.inl (wireLetter false))).pass s) ((wordCar (PcY) (wireWord l)).pass s)
    rw [← successiveCarrierPassage_reindexCarrier, ih]
    exact congrArg (fun p => successiveCarrierPassage p _) hb
  | true :: l, s => by
    have ih := oldPass_wireWord l s
    have hb := cellWireCarrier_pass_old Y N R' X E true s
    show reindexCarrierPassage ((X.cellWireCoord R' E true).symm.prodCongr (wireWordEquiv Y N R' X E l).symm)
        (successiveCarrierPassage
          ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass (Sum.inl s))
          ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).pass (Sum.inl s))) =
      successiveCarrierPassage (((PcY) (Sum.inl (wireLetter true))).pass s) ((wordCar (PcY) (wireWord l)).pass s)
    rw [← successiveCarrierPassage_reindexCarrier, ih]
    exact congrArg (fun p => successiveCarrierPassage p _) hb

/-- The passage of an old code through the carrier of a word, read on the coordinates of an equal word. -/
theorem reindexCarrierPassage_cast_wordCar {w w' : Word (ShoreCharged ⊕ Bool)} (h : w' = w) (s : Bool) :
    reindexCarrierPassage (Equiv.cast (congrArg (wordTy (YB)) h)) ((wordCar (PcY) w).pass s) =
      (wordCar (PcY) w').pass s := by
  subst h
  ext ⟨a, x⟩ ⟨x', a'⟩
  rfl

/-- **The old codes pass the extra word of the cell as its base word** (Lemma 15.17): the relation `RelPassYOld` of the
adjoined frame at the carrier of the extra word of a list of letters, on the coordinates of the base word. -/
theorem relPassYOld_cell (l : List Bool) :
    FrameChain.RelPassYOld S.outer N.G N.mixed (PcY) (wireBase Y l)
      ((X.adjoinWireWordCarrier R' E false (l.map (X.cellWireLetter R' E))).ofEquiv (wireEquiv Y N R' X E l).symm) :=
  fun s => by
    show reindexCarrierPassage ((wireWordEquiv Y N R' X E l).trans
      (Equiv.cast (congrArg (wordTy (YB)) (wireBase_eq Y l).symm))).symm _ = _
    rw [Equiv.symm_trans, reindexCarrierPassage_trans, oldPass_wireWord Y N R' X E l s, Equiv.cast_symm]
    exact reindexCarrierPassage_cast_wordCar Y (wireBase_eq Y l) s

end RNatCell

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.FrobFusedFrame
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The fused datum with the wire of a shore adjoined at the Frobenius frame

Lemma 15.17 (the wire `V` of a shore and its dual; the pairs `V^v V`),
Lemma 15.19, Theorem 13.16 and Lemmas 13.19, 13.25, 13.27 and 13.28, Lemma 15.17.

The fused datum of charged data on a resolved frame with the wire of a shore adjoined, with its coupons read on the
flat words (`ResolvedChargedData.adjoinWireDatum`, `ResolvedChargedData.adjoinWire_flatRead`), is placed at the
Frobenius frame. At the Frobenius frame of codes placed by ranges (`CodeRanges`), the carrier of a letter of the datum
with the wire is
the tensor carrier of its charged letters (`adjoinWireLetterCarrier`), the passages of the datum are those of the merged
frame of the resolution through these carriers (`adjoinWire_wordPassage_tie`), its readers are those of the charged
letters at the wire letters and of the fused letters at the pairs (`adjoinWireLineReaders`, `adjoinWireMergedTies`),
and the frame parts of Lemma 15.19 hold at its member frame (`CodeRanges.adjoinWire_frobFrameParts`) when the readers
of the two wire letters are actual (`CodeRanges.ChargedReaderActual`).

At the new codes of Theorem 13.16 placed on the local palette, with the readers of the wire letters those of the support
pair at the points of the old codes (`FrobNewCodes.wireReadAt`), the reader of a wire letter is actual when the
coaction of the support reader at its letter is (`chargedReaderActual_of_coaction`), and then the frame parts hold at
the fused record of the family with the wire of a shore adjoined (`FrobNewCodes.Placement.adjoinWire_frameParts`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct isometry_submatrix)
open PlanarCounting.Statement (ExactFieldPresentation)


/-! ## The frame parts at the Frobenius frame -/

section FrobFrame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record


without_info_trees
open scoped Notation.Lp

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.cwi

without_info_trees
variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

/-- The passages of the regular frame through the charged letters, cabled over a word, are the passage through the
carrier of the word. -/
theorem wordC_frobChargedWordCarrier {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    (V W : ℕ → F.Carrier (Fin qP)) {Cd : F.Coords} {k : ℕ} (R : Cd.FrameResolution k) :
    ∀ w : List (Fin (Charged.dLetters period)),
      wordC (fun b => R.carrierPass (frobChargedCarrier period V W (Charged.chargeOf period b))) w =
        R.carrierPass (frobChargedWordCarrier period V W w)
  | [] => (FrobCodeFamily.Coords.FrameResolution.carrierPass_unitC R).symm
  | a :: w => (wordC_cons_successive _ a w).trans
      ((congrArg (successiveCarrierPassage (R.carrierPass (frobChargedCarrier period V W (Charged.chargeOf period a))))
        (wordC_frobChargedWordCarrier V W R w)).trans
        (FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor R _ _).symm)

namespace ResolvedChargedData

without_info_trees
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool)

/-- The charged letters of a letter of the datum with the wire have charge `±1`: the wire letter `l(s, −e)`, its dual
and the pairs of the fused letters. -/
theorem adjoinWirePairOf_kept (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) :
    ∀ b ∈ X.adjoinWirePairOf E s a, Charged.IsKeptD period b := by
  refine Fin.cases ?_ (fun a' => Fin.cases ?_ (fun j => ?_) a') a
  · intro b hb
    obtain rfl : b = Charged.dletter period s (ExpansionTable.pairDegV period s) := List.mem_singleton.mp hb
    exact Charged.isKeptD_pairDegV period s
  · intro b hb
    obtain rfl : b = Charged.ddual period (Charged.dletter period s (ExpansionTable.pairDegV period
        s)) := List.mem_singleton.mp hb
    exact Charged.isKeptD_ddual (Charged.isKeptD_pairDegV period s)
  · intro b hb
    exact X.pairOf_kept j b hb

/-- **The carrier of a letter of the datum with the wire** (Lemma 13.19): the tensor carrier of its
charged letters, read
on its coordinates. -/
def adjoinWireLetterCarrier (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) :
    F.Carrier (Fin ((X.adjoinWireDatum E s).letterDim a)) :=
  (frobChargedWordCarrier period V W (X.adjoinWirePairOf E s a)).ofEquiv (X.adjoinWireCoord E s a)

/-- **The carrier of a word of letters of the datum with the wire**: the tensor of the carriers of its letters. -/
def adjoinWireWordCarrier :
    (w : List (Fin (X.adjoinWireDatum E s).letters)) → F.Carrier (WordIdx (X.adjoinWireDatum E s).letterDim w)
  | [] => FrobCodeFamily.Carrier.unitC F
  | a :: w => (X.adjoinWireLetterCarrier R E s a).tensor (adjoinWireWordCarrier w)

/-- The passage of the charged datum through a letter is the passage of the regular frame through the carrier of the
one-letter word, read on the coordinates of the letter. -/
theorem single_letterPassage_tie (x : Fin X.base.letters) (y'' : Fin qP) (r r' : Fin k) (y : Fin qP) :
    X.L.complexEmbedding (X.base.passage x (y'', r) (r', y)) =
      R.carrierPass ((frobChargedWordCarrier period V W [x]).ofEquiv (Equiv.prodPUnit (Fin qP)).symm)
        (y'', r) (r', y) := by
  refine (X.emb_passage_eq x y'' r r' y).trans ?_
  have h1 := congrFun (congrFun (wordC_frobChargedWordCarrier V W R [x]) ((y'', ()), r)) (r', (y, ()))
  refine ((ChargedInputData.wordC_singleton
    (fun b => R.carrierPass (frobChargedCarrier period V W (Charged.chargeOf period b))) x y'' r r' y).symm.trans
      h1).trans ?_
  exact (congrFun (congrFun (FrobCodeFamily.Coords.FrameResolution.carrierPass_ofEquiv R
    (Equiv.prodPUnit (Fin qP)).symm (frobChargedWordCarrier period V W [x])) (y'', r)) (r', y)).symm

/-- **The passage of the datum with the wire through a letter is the passage of the regular frame through its
carrier** (Lemma 13.19). -/
theorem adjoinWire_letterPassage_tie (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2))
    (y'' : Fin ((X.adjoinWireDatum E s).letterDim a)) (r r' : Fin k) (y : Fin ((X.adjoinWireDatum E s).letterDim a)) :
    X.L.complexEmbedding ((X.adjoinWireDatum E s).passage a (y'', r) (r', y)) =
      R.carrierPass (X.adjoinWireLetterCarrier R E s a) (y'', r) (r', y) := by
  cases a using Fin.cases with
  | zero =>
    exact X.single_letterPassage_tie R (Charged.dletter period s (ExpansionTable.pairDegV period s)) y'' r r' y
  | succ b =>
    cases b using Fin.cases with
    | zero =>
      exact X.single_letterPassage_tie R (X.base.dual (Charged.dletter period s (ExpansionTable.pairDegV period s)))
        y'' r r' y
    | succ j => exact X.frob_letterPassage_tie R E j y'' r r' y

/-- The passages of the regular frame through the letters, cabled over a word, are the passage through the carrier of
the word. -/
theorem wordC_adjoinWireWordCarrier : ∀ w : List (Fin (X.adjoinWireDatum E s).letters),
    wordC (fun a => R.carrierPass (X.adjoinWireLetterCarrier R E s a)) w =
      R.carrierPass (X.adjoinWireWordCarrier R E s w)
  | [] => (FrobCodeFamily.Coords.FrameResolution.carrierPass_unitC R).symm
  | a :: w => (wordC_cons_successive _ a w).trans
    ((congrArg (successiveCarrierPassage (R.carrierPass (X.adjoinWireLetterCarrier R E s a)))
      (wordC_adjoinWireWordCarrier w)).trans
      (FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor R (X.adjoinWireLetterCarrier R E s a)
        (X.adjoinWireWordCarrier R E s w)).symm)

without_info_trees
variable (n : ℕ) (cin cout : Fin n → List (Fin (X.adjoinWireDatum E s).letters))
  (cp : ∀ j, Matrix (WordIdx (X.adjoinWireDatum E s).letterDim (cout j))
    (WordIdx (X.adjoinWireDatum E s).letterDim (cin j)) X.L.K)

without_info_trees
local notation "Dc" => RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp

/-- **The passage of the datum with the wire with other coupons through a word is the passage of the merged frame
through the carrier of the word** (Lemma 13.19: successive passages). -/
theorem wireCoupons_wordPassage_tie (laws : (Dc).Laws) (u : List (Fin (Dc).letters)) (y'' : WordIdx (Dc).letterDim u)
    (r r' : Fin k) (y : WordIdx (Dc).letterDim u) :
    X.L.complexEmbedding ((wordPassage ((Dc).refPassage laws) u).c (y'', r) (r', y)) =
      (R.carrierPassageFull (X.adjoinWireWordCarrier R E s u)).pass (y'', r) (r', y) := by
  rw [wordPassage_c, wordC_map]
  have e : (fun a => (((Dc).refPassage laws a).c).map X.L.complexEmbedding) =
      fun a => R.carrierPass (X.adjoinWireLetterCarrier R E s a) := by
    funext a
    ext ⟨y₁, r₁⟩ ⟨r₂, y₂⟩
    exact X.adjoinWire_letterPassage_tie R E s a y₁ r₁ r₂ y₂
  exact (congrFun (congrFun (congrArg (fun c => wordC c u) e) (y'', r)) (r', y)).trans
    (congrFun (congrFun (X.wordC_adjoinWireWordCarrier R E s u) (y'', r)) (r', y))

/-- **The passage of the datum with the wire through a word is the passage of the merged frame through the carrier of
the word** (Lemma 13.19: successive passages). -/
theorem adjoinWire_wordPassage_tie (laws : (X.adjoinWireDatum E s).Laws)
    (u : List (Fin (X.adjoinWireDatum E s).letters)) (y'' : WordIdx (X.adjoinWireDatum E s).letterDim u) (r r' : Fin k)
    (y : WordIdx (X.adjoinWireDatum E s).letterDim u) :
    X.L.complexEmbedding ((wordPassage ((X.adjoinWireDatum E s).refPassage laws) u).c (y'', r) (r', y)) =
      (R.carrierPassageFull (X.adjoinWireWordCarrier R E s u)).pass (y'', r) (r', y) :=
  X.wireCoupons_wordPassage_tie R E s
    (X.adjoinWireDatum E s).coupons (X.adjoinWireDatum E s).couponIn (X.adjoinWireDatum E s).couponOut
    (X.adjoinWireDatum E s).coupon laws u y'' r r' y

without_info_trees
variable (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (rdW : ∀ c : Fin (2 * period), R.toMergedFrameFull.ReadAt (letterSort c) (pts c))

/-- **The reader of a charged letter on the lines of the merged frame** (Lemma 15.17): the projection of a point on the
line carrying the point, and zero on the other lines. -/
def chargedLineReader (rdr : ∀ c, ResolvedReader (pts c) (Fin qP))
    (rdW : ∀ c : Fin (2 * period), R.toMergedFrameFull.ReadAt (letterSort c) (pts c)) (c : Fin (2 * period))
    (line : R.toMergedFrameFull.P) : Matrix (Fin qP) (Fin qP) ℂ :=
  ∑ x, if line = (rdW c).line x then (rdr c).proj x else 0

/-- **The readers of the letters of the datum with the wire on the lines of the merged frame**: those of the charged
letters at the wire letters, those of the fused letters at the pairs. -/
def adjoinWireLineReaders : ∀ a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2), R.toMergedFrameFull.P →
    Matrix (Fin ((X.adjoinWireDatum E s).letterDim a)) (Fin ((X.adjoinWireDatum E s).letterDim a)) ℂ :=
  fun a => Fin.cases (motive := fun a => R.toMergedFrameFull.P →
      Matrix (Fin ((X.adjoinWireDatum E s).letterDim a)) (Fin ((X.adjoinWireDatum E s).letterDim a)) ℂ)
    (chargedLineReader R rdr rdW (Charged.chargeOf period (Charged.dletter period s (ExpansionTable.pairDegV period
        s))))
    (fun b => Fin.cases (motive := fun b => R.toMergedFrameFull.P →
        Matrix (Fin ((X.adjoinWireDatum E s).letterDim b.succ)) (Fin ((X.adjoinWireDatum E s).letterDim b.succ)) ℂ)
      (chargedLineReader R rdr rdW (Charged.chargeOf period (X.base.dual (Charged.dletter period s
          (ExpansionTable.pairDegV period s)))))
      (fun j => X.fusedLineReaders R E rd j) b) a

/-- **The reader of a charged letter is the merge of the lines carrying the points** (Lemmas 15.17 and 13.19). -/
theorem base_reader_tie (x : Fin X.base.letters) (i : Fin (X.base.slots (X.base.letterSort x))) (k' k'' : Fin k)
    (y' y : Fin qP) :
    X.L.complexEmbedding (X.base.reader x i (k', y') (k'', y)) =
      ∑ c, R.toMergedFrameFull.z c (R.toMergedFrameFull.place (letterSort (Charged.chargeOf period x)) i) k' k'' *
        chargedLineReader R rdr rdW (Charged.chargeOf period x) c y' y := by
  refine ((X.hf _ (X.complexData.reader_mem x i (k', y') (k'', y))).trans (actionReader_apply _ _ _ _ _)).trans ?_
  refine Eq.trans ?_ (sum_mul_lineReaders (fun c => R.toMergedFrameFull.z c
    (R.toMergedFrameFull.place (letterSort (Charged.chargeOf period x)) i) k' k'')
    (rdW (Charged.chargeOf period x)).line (fun x' => (rdr (Charged.chargeOf period x)).proj x') y' y).symm
  refine Finset.sum_congr rfl fun x' _ => congrArg₂ (· * ·) ?_ rfl
  exact (congrArg (fun M => M k' k'') ((rdW (Charged.chargeOf period x)).join i x')).symm

/-- **The ties of the datum with the wire with other coupons with the merged frame of the
resolution** (Theorem 13.16 and
Lemmas 13.19, 15.17 and 15.19): the unit, the product and the root of the charged datum, the readers of the charged
letters
at the wire letters and of the fused letters at the pairs. -/
theorem wireCouponsMergedTies :
    MergedTies (Dc) R.toMergedFrameFull
      (mergedSlotPlace (Dc) R.toMergedFrameFull) (X.adjoinWireLineReaders R E s rd rdW) X.h where
  unit r := (X.unitVecC_eq r).symm.trans (congrFun R.toMergedFrame.unit_eq r)
  mul r r₁ r₂ := X.emb_mul_eq r r₁ r₂
  root i := X.hf _ (X.complexData.root_mem i)
  reader a i k' y' k'' y := by
    cases a using Fin.cases with
    | zero =>
      have hj : mergedSlotPlace (Dc) R.toMergedFrameFull
          ((Dc).globalSlot ⟨(Dc).letterSort 0, i⟩) =
            R.toMergedFrameFull.place (letterSort (Charged.chargeOf period (Charged.dletter period s
                (ExpansionTable.pairDegV period s))))
              i :=
        mergedSlotPlace_globalSlot _ _ _ _
      refine (X.base_reader_tie R rdW (Charged.dletter period s (ExpansionTable.pairDegV period s)) i k' k'' y'.1
        y.1).trans ?_
      rw [← hj]
      rfl
    | succ b =>
      cases b using Fin.cases with
      | zero =>
        have hj : mergedSlotPlace (Dc) R.toMergedFrameFull
            ((Dc).globalSlot ⟨(Dc).letterSort (Fin.succ 0), i⟩) =
              R.toMergedFrameFull.place
                (letterSort (Charged.chargeOf period (X.base.dual (Charged.dletter period s (ExpansionTable.pairDegV
                    period s))))) i :=
          mergedSlotPlace_globalSlot _ _ _ _
        refine (X.base_reader_tie R rdW (X.base.dual (Charged.dletter period s (ExpansionTable.pairDegV period
            s))) i k' k'' y'.1 y.1).trans ?_
        rw [← hj]
        rfl
      | succ j => exact (X.fusedMergedTies R E rd).reader j i k' y' k'' y

/-- **The slot action of the datum with the wire with other coupons is the slot action of the merged frame**
(Lemma 13.27). -/
theorem wireCouponsMergedActionTie :
    MergedActionTie (Dc) R.toMergedFrameFull
      (mergedSlotPlace (Dc) R.toMergedFrameFull) :=
  mergedActionTie_of (Dc) R.toMergedFrameFull fun g r r' =>
    X.hf _ (X.complexData.slotAction_mem g r r')

end ResolvedChargedData

end FrobFrame

section FrobFrameParts

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame
open SymPlGH.Record.Direct (emptyChart isometry_submatrix)
open scoped Kronecker


without_info_trees
open scoped Notation.Lp

without_info_trees
open scoped Notation.cw_2

without_info_trees
open scoped Notation.cwi_2

without_info_trees
variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

namespace CodeRanges

without_info_trees
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin qP)}
  (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k) {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool) (Cp : FramedCyclicPresentation D period) (positive : 0 < qP)
  (n : ℕ) (cin cout : Fin n → List (Fin (X.adjoinWireDatum E s).letters))
  (cp : ∀ j, Matrix (WordIdx (X.adjoinWireDatum E s).letterDim (cout j))
    (WordIdx (X.adjoinWireDatum E s).letterDim (cin j)) X.L.K)

without_info_trees
local notation "Dc" => RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp

include full Cp positive in
/-- **The passage of a code through a letter of the datum with the wire with other coupons is a
member** at the chart of the code and the
chart of the letter: the passage through its charged letters (`chargedWordPass_mem`), read on its coordinates. -/
theorem wireCouponsLetterPass_mem (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) (t : σ) :
    (X.adjoinWireLetterCarrier R E s a).pass t ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb t)) (shores (cw (X.adjoinWirePairOf E s a))))
      (Fin.append (shores (cw (X.adjoinWirePairOf E s a))) (shores (Cr.amb t)))
      (Fin.append (currents (Cr.amb t)) (currents (cw (X.adjoinWirePairOf E s a))))
      (Fin.append (currents (cw (X.adjoinWirePairOf E s a))) (currents (Cr.amb t)))
      (orderedProductChart (Cr.codeChart t)
        (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s) a))
      (orderedProductChart
        (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s) a)
        (Cr.codeChart t)) := by
  let : Fintype (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (X.adjoinWirePairOf E s a)) :=
    wordIdxFintype _ _
  have r := (Lp).currentCodeMapBank_recastCuts
    (Cr.chargedWordPass_mem full Cp positive t (X.adjoinWirePairOf E s a) (X.adjoinWirePairOf_kept R E s a))
    rfl rfl rfl rfl rfl rfl ((Equiv.refl _).prodCongr (X.adjoinWireCoord E s a))
    ((X.adjoinWireCoord E s a).prodCongr (Equiv.refl _))
    (A' := orderedProductChart (Cr.codeChart t)
      (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s) a))
    (B' := orderedProductChart
      (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s) a)
      (Cr.codeChart t)) (by ext z ⟨x, y⟩; rfl) (by ext z ⟨y, x⟩; rfl)
  exact r

/-- **The member frame at the datum with the wire** (Lemmas 13.28 and 15.7 and Section 14): the codes at their range
charts, every letter on the typed word of its charged letters at the pin chart read on its coordinates, and the full
frame at the chart of the ambient word of the frame word. -/
abbrev adjoinWireFramePlacement :
    LinePlacement (X.adjoinWireDatum E s) (Sigma.fst : F.LineP → σ) Cd.frameCode.H (Rp := Lp) :=
  Cr.framePlacement (X.adjoinWireDatum E s) full ew Cd (fun a => cw (X.adjoinWirePairOf E s a))
    (LegsX.groupChart D (X.adjoinWireDatum E s) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (LegsX.groupChart_iso D (X.adjoinWireDatum E s) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (LegsX.groupChart_typed D (X.adjoinWireDatum E s) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (fun a => one_mem_bank_pinChart (thetaData Cp positive) _
      ((X.adjoinWireCoord E s a).trans (cwi (X.adjoinWirePairOf E s a)).symm))

without_info_trees
open scoped Notation.WFP

without_info_trees
open scoped Notation.slotW

without_info_trees
open scoped Notation.typedW

without_info_trees
open scoped Notation.injW

without_info_trees
open scoped Notation.WMMz

/-- **The member frame at the datum with the wire with other coupons** (Lemma 17.24): that of the datum with the wire
(`adjoinWireFramePlacement`), which does not involve the coupons. -/
abbrev wireCouponsFramePlacement :
    LinePlacement (Dc) (Sigma.fst : F.LineP → σ) Cd.frameCode.H (Rp := Lp) :=
  Cr.framePlacement (Dc) full ew Cd (fun a => cw (X.adjoinWirePairOf E s a))
    (LegsX.groupChart D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (LegsX.groupChart_iso D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (LegsX.groupChart_typed D (Dc) (X.adjoinWirePairOf E s) (X.adjoinWireCoord E s))
    (fun a => one_mem_bank_pinChart (thetaData Cp positive) _
      ((X.adjoinWireCoord E s a).trans (cwi (X.adjoinWirePairOf E s a)).symm))

without_info_trees
open scoped Notation.WFPc

without_info_trees
open scoped Notation.slotC

without_info_trees
open scoped Notation.typedC

without_info_trees
open scoped Notation.injC

without_info_trees
open scoped Notation.WMMc

set_option maxHeartbeats 400000 in
/-- **The passage of a code through a word of letters of the datum with the wire with other coupons is a
member** at the member frame
(Lemma 13.19: successive passages through the letters). -/
theorem wireCoupons_wordPass_mem (w : List (Fin (Dc).letters)) (t : σ) :
    (X.adjoinWireWordCarrier R E s w).pass t ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb t)) (shores ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w))))
      (Fin.append (shores ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w))) (shores (Cr.amb t)))
      (Fin.append (currents (Cr.amb t))
        (currents ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w))))
      (Fin.append (currents ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w)))
        (currents (Cr.amb t)))
      (orderedProductChart (Cr.codeChart t)
        ((WFPc).lettersWordChart R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem w))
      (orderedProductChart ((WFPc).lettersWordChart R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem w)
        (Cr.codeChart t)) := by
  refine LinePlacement.lettersWordPass (D := Dc) R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem (WFPc)
    (fun a s' => (X.adjoinWireLetterCarrier R E s a).pass s')
    (fun a s' => Cr.wireCouponsLetterPass_mem full Cd R X E s Cp positive n cin cout cp a s')
    (fun w s' => (X.adjoinWireWordCarrier R E s w).pass s') ?_ ?_ w t
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl

/-- The passage of the lines of a sort through the carrier of a word, on the line coordinates, is the passage of the
code of the sort, at the datum with the wire with other coupons. -/
theorem wireCoupons_objPassAt (w : List (Fin (Dc).letters)) (t : σ) :
    (WFPc).objPassAt (R.carrierPassageFull (X.adjoinWireWordCarrier R E s w)).linePass t =
      (X.adjoinWireWordCarrier R E s w).pass t := by
  ext ⟨y', g'⟩ ⟨g, y⟩
  exact (X.adjoinWireWordCarrier R E s w).linePassage_mk t y' g' g y

set_option maxHeartbeats 800000 in
/-- **The passages of the frame through the words of letters of the datum with the wire with other coupons are
members** (the field
`passF`): the cable of the carrier of the word over the frame word (`cable_mem`). -/
theorem wireCoupons_passF (w : List (Fin (Dc).letters)) :
    (R.carrierPassageFull (X.adjoinWireWordCarrier R E s w)).framePass ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (WFPc).frameWord)
        (shores ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w))))
      (Fin.append (shores ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w)))
        (shores (WFPc).frameWord))
      (Fin.append (currents (WFPc).frameWord)
        (currents ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w))))
      (Fin.append (currents ((WFPc).placement.realization.realize ((WMMc).toPhysical.lettersWord w)))
        (currents (WFPc).frameWord))
      (orderedProductChart (WFPc).frameChart
        ((WFPc).lettersWordChart R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem w))
      (orderedProductChart ((WFPc).lettersWordChart R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem w)
        (WFPc).frameChart) := by
  have h := Cr.cable_mem full ew ((WFPc).lettersWordChart_iso R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem w)
    ((WFPc).lettersWordChart_wire R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem w)
    (X.adjoinWireWordCarrier R E s w)
    (fun t => Cr.wireCoupons_wordPass_mem full ew Cd R X E s Cp positive n cin cout cp w t)
    Cd.frameWord
  exact h

variable (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

/-- **The coupons of the datum with the wire with other coupons are zero or members** at its member frame (the field
`hcoupon`) when they are zero or read on the flat words (Theorem 15.22). -/
theorem wireCoupons_coupon (hfr : X.WireCouponsRead E s n cin cout cp) (kk : Fin (Dc).signature.coupons) :
    (WFPc).ZeroMem ((WMMc).toPhysical.physWord (.word ((Dc).signature.input kk)) ())
      ((WMMc).toPhysical.physWord (.word ((Dc).signature.output kk)) ())
      (((WMMc).toPhysical.opening (.word ((Dc).signature.output kk)) ())ᴴ *
        (WMMc).toPhysical.withSpectators (s := .word ((Dc).signature.input kk))
          (t := .word ((Dc).signature.output kk)) (P := 0)
          (σ := Attach.sorts (WMMc).toPhysical (s := .word ((Dc).signature.input kk)) ())
          (σ' := Attach.sorts (WMMc).toPhysical (s := .word ((Dc).signature.output kk)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => ((Dc).signatureMat kk).map X.L.complexEmbedding) *
        (WMMc).toPhysical.opening (.word ((Dc).signature.input kk)) ()) := by
  rcases hfr kk with h0 | ⟨M, hPM, hM⟩
  · exact Or.inl (mergedCoupon_zero (Dc) R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem kk h0)
  · exact Or.inr (LegsX.mergedBankMem_of_flat D (Dc) (X.adjoinWirePairOf E s)
      (X.adjoinWireCoord E s) R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem (WFPc).placement (fun _ => rfl)
      (fun _ => HEq.rfl) Cp positive kk hPM hM)

variable (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (rdW : ∀ c : Fin (2 * period), R.toMergedFrameFull.ReadAt (letterSort c) (pts c))

/-- **The coaction of a reader of the points of a code on a charged letter is actual** at the codes placed by ranges
(Lemma 15.17: the reader and its adjoint are actual): the coaction of the projections `ρ` at the points of the code
of the sort `t` is a member from the pin chart of the letter `x` to the chart of the code and the pin chart. -/
def LetterCoactionActual (t : σ) (x : Fin (Charged.dLetters period)) (ρ : (F.code t).H → Matrix (Fin qP) (Fin qP) ℂ) :
    Prop :=
  (fun (cy : (F.code t).H × Fin qP) y => ρ cy.1 cy.2 y) ∈ (Lp).currentCodeMapBank
    (shores (cw [x])) (Fin.append (shores (Cr.amb t)) (shores (cw [x])))
    (currents (cw [x])) (Fin.append (currents (Cr.amb t)) (currents (cw [x])))
    ((chargedWordChart D period [x]).submatrix id (Equiv.prodPUnit (Fin qP)).symm)
    (orderedProductChart (Cr.codeChart t)
      ((chargedWordChart D period [x]).submatrix id (Equiv.prodPUnit (Fin qP)).symm))

without_info_trees
variable (rdr) in
/-- **The reader of a charged letter is actual** at the codes placed by ranges (Lemma 15.17): the coaction of its
reader on the lines of the merged frame at the points of the code of its sort. -/
def ChargedReaderActual (x : Fin (Charged.dLetters period)) : Prop :=
  Cr.LetterCoactionActual (letterSort (Charged.chargeOf period x)) x fun y =>
    ResolvedChargedData.chargedLineReader R rdr rdW (Charged.chargeOf period x)
      (⟨letterSort (Charged.chargeOf period x), y⟩ : F.LineP)

end CodeRanges

end FrobFrameParts

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame

without_info_trees
variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

/-- **The merges at the points of the old code of a charged letter** in the merged frame with the uncut slot states. -/
abbrev wireReadAt (c : Fin (2 * period)) : R'.toMergedFrameFull.ReadAt (N.letterSort c) (N.points R' c) :=
  R'.copyPointsReadAtFull (N.letterSort c) (N.letter_isCopy c)

/-- **The reader of a charged letter on the line of a point of its old code** is the projection of the reader of the
support pair at the point. -/
theorem chargedLineReader_letterSort (c : Fin (2 * period)) (y : (N.family.code (N.letterSort c)).H) :
    ResolvedChargedData.chargedLineReader R' (N.readers R') (N.wireReadAt R') c
      (⟨N.letterSort c, y⟩ : N.family.LineP) = (S.rd c).proj y := by
  refine (Finset.sum_eq_single y (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun e => hx (eq_of_heq (Sigma.mk.inj e).2).symm)
  · exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

namespace Placement

without_info_trees
variable {N} (Np : N.Placement) {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The reader of a charged letter is actual** (Lemma 15.17) when the coaction of the reader of
the support pair at the
letter is: on the line of a point of its old code the reader is the projection of the support reader at the point. -/
theorem chargedReaderActual_of_coaction (x : Fin (Charged.dLetters period))
    (hx : (Np.familyRanges xfer roots C conj keep).LetterCoactionActual (N.letterSort (Charged.chargeOf period x)) x
      (S.rd (Charged.chargeOf period x)).proj) :
    (Np.familyRanges xfer roots C conj keep).ChargedReaderActual Cd R' (N.readers R') (N.wireReadAt R') x :=
  (congrArg ((Np.familyRanges xfer roots C conj keep).LetterCoactionActual (N.letterSort (Charged.chargeOf period x)) x)
    (funext fun y => N.chargedLineReader_letterSort R' (Charged.chargeOf period x) y)).mpr hx

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.OuterPaletteFrame
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPassages
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Fine.OpenedFrameActual
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Even.Direct.Even.EvenRouteBankFrame
public import SymPlGH.Problem.Marked.MarkedFiniteProjectionTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The base letters of the shores and their actual opened maps (Section 15 and Theorem 15.11)

Section 15 (the opening `F = F_K` is the joint old opening of Theorem 15.11; a supported actual map is the
restriction of an actual map to the ranges of actual orthogonal projections at its two ends; the actual opened maps are
composites of openings of actual maps of the palette natural for the passages of the reference), Theorem 15.11 (the
passages of the outer codes through the charged carriers and the fine carriers), Theorem 13.16 and
Lemmas 13.19 and 13.28.

The letters from which the objects of the two shores are cut are carriers of the outer codes of two kinds:

* a *charged base letter* (`ChargedBase`) is a carrier equal to the charged carrier of a grade `n` of a shore, `W n` on
  the left and `V n` on the right (Section 15); it is placed on one pin of its shore at the current of its grade
  (`ChargedBase.word`), and the passages of the outer codes through it are members (`ChargedBase.pass_mem`: the charged
  passages of the fine palette at the grade, transferred);
* a *fine base letter* (`FineBase`) is a carrier placed on the pin of a charged base letter through an isometry natural
  for the codes whose identity at the restricted chart is a member (Theorem 15.11: `D_L` in `A_L` through `J_L`); the
  passages of the codes through it are the restrictions of those through its host, members by the projection rule
  (`FineBase.pass_mem`).

For families `cb` of charged and `fb` of fine base letters, the outer codes with these letters are palette frame data
with scalars of the field (`baseFrameData`) whose passages are members (`baseFrameData_slotPasses`), hence a frame bank
(`baseFrameBank`) and, at every slot resolution with a component passing the letters, the actual class of the opened
words in the base letters (`baseAct`, with finitely many rays: `baseAct_finite`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **The charged carrier of a grade of a shore** (for Lemma 15.17): `W n` on the left, `V n` on the right. -/
def ChargedSupportInputs.gradeCarrier : Bool → ℕ → S.outer.Carrier (Fin q)
  | false, n => S.W n
  | true, n => S.V n

variable (D period) in
/-- **The current of the charged carrier of a grade of a shore**: `n` on the left, `−n` on the right. -/
def baseCurrent : Bool → ℕ → (FramedCyclicPresentation.localPalette D period).PortCurrent
  | false, n => PlacedMaskedHadamardForm.leftCyclicCharge (FramedCyclicPresentation.localPalette D period) n
  | true, n => PlacedMaskedHadamardForm.rightCyclicCharge (FramedCyclicPresentation.localPalette D period) n

/-- **A charged base letter** (Section 15 and Theorem 15.11): a carrier of the outer codes equal to the charged carrier
of a grade of a shore. -/
structure ChargedBase where
  shore : Bool
  grade : ℕ
  car : S.outer.Carrier (Fin q)
  eq : car = S.gradeCarrier shore grade

variable {S}

/-- **The word of a charged base letter**: one pin of its shore at the current of its grade. -/
abbrev ChargedBase.word (c : ChargedBase S) : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  .letter (c.shore, baseCurrent D period c.shore c.grade)

section Reduce

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
  (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder)

/-- The current of the left letter of `P_L^n`, reduced, is the current of grade `n` of the left shore. -/
theorem reduce_up_nat (n : ℕ) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.leftCyclicCharge X.palette n) = baseCurrent D period false n := by
  simp only [reduceCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, baseCurrent, map_zero, map_natCast]

/-- The current of the left letter of `Q_L^((N − 1) n)`, reduced, is the current of grade `n` of the left shore. -/
theorem reduce_leftDown_nat (n : ℕ) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.rightCyclicCharge X.palette.transpose ((period - 1) * n)).swap =
      baseCurrent D period false n := by
  change ((ZMod.castHom hl (ZMod (FramedCyclicPresentation.localPalette D period).leftOrder)
      (-(((period - 1) * n : ℕ) : ZMod X.palette.leftOrder))),
    ZMod.castHom hr (ZMod (FramedCyclicPresentation.localPalette D period).rightOrder) (0 : ZMod X.palette.rightOrder)) =
    (((n : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).leftOrder), 0)
  rw [map_zero, map_neg, map_natCast,
    natCast_eq_castHom_natCast (localPalette_leftOrder_dvd D period) ((period - 1) * n), Nat.cast_mul,
    natCast_pred_eq_neg_one, neg_one_mul, map_neg, neg_neg, map_natCast]

/-- The current of the right letter of `P_R^n`, reduced, is the current of grade `n` of the right shore. -/
theorem reduce_down_nat (n : ℕ) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.rightCyclicCharge X.palette n) = baseCurrent D period true n := by
  simp only [reduceCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, baseCurrent, map_zero, map_neg, map_natCast]

/-- The current of the right letter of `Q_R^((N − 1) n)`, reduced, is the current of grade `n` of the right shore. -/
theorem reduce_rightUp_nat (n : ℕ) :
    reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
        (PlacedMaskedHadamardForm.leftCyclicCharge X.palette.transpose ((period - 1) * n)).swap =
      baseCurrent D period true n := by
  change (ZMod.castHom hl (ZMod (FramedCyclicPresentation.localPalette D period).leftOrder) (0 : ZMod X.palette.leftOrder),
    ZMod.castHom hr (ZMod (FramedCyclicPresentation.localPalette D period).rightOrder)
      ((((period - 1) * n : ℕ) : ZMod X.palette.rightOrder))) =
    (0, -((n : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder))
  rw [map_zero, map_natCast,
    natCast_eq_castHom_natCast (localPalette_rightOrder_dvd D period) ((period - 1) * n), Nat.cast_mul,
    natCast_pred_eq_neg_one, neg_one_mul, map_neg, map_natCast]

end Reduce

/-- **A fine base letter** (Section 15 and Theorem 15.11): a carrier of the outer codes placed on the pin of a charged
base letter through an isometry natural for the codes, whose identity at the restricted chart is a member. -/
structure FineBase (S : ChargedSupportInputs D period pair) where
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  host : ChargedBase S
  car : S.outer.Carrier Y
  J : Matrix (Fin q) Y ℂ
  iso : Jᴴ * J = 1
  wire : (1 : Matrix Y Y ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores host.word) (shores host.word) (currents host.word) (currents host.word)
    (wordPinChart host.word * J) (wordPinChart host.word * J)
  hom : Carrier.Hom car host.car J

attribute [instance] FineBase.fin FineBase.dec

/-- The passages of a carrier mapped isometrically into another one are the restrictions of the passages there. -/
theorem pass_eq_restrict_of_hom {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X Y : Type} [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {Q : F.Carrier X} {J : Matrix X Y ℂ}
    (iso : Jᴴ * J = 1) (h : Carrier.Hom P Q J) (s : σ) :
    P.pass s = restrictBetweenCurrentCharts J J (Q.pass s) := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  have hb : passageBlock (P.pass s) a b = passageBlock (restrictBetweenCurrentCharts J J (Q.pass s)) a b := by
    rw [Fine.passageBlock_restrict, Matrix.mul_assoc, h s a b, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  exact congrFun (congrFun hb y) y'

section Passages

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)

include xfer in
/-- **The passage of an outer code through a charged base letter is a member** (Section 15): the left carrier `W n`
is passed by `P_L^n` and `Q_L^((N−1) n)`, the right carrier `V n` by `P_R^n` and `Q_R^((N−1) n)`, members of the fine
palette at the charge of the grade, transferred to the local palette. -/
theorem ChargedBase.pass_mem (c : ChargedBase S) (s : Bool) :
    c.car.pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (shores c.word))
      (Fin.append (shores c.word) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (currents c.word))
      (Fin.append (currents c.word) (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (wordPinChart c.word))
      (orderedProductChart (wordPinChart c.word) (outerCodeChart S.charts s)) := by
  obtain ⟨sh, n, car, rfl⟩ := c
  cases sh <;> cases s
  · show (S.W n).pass false ∈ _
    rw [(S.passW n).2]
    exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm ((period - 1) * n)).2.2.1 (reduce_append_zero_left hl hr (reduce_leftDown_nat hl hr n))
      (reduce_append_zero_right hl hr (reduce_leftDown_nat hl hr n))
  · show (S.W n).pass true ∈ _
    rw [(S.passW n).1]
    exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm n).2.1 (reduce_append_zero_left hl hr (reduce_up_nat hl hr n))
      (reduce_append_zero_right hl hr (reduce_up_nat hl hr n))
  · show (S.V n).pass false ∈ _
    rw [(S.passV n).2]
    exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm ((period - 1) * n)).2.2.2 (reduce_append_zero_left hl hr (reduce_rightUp_nat hl hr n))
      (reduce_append_zero_right hl hr (reduce_rightUp_nat hl hr n))
  · show (S.V n).pass true ∈ _
    rw [(S.passV n).1]
    exact fineToLocal_currents xfer (X.chargeCarrierPassages S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm n).1 (reduce_append_zero_left hl hr (reduce_down_nat hl hr n))
      (reduce_append_zero_right hl hr (reduce_down_nat hl hr n))

/-- The range projection of the isometry of a fine base letter is a member at the pin chart of its host. -/
theorem FineBase.proj_mem (f : FineBase S) :
    f.J * f.Jᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores f.host.word) (shores f.host.word) (currents f.host.word) (currents f.host.word)
      (wordPinChart f.host.word) (wordPinChart f.host.word) := by
  have h := ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rechart
    (wordPinChart f.host.word) (wordPinChart f.host.word) f.J f.J 1).mp f.wire
  rwa [Matrix.mul_one] at h

include xfer in
/-- **The passage of an outer code through a fine base letter is a member** (Theorem 15.11 and
Lemma 15.16): the restriction
of its passage through the host by the isometry of the letter, whose range projection is a member. -/
theorem FineBase.pass_mem (f : FineBase S) (s : Bool) :
    f.car.pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (shores f.host.word))
      (Fin.append (shores f.host.word) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (currents f.host.word))
      (Fin.append (currents f.host.word) (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (wordPinChart f.host.word * f.J))
      (orderedProductChart (wordPinChart f.host.word * f.J) (outerCodeChart S.charts s)) := by
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
    (outerCodeChart_iso S.charts s) (wordPinChart_iso f.host.word) f.J (f.host.car.pass s)
    (outerCode_wire xfer S.charts s) f.proj_mem (f.host.pass_mem xfer s)
  rw [pass_eq_restrict_of_hom f.iso f.hom s]
  exact h

end Passages

section Frame

variable (A : Type) {B : Type} (cb : A → ChargedBase S) (fb : B → FineBase S)

/-- The coordinates of the base letters. -/
def baseY : A ⊕ B → Type
  | .inl _ => Fin q
  | .inr b => (fb b).Y

/-- The base fibres are finite. -/
instance baseY.instFintype : ∀ x, Fintype (baseY A fb x)
  | .inl _ => inferInstanceAs (Fintype (Fin q))
  | .inr b => (fb b).fin

/-- The base fibres have decidable equality. -/
instance baseY.instDecidableEq : ∀ x, DecidableEq (baseY A fb x)
  | .inl _ => inferInstanceAs (DecidableEq (Fin q))
  | .inr b => (fb b).dec

variable {A}

/-- The carriers of the base letters. -/
def baseCar : ∀ x : A ⊕ B, S.outer.Carrier (baseY A fb x)
  | .inl a => (cb a).car
  | .inr b => (fb b).car

/-- The words of the base letters: a fine letter sits on the pin of its host. -/
def baseWord : A ⊕ B → Word (Letter (FramedCyclicPresentation.localPalette D period))
  | .inl a => (cb a).word
  | .inr b => (fb b).host.word

/-- The charts of the base letters: the pin chart, restricted by the isometry for a fine letter. -/
def baseChart : ∀ x : A ⊕ B, Matrix (Fin (len (baseWord cb fb x)) → Fin q ⊕ Fin q) (baseY A fb x) ℂ
  | .inl a => wordPinChart (cb a).word
  | .inr b => wordPinChart (fb b).host.word * (fb b).J

/-- Every base chart is an isometry. -/
theorem baseChart_iso : ∀ x : A ⊕ B, (baseChart cb fb x)ᴴ * baseChart cb fb x = 1
  | .inl a => wordPinChart_iso (cb a).word
  | .inr b => by
    change (wordPinChart (fb b).host.word * (fb b).J)ᴴ * (wordPinChart (fb b).host.word * (fb b).J) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordPinChart (fb b).host.word)ᴴ,
      wordPinChart_iso, Matrix.one_mul, (fb b).iso]

/-- The identity of every base word is in the current code map bank. -/
theorem baseChart_wire (C : FramedCyclicPresentation D period) (positive : 0 < q) :
    ∀ x : A ⊕ B, (1 : Matrix (baseY A fb x) (baseY A fb x) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (baseWord cb fb x))
        (shores (baseWord cb fb x)) (currents (baseWord cb fb x)) (currents (baseWord cb fb x))
        (baseChart cb fb x) (baseChart cb fb x)
  | .inl a => by
    have h := one_mem_bank_pinChart (thetaData C positive) (cb a).word (Equiv.refl _)
    rw [Equiv.coe_refl, Matrix.submatrix_id_id] at h
    exact h
  | .inr b => (fb b).wire

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The outer codes with the base letters on the local palette** (Section 15 and Theorem 15.11): the outer codes on
one pin of their shore at their class charts, the base letters on the pins of their shores. -/
def baseFrameData : Fine.PaletteFrameData (FramedCyclicPresentation.localPalette D period) S.outer (baseY A fb) where
  codeWord := outerCodeWord D period
  codeChart := outerCodeChart S.charts
  codeIso := outerCodeChart_iso S.charts
  codeWire := outerCode_wire xfer S.charts
  letterWord := baseWord cb fb
  letterChart := baseChart cb fb
  letterIso := baseChart_iso cb fb
  letterWire := baseChart_wire cb fb C positive
  emptyWire := local_emptyWire xfer S.charts roots C conj keep

include xfer in
/-- **The passages of the outer codes through the base letters are members** (Theorem 15.11). -/
theorem baseFrameData_slotPasses :
    (baseFrameData cb fb xfer C positive conj keep roots).SlotPassesBank (baseCar cb fb)
  | .inl a, s => (cb a).pass_mem xfer s
  | .inr b, s => (fb b).pass_mem xfer s

/-- **The bank of the opened base letters** (Section 15 and Lemma 13.28): at any sort of slots of the outer codes, the
frame matrices on `Tup ⊗ Y_u` realized on the palette with scalars of the field, a frame bank for the base carriers. -/
def baseFrameBank (finite : C.HasFiniteRawType) {n : ℕ} (sort : Fin (n + 2) → Bool) :
    Fine.FrameBank (sort := sort) (Y := baseY A fb) (baseCar cb fb) :=
  (baseFrameData cb fb xfer C positive conj keep roots).bankFrameBank sort (fun h => local_adjoint C conj keep h)
    (baseFrameData_slotPasses cb fb xfer C positive conj keep roots)
    ((baseFrameData cb fb xfer C positive conj keep roots).raysFinite sort
      (fun word => C.finite_markedRays_of_rawType finite word))

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : S.outer.SlotResolution sort k) {r : ℕ}
  {V : Matrix (Fin k) (Fin r) ℂ} (hV : Fine.CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (passL : ∀ x, Fine.CPass R V (baseCar cb fb x))

/-- **The actual class of the opened words in the base letters** (Section 15 and Lemmas 13.28 and 13.19): at a slot
resolution of the outer codes and a component passing the base letters, the opened maps between words in the base
letters whose transport to the openings of the word carriers is the compression of a member of the bank. -/
abbrev baseAct (finite : C.HasFiniteRawType) :=
  Fine.frameAct R hV hp (baseCar cb fb) (Fine.passesCarrier_word R hV hp (baseCar cb fb) passL)
    (baseFrameBank cb fb xfer C positive conj keep roots finite sort)

/-- The base action has finitely many rays. -/
theorem baseAct_finite (finite : C.HasFiniteRawType) :
    Chains.ActualFiniteRays (baseAct cb fb xfer C positive conj keep roots R hV hp passL finite) :=
  Fine.frameAct_finite R hV hp _ _ _

end Frame

end SymPlGH.Evaluation.Odd.Record

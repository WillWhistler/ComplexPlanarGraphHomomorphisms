module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBank
public import SymPlGH.Evaluation.Odd.Record.Even.EvenPortNest
public import SymPlGH.Evaluation.Odd.Record.CompileGood

/-!
# A bank of the probe rows of the expressions whose coupons lie in a class

The probe rows of the expressions of a record datum whose coupons all satisfy a predicate `P` (`Bend.CouponsIn P`)
at bounded input words may lie in one finite bank (`ProbeRowBankIn`) even when the probe rows of all expressions do not
(Section 14.10, 'The table'). Such a bank gives the bank of the levels of every word subdivision whose gates and inner
map have their coupons in the class (`PortNest.stripBank_of_bankIn`).

A record datum with its coupons replaced (`RecordDatum.recoupon`) has the same letters, frame, readers, laws, Morita
lines and lines with multiplicities (`MoritaLines.recoupon`, `MultLines.recoupon`). On the expressions whose coupons
keep their matrices, the consistent labels and the probe rows are the same (`consistentNode_recoupon_iff`,
`prow_recoupon`), so a bank of the probe rows of the recouponed datum is a bank of the probe rows of these expressions
(`probeRowBankIn_of_recoupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The restricted bank -/

/-- **A bank of the probe rows of the expressions with coupons in `P`** at the input words of length at most `N`: a
finite family of nonzero probe rows, each at one input word, one left output block and one output column, whose lines
contain the probe row of every expression with coupons in `P` and an input word of length at most `N`, at every
consistent labelling, twist, output selected word of line letters and output column. -/
def ProbeRowBankIn {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (N : ℕ)
    (P : Fin R.signature.coupons → Prop) : Prop :=
  ∃ (nb : ℕ) (brep : Fin nb → M.PRow) (bword : Fin nb → List (Fin R.letters)) (bleft bcol : Fin nb → Fin M.blocks),
    (∀ r, brep r ≠ 0) ∧
    (∀ r (p : Σ u : List (Fin R.letters), M.BasisIdx u) (o q : M.UnitIdx), brep r p o q ≠ 0 →
      p.1 = bword r ∧ o.1 = bleft r ∧ q.1 = bcol r) ∧
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      u.length ≤ N → Bend.CouponsIn P e → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R)
      (ev : sv.letters = v), (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP brep (ML.prow e ℓ h sv ev c)

/-- The coupons of an expression in a class lie in every larger class. -/
theorem couponsIn_of_imp {n : ℕ} {S : CouponSignature n} {P P' : Fin S.coupons → Prop} (hP : ∀ k, P k → P' k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Bend.CouponsIn P e → Bend.CouponsIn P' e
  | _, _, .coupon k, h => hP k h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp f g, h => ⟨couponsIn_of_imp hP f h.1, couponsIn_of_imp hP g h.2⟩
  | _, _, .tensor f g, h => ⟨couponsIn_of_imp hP f h.1, couponsIn_of_imp hP g h.2⟩

/-- A bank of the probe rows of the expressions with coupons in a class is one for every smaller class. -/
theorem probeRowBankIn_of_imp {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {N : ℕ}
    {P P' : Fin R.signature.coupons → Prop} (hP : ∀ k, P' k → P k) (h : ProbeRowBankIn ML N P) :
    ProbeRowBankIn ML N P' := by
  obtain ⟨nb, brep, bword, bleft, bcol, hne, hsupp, hbank⟩ := h
  exact ⟨nb, brep, bword, bleft, bcol, hne, hsupp, fun e ℓ hu he => hbank e ℓ hu (couponsIn_of_imp hP e he)⟩

namespace PortNest

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {α π : Type}

/-- **The nested word subdivision has its coupons in a class** when its gates and its inner map do. -/
theorem couponsIn_nestStrip (far dualL : α → π → Fin R.letters) (nextPort : α → π → π)
    {portW : π → List (Fin R.letters)}
    (gate : ∀ (a : α) (Q : π), Expr R.signature (portW Q) ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])))
    {P : Fin R.signature.coupons → Prop} (hgate : ∀ a Q, Bend.CouponsIn P (gate a Q)) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R.letters)} (C : Expr R.signature (portW (innerPort nextPort W Q)) Y),
      Bend.CouponsIn P C → Bend.CouponsIn P (nestStrip far dualL nextPort gate W Q C)
  | [], _, _, _, hC => hC
  | a :: W, Q, _, C, hC =>
      ⟨hgate a Q, trivial, couponsIn_nestStrip far dualL nextPort gate hgate W (nextPort a Q) C hC, trivial⟩

/-- **The bank of the levels from a bank of the probe rows of the expressions with coupons in a class**: as `stripBank_of_bank`, for the word subdivisions whose gates and inner map have their coupons in the
class. -/
theorem stripBank_of_bankIn (far dualL : α → π → Fin R.letters) (nextPort : α → π → π)
    {portW : π → List (Fin R.letters)}
    (gate : ∀ (a : α) (Q : π), Expr R.signature (portW Q) ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])))
    (ML : MultLines M hsize) (Pt : ProbeTables M hsize Λ val) {P : Fin R.signature.coupons → Prop}
    (hgate : ∀ a Q, Bend.CouponsIn P (gate a Q)) (K : ℕ) (portOK : List α → π → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → (portW Q).length ≤ K →
      portOK W (nextPort a Q) ∧ (portW (nextPort a Q)).length ≤ K)
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      u.length ≤ K + 2 → Bend.CouponsIn P e → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R)
      (ev : sv.letters = v), (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP Pt.rep (ML.prow e ℓ h sv ev c)) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R.letters)} (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms R.readerCount C), Bend.CouponsIn P C → portOK W Q → (portW Q).length ≤ K →
      StripBank far dualL nextPort gate ML Pt W Q C ℓC
  | [], _, _, _, _, _, _, _ => trivial
  | a :: W, Q, _, C, ℓC, hC, hOK, hQ => by
      have hQ' := (hport a W Q hOK hQ).2
      have hN := couponsIn_nestStrip far dualL nextPort gate hgate W (nextPort a Q) C hC
      refine ⟨fun ℓ hc _ => ⟨fun h sv ev hl c => hbank _ ℓ (by omega)
          (couponsIn_nestStrip far dualL nextPort gate hgate (a :: W) Q C hC) hc h sv ev hl c,
        fun sv ev hl c => hbank _ ℓ.2.2 ?_ ⟨trivial, hN, trivial⟩ hc.2.1 1 sv ev hl c,
        fun sv ev hl c => hbank _ ℓ.2.2.2.2 ?_ ⟨hN, trivial⟩ hc.2.1.2.1 1 sv ev hl c⟩,
        stripBank_of_bankIn far dualL nextPort gate ML Pt hgate K portOK hport hbank W (nextPort a Q) C ℓC hC
          (hport a W Q hOK hQ).1 hQ'⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp only [List.length_append, List.length_singleton]
        omega

end PortNest

/-! ## Replacing the coupons of a datum -/

namespace RecordDatum

variable (R)

/-- **The datum with its coupons replaced**: the same letters, frame, readers, coupon words, cups and caps. -/
abbrev recoupon (c' : (k : Fin R.coupons) →
    Matrix (WordIdx R.letterDim (R.couponOut k)) (WordIdx R.letterDim (R.couponIn k)) L.K) : RecordDatum L :=
  { R with coupon := c' }

variable {R}
variable {c' : (k : Fin R.coupons) →
    Matrix (WordIdx R.letterDim (R.couponOut k)) (WordIdx R.letterDim (R.couponIn k)) L.K}

/-- The laws of the datum hold for the datum with its coupons replaced: they do not read the coupons. -/
theorem laws_recoupon (laws : R.Laws) : (R.recoupon c').Laws := by
  cases laws
  constructor <;> assumption

/-- The coupon types whose matrices are kept: every coupon of the datum with its old matrix, every cup and cap. -/
def KeepsCoupon (c' : (k : Fin R.coupons) →
    Matrix (WordIdx R.letterDim (R.couponOut k)) (WordIdx R.letterDim (R.couponIn k)) L.K)
    (k : Fin R.signature.coupons) : Prop :=
  ∀ h : k.val < R.coupons, c' ⟨k.val, h⟩ = R.coupon ⟨k.val, h⟩

theorem signatureMat_recoupon {k : Fin R.signature.coupons} (hk : KeepsCoupon c' k) :
    (R.recoupon c').signatureMat k = R.signatureMat k := by
  unfold signatureMat
  by_cases h : k.val < R.coupons
  · simp only [dite_eq_left h]
    congr 2
    exact hk h
  · simp only [dite_eq_right h]
    rfl

theorem term_recoupon {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (he : Bend.CouponsIn (KeepsCoupon c') e) :
    (R.recoupon c').termOf (laws_recoupon (c' := c') laws) e ℓ = R.termOf laws e ℓ := by
  show Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) (R.recoupon c').signatureMat R.resolution
    R.readerCount R.wordReader e ℓ = Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
    R.resolution R.readerCount R.wordReader e ℓ
  induction e with
  | coupon k =>
      simp only [Expr.term, Expr.refValue]
      rw [signatureMat_recoupon he]
      rfl
  | id w => rfl
  | read a => rfl
  | comp f g ihf ihg =>
      simp only [Expr.term]
      rw [ihf ℓ.2.1 he.1, ihg ℓ.2.2 he.2]
  | tensor f g ihf ihg =>
      simp only [Expr.term]
      rw [ihf ℓ.2.1 he.1, ihg ℓ.2.2 he.2]

theorem naturalCoupon_recoupon_iff {k : Fin R.signature.coupons} (hk : KeepsCoupon c' k) :
    (R.recoupon c').NaturalCoupon (laws_recoupon (c' := c') laws) k ↔ R.NaturalCoupon laws k := by
  unfold NaturalCoupon
  rw [signatureMat_recoupon hk]
  exact Iff.rfl

theorem topLabel_recoupon {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : (R.recoupon c').topLabel e ℓ = R.topLabel e ℓ := by
  cases e <;> rfl

theorem consistentNode_recoupon_iff {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (he : Bend.CouponsIn (KeepsCoupon c') e) :
    (R.recoupon c').ConsistentNode (laws_recoupon (c' := c') laws) e ℓ ↔ R.ConsistentNode laws e ℓ := by
  induction e with
  | coupon k =>
      simp only [ConsistentNode]
      rw [naturalCoupon_recoupon_iff he]
  | id w => exact Iff.rfl
  | read a => exact Iff.rfl
  | comp f g ihf ihg =>
      simp only [ConsistentNode]
      rw [ihf ℓ.2.1 he.1, ihg ℓ.2.2 he.2]
      refine and_congr Iff.rfl (and_congr Iff.rfl (Eq.to_iff ?_))
      rw [← topLabel_recoupon (c' := c') f ℓ.2.1, ← topLabel_recoupon (c' := c') g ℓ.2.2]
  | tensor f g ihf ihg =>
      simp only [ConsistentNode]
      rw [ihf ℓ.2.1 he.1, ihg ℓ.2.2 he.2]
      refine and_congr Iff.rfl (and_congr Iff.rfl (Eq.to_iff ?_))
      rw [← topLabel_recoupon (c' := c') f ℓ.2.1, ← topLabel_recoupon (c' := c') g ℓ.2.2]

end RecordDatum

namespace MoritaLines

variable {c' : (k : Fin R.coupons) →
    Matrix (WordIdx R.letterDim (R.couponOut k)) (WordIdx R.letterDim (R.couponIn k)) L.K}

/-- **The Morita lines of a datum are Morita lines of the datum with its coupons replaced**: they do not read the
coupons. -/
def recoupon (M : MoritaLines R laws) : MoritaLines (R.recoupon c') (RecordDatum.laws_recoupon laws) where
  blocks := M.blocks
  size := M.size
  unit := M.unit
  unit_mul := M.unit_mul
  unit_star := M.unit_star
  unit_sum := M.unit_sum
  coord := M.coord
  expand := M.expand
  coord_unit := M.coord_unit
  unit_ne := M.unit_ne
  size_pos := M.size_pos
  unit_inner := M.unit_inner
  mult := M.mult
  isLine := M.isLine
  line_partial := M.line_partial
  line_rankOne := M.line_rankOne
  line := M.line
  line_reader := M.line_reader
  line_left := M.line_left
  line_right := M.line_right
  line_orthonormal := M.line_orthonormal
  reader_expand := M.reader_expand

end MoritaLines

namespace MultLines

variable {c' : (k : Fin R.coupons) →
    Matrix (WordIdx R.letterDim (R.couponOut k)) (WordIdx R.letterDim (R.couponIn k)) L.K}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}

set_option smartUnfolding false in
/-- **The lines with multiplicities of a datum are those of the datum with its coupons replaced.** -/
def recoupon (ML : MultLines M hsize) : MultLines (M.recoupon (c' := c')) hsize where
  norm := ML.norm
  norm_ne := ML.norm_ne
  line_sel := ML.line_sel
  line_orth_pair := ML.line_orth_pair
  line_orth := ML.line_orth
  sel_expand := ML.sel_expand
  line_left := ML.line_left
  line_right := ML.line_right

set_option smartUnfolding false in
/-- **The probe rows of an expression whose coupons keep their matrices are the same in the datum with its coupons
replaced.** -/
theorem prow_recoupon (ML : MultLines M hsize) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (he : Bend.CouponsIn (RecordDatum.KeepsCoupon c') e) (h : R.Perms)
    (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) :
    (ML.recoupon (c' := c')).prow e ℓ h sv ev c = ML.prow e ℓ h sv ev c := by
  have ht := RecordDatum.term_recoupon (laws := laws) e ℓ he
  unfold prow trow RecordDatum.unitOf
  simp only [ht]
  rfl

end MultLines

set_option smartUnfolding false in
/-- **A bank of the probe rows of the datum with its coupons replaced is a bank of the probe rows of the expressions
whose coupons keep their matrices.** -/
theorem probeRowBankIn_of_recoupon {c' : (k : Fin R.coupons) →
    Matrix (WordIdx R.letterDim (R.couponOut k)) (WordIdx R.letterDim (R.couponIn k)) L.K}
    {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {N : ℕ}
    (hB : ProbeRowBank (ML.recoupon (c' := c')) N) : ProbeRowBankIn ML N (RecordDatum.KeepsCoupon c') := by
  obtain ⟨nb, brep, bword, bleft, bcol, hne, hsupp, hbank⟩ := hB
  refine ⟨nb, brep, bword, bleft, bcol, hne, hsupp, fun e ℓ hu he hc h sv ev hl c => ?_⟩
  have := hbank e ℓ hu ((RecordDatum.consistentNode_recoupon_iff e ℓ he).mpr hc) h sv ev hl c
  rwa [MultLines.prow_recoupon ML e ℓ he] at this

end SymPlGH.Evaluation.Odd.Record

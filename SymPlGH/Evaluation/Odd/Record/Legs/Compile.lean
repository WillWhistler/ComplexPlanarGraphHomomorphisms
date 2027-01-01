module

public import SymPlGH.Evaluation.Odd.Record.Legs.Datum
public import SymPlGH.Evaluation.Odd.Record.Legs.Trees
public import SymPlGH.Evaluation.Odd.Record.ReadShape

/-!
# The record compilation after the leg expansion

Lemma 15.18 (the expansions of Lemma 15.17 insert isometries and their adjoints on the legs, so the resulting closed
diagram `N` has the normalized value; a tree state without grows read at every letter, followed by a cap system).

For a record datum `R` (in the application the datum with the rotations of the charged datum) and an isometric
leg expansion `X` with non-empty words, a closed expression `e = A ; c` over `R` goes to the closed expression
`readAll (A') ; c'` over the datum with the rotations of the expanded datum (`RecordDatum.expandedRecord`), where
`A'` and `c'` are the leg expansions of `A` and `c` (`Legs.expandT`, coupons sent to the first copy of the expanded
coupons). It has the value of `e` (`value_expandedRecord`), and when `e` is a tree state without grows read at every
letter followed by a cap system, so is it (`readRecordShape_expandedRecord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Legs SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X Y : R.LegExpansion)
  (hd : ∀ a, R.dual (R.dual a) = a)

/-- The index of the first-copy expanded coupon of a coupon of the signature of `R` in the signature of the
datum with the rotations of the expanded datum. -/
def expandBendIdx (k : Fin R.signature.coupons) :
    Fin ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signature.coupons :=
  ⟨k.val, by
    show k.val < R.signature.coupons + R.signature.coupons + (R.signature.coupons + R.signature.coupons) +
      R.letters + R.letters
    omega⟩

theorem expandBendIdx_lt (k : Fin R.signature.coupons) :
    (expandBendIdx X Y hd k).val < ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).coupons := by
  show k.val < R.signature.coupons + R.signature.coupons + (R.signature.coupons + R.signature.coupons)
  omega

theorem expandBend_couponIn (k : Fin R.signature.coupons) :
    ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).couponIn ⟨k.val, expandBendIdx_lt X Y hd k⟩ =
      X.flat (R.signature.input k) := by
  have h : k.val < (R.expand X Y).coupons := expandIdx_lt X Y k
  simp only [bendDatum, h, dite_true]
  exact expand_couponIn X Y k

theorem expandBend_couponOut (k : Fin R.signature.coupons) :
    ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).couponOut ⟨k.val, expandBendIdx_lt X Y hd k⟩ =
      X.flat (R.signature.output k) := by
  have h : k.val < (R.expand X Y).coupons := expandIdx_lt X Y k
  simp only [bendDatum, h, dite_true]
  exact expand_couponOut X Y k

theorem expandBend_coupon_heq (k : Fin R.signature.coupons) :
    HEq (((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).coupon ⟨k.val, expandBendIdx_lt X Y hd k⟩)
      (X.couponMat k) :=
  ((R.expand X Y).bendDatum_coupon_heq_lt (expand_dual_dual X Y hd) ⟨k.val, expandBendIdx_lt X Y hd k⟩
    (expandIdx_lt X Y k)).trans (expand_coupon_heq X Y k)

/-- **The expansion of the signature of `R` into that of the datum with the rotations of the expanded datum.** -/
def expandBendSig : ExpandSig R.signature ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signature X.word where
  emb := expandBendIdx X Y hd
  emb_input k := (signature_input_lt (expandBendIdx X Y hd k) (expandBendIdx_lt X Y hd k)).trans
    (expandBend_couponIn X Y hd k)
  emb_output k := (signature_output_lt (expandBendIdx X Y hd k) (expandBendIdx_lt X Y hd k)).trans
    (expandBend_couponOut X Y hd k)

theorem expandBend_signatureMat (k : Fin R.signature.coupons)
    (y : WordIdx R.letterDim (((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signature.output
      ((expandBendSig X Y hd).emb k)))
    (x : WordIdx R.letterDim (((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signature.input
      ((expandBendSig X Y hd).emb k))) :
    ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat ((expandBendSig X Y hd).emb k) y x =
      (X.wordMap (R.signature.output k) * R.signatureMat k * (X.wordMap (R.signature.input k))ᵀ.map R.conj)
        (cast (congrArg (WordIdx R.letterDim) ((expandBendSig X Y hd).emb_output k)) y)
        (cast (congrArg (WordIdx R.letterDim) ((expandBendSig X Y hd).emb_input k)) x) := by
  refine (signatureMat_lt_apply (R := (R.expand X Y).bendDatum (expand_dual_dual X Y hd))
    (expandBendIdx X Y hd k) (expandBendIdx_lt X Y hd k) y x).trans ?_
  refine (entry_of_heq (expandBend_coupon_heq X Y hd k)
    (congrArg (WordIdx R.letterDim) (expandBend_couponOut X Y hd k))
    (congrArg (WordIdx R.letterDim) (expandBend_couponIn X Y hd k)) _ _).trans ?_
  congr 1 <;> exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

/-- **The record expression after the leg expansion** (Section 15): `A ; c` goes to `readAll (A') ; c'`. -/
def expandedRecord : Expr R.signature [] [] →
    Expr ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signature [] []
  | .comp A c => .comp (readAll (expandT (expandBendSig X Y hd) A)) (expandT (expandBendSig X Y hd) c)
  | e => expandT (expandBendSig X Y hd) e

theorem readLayerOf_closed {S : CouponSignature R.letters} {v : List (Fin R.letters)} (c : Expr S v []) :
    readLayerOf c = none := by
  cases h : readLayerOf c with
  | none => rfl
  | some L => exact absurd L.hw (by simp)

theorem expandT_comp_of_none {S S' : CouponSignature R.letters} {word : Fin R.letters → List (Fin R.letters)}
    (B : ExpandSig S S' word) {u v w : List (Fin R.letters)} (f : Expr S u v) (g : Expr S v w)
    (hg : readLayerOf g = none) : expandT B (.comp f g) = .comp (expandT B f) (expandT B g) := by
  rw [expandT, hg]

theorem expandedRecord_comp {m : List (Fin R.letters)} (A : Expr R.signature [] m) (c : Expr R.signature m []) :
    expandedRecord X Y hd (.comp A c) =
      .comp (readAll (expandT (expandBendSig X Y hd) A)) (expandT (expandBendSig X Y hd) c) := rfl

variable {X}

/-- **The record expression after the leg expansion has the value of the record expression** (Section 15). -/
theorem value_expandedRecord (hX : X.Isometric) {e : Expr R.signature [] []} (he : ReadRecordShape e) :
    Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
        (expandedRecord X Y hd e) () () = Expr.value R.letterDim R.signatureMat e () () := by
  have key : Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
      (expandT (expandBendSig X Y hd) e) () () = Expr.value R.letterDim R.signatureMat e () () := by
    have h := congrFun (congrFun (value_expandT X.word X.iso (expandBendSig X Y hd) R.conj hX R.signatureMat
      _ (expandBend_signatureMat X Y hd) e) ()) ()
    have e1 : (Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
        (expandT (expandBendSig X Y hd) e) * wordIso R.letterDim X.word X.iso []) () () =
        Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
          (expandT (expandBendSig X Y hd) e) () () := by
      show ∑ x : Unit, _ * (1 : Matrix Unit Unit L.K) x () = _
      rw [Fintype.sum_unique, Matrix.one_apply_eq, mul_one]
    have e2 : (wordIso R.letterDim X.word X.iso [] * Expr.value R.letterDim R.signatureMat e) () () =
        Expr.value R.letterDim R.signatureMat e () () := by
      show ∑ x : Unit, (1 : Matrix Unit Unit L.K) () x * _ = _
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_mul]
    rw [← e1, h, e2]
  obtain ⟨w, t, c, rfl, -, -⟩ := he
  rw [← key, expandedRecord_comp]
  erw [expandT_comp_of_none _ _ _ (readLayerOf_closed c)]
  change (Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
      (expandT (expandBendSig X Y hd) c) *
      Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
        (readAll (expandT (expandBendSig X Y hd) (readAll t)))) () () =
    (Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
      (expandT (expandBendSig X Y hd) c) *
      Expr.value R.letterDim ((R.expand X Y).bendDatum (expand_dual_dual X Y hd)).signatureMat
        (expandT (expandBendSig X Y hd) (readAll t))) () ()
  erw [value_readAll]
  rfl

/-- **The record expression after the leg expansion keeps the shape** of Lemma 15.18: a tree state without
grows read at every letter, followed by a cap system. -/
theorem readRecordShape_expandedRecord (hword : ∀ a, X.word a ≠ []) {e : Expr R.signature [] []}
    (he : ReadRecordShape e) : ReadRecordShape (expandedRecord X Y hd e) := by
  obtain ⟨w, t, c, rfl, ht, hc⟩ := he
  exact ⟨_, _, _, rfl, expandT_flat (expandBendSig X Y hd) hword (readAll_flat ht),
    expandT_capSystem (expandBendSig X Y hd) hc⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

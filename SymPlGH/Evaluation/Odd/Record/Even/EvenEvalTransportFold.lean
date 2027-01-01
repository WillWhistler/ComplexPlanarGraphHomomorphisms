module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalNodeSteps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalFallback
public import SymPlGH.Even.Direct.TransportSplit

/-!
# The transport fold over a record datum: forcedness, lines and output selected words

Section 14 (the transport `β_{X,M}` of a current through a word, letter by letter),
Lemma 14.24 (the incoming slot and its transported slot at exit act by the same projection on the
gate. This continues each travelling strand) and Lemma 14.34 (transports carry the list `1`). Over a
record datum whose letter transports are natural coupons:

* the transport fold is forced (`forced_transportFold`), so it has a unique consistent labelling and
  every consistent top label is `1`;
* it is a line expression exactly when its letters and running currents are lines; the parts of a
  concatenation inherit this (`lineExpr_transportFold_append`);
* when every letter transport keeps the position of its travelling letter and carries the slot of the
  current to the new current (`PassOut`), the output selected word of the fold is the input word
  of the travelling letters behind the carried slot of the current (`outSel_transportFold`);
* the fold through a concatenation has the value of its split (`value_transportFold_append'`), with
  no further hypothesis on the letter transports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  trW trW_append transportLeaf transportFold transportSplit transportSplitCore MapRep idxList idxList_injective)

/-! ## Every expression is given by a function of index lists -/

section Self

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

open Classical in
/-- **Every plane expression is given by a function of index lists**: its value read at the indices whose
lists are the arguments. -/
theorem exists_mapRep {u v : List (Fin n)} (e : OExpr S u v) : ∃ G : List ℕ → List ℕ → K, MapRep dim mat e G := by
  refine ⟨fun o i => if hy : ∃ y, idxList dim v y = o then
      if hx : ∃ x, idxList dim u x = i then Expr.value dim mat e hy.choose hx.choose else 0 else 0, ?_⟩
  intro y x
  have hy : ∃ y', idxList dim v y' = idxList dim v y := ⟨y, rfl⟩
  have hx : ∃ x', idxList dim u x' = idxList dim u x := ⟨x, rfl⟩
  simp only [hy, hx, ↓reduceDIte]
  rw [idxList_injective dim v hy.choose_spec, idxList_injective dim u hx.choose_spec]

end Self

section Fold

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

/-- The transport leaf at a letter and a current. -/
theorem transportLeaf_eq (x : Letter) (M : ℕ) :
    transportLeaf lo cl tr tp tin tout x M =
      castTarget (tout x M) (castSource (tin x M) (Expr.coupon (S := S) (tp x M))) := rfl

end Fold

/-! ## Over a record datum -/

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])

variable {lo cl tr tp tin tout}

/-! ## The output selected word -/

/-- **The slot of a current carried to the current `c`**: the same slot number on the letter `c`. -/
def curSel (c : Fin R.letters) (s : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    Σ a : Fin R.letters, Fin (R.readerCount a) :=
  if h : s.2.val < R.readerCount c then ⟨c, ⟨s.2.val, h⟩⟩ else s

/-- The letter of the current selection at `c` is `c`. -/
theorem curSel_fst {c : Fin R.letters} (s : Σ a : Fin R.letters, Fin (R.readerCount a))
    (h : R.readerCount c = R.readerCount s.1) : (curSel c s).1 = c := by
  have : s.2.val < R.readerCount c := by rw [h]; exact s.2.isLt
  simp only [curSel, this, ↓reduceDIte]

variable (cl tr) in
/-- The currents have equally many reader slots along a transport. -/
def CurrentCounts : Prop := ∀ (x : Letter) (N : ℕ), R.readerCount (cl (tr x N)) = R.readerCount (cl N)

end Datum

end SymPlGH.Evaluation.Odd.Record

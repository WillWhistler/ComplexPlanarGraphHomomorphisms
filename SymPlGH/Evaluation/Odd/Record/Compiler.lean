module

public import SymPlGH.Evaluation.Odd.Record.Datum
public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Evaluation.Odd.Skeleton

/-!
# The record of a connected input

Lemma 15.18 (from a connected input `G` with `n_E > 0` edges the record of Theorem 15.20 is
constructed in polynomial time, with `F(z) = ζ_α(t_final(z))` and
`Z(G) = q^{n_E/2} ∑_z F(z)`), Theorem 15.20, Lemma 15.7
(vertex expansion).

* `RecordDatum.signature`: the coupon types of the datum together with the cup and the cap of
  every letter, as one coupon signature for plane expressions.
* `RecordDatum.refPassage`, `regAlgebra`, `resolution`, `wordReader`: the passages, the regular
  summand, the resolutions `Π_g` and the readers of the datum in the form of `Expression.lean`.
* `RecordDatum.recordOf`: the record of a closed plane expression over the datum, at the
  labels of its reference tree (`Expr.record`).
* `RecordDatum.recordOf_sum`: its sum is the value of the expression (Section 15).
* `RecordCompilation`: the expanded closed diagram `N` of a connected input as a plane
  expression over the datum whose value is `q^{-n_E/2} Z(G)` (Lemma 15.18, first
  paragraph of the proof: vertex expansion and leg expansion). With it the record identity
  `Z(G) = q^{n_E/2} ∑_z F(z)` holds (`RecordCompilation.value_eq_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The coupon types of plane expressions over the datum: its coupons, then a cup and a cap
for every letter. -/
def signature : CouponSignature R.letters where
  coupons := R.coupons + R.letters + R.letters
  input := fun k =>
    if h : k.val < R.coupons then R.couponIn ⟨k.val, h⟩
    else if h' : k.val < R.coupons + R.letters then []
    else
      let a : Fin R.letters := ⟨k.val - R.coupons - R.letters, by omega⟩
      [R.dual a, a]
  output := fun k =>
    if h : k.val < R.coupons then R.couponOut ⟨k.val, h⟩
    else if h' : k.val < R.coupons + R.letters then
      let a : Fin R.letters := ⟨k.val - R.coupons, by omega⟩
      [a, R.dual a]
    else []

/-- The matrices of the coupon types of `signature`. -/
def signatureMat : ∀ k : Fin R.signature.coupons,
    Matrix (WordIdx R.letterDim (R.signature.output k)) (WordIdx R.letterDim (R.signature.input k)) L.K :=
  fun k =>
    if h : k.val < R.coupons then by
      have eIn : R.signature.input k = R.couponIn ⟨k.val, h⟩ := by simp [signature, h]
      have eOut : R.signature.output k = R.couponOut ⟨k.val, h⟩ := by simp [signature, h]
      rw [eIn, eOut]
      exact R.coupon ⟨k.val, h⟩
    else if h' : k.val < R.coupons + R.letters then by
      let a : Fin R.letters := ⟨k.val - R.coupons, by omega⟩
      have eIn : R.signature.input k = [] := by simp [signature, h, h']
      have eOut : R.signature.output k = [a, R.dual a] := by simp [signature, h, h', a]
      rw [eIn, eOut]
      exact R.cup a
    else by
      have hk : k.val < R.coupons + R.letters + R.letters := k.2
      let a : Fin R.letters := ⟨k.val - R.coupons - R.letters, by omega⟩
      have eIn : R.signature.input k = [R.dual a, a] := by simp [signature, h, h', a]
      have eOut : R.signature.output k = [] := by simp [signature, h, h']
      rw [eIn, eOut]
      exact R.cap a

/-- The passage of the datum through a letter, with its inverse the adjoint. -/
def refPassage (laws : R.Laws) (a : Fin R.letters) : RefPassage R.Reg (Fin (R.letterDim a)) L.K where
  c := R.passage a
  cinv := R.adj (R.passage a)
  c_cinv := laws.passage_unitary_right a
  cinv_c := laws.passage_unitary_left a

/-- The regular summand of the datum. -/
def regAlgebra (laws : R.Laws) : RegAlgebra R.Reg L.K where
  mul := R.mul
  unit := R.unit
  unit_mul := laws.unit_mul

/-- The resolution `Π_g = π_g^* π_g` of the outer bimodule Lemma 13.27. -/
def resolution (g : R.Perms) : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K :=
  R.adj (R.pi g) * R.pi g

/-- The readers on the coordinates of the one-letter word. -/
def wordReader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K :=
  (R.reader a i).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _))

/-- **The record of a closed plane expression over the datum** (for Lemma 15.18): at the labels of
the reference tree (a slot permutation on every edge, a slot at every reader), the term read
at the root `σ(h)` and the character `ζ_α`. -/
def recordOf (laws : R.Laws) (e : Expr R.signature [] [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) : L.K :=
  Expr.record (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat R.resolution
    R.readerCount R.wordReader R.comul R.root R.reading e ℓ

/-- **The record identity of the datum** (for Lemma 15.18): the record sums to the value. -/
theorem recordOf_sum (laws : R.Laws) (e : Expr R.signature [] []) :
    ∑ ℓ, R.recordOf laws e ℓ = Expr.value R.letterDim R.signatureMat e () () := by
  apply Expr.record_sum
  · exact laws.pi_complete
  · intro a
    have h := laws.reader_sum a
    ext ⟨u, y, _⟩ ⟨u', y', _⟩
    have := congrFun (congrFun h (u, y)) (u', y')
    simp only [Matrix.sum_apply] at this
    simp [wordReader, Matrix.sum_apply, this, Matrix.one_apply]
  · exact laws.special
  · exact laws.reading_root

end RecordDatum

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- The number of edges of a context. -/
def edgeCount {ι : D.presentation.field.K →ₐ[ℚ] L.K} (x : OddContext D period ι) : ℕ :=
  x.val.val.val.val.graph.val.edges.length

/-- **The expanded diagram of a connected input** (Lemma 15.7: the vertex expansion; Section 15: the leg
expansion): a closed plane expression over the
datum whose value is `q^{-n_E/2} Z(G)`, with `root` the fixed `√q` of `L`. -/
structure RecordCompilation (ι : D.presentation.field.K →ₐ[ℚ] L.K) (R : RecordDatum L)
    (root : L.K) where
  expr : OddContext D period ι → Expr R.signature [] []
  value_eq : ∀ x, oddValue ι x =
    root ^ edgeCount x * Expr.value R.letterDim R.signatureMat (expr x) () ()

namespace RecordCompilation

variable {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}

/-- **The record identity** `Z(G) = q^{n_E/2} ∑_z F(z)` (Lemma 15.18). -/
theorem value_eq_sum (C : RecordCompilation (period := period) ι R root) (laws : R.Laws)
    (x : OddContext D period ι) :
    oddValue ι x = root ^ edgeCount x * ∑ ℓ, R.recordOf laws (C.expr x) ℓ := by
  rw [C.value_eq x, R.recordOf_sum laws]

end RecordCompilation

end SymPlGH.Evaluation.Odd.Record

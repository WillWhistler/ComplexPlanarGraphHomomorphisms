module

public import SymPlGH.Even.Direct.CupSelLines
public import SymPlGH.Even.Direct.RailPassSel
public import SymPlGH.Even.Direct.TransportSelCoupon

/-!
# The cut cup is nonzero at every block, and spans the selected cup word

Lemmas 14.36 and 14.37 (the cup of `L` restricted to the pair `(b, c)` is a nonzero
multiple of an isomorphism, Lemma 13.11), Lemma 14.34 (a genuine cup intertwines `Θ_i` with its
mate, Lemma 13.23), with Lemmas 13.11 and 14.21 (a selected letter is a total line).

For a letter `y` read at the slot `i`, a cup `[] → [y, y']` and a cap `[y', y] → []` with the zigzag
`(1 ⊗ cap)(cup ⊗ 1) = 1` in their coordinates, and a left-linear selection `S` of the cup word agreeing on the cup with
the reader of `y` alone, the vector `m = S (1 ⊗ cup)(1)` is not killed by `z_b` at any left block `b` of the selected
piece `Θ_i F(Y_y)` (`MoritaLines.blockUnit_cutCup_ne_zero`): a line `x` of the piece at the left block `b` is
`x = e x = Θ_i x`, and through the zigzag `Θ_i x = (1 ⊗ cap)(Θ_i cup ⊗ x)`, whose block `b` part is
`(1 ⊗ cap)(e · S cup ⊗ x)`; `e` times any left multiple of `m` vanishes when `z_b m = 0`, `z_b` being central and
`e z_b = e`.

The reader of the first letter of a two-letter word is the sum of the selections at the slots of the second
(`RecordDatum.firstOn_readerAt_eq_sum`), so on a cup killed by the selections at two different slots (the diagonal law)
it is the selection at the matched slot (`RecordDatum.firstOn_mul_eq_selAt_mul`). Together with the range of a central
selected vector (`MultLines.exists_mul_eq_selAt_pair`) this gives the factorization of the selection of a cup word of
line letters through its cut cup (`MultLines.exists_cutCup_range`), the letter `y` meeting every block on the left.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

omit M in
/-- Left multiplication beside the identity of a word, entrywise. -/
theorem leftMulR_kron_mulVec_apply {W : Type} [Fintype W] [DecidableEq W] (z : R.Reg → L.K)
    (v : R.Reg × W → L.K) (r : R.Reg) (ω : W) :
    ((leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix W W L.K)) *ᵥ v) (r, ω) = ∑ q, R.leftMul z r q * v (q, ω) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

omit M in
/-- The reader of the first letter after a map beside the cup word, entrywise. -/
theorem firstOn_mul_one_kron_apply {y y' : Fin R.letters} (T : Matrix (R.Reg × Fin (R.letterDim y))
    (R.Reg × Fin (R.letterDim y)) L.K) (cupM : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim []) L.K)
    (v : R.Reg → L.K) (q : R.Reg) (a : Fin (R.letterDim y)) (w : WordIdx R.letterDim [y']) :
    ((firstOn T (WordIdx R.letterDim [y']) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) *ᵥ
        fun p : R.Reg × WordIdx R.letterDim [] => v p.1) (q, (a, w)) =
      ∑ t, ∑ a'', T (q, a) (t, a'') * cupM (a'', w) () * v t := by
  obtain ⟨w₁, ⟨⟩⟩ := w
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, firstOn, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_unique, Prod.mk.injEq, and_true, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  rw [Finset.sum_eq_single w₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp


/-- **The cut cup is nonzero at every left block of the selected letter** (Lemma 13.11; the zigzag
of the cup with a cap of
the word, read through the reader of `y` at `i`): if the selected piece `Θ_i F(Y_y)` has a line at a pair with left
block `b`, the vector at the unit of `S · (1 ⊗ cup)` is not killed by `z_b`, `S` any left-linear selection of the cup
word agreeing on the cup with the reader of `y` alone (`hS`). -/
theorem blockUnit_cutCup_ne_zero {y y' : Fin R.letters} (i : Fin (R.readerCount y))
    (cupM : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim []) L.K)
    (capM : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [y', y]) L.K)
    (hzig : ∀ a a' : Fin (R.letterDim y),
      ∑ w : Fin (R.letterDim y'), cupM (a, w, ()) () * capM () (w, a', ()) = if a = a' then 1 else 0)
    (S : Matrix (R.Reg × WordIdx R.letterDim [y, y']) (R.Reg × WordIdx R.letterDim [y, y']) L.K)
    (hSl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)))
    (hS : firstOn (R.readerAt y i) (WordIdx R.letterDim [y']) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM) =
      S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM))
    (b : Fin M.blocks) (hb : ∃ c, 0 < M.mult y i b c) :
    (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ
      ((S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) *ᵥ fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := hb
  have hXl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *
        (S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) =
      (S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) := by
    intro x
    rw [← Matrix.mul_assoc, hSl, Matrix.mul_assoc, Matrix.mul_assoc]
    first | refine congrArg (fun t => t * _) ?_ | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hread : R.readerAt y i = R.reader y i := by
    simp [RecordDatum.readerAt, i.isLt]
  set m := (S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) *ᵥ fun p : R.Reg × WordIdx R.letterDim [] => R.unit p.1
    with hm
  set e := M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩ with he
  set x := M.line y i b c ⟨0, hc⟩ ⟨0, M.size_pos b⟩ ⟨0, M.size_pos c⟩ with hxdef
  have hxr : R.reader y i *ᵥ x = x := M.line_reader y i b c _ _ _
  have hxl : R.actLeft y e x = x := by
    rw [hxdef, he, M.line_left]
    simp
  have hxn : R.inner x x = 1 := by
    rw [hxdef, M.line_orthonormal]
    simp
  -- `e` kills `m` after any left multiplication, `z_b` killing `m`
  have hkill : ∀ v : R.Reg → L.K, (leftMulR (R.regAlgebra laws) e ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ
        ((leftMulR (R.regAlgebra laws) v ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m) = 0 := by
    intro v
    have hez : R.prod e (M.blockUnit b) = e := by
      rw [he, M.unit_prod_blockUnit, ite_eq_left rfl]
    have hprod : R.prod e v = R.prod (R.prod e v) (M.blockUnit b) := by
      rw [R.prod_assoc laws, ← (M.blockUnit_central b).prod_comm, ← R.prod_assoc laws, hez]
    have hsplit : (leftMulR (R.regAlgebra laws) e ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *
        (leftMulR (R.regAlgebra laws) v ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) =
        (leftMulR (R.regAlgebra laws) (R.prod e v) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *
        (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← R.leftMulR_prod laws,
        ← R.leftMulR_prod laws, ← hprod]
    rw [Matrix.mulVec_mulVec, hsplit, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  -- the reader of `x` through the zigzag
  have hzx : ∀ q a, (R.reader y i *ᵥ x) (q, a) = ∑ a', ∑ w : Fin (R.letterDim y'), capM () (w, a', ()) *
      ((leftMulR (R.regAlgebra laws) (fun t => x (t, a')) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m) (q, (a, (w, ()))) := by
    intro q a
    calc (R.reader y i *ᵥ x) (q, a) = ∑ t, ∑ a'', R.reader y i (q, a) (t, a'') * x (t, a'') := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      _ = ∑ t, ∑ a'', ∑ a', ∑ w : Fin (R.letterDim y'),
            R.reader y i (q, a) (t, a'') * cupM (a'', w, ()) () * capM () (w, a', ()) * x (t, a') := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a'' _ => ?_
          have hz : x (t, a'') = ∑ a', (∑ w : Fin (R.letterDim y'), cupM (a'', w, ()) () * capM () (w, a', ())) *
              x (t, a') := by
            simp only [hzig, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [hz, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ a', ∑ w : Fin (R.letterDim y'), ∑ t, ∑ a'',
            R.reader y i (q, a) (t, a'') * cupM (a'', w, ()) () * capM () (w, a', ()) * x (t, a') :=
          RecordDatum.sum_four_comm _
      _ = ∑ a', ∑ w : Fin (R.letterDim y'), capM () (w, a', ()) *
            ∑ t, ∑ a'', R.reader y i (q, a) (t, a'') * cupM (a'', w, ()) () * x (t, a') := by
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a'' _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w _ => ?_
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          rw [← firstOn_mul_one_kron_apply (R.reader y i) cupM (fun t => x (t, a')) q a (w, ()), ← hread, hS]
          exact congrFun (MultLines.mulVec_eq_leftMul_unit _ hXl (fun t => x (t, a'))) (q, (a, (w, ())))
  have hx0 : x = 0 := by
    funext ⟨r, a⟩
    have h1 : x (r, a) = ∑ q, R.leftMul e r q * (R.reader y i *ᵥ x) (q, a) := by
      conv_lhs => rw [← hxl, ← hxr]
      rfl
    rw [h1, Pi.zero_apply]
    simp only [hzx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hk := congrFun (hkill (fun t => x (t, a'))) (r, (a, (w, ())))
    rw [leftMulR_kron_mulVec_apply, Pi.zero_apply] at hk
    calc ∑ q, R.leftMul e r q * (capM () (w, a', ()) *
          ((leftMulR (R.regAlgebra laws) (fun t => x (t, a')) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m) (q, (a, (w, ()))))
        = capM () (w, a', ()) * ∑ q, R.leftMul e r q *
          ((leftMulR (R.regAlgebra laws) (fun t => x (t, a')) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *ᵥ m) (q, (a, (w, ()))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = 0 := by rw [hk, mul_zero]
  rw [hx0] at hxn
  simp [RecordDatum.inner] at hxn

end MoritaLines

namespace RecordDatum

/-- The reader at the value of an index is the reader at the index. -/
theorem readerAt_val (a : Fin R.letters) (j : Fin (R.readerCount a)) : R.readerAt a j.val = R.reader a j := by
  simp [RecordDatum.readerAt, j.isLt]

/-- **The reader of the first letter of a two-letter word is the sum of the selections at the slots of the second.** -/
theorem firstOn_readerAt_eq_sum (laws : R.Laws) (y y' : Fin R.letters) (n : ℕ) :
    firstOn (R.readerAt y n) (WordIdx R.letterDim [y']) =
      ∑ j : Fin (R.readerCount y'), R.selAt laws [y, y'] (fun k => if k = 0 then n else j.val) := by
  have hsum : ∑ j : Fin (R.readerCount y'), R.readerAt y' j.val = 1 := by
    simp only [readerAt_val]
    exact laws.reader_sum y'
  simp only [SymPlGH.Record.Direct.selAt_pair laws y y', ite_true, one_ne_zero, ite_false]
  rw [← Matrix.mul_sum, ← RecordDatum.passOn_sum, ← RecordDatum.firstOn_sum, hsum, RecordDatum.firstOn_one,
    passOn_one, Matrix.mul_one]

/-- **The reader of the first letter on a map killed by the selections at the other slots of the second letter** is the
selection at the remaining slot (the diagonal law of a cup, Lemma 14.34). -/
theorem firstOn_mul_eq_selAt_mul (laws : R.Laws) {y y' : Fin R.letters} {W : Type}
    (U : Matrix (R.Reg × WordIdx R.letterDim [y, y']) W L.K) (n : ℕ) (j : Fin (R.readerCount y'))
    (hoff : ∀ j' : ℕ, j' ≠ j.val → R.selAt laws [y, y'] (fun k => if k = 0 then n else j') * U = 0) :
    firstOn (R.readerAt y n) (WordIdx R.letterDim [y']) * U =
      R.selAt laws [y, y'] (fun k => if k = 0 then n else j.val) * U := by
  rw [firstOn_readerAt_eq_sum laws y y' n, Matrix.sum_mul, Finset.sum_eq_single j]
  · intro j' _ hj'
    exact hoff j'.val fun h => hj' (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

end RecordDatum

namespace MoritaLines

variable (M : MoritaLines R laws)

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

include ML in
/-- **The cut cup spans the selected part of the cup word** (Lemmas 13.11, 14.36 and 14.37): for
line letters `y`, `y'` read at
the same slot `i`, the selected piece of `y` meeting every block on the left, a cup of the word passing the reference,
a cap of the reversed word with the zigzag, and the diagonal law of the cup (the selections at two different slots
kill it), the selection `Sel(i, i)` of the cup word factors through the cut cup: `Sel (1 ⊗ cup) Z₀ = Sel`. -/
theorem exists_cutCup_range {y y' : Fin R.letters} (hy : M.isLine y) (hy' : M.isLine y')
    (i : Fin (R.readerCount y)) (i' : Fin (R.readerCount y')) (hii : i'.val = i.val)
    (hrow : ∀ b, ∃ c, 0 < M.mult y i b c)
    (cupM : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim []) L.K)
    (hpass : SymPlGH.Record.Direct.PassesReference [] [y, y'] cupM)
    (capM : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [y', y]) L.K)
    (hzig : ∀ a a' : Fin (R.letterDim y),
      ∑ w : Fin (R.letterDim y'), cupM (a, w, ()) () * capM () (w, a', ()) = if a = a' then 1 else 0)
    (hdiag : ∀ j : ℕ, j ≠ i.val →
      R.selAt laws [y, y'] (fun k => if k = 0 then i.val else j) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM) = 0) :
    ∃ Z₀ : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [y, y']) L.K,
      R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) * (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM) * Z₀) =
        R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) := by
  set S := R.selAt laws [y, y'] (R.posOf [⟨y, i⟩, ⟨y', i'⟩]) with hSdef
  have hSpair : S = R.selAt laws [y, y'] (fun k => if k = 0 then i.val else i.val) := by
    rw [hSdef, SymPlGH.Record.Direct.selAt_pair laws y y', SymPlGH.Record.Direct.selAt_pair laws y y']
    simp [RecordDatum.posOf, hii]
  have hS : firstOn (R.readerAt y i) (WordIdx R.letterDim [y']) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM) =
      S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM) := by
    rw [hSpair]
    exact RecordDatum.firstOn_mul_eq_selAt_mul laws _ i.val ⟨i.val, hii ▸ i'.isLt⟩ hdiag
  have hSl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) :=
    fun x => R.selAt_leftLinear laws [y, y'] _ x
  have hXl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim [y, y']) L.K)) *
        (S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) =
      (S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) := by
    intro x
    rw [← Matrix.mul_assoc, hSl, Matrix.mul_assoc, Matrix.mul_assoc]
    first | refine congrArg (fun t => t * _) ?_ | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) [y, y'])
      (S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) := by
    refine RightLin.mul (R.selAt_rightLin laws [y, y'] _) ?_
    rw [← SymPlGH.Record.Direct.conjugate_eq_of_passes laws hpass]
    exact rightLin_conjugate _ _ _ _
  have hXS : S * (S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM)) = S * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupM) := by
    rw [← Matrix.mul_assoc, hSdef, RecordDatum.selAt_idem]
  obtain ⟨Z₀, hZ₀⟩ := ML.exists_mul_eq_selAt_pair i i' hy hy' _ hXl hXr hXS
    (fun b => M.blockUnit_cutCup_ne_zero i cupM capM hzig S hSl hS b (hrow b))
  exact ⟨Z₀, by rw [← Matrix.mul_assoc]; exact hZ₀⟩

end MultLines

end SymPlGH.Evaluation.Odd.Record

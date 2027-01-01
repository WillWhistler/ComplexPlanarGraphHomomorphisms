module

public import SymPlGH.Even.Direct.LetterCodeCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The gate square of the dual letter

Section 14 (duals: the genuine mates and the cups of `X` and of `A`, which are
natural for every passage and its mate, bend the square; the dual letter carries the mates of the blocks).

On the coordinates of a letter, with a strand colour and a code colour, the strand blocks `hA_(k f)`, the code blocks
`hP_(l c)` and a passage `σ` of the code through the strand are operators `Ã`, `P̃`, `Σ` (`strandOp`, `codeOp`,
`passOp`), and the gate square `σa → σb` of the letter (`LetterGate`) is `Ã P̃ Σa = Σb P̃ Ã`
(`strandOp_codeOp_passOp`, `passOp_codeOp_strandOp`). The blocks of a passage resolve the identity in both orders
(`BlockUnitary`, from the magic laws: `blockUnitary_of_magic`), so `Ã` and `P̃` are invertible, with the inverses `Ã'`,
`P̃'` whose blocks are the transposed arrays `hA_(f k)`, `hP_(c l)` (`strandOp'`, `codeOp'`). The dual letter carries
the mates, so its gate square `σb → σa` reads `P̃' Ã' Σb = Σa Ã' P̃'`: the square of the letter conjugated by `P̃' Ã'`
(`LetterGate.dual_of_unitary`). No symmetry of the passages `σ` is used.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.Record.Direct
open scoped BigOperators Matrix

section Ops

variable {K : Type} [CommRing K] (dim : ℕ → ℕ) (nA nP : ℕ) (hA hP : Blocks K) (a : Letter)

/-- **The strand blocks as an operator**: `Ã((k, l, i), (f, c, j)) = [l = c] hA_(k f)(i, j)`. -/
def strandOp : Matrix (Fin nA × Fin nP × Fin (dim a.1)) (Fin nA × Fin nP × Fin (dim a.1)) K :=
  Matrix.of fun p r => if p.2.1 = r.2.1 then hA a p.1.val r.1.val p.2.2.val r.2.2.val else 0

/-- **The transposed strand blocks**: `Ã'((k, l, i), (f, c, j)) = [l = c] hA_(f k)(i, j)`. -/
def strandOp' : Matrix (Fin nA × Fin nP × Fin (dim a.1)) (Fin nA × Fin nP × Fin (dim a.1)) K :=
  Matrix.of fun p r => if p.2.1 = r.2.1 then hA a r.1.val p.1.val p.2.2.val r.2.2.val else 0

/-- **The code blocks as an operator**: `P̃((k, l, i), (f, c, j)) = [k = f] hP_(l c)(i, j)`. -/
def codeOp : Matrix (Fin nA × Fin nP × Fin (dim a.1)) (Fin nA × Fin nP × Fin (dim a.1)) K :=
  Matrix.of fun p r => if p.1 = r.1 then hP a p.2.1.val r.2.1.val p.2.2.val r.2.2.val else 0

/-- **The transposed code blocks**: `P̃'((k, l, i), (f, c, j)) = [k = f] hP_(c l)(i, j)`. -/
def codeOp' : Matrix (Fin nA × Fin nP × Fin (dim a.1)) (Fin nA × Fin nP × Fin (dim a.1)) K :=
  Matrix.of fun p r => if p.1 = r.1 then hP a r.2.1.val p.2.1.val p.2.2.val r.2.2.val else 0

/-- **A passage of the code through the strand as an operator**: `Σ((k, l, i), (x, y, j)) = [i = j] σ(k, l; y, x)`. -/
def passOp (σ : ℕ → ℕ → ℕ → ℕ → K) :
    Matrix (Fin nA × Fin nP × Fin (dim a.1)) (Fin nA × Fin nP × Fin (dim a.1)) K :=
  Matrix.of fun p r => if p.2.2 = r.2.2 then σ p.1.val p.2.1.val r.2.1.val r.1.val else 0

variable {dim nA nP hA hP a}

/-- An entry of the strand operator times the code operator is the sum over `m` of the strand entry
    times the code entry. -/
theorem strandOp_codeOp_apply (k f : Fin nA) (l c : Fin nP) (i j : Fin (dim a.1)) :
    (strandOp dim nA nP hA a * codeOp dim nA nP hP a) (k, l, i) (f, c, j) =
      ∑ m : Fin (dim a.1), hA a k.val f.val i.val m.val * hP a l.val c.val m.val j.val := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, strandOp, codeOp, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single f]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'; exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hl']
    · simp
  · intro f' _ hf'
    exact Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun m _ => by simp [hf']
  · simp

/-- An entry of the pass operator times the code operator is the sum over `b` of the pass entry
    times the code entry. -/
theorem passOp_codeOp_apply (σ : ℕ → ℕ → ℕ → ℕ → K) (k k' : Fin nA) (l v : Fin nP) (i m : Fin (dim a.1)) :
    (passOp dim nA nP a σ * codeOp dim nA nP hP a) (k, l, i) (k', v, m) =
      ∑ b : Fin nP, σ k.val l.val b.val k'.val * hP a b.val v.val i.val m.val := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passOp, codeOp, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single k']
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [Ne.symm hi']
    · simp
  · intro k'' _ hk''
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m' _ => by simp [hk'']
  · simp

/-- **The left side of the gate square as an operator.** -/
theorem strandOp_codeOp_passOp (σ : ℕ → ℕ → ℕ → ℕ → K) (k x : Fin nA) (l y : Fin nP) (i j : Fin (dim a.1)) :
    (strandOp dim nA nP hA a * codeOp dim nA nP hP a * passOp dim nA nP a σ) (k, l, i) (x, y, j) =
      ∑ f : Fin nA, ∑ c : Fin nP, σ f.val c.val y.val x.val *
        ∑ m : Fin (dim a.1), hA a k.val f.val i.val m.val * hP a l.val c.val m.val j.val := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [strandOp_codeOp_apply, passOp, Matrix.of_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    ring
  · intro m _ hm; simp [hm]
  · simp

/-- **The right side of the gate square as an operator.** -/
theorem passOp_codeOp_strandOp (σ : ℕ → ℕ → ℕ → ℕ → K) (k x : Fin nA) (l y : Fin nP) (i j : Fin (dim a.1)) :
    (passOp dim nA nP a σ * codeOp dim nA nP hP a * strandOp dim nA nP hA a) (k, l, i) (x, y, j) =
      ∑ v : Fin nP, ∑ k' : Fin nA, σ k.val l.val v.val k'.val *
        ∑ m : Fin (dim a.1), hP a v.val y.val i.val m.val * hA a k'.val x.val m.val j.val := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have inner : ∀ k' : Fin nA, ∑ r : Fin nP × Fin (dim a.1),
      (passOp dim nA nP a σ * codeOp dim nA nP hP a) (k, l, i) (k', r) * strandOp dim nA nP hA a (k', r) (x, y, j) =
        ∑ b : Fin nP, σ k.val l.val b.val k'.val *
          ∑ m : Fin (dim a.1), hP a b.val y.val i.val m.val * hA a k'.val x.val m.val j.val := by
    intro k'
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [passOp_codeOp_apply, strandOp, Matrix.of_apply, ite_true, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
    · intro v _ hv
      exact Finset.sum_eq_zero fun m _ => by simp [strandOp, hv]
    · simp
  simp only [inner]
  rw [Finset.sum_comm]

/-- An entry of the inverse code operator times the inverse strand operator is the sum over `m` of
    the code entry times the strand entry. -/
theorem codeOp'_strandOp'_apply (k f : Fin nA) (l c : Fin nP) (i j : Fin (dim a.1)) :
    (codeOp' dim nA nP hP a * strandOp' dim nA nP hA a) (k, l, i) (f, c, j) =
      ∑ m : Fin (dim a.1), hP a c.val l.val i.val m.val * hA a f.val k.val m.val j.val := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, codeOp', strandOp', Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; exact Finset.sum_eq_zero fun m _ => by simp [hc']
    · simp
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hk']
  · simp

/-- An entry of the pass operator times the inverse strand operator is the sum over `b` of the pass
    entry times the strand entry. -/
theorem passOp_strandOp'_apply (σ : ℕ → ℕ → ℕ → ℕ → K) (k k' : Fin nA) (l v : Fin nP) (i m : Fin (dim a.1)) :
    (passOp dim nA nP a σ * strandOp' dim nA nP hA a) (k, l, i) (k', v, m) =
      ∑ b : Fin nA, σ k.val l.val v.val b.val * hA a k'.val b.val i.val m.val := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passOp, strandOp', Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [Ne.symm hi']
    · simp
  · intro v' _ hv'
    exact Finset.sum_eq_zero fun m' _ => by simp [hv']
  · simp

/-- **The left side of the gate square of the dual letter as an operator.** -/
theorem codeOp'_strandOp'_passOp (σ : ℕ → ℕ → ℕ → ℕ → K) (k x : Fin nA) (l y : Fin nP) (i j : Fin (dim a.1)) :
    (codeOp' dim nA nP hP a * strandOp' dim nA nP hA a * passOp dim nA nP a σ) (k, l, i) (x, y, j) =
      ∑ f : Fin nA, ∑ c : Fin nP, σ f.val c.val y.val x.val *
        ∑ m : Fin (dim a.1), hP a c.val l.val i.val m.val * hA a f.val k.val m.val j.val := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [codeOp'_strandOp'_apply, passOp, Matrix.of_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    ring
  · intro m _ hm; simp [hm]
  · simp

/-- **The right side of the gate square of the dual letter as an operator.** -/
theorem passOp_strandOp'_codeOp' (σ : ℕ → ℕ → ℕ → ℕ → K) (k x : Fin nA) (l y : Fin nP) (i j : Fin (dim a.1)) :
    (passOp dim nA nP a σ * strandOp' dim nA nP hA a * codeOp' dim nA nP hP a) (k, l, i) (x, y, j) =
      ∑ v : Fin nP, ∑ k' : Fin nA, σ k.val l.val v.val k'.val *
        ∑ m : Fin (dim a.1), hA a x.val k'.val i.val m.val * hP a y.val v.val m.val j.val := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [passOp_strandOp'_apply, codeOp', Matrix.of_apply, ite_true, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun r _ => by simp [codeOp', hk']
  · simp

end Ops

section Unitary

variable {K : Type} [CommRing K]

/-- **The blocks of a passage through a letter resolve the identity in both orders** (the passage is unitary,
Section 13): `Σ_k h_(k f) h_(k f') = [f = f'] I` and `Σ_f h_(k f) h_(k' f) = [k = k'] I`. -/
structure BlockUnitary (dim : ℕ → ℕ) (n : ℕ) (h : Blocks K) (a : Letter) : Prop where
  left : ∀ (f f' : Fin n) (i j : Fin (dim a.1)),
    ∑ k : Fin n, ∑ m : Fin (dim a.1), h a k.val f.val i.val m.val * h a k.val f'.val m.val j.val =
      if f = f' ∧ i = j then 1 else 0
  right : ∀ (k k' : Fin n) (i j : Fin (dim a.1)),
    ∑ f : Fin n, ∑ m : Fin (dim a.1), h a k.val f.val i.val m.val * h a k'.val f.val m.val j.val =
      if k = k' ∧ i = j then 1 else 0

variable {dim : ℕ → ℕ} {nA nP : ℕ} {hA hP : Blocks K} {a : Letter}

/-- The inverse strand operator is a left inverse. -/
theorem strandOp'_mul_strandOp (uA : BlockUnitary dim nA hA a) :
    strandOp' dim nA nP hA a * strandOp dim nA nP hA a = 1 := by
  ext ⟨k, l, i⟩ ⟨f, c, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, strandOp', strandOp, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_comm, Finset.sum_eq_single l]
  · by_cases hl : l = c
    · subst hl
      simp only [ite_true]
      rw [uA.left k f i j]
      by_cases hk : k = f <;> by_cases hi : i = j <;> simp [hk, hi]
    · simp [hl]
  · intro l' _ hl'
    exact Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hl']
  · simp

/-- The inverse strand operator is a right inverse. -/
theorem strandOp_mul_strandOp' (uA : BlockUnitary dim nA hA a) :
    strandOp dim nA nP hA a * strandOp' dim nA nP hA a = 1 := by
  ext ⟨k, l, i⟩ ⟨f, c, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, strandOp', strandOp, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_comm, Finset.sum_eq_single l]
  · by_cases hl : l = c
    · subst hl
      simp only [ite_true]
      rw [uA.right k f i j]
      by_cases hk : k = f <;> by_cases hi : i = j <;> simp [hk, hi]
    · simp [hl]
  · intro l' _ hl'
    exact Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hl']
  · simp

/-- The inverse code operator is a left inverse. -/
theorem codeOp'_mul_codeOp (uP : BlockUnitary dim nP hP a) :
    codeOp' dim nA nP hP a * codeOp dim nA nP hP a = 1 := by
  ext ⟨k, l, i⟩ ⟨f, c, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, codeOp', codeOp, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single k]
  · by_cases hk : k = f
    · subst hk
      simp only [ite_true]
      rw [uP.left l c i j]
      by_cases hl : l = c <;> by_cases hi : i = j <;> simp [hl, hi]
    · simp [hk]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hk']
  · simp

/-- The inverse code operator is a right inverse. -/
theorem codeOp_mul_codeOp' (uP : BlockUnitary dim nP hP a) :
    codeOp dim nA nP hP a * codeOp' dim nA nP hP a = 1 := by
  ext ⟨k, l, i⟩ ⟨f, c, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, codeOp', codeOp, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single k]
  · by_cases hk : k = f
    · subst hk
      simp only [ite_true]
      rw [uP.right l c i j]
      by_cases hl : l = c <;> by_cases hi : i = j <;> simp [hl, hi]
    · simp [hk]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hk']
  · simp

/-- **The first passage of a gate square from the last** (the blocks resolve the identity): the square
`Ã P̃ Σa = Σb P̃ Ã` gives `Σa = P̃' Ã' Σb P̃ Ã`. -/
theorem passOp_eq_of_letterGate {σa σb : ℕ → ℕ → ℕ → ℕ → K} (h : LetterGate dim nA nP hA hP a σa σb)
    (uA : BlockUnitary dim nA hA a) (uP : BlockUnitary dim nP hP a) :
    passOp dim nA nP a σa = codeOp' dim nA nP hP a * strandOp' dim nA nP hA a *
      (passOp dim nA nP a σb * codeOp dim nA nP hP a * strandOp dim nA nP hA a) := by
  have square : strandOp dim nA nP hA a * codeOp dim nA nP hP a * passOp dim nA nP a σa =
      passOp dim nA nP a σb * codeOp dim nA nP hP a * strandOp dim nA nP hA a := by
    ext ⟨k, l, i⟩ ⟨x, y, j⟩
    rw [strandOp_codeOp_passOp, passOp_codeOp_strandOp]
    exact h y x k l i.val j.val i.isLt j.isLt
  rw [← square, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (codeOp' dim nA nP hP a),
    strandOp'_mul_strandOp uA, Matrix.mul_one, codeOp'_mul_codeOp uP, Matrix.one_mul]

/-- **The gate square of the dual letter** (for Lemma 14.13): if the blocks of the strand and of the code
resolve the identity in both orders and the dual letter carries their mates, the gate square `σa → σb` of the letter
gives the gate square `σb → σa` of its dual. -/
theorem _root_.SymPlGH.Record.Direct.LetterGate.dual_of_unitary {σa σb : ℕ → ℕ → ℕ → ℕ → K}
    (h : LetterGate dim nA nP hA hP a σa σb) (uA : BlockUnitary dim nA hA a) (uP : BlockUnitary dim nP hP a)
    (mateA : ∀ j i r s, hA (a.1, !a.2) j i r s = hA a i j s r)
    (mateP : ∀ j i r s, hP (a.1, !a.2) j i r s = hP a i j s r) :
    LetterGate dim nA nP hA hP (a.1, !a.2) σb σa := by
  have dual : codeOp' dim nA nP hP a * strandOp' dim nA nP hA a * passOp dim nA nP a σb =
      passOp dim nA nP a σa * strandOp' dim nA nP hA a * codeOp' dim nA nP hP a := by
    rw [passOp_eq_of_letterGate h uA uP]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (strandOp dim nA nP hA a) (strandOp' dim nA nP hA a), strandOp_mul_strandOp' uA,
      Matrix.one_mul, codeOp_mul_codeOp' uP, Matrix.mul_one]
  intro y x k l i j hi hj
  have e := congrFun₂ dual (k, l, (⟨j, hj⟩ : Fin (dim a.1))) (x, y, (⟨i, hi⟩ : Fin (dim a.1)))
  rw [codeOp'_strandOp'_passOp, passOp_strandOp'_codeOp'] at e
  simp only [mateA, mateP]
  calc
    _ = ∑ f : Fin nA, ∑ c : Fin nP, σb f.val c.val y.val x.val *
          ∑ m : Fin (dim a.1), hP a c.val l.val j m.val * hA a f.val k.val m.val i := by
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    _ = ∑ v : Fin nP, ∑ k' : Fin nA, σa k.val l.val v.val k'.val *
          ∑ m : Fin (dim a.1), hA a x.val k'.val j m.val * hP a y.val v.val m.val i := e
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _

end Unitary

section Magic

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **Magic blocks resolve the identity in both orders** (Theorem 14.1). -/
theorem blockUnitary_of_magic (hM : MagicBlocks dim letters n h) (a : Letter) (ha : a.1 ∈ letters) :
    BlockUnitary dim n h a where
  left f f' i j := by
    have e : ∀ k : Fin n, ∑ m : Fin (dim a.1), h a k.val f.val i.val m.val * h a k.val f'.val m.val j.val =
        if f = f' then h a k.val f.val i.val j.val else 0 := by
      intro k
      rw [hM.rowOrthogonal a ha k.val f.val f'.val k.isLt f.isLt f'.isLt i.val j.val i.isLt j.isLt]
      simp only [Fin.val_inj]
    simp only [e]
    by_cases hf : f = f'
    · subst hf
      simp only [ite_true, true_and]
      rw [hM.column a ha f.val f.isLt i.val j.val i.isLt j.isLt]
      simp only [Fin.val_inj]
    · simp [hf]
  right k k' i j := by
    by_cases hk : k = k'
    · subst hk
      have e : ∀ f : Fin n, ∑ m : Fin (dim a.1), h a k.val f.val i.val m.val * h a k.val f.val m.val j.val =
          h a k.val f.val i.val j.val :=
        fun f => hM.idempotent a ha k.val f.val k.isLt f.isLt i.val j.val i.isLt j.isLt
      simp only [e, true_and]
      rw [hM.row a ha k.val k.isLt i.val j.val i.isLt j.isLt]
      simp only [Fin.val_inj]
    · have e : ∀ f : Fin n, ∑ m : Fin (dim a.1), h a k.val f.val i.val m.val * h a k'.val f.val m.val j.val = 0 :=
        fun f => hM.orthogonal a ha k.val k'.val f.val k.isLt k'.isLt f.isLt (fun e => hk (Fin.ext e)) i.val j.val
          i.isLt j.isLt
      simp [e, hk]

end Magic

end SymPlGH.Even.Support

module

public import SymPlGH.Even.Direct.LetterOppositeCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cable identity of a letter for a code, from its gate squares

Lemmas 14.24 and 14.34. The gate square of a letter (`LetterGate`, the source cube of Theorem 14.1
with the code in place
of the opposite strand), between the passages of the code through the strand at the first and the last source of the
letter, is inverted with the unitary passage at the last source (`letterGate_inverse`); the gate square of the dual
letter, whose blocks are the mates, read transposed, moves the code past the second strand block
(`letterGate_dual_inverse`); the passage at the first source contracts in both brackets because it is unitary with
self-adjoint blocks (`UnitaryPassage`). The two brackets give the cable identity of the letter for the code
(`codeCable_of_gates`), the argument of `oppositeCable_of_cube_left` with the symmetries of the crossing replaced by
the gate square of the dual letter.

* `LetterGate`, `UnitaryPassage`, `gate_bracket_one`, `gate_bracket_two`, `codeCable_matrix`, `codeCable_of_gates`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open scoped BigOperators

section Gate

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {q p : ℕ}

variable (dim q p) in
/-- **The gate square of a letter for a code** (for Lemma 14.13): for the blocks `hA` of the strand
(`q` colours) and `hP`
of the code (`p` colours) through the letter `a`, and the passages `σa`, `σb` of the code through the strand at the
two sources of the letter, `σ(f, c; y, x)` with the code entering at `y`, the strand at `x`, and leaving at `c` and
`f`: `Σ_(f,c) σa(f, c; y, x) (hA_(k f) hP_(l c))_(i j) = Σ_(v,k') σb(k, l; v, k') (hP_(v y) hA_(k' x))_(i j)`. -/
def LetterGate (hA hP : Blocks K) (a : Letter) (σa σb : ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  ∀ (y : Fin p) (x : Fin q) (k : Fin q) (l : Fin p), ∀ i j, i < dim a.1 → j < dim a.1 →
    ∑ f : Fin q, ∑ c : Fin p, σa f.val c.val y.val x.val *
        ∑ m : Fin (dim a.1), hA a k.val f.val i m.val * hP a l.val c.val m.val j =
      ∑ v : Fin p, ∑ k' : Fin q, σb k.val l.val v.val k'.val *
        ∑ m : Fin (dim a.1), hP a v.val y.val i m.val * hA a k'.val x.val m.val j

end Gate

section GateCable

variable {K : Type} [Field K] [StarRing K]

/-- **A unitary passage with self-adjoint blocks** (Lemma 14.24: the passage `c^t` of a code through a strand is the
passage of a probe placement): `σ(f, c; y, x)`, read as the matrix from `(y, x)` to `(f, c)`, is unitary, and its
blocks `(f, x) ↦ σ(f, c; y, x)` are self-adjoint. -/
structure UnitaryPassage (q p : ℕ) (σ : ℕ → ℕ → ℕ → ℕ → K) : Prop where
  iso : ∀ (v : Fin p) (k : Fin q) (v' : Fin p) (k' : Fin q),
    ∑ z : Fin q, ∑ w : Fin p, star (σ z.val w.val v.val k.val) * σ z.val w.val v'.val k'.val =
      if v = v' ∧ k = k' then 1 else 0
  coiso : ∀ (f : Fin q) (c : Fin p) (f' : Fin q) (c' : Fin p),
    ∑ y : Fin p, ∑ x : Fin q, star (σ f.val c.val y.val x.val) * σ f'.val c'.val y.val x.val =
      if f = f' ∧ c = c' then 1 else 0
  hermitian : ∀ (f : Fin q) (c y : Fin p) (x : Fin q), star (σ f.val c.val y.val x.val) = σ x.val c.val y.val f.val

variable {dim : ℕ → ℕ} {q p : ℕ} {hA hP : Blocks K} {σa σb : ℕ → ℕ → ℕ → ℕ → K}

/-- **First contraction of a unitary passage**: `Σ_(k,v') σ(v', l; k, v) σ(f, c; k, v') = [f = v][c = l]`. -/
theorem UnitaryPassage.contract_one {σ : ℕ → ℕ → ℕ → ℕ → K} (hσ : UnitaryPassage q p σ) (l : Fin p) (v f : Fin q)
    (c : Fin p) :
    ∑ k : Fin p, ∑ v' : Fin q, σ v'.val l.val k.val v.val * σ f.val c.val k.val v'.val =
      if f = v ∧ c = l then 1 else 0 := by
  have e := hσ.coiso v l f c
  simp only [hσ.hermitian] at e
  rw [e]
  simp only [@eq_comm _ v f, @eq_comm _ l c]

/-- **Second contraction of a unitary passage**: `Σ_(l,u') σ(u, l; i, u') σ(u', l; v, k') = [i = v][u = k']`. -/
theorem UnitaryPassage.contract_two {σ : ℕ → ℕ → ℕ → ℕ → K} (hσ : UnitaryPassage q p σ) (u : Fin q) (i v : Fin p)
    (k' : Fin q) :
    ∑ l : Fin p, ∑ u' : Fin q, σ u.val l.val i.val u'.val * σ u'.val l.val v.val k'.val =
      if i = v ∧ u = k' then 1 else 0 := by
  have e := hσ.iso i u v k'
  simp only [hσ.hermitian] at e
  rw [Finset.sum_comm]
  exact e

omit [StarRing K] in
/-- The gate square of a letter as an identity of matrices. -/
theorem letterGate_matrix {a : Letter} (gate : LetterGate dim q p hA hP a σa σb) (y : Fin p) (x k : Fin q)
    (l : Fin p) :
    ∑ f : Fin q, ∑ c : Fin p, σa f.val c.val y.val x.val •
        (letterBlockMatrix dim hA a k.val f.val * letterBlockMatrix dim hP a l.val c.val) =
      ∑ v : Fin p, ∑ k' : Fin q, σb k.val l.val v.val k'.val •
        (letterBlockMatrix dim hP a v.val y.val * letterBlockMatrix dim hA a k'.val x.val) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, letterBlockMatrix, Matrix.of_apply, smul_eq_mul]
  exact gate y x k l i.val j.val i.isLt j.isLt

/-- **The inverse gate square** (the passage at the last source is unitary). -/
theorem letterGate_inverse {a : Letter} (gate : LetterGate dim q p hA hP a σa σb) (ub : UnitaryPassage q p σb)
    (v y : Fin p) (k' x : Fin q) :
    letterBlockMatrix dim hP a v.val y.val * letterBlockMatrix dim hA a k'.val x.val =
      ∑ k : Fin q, ∑ l : Fin p, star (σb k.val l.val v.val k'.val) • ∑ f : Fin q, ∑ c : Fin p,
        σa f.val c.val y.val x.val • (letterBlockMatrix dim hA a k.val f.val * letterBlockMatrix dim hP a l.val c.val) := by
  simp only [letterGate_matrix gate, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ v₂ : Fin p, ∑ k₂ : Fin q, (if v = v₂ ∧ k' = k₂ then (1 : K) else 0) •
          (letterBlockMatrix dim hP a v₂.val y.val * letterBlockMatrix dim hA a k₂.val x.val) := by
      rw [Finset.sum_eq_single v, Finset.sum_eq_single k']
      · simp
      · intro k₂ _ hk; simp [Ne.symm hk]
      · simp
      · intro v₂ _ hv
        exact Finset.sum_eq_zero fun k₂ _ => by simp [Ne.symm hv]
      · simp
    _ = _ := by
      simp only [← ub.iso v k', Finset.sum_smul]
      rw [sum_comm_22_mod]

omit [StarRing K] in
/-- **The gate square of the dual letter, transposed**: with the mates of the strand and the code blocks on the dual
letter, the gate square of the dual letter (the passages of the two sources exchanged) is an identity of products of
the blocks of the letter. -/
theorem letterGate_dual_matrix {a : Letter} (gate : LetterGate dim q p hA hP (a.1, !a.2) σb σa)
    (mateA : ∀ j i r s, hA (a.1, !a.2) j i r s = hA a i j s r) (mateP : ∀ j i r s, hP (a.1, !a.2) j i r s = hP a i j s r)
    (y : Fin p) (x k : Fin q) (l : Fin p) :
    ∑ f : Fin q, ∑ c : Fin p, σb f.val c.val y.val x.val •
        (letterBlockMatrix dim hP a c.val l.val * letterBlockMatrix dim hA a f.val k.val) =
      ∑ v : Fin p, ∑ k' : Fin q, σa k.val l.val v.val k'.val •
        (letterBlockMatrix dim hA a x.val k'.val * letterBlockMatrix dim hP a y.val v.val) := by
  ext i j
  have e := gate y x k l j.val i.val j.isLt i.isLt
  simp only [mateA, mateP] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, letterBlockMatrix, Matrix.of_apply, smul_eq_mul]
  calc
    _ = ∑ f : Fin q, ∑ c : Fin p, σb f.val c.val y.val x.val *
          ∑ m : Fin (dim a.1), hA a f.val k.val m.val j.val * hP a c.val l.val i.val m.val := by
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    _ = ∑ v : Fin p, ∑ k' : Fin q, σa k.val l.val v.val k'.val *
          ∑ m : Fin (dim a.1), hP a y.val v.val m.val j.val * hA a x.val k'.val i.val m.val := e
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- **The inverse of the transposed gate square of the dual letter** (the passage at the last source is unitary). -/
theorem letterGate_dual_inverse {a : Letter} (gate : LetterGate dim q p hA hP (a.1, !a.2) σb σa)
    (mateA : ∀ j i r s, hA (a.1, !a.2) j i r s = hA a i j s r) (mateP : ∀ j i r s, hP (a.1, !a.2) j i r s = hP a i j s r)
    (ub : UnitaryPassage q p σb) (c' l : Fin p) (f' k : Fin q) :
    letterBlockMatrix dim hP a c'.val l.val * letterBlockMatrix dim hA a f'.val k.val =
      ∑ y : Fin p, ∑ x : Fin q, star (σb f'.val c'.val y.val x.val) • ∑ v : Fin p, ∑ k' : Fin q,
        σa k.val l.val v.val k'.val • (letterBlockMatrix dim hA a x.val k'.val * letterBlockMatrix dim hP a y.val v.val) := by
  simp only [← letterGate_dual_matrix gate mateA mateP, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ f : Fin q, ∑ c : Fin p, (if f' = f ∧ c' = c then (1 : K) else 0) •
          (letterBlockMatrix dim hP a c.val l.val * letterBlockMatrix dim hA a f.val k.val) := by
      rw [Finset.sum_eq_single f', Finset.sum_eq_single c']
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
      · intro f _ hf
        exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hf]
      · simp
    _ = _ := by
      simp only [← ub.coiso f', Finset.sum_smul]
      rw [sum_comm_22_mod]

omit [StarRing K] in
/-- A Kronecker delta in a strand colour and a code colour summed against matrices. -/
theorem sum_delta_mixed {M : Type} [AddCommMonoid M] [Module K M] (f₀ : Fin q) (c₀ : Fin p) (X : Fin q → Fin p → M) :
    ∑ f : Fin q, ∑ c : Fin p, (if f = f₀ ∧ c = c₀ then (1 : K) else 0) • X f c = X f₀ c₀ := by
  rw [Finset.sum_eq_single f₀, Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; simp [hc]
  · simp
  · intro f _ hf
    exact Finset.sum_eq_zero fun c _ => by simp [hf]
  · simp

omit [StarRing K] in
/-- A Kronecker delta in a code colour and a strand colour summed against matrices. -/
theorem sum_delta_mixed' {M : Type} [AddCommMonoid M] [Module K M] (c₀ : Fin p) (f₀ : Fin q) (X : Fin p → Fin q → M) :
    ∑ c : Fin p, ∑ f : Fin q, (if c₀ = c ∧ f₀ = f then (1 : K) else 0) • X c f = X c₀ f₀ := by
  rw [Finset.sum_eq_single c₀, Finset.sum_eq_single f₀]
  · simp
  · intro f _ hf; simp [Ne.symm hf]
  · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun f _ => by simp [Ne.symm hc]
  · simp

/-- **First bracket**: the code block moved past the first strand block, with the passage at the first source
contracted. -/
theorem gate_bracket_one {a : Letter} (gate : LetterGate dim q p hA hP a σa σb) (ua : UnitaryPassage q p σa)
    (ub : UnitaryPassage q p σb) (l : Fin p) (v : Fin q) (j : Fin p) (b₃ : Fin q) :
    ∑ k : Fin p, ∑ v' : Fin q, σa v'.val l.val k.val v.val •
        (letterBlockMatrix dim hP a j.val k.val * letterBlockMatrix dim hA a b₃.val v'.val) =
      ∑ k₀ : Fin q, ∑ l₀ : Fin p, star (σb k₀.val l₀.val j.val b₃.val) •
        (letterBlockMatrix dim hA a k₀.val v.val * letterBlockMatrix dim hP a l₀.val l.val) := by
  simp only [letterGate_inverse gate ub, Finset.smul_sum, smul_smul]
  rw [sum_comm_22_mod]
  refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun l₀ _ => ?_
  rw [sum_comm_22_mod]
  calc
    _ = ∑ f : Fin q, ∑ c : Fin p, (∑ k : Fin p, ∑ v' : Fin q,
          σa v'.val l.val k.val v.val * σa f.val c.val k.val v'.val) •
          (star (σb k₀.val l₀.val j.val b₃.val) •
            (letterBlockMatrix dim hA a k₀.val f.val * letterBlockMatrix dim hP a l₀.val c.val)) := by
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [smul_smul]
      first | refine congrArg (fun t => t • _) ?_ | congr 1
      ring
    _ = _ := by
      simp only [ua.contract_one]
      exact sum_delta_mixed v l _

/-- **Second bracket**: the code block moved past the second strand block, from the transposed gate square of the
dual letter, with the passage at the first source contracted. -/
theorem gate_bracket_two {a : Letter} (gate : LetterGate dim q p hA hP (a.1, !a.2) σb σa)
    (mateA : ∀ j i r s, hA (a.1, !a.2) j i r s = hA a i j s r) (mateP : ∀ j i r s, hP (a.1, !a.2) j i r s = hP a i j s r)
    (ua : UnitaryPassage q p σa) (ub : UnitaryPassage q p σb) (u : Fin q) (i l₀ : Fin p) (a' : Fin q) :
    ∑ l : Fin p, ∑ u' : Fin q, σa u.val l.val i.val u'.val •
        (letterBlockMatrix dim hP a l₀.val l.val * letterBlockMatrix dim hA a a'.val u'.val) =
      ∑ y : Fin p, ∑ x : Fin q, star (σb a'.val l₀.val y.val x.val) •
        (letterBlockMatrix dim hA a x.val u.val * letterBlockMatrix dim hP a y.val i.val) := by
  simp only [letterGate_dual_inverse gate mateA mateP ub, Finset.smul_sum, smul_smul]
  rw [sum_comm_22_mod]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [sum_comm_22_mod]
  calc
    _ = ∑ v : Fin p, ∑ k' : Fin q, (∑ l : Fin p, ∑ u' : Fin q,
          σa u.val l.val i.val u'.val * σa u'.val l.val v.val k'.val) •
          (star (σb a'.val l₀.val y.val x.val) •
            (letterBlockMatrix dim hA a x.val k'.val * letterBlockMatrix dim hP a y.val v.val)) := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [smul_smul]
      first | refine congrArg (fun t => t • _) ?_ | congr 1
      ring
    _ = _ := by
      simp only [ua.contract_two]
      exact sum_delta_mixed' i u _

/-- **The cable identity of a letter for a code, as matrices** (Lemma 14.34 on the two rails of `End(A)`). -/
theorem codeCable_matrix {a : Letter} (gate : LetterGate dim q p hA hP a σa σb)
    (gateDual : LetterGate dim q p hA hP (a.1, !a.2) σb σa)
    (mateA : ∀ j i r s, hA (a.1, !a.2) j i r s = hA a i j s r) (mateP : ∀ j i r s, hP (a.1, !a.2) j i r s = hP a i j s r)
    (ua : UnitaryPassage q p σa) (ub : UnitaryPassage q p σb) (i j : Fin p) (u v a' b₃ : Fin q) :
    ∑ k : Fin p, ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q,
        (σa u.val l.val i.val u'.val * σa v'.val l.val k.val v.val) •
          (letterBlockMatrix dim hP a j.val k.val * letterBlockMatrix dim hA a b₃.val v'.val *
            letterBlockMatrix dim hA a a'.val u'.val) =
      ∑ k : Fin p, ∑ l : Fin p, ∑ x : Fin q, ∑ x' : Fin q,
        (σb x.val l.val k.val a'.val * σb b₃.val l.val j.val x'.val) •
          (letterBlockMatrix dim hA a x'.val v.val * letterBlockMatrix dim hA a x.val u.val *
            letterBlockMatrix dim hP a k.val i.val) := by
  set B := letterBlockMatrix dim hA a
  set G := letterBlockMatrix dim hP a
  calc
    _ = ∑ l : Fin p, ∑ u' : Fin q, σa u.val l.val i.val u'.val •
          ((∑ k : Fin p, ∑ v' : Fin q, σa v'.val l.val k.val v.val •
            (G j.val k.val * B b₃.val v'.val)) * B a'.val u'.val) := by
      rw [sum_move_two]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ => ?_
      simp only [Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
    _ = ∑ l : Fin p, ∑ u' : Fin q, σa u.val l.val i.val u'.val •
          ((∑ k₀ : Fin q, ∑ l₀ : Fin p, star (σb k₀.val l₀.val j.val b₃.val) •
            (B k₀.val v.val * G l₀.val l.val)) * B a'.val u'.val) := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [gate_bracket_one gate ua ub l v j b₃]
    _ = ∑ k₀ : Fin q, ∑ l₀ : Fin p, star (σb k₀.val l₀.val j.val b₃.val) •
          (B k₀.val v.val * ∑ l : Fin p, ∑ u' : Fin q, σa u.val l.val i.val u'.val •
            (G l₀.val l.val * B a'.val u'.val)) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
        Matrix.mul_assoc]
      rw [sum_comm_22_mod]
      exact Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun l₀ _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun u' _ => by rw [mul_comm]
    _ = ∑ k₀ : Fin q, ∑ l₀ : Fin p, ∑ y : Fin p, ∑ x : Fin q,
          (star (σb k₀.val l₀.val j.val b₃.val) * star (σb a'.val l₀.val y.val x.val)) •
            (B k₀.val v.val * B x.val u.val * G y.val i.val) := by
      refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun l₀ _ => ?_
      rw [gate_bracket_two gateDual mateA mateP ua ub u i l₀ a']
      simp only [Matrix.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, Matrix.mul_assoc]
      rfl
    _ = ∑ k₀ : Fin q, ∑ l₀ : Fin p, ∑ x : Fin q, ∑ y : Fin p,
          (star (σb k₀.val l₀.val j.val b₃.val) * star (σb a'.val l₀.val y.val x.val)) •
            (B k₀.val v.val * B x.val u.val * G y.val i.val) :=
      Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun l₀ _ => Finset.sum_comm
    _ = _ := by
      rw [sum_rev_four]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun x' _ => ?_
      rw [ub.hermitian, ub.hermitian]
      congr 1
      ring

/-- **The cable identity of a letter for a code from its gate squares** (Lemma 14.34): the gate square of the
letter from its first to its last source, the gate square of the dual letter (with the mates of both passages) from
its first to its last source, which are those of the letter exchanged, and the unitary passages at the two sources. -/
theorem codeCable_of_gates {a : Letter} (gate : LetterGate dim q p hA hP a σa σb)
    (gateDual : LetterGate dim q p hA hP (a.1, !a.2) σb σa)
    (mateA : ∀ j i r s, hA (a.1, !a.2) j i r s = hA a i j s r) (mateP : ∀ j i r s, hP (a.1, !a.2) j i r s = hP a i j s r)
    (ua : UnitaryPassage q p σa) (ub : UnitaryPassage q p σb) :
    TransportLabel.CodeCable q (dim a.1) p (hA a) (hP a) (fun l y f x => σa f l y x) (fun l y f x => σb f l y x) := by
  intro i j u v a' b₃ b'' b hi hj hu hv ha' hb₃ hb'' hb
  have e := congrArg (fun A : Matrix (Fin (dim a.1)) (Fin (dim a.1)) K => A ⟨b'', hb''⟩ ⟨b, hb⟩)
    (codeCable_matrix (dim := dim) gate gateDual mateA mateP ua ub ⟨i, hi⟩ ⟨j, hj⟩ ⟨u, hu⟩ ⟨v, hv⟩ ⟨a', ha'⟩
      ⟨b₃, hb₃⟩)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, letterBlockMatrix, Matrix.of_apply,
    smul_eq_mul] at e
  simp only [Finset.mul_sum] at e ⊢
  convert e using 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]

end GateCable

end SymPlGH.Record.Direct

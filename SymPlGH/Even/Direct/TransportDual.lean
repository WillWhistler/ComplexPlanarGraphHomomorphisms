module

public import SymPlGH.Even.Direct.FoldedExtractionOfTransport
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Decision.Even.Exist.TransportUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport through the dual of a word returns the current

Lemma 14.13 and its finite description (the inverse is given by the adjoint; a dual letter uses the
transition of its genuine mate with reversed endpoints). The current
transported through a letter is fixed by the two range facts of `EvenTableLetters.letterRange`: the cable of the
letter maps `y ⊗ M` into `N ⊗ y` and its adjoint maps `N ⊗ y` into `y ⊗ M`.

* `TransportLabel.letterCableKernel_unitary`: the cable of a letter with magic blocks is unitary (`C C^* = I`): it is a
  square matrix and an isometry (`SymPlGH.Decision.Even.Exist.cableMat_conjTranspose_mul`).
* `TransportLabel.RangeFacts.proj_eq`: the output current of the range facts is unique: the coordinates of one
  output current lie in the span of those of any other.
* `TransportLabel.RangeFacts.mate`: the range facts of a letter from `M` to `N` are the range facts of its genuine mate
  (the dual letter, with the mate blocks) from `N` to `M`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators Matrix

namespace TransportLabel

section Dual

variable {K : Type} [Field K] [StarRing K] {q d : ℕ} (h : ℕ → ℕ → ℕ → ℕ → K)

/-- **The kernel of the cable of a letter** with blocks `h` (Section 14): the coefficient of the matrix entry `(a', e)`
of the input at the matrix entry `(u, v)` of the output, from the letter input `b` to the letter output `j`. -/
def letterCableKernel (d : ℕ) (j b u v a' e : ℕ) : K := ∑ c : Fin d, h e v j c.val * h a' u c.val b

variable {h}

variable (q d) in
/-- **The two range facts of a letter** (Lemma 14.13, the form of `EvenTableLetters.letterRange`) with blocks `h`, for
an
input current with coordinates `Mc` (`m` of them) and an output current with coordinates `Nc` (`m'` of them): the
cable maps `y ⊗ M` into `N ⊗ y` (the projection on `N` fixes the cable of `e_b ⊗ M_a`) and its adjoint maps `N ⊗ y`
into `y ⊗ M`. -/
def RangeFacts (h : ℕ → ℕ → ℕ → ℕ → K) (m m' : ℕ) (Mc Nc : ℕ → ℕ → ℕ → K) : Prop :=
  (∀ b a u v j, b < d → a < m → u < q → v < q → j < d →
    ∑ n : Fin m', Nc n.val u v * (∑ u' : Fin q, ∑ v' : Fin q, star (Nc n.val u'.val v'.val) *
      ∑ a' : Fin q, ∑ b'' : Fin q, (∑ c : Fin d, h b''.val v'.val j c.val * h a'.val u'.val c.val b) *
        Mc a a'.val b''.val) =
      ∑ a' : Fin q, ∑ b'' : Fin q, (∑ c : Fin d, h b''.val v j c.val * h a'.val u c.val b) * Mc a a'.val b''.val) ∧
  (∀ n' b'' b₀ k j, n' < m' → b'' < d → b₀ < d → k < q → j < q →
    ∑ a₀ : Fin m, (∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) *
      ∑ a' : Fin q, ∑ e : Fin q, (∑ c : Fin d, h e.val v.val b'' c.val * h a'.val u.val c.val b₀) *
        Mc a₀.val a'.val e.val) * star (Mc a₀.val k j) =
      ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) * ∑ c : Fin d, h j v.val b'' c.val * h k u.val c.val b₀)

omit [StarRing K] in
/-- Two pairs of finite sums exchanged. -/
private alias sum_swap_pairs := SymPlGH.Record.Direct.sum_comm_22_island

omit [StarRing K] in
/-- A finite sum moved in front of three others. -/
private theorem sum_front3 {A B C ι : Type} [Fintype A] [Fintype B] [Fintype C] (s : Finset ι) (f : A → B → C → ι → K) :
    ∑ a, ∑ b, ∑ c, ∑ i ∈ s, f a b c i = ∑ i ∈ s, ∑ a, ∑ b, ∑ c, f a b c i := by
  calc
    _ = ∑ a, ∑ b, ∑ i ∈ s, ∑ c, f a b c i :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ i ∈ s, ∑ b, ∑ c, f a b c i := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The projection on the span of orthonormal coordinates is linear. -/
theorem proj_linear {m₂ : ℕ} (Xc : ℕ → ℕ → ℕ → K) {ι : Type} (s : Finset ι) (c : ι → K) (Y : ι → ℕ → ℕ → K)
    (u v : ℕ) :
    ∑ n' : Fin m₂, Xc n'.val u v * ∑ u' : Fin q, ∑ v' : Fin q,
        star (Xc n'.val u'.val v'.val) * ∑ i ∈ s, c i * Y i u'.val v'.val =
      ∑ i ∈ s, c i * ∑ n' : Fin m₂, Xc n'.val u v * ∑ u' : Fin q, ∑ v' : Fin q,
        star (Xc n'.val u'.val v'.val) * Y i u'.val v'.val := by
  simp only [Finset.mul_sum]
  rw [sum_front3]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n' _ => Finset.sum_congr rfl fun u' _ =>
    Finset.sum_congr rfl fun v' _ => ?_
  ring

/-- The first range fact in the kernel form: the projection on `N` fixes the cable of `e_b ⊗ M_a`. -/
theorem RangeFacts.forward {m m' : ℕ} {Mc Nc : ℕ → ℕ → ℕ → K} (R : RangeFacts q d h m m' Mc Nc) (b a u v j : ℕ)
    (hb : b < d) (ha : a < m) (hu : u < q) (hv : v < q) (hj : j < d) :
    ∑ n : Fin m', Nc n.val u v * (∑ u' : Fin q, ∑ v' : Fin q, star (Nc n.val u'.val v'.val) *
      ∑ a' : Fin q, ∑ e : Fin q, letterCableKernel h d j b u'.val v'.val a'.val e.val * Mc a a'.val e.val) =
      ∑ a' : Fin q, ∑ e : Fin q, letterCableKernel h d j b u v a'.val e.val * Mc a a'.val e.val :=
  R.1 b a u v j hb ha hu hv hj

/-- The second range fact in the kernel form: the adjoint cable maps `N ⊗ y` into `y ⊗ M`. -/
theorem RangeFacts.backward {m m' : ℕ} {Mc Nc : ℕ → ℕ → ℕ → K} (R : RangeFacts q d h m m' Mc Nc) (n' j b₀ k l : ℕ)
    (hn : n' < m') (hj : j < d) (hb₀ : b₀ < d) (hk : k < q) (hl : l < q) :
    ∑ a₀ : Fin m, (∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) *
      ∑ a' : Fin q, ∑ e : Fin q, letterCableKernel h d j b₀ u.val v.val a'.val e.val * Mc a₀.val a'.val e.val) *
        star (Mc a₀.val k l) =
      ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) * letterCableKernel h d j b₀ u.val v.val k l :=
  R.2 n' j b₀ k l hn hj hb₀ hk hl

omit [StarRing K] in
/-- Five finite sums rotated by three places. -/
private theorem sum_rotate5 {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → K) :
    ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, f a b c x y = ∑ c, ∑ x, ∑ y, ∑ a, ∑ b, f a b c x y := by
  let eq : (A × B × C × D × F) ≃ (C × D × F × A × B) :=
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ p : C × D × F × A × B, f p.2.2.2.1 p.2.2.2.2 p.1 p.2.1 p.2.2.1 :=
      Fintype.sum_equiv eq _ _ fun _ => rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

omit [StarRing K] in
/-- The innermost of three finite sums moved to the front. -/
private theorem sum_rotate3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → K) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **The cable of a letter as a square matrix**: rows `(u, v, j)` (the two rails of `End(A)` and the letter output),
columns `(a, b'', b)` (an entry of `End(A)` and the letter input); the column block of the letter input `b` is
`SymPlGH.Decision.Even.Exist.cableMat q d h b`. -/
def cableSquare (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → K) : Matrix (Fin q × Fin q × Fin d) (Fin q × Fin q × Fin d) K :=
  fun r p => SymPlGH.Decision.Even.Exist.cableMat q d h p.2.2.val r (p.1, p.2.1)

/-- **The cable of a letter with magic blocks is unitary** (Lemma 14.13: `C_X` is the composite of the passage on
the rail `A` and its genuine mate on the rail `A^v`, a unitary): the square cable is an isometry
(`SymPlGH.Decision.Even.Exist.cableMat_conjTranspose_mul`), hence `C C^* = I`. -/
theorem cableSquare_mul_conjTranspose (sa : ∀ j i a b, star (h j i a b) = h j i b a)
    (col : ∀ j k i, j < q → k < q → i < q → ∀ a b, a < d → b < d →
      ∑ c : Fin d, h j i a c.val * h k i c.val b = if j = k then h j i a b else 0)
    (row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0) :
    cableSquare q d h * (cableSquare q d h)ᴴ = 1 := by
  refine mul_eq_one_comm.mp ?_
  ext ⟨a₂, e₂, b₂⟩ ⟨a₁, e₁, b₁⟩
  have e := congrFun (congrFun (SymPlGH.Decision.Even.Exist.cableMat_conjTranspose_mul sa col row b₁.isLt b₂.isLt)
    (a₂, e₂)) (a₁, e₁)
  rw [Matrix.mul_apply] at e ⊢
  simp only [Matrix.conjTranspose_apply, cableSquare] at e ⊢
  rw [e]
  by_cases hb : b₂ = b₁
  · subst hb
    simp [Matrix.one_apply]
  · have hb' : b₂.val ≠ b₁.val := fun h' => hb (Fin.ext h')
    simp [hb, hb']

/-- **The cable of a letter with magic blocks is unitary**, in entries (`C C^* = I` at one letter output `j`): the
contraction of the letter input and of the input matrix entry of the kernel with its conjugate is the identity on
the output matrix entries. -/
theorem letterCableKernel_unitary (sa : ∀ j i a b, star (h j i a b) = h j i b a)
    (col : ∀ j k i, j < q → k < q → i < q → ∀ a b, a < d → b < d →
      ∑ c : Fin d, h j i a c.val * h k i c.val b = if j = k then h j i a b else 0)
    (row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0)
    (j u v u₁ v₁ : ℕ) (hj : j < d) (hu : u < q) (hv : v < q) (hu₁ : u₁ < q) (hv₁ : v₁ < q) :
    ∑ b : Fin d, ∑ a' : Fin q, ∑ e : Fin q,
      letterCableKernel h d j b.val u v a'.val e.val * star (letterCableKernel h d j b.val u₁ v₁ a'.val e.val) =
      if u = u₁ ∧ v = v₁ then 1 else 0 := by
  have e := congrFun (congrFun (cableSquare_mul_conjTranspose sa col row) (⟨u, hu⟩, ⟨v, hv⟩, ⟨j, hj⟩))
    (⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, ⟨j, hj⟩)
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [Matrix.conjTranspose_apply, cableSquare, SymPlGH.Decision.Even.Exist.cableMat, Fintype.sum_prod_type,
    Prod.mk.injEq, Fin.mk.injEq, and_true] at e
  rw [sum_rotate3] at e
  simpa only [letterCableKernel] using e

/-- **The output current of the range facts is unique** (Section 14): if `X` and `X'` both satisfy the range facts of a
letter of positive dimension with magic blocks from the same input current, the coordinates of `X` lie in the span of
those of `X'` (the projection on `X'` fixes them). Every coordinate of `X`, tensored with a letter vector, is the
cable of its image under the adjoint cable, which lies in `y ⊗ M`; the cable maps `y ⊗ M` into `X' ⊗ y`. -/
theorem RangeFacts.proj_eq (sa : ∀ j i a b, star (h j i a b) = h j i b a)
    (col : ∀ j k i, j < q → k < q → i < q → ∀ a b, a < d → b < d →
      ∑ c : Fin d, h j i a c.val * h k i c.val b = if j = k then h j i a b else 0)
    (row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0)
    (hd : 0 < d) {m m₁ m₂ : ℕ} {Mc Xc X'c : ℕ → ℕ → ℕ → K}
    (hX : RangeFacts q d h m m₁ Mc Xc) (hX' : RangeFacts q d h m m₂ Mc X'c) (n : ℕ) (hn : n < m₁) (u v : ℕ)
    (hu : u < q) (hv : v < q) :
    ∑ n' : Fin m₂, X'c n'.val u v * ∑ u' : Fin q, ∑ v' : Fin q, star (X'c n'.val u'.val v'.val) * Xc n u'.val v'.val =
      Xc n u v := by
  -- the cable of `e_b ⊗ M_a` at the letter output `0`, and the coefficients of the coordinate `n` of `X`
  obtain ⟨cab, hcab⟩ : ∃ cab : ℕ → ℕ → ℕ → ℕ → K, ∀ a b u v, cab a b u v =
      ∑ a' : Fin q, ∑ e : Fin q, letterCableKernel h d 0 b u v a'.val e.val * Mc a a'.val e.val := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ℕ → K, ∀ b a, γ b a =
      star (∑ u' : Fin q, ∑ v' : Fin q, star (Xc n u'.val v'.val) * cab a b u'.val v'.val) := ⟨_, fun _ _ => rfl⟩
  -- the adjoint range fact at the letter output `0`, conjugated
  have adj : ∀ (b : Fin d) (a' e : Fin q), ∑ u₁ : Fin q, ∑ v₁ : Fin q,
      star (letterCableKernel h d 0 b.val u₁.val v₁.val a'.val e.val) * Xc n u₁.val v₁.val =
        ∑ a : Fin m, γ b.val a.val * Mc a.val a'.val e.val := by
    intro b a' e
    have r := congrArg star (hX.backward n 0 b.val a'.val e.val hn hd b.isLt a'.isLt e.isLt)
    simp only [star_sum, star_mul', star_star] at r
    simp only [hγ, hcab, star_sum, star_mul', star_star]
    rw [r]
    exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => mul_comm _ _
  -- the coordinate `n` of `X` in the span of the cables of `y ⊗ M`
  have span : ∀ u v, u < q → v < q →
      Xc n u v = ∑ p ∈ (Finset.univ : Finset (Fin d × Fin m)), γ p.1.val p.2.val * cab p.2.val p.1.val u v := by
    intro u v hu hv
    have collapse : ∑ u₁ : Fin q, ∑ v₁ : Fin q,
        (if u = u₁.val ∧ v = v₁.val then (1 : K) else 0) * Xc n u₁.val v₁.val = Xc n u v := by
      rw [Finset.sum_eq_single ⟨u, hu⟩, Finset.sum_eq_single ⟨v, hv⟩]
      · simp
      · intro v₁ _ hv₁
        have : ¬ v = v₁.val := fun e => hv₁ (Fin.ext e.symm)
        simp [this]
      · simp
      · intro u₁ _ hu₁
        have : ¬ u = u₁.val := fun e => hu₁ (Fin.ext e.symm)
        simp [this]
      · simp
    calc
      Xc n u v = ∑ u₁ : Fin q, ∑ v₁ : Fin q,
          (if u = u₁.val ∧ v = v₁.val then (1 : K) else 0) * Xc n u₁.val v₁.val := collapse.symm
      _ = ∑ u₁ : Fin q, ∑ v₁ : Fin q, (∑ b : Fin d, ∑ a' : Fin q, ∑ e : Fin q,
            letterCableKernel h d 0 b.val u v a'.val e.val * star (letterCableKernel h d 0 b.val u₁.val v₁.val a'.val e.val)) *
              Xc n u₁.val v₁.val := by
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        rw [letterCableKernel_unitary sa col row 0 u v u₁.val v₁.val hd hu hv u₁.isLt v₁.isLt]
      _ = ∑ b : Fin d, ∑ a' : Fin q, ∑ e : Fin q, ∑ u₁ : Fin q, ∑ v₁ : Fin q,
            letterCableKernel h d 0 b.val u v a'.val e.val *
              (star (letterCableKernel h d 0 b.val u₁.val v₁.val a'.val e.val) * Xc n u₁.val v₁.val) := by
        simp only [Finset.sum_mul, mul_assoc]
        exact sum_rotate5 _
      _ = ∑ b : Fin d, ∑ a' : Fin q, ∑ e : Fin q, letterCableKernel h d 0 b.val u v a'.val e.val *
            ∑ a : Fin m, γ b.val a.val * Mc a.val a'.val e.val := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun e _ => ?_
        rw [← adj b a', Finset.mul_sum]
        exact Finset.sum_congr rfl fun u₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ b : Fin d, ∑ a : Fin m, γ b.val a.val * cab a.val b.val u v := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hcab, Finset.mul_sum]
        rw [sum_rotate3]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun e _ => ?_
        ring
      _ = _ := by rw [Fintype.sum_prod_type]
  rw [span u v hu hv]
  have lhs : ∑ n' : Fin m₂, X'c n'.val u v * ∑ u' : Fin q, ∑ v' : Fin q,
      star (X'c n'.val u'.val v'.val) * Xc n u'.val v'.val =
      ∑ n' : Fin m₂, X'c n'.val u v * ∑ u' : Fin q, ∑ v' : Fin q, star (X'c n'.val u'.val v'.val) *
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin m)), γ p.1.val p.2.val * cab p.2.val p.1.val u'.val v'.val := by
    refine Finset.sum_congr rfl fun n' _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [span u'.val v'.val u'.isLt v'.isLt]
  rw [lhs, proj_linear]
  refine Finset.sum_congr rfl fun p _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  have e := hX'.forward p.1.val p.2.val u v 0 p.1.isLt p.2.isLt hu hv hd
  simp only [← hcab] at e
  exact e

/-- **The range facts of the genuine mate** (Lemma 14.13: a dual letter uses the transition of its
genuine mate with reversed endpoints): if a letter with self-adjoint blocks `h` carries `M` to `N`, its
mate, with the blocks `h_(j i)(a, b) := h_(i j)(b, a)` of the dual letter, carries `N` to `M`. The cable of the mate is
the adjoint cable of the letter with its two letter legs exchanged, so each range fact of the mate is the conjugate
of the other range fact of the letter. -/
theorem RangeFacts.mate (selfAdj : ∀ x y a b, star (h x y a b) = h x y b a) {m m' : ℕ} {Mc Nc : ℕ → ℕ → ℕ → K}
    (R : RangeFacts q d h m m' Mc Nc) : RangeFacts q d (fun j i a b => h i j b a) m' m Nc Mc := by
  constructor
  · intro b n u v j hb hn hu hv hj
    have e := congrArg star (R.2 n j b u v hn hj hb hu hv)
    simp only [star_sum, star_mul', star_star, selfAdj] at e
    calc
      _ = ∑ a : Fin m, (∑ x : Fin q, ∑ y : Fin q, Nc n x.val y.val *
            ∑ a' : Fin q, ∑ e : Fin q, (∑ c : Fin d, h e.val y.val c.val j * h a'.val x.val b c.val) *
              star (Mc a.val a'.val e.val)) * Mc a.val u v := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_swap_pairs]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun e _ => ?_
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ x : Fin q, ∑ y : Fin q, Nc n x.val y.val * ∑ c : Fin d, h v y.val c.val j * h u x.val b c.val := e
      _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm]
  · intro a b'' b₀ k j ha hb'' hb₀ hk hj
    have e := congrArg star (R.1 b₀ a k j b'' hb₀ ha hk hj hb'')
    simp only [star_sum, star_mul', star_star, selfAdj] at e
    calc
      _ = ∑ n : Fin m', star (Nc n.val k j) * (∑ x : Fin q, ∑ y : Fin q, Nc n.val x.val y.val *
            ∑ a' : Fin q, ∑ e₁ : Fin q, (∑ c : Fin d, h e₁.val y.val c.val b'' * h a'.val x.val b₀ c.val) *
              star (Mc a a'.val e₁.val)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_comm]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_swap_pairs]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun e₁ _ => ?_
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a' : Fin q, ∑ e₁ : Fin q, (∑ c : Fin d, h e₁.val j c.val b'' * h a'.val k b₀ c.val) *
            star (Mc a a'.val e₁.val) := e
      _ = _ := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun e₁ _ => ?_
        rw [mul_comm]

end Dual

end TransportLabel

/-- Two orthogonal projections, each fixing the range of the other, are equal: for matrices `B₀`, `B₂` with
`B₂ B₂^* B₀ = B₀` and `B₀ B₀^* B₂ = B₂`, `B₀ B₀^* = B₂ B₂^*`. -/
theorem gram_eq_of_mutual {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
    (B₀ : Matrix X Y ℂ) (B₂ : Matrix X Z ℂ) (h₀ : B₂ * B₂ᴴ * B₀ = B₀) (h₂ : B₀ * B₀ᴴ * B₂ = B₂) :
    B₀ * B₀ᴴ = B₂ * B₂ᴴ := by
  have e1 : B₂ * B₂ᴴ * (B₀ * B₀ᴴ) = B₀ * B₀ᴴ := by rw [← Matrix.mul_assoc, h₀]
  have e2 : B₀ * B₀ᴴ * (B₂ * B₂ᴴ) = B₂ * B₂ᴴ := by rw [← Matrix.mul_assoc, h₂]
  calc
    B₀ * B₀ᴴ = (B₀ * B₀ᴴ)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (B₂ * B₂ᴴ * (B₀ * B₀ᴴ))ᴴ := by rw [e1]
    _ = B₀ * B₀ᴴ * (B₂ * B₂ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := e2

/-- The range of an isometry is the range of its Gram projection. -/
theorem range_mulVecLin_eq_gram {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (J : Matrix X Y ℂ) (iso : Jᴴ * J = 1) :
    LinearMap.range J.mulVecLin = LinearMap.range (J * Jᴴ).mulVecLin := by
  apply le_antisymm
  · have e : J = (J * Jᴴ) * J := by rw [Matrix.mul_assoc, iso, Matrix.mul_one]
    calc
      LinearMap.range J.mulVecLin = LinearMap.range ((J * Jᴴ) * J).mulVecLin := by rw [← e]
      _ ≤ _ := by
        rw [Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (D DL DR C) in
/-- **The coordinates of every key are indexed by a nonempty type**: the classes of a carry, the atoms of a bank
current, a pad or a field current. -/
theorem nonempty_segmentIndex : ∀ k : EntranceTableKey D period phasePeriod DL DR,
    Nonempty (entranceTableSegment D DL DR C k).Index
  | .inl (.inl _) =>
      ⟨SymPlGH.Envelope.fieldReaderClass
        (FieldReaderCycle.rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
        (Classical.arbitrary (Fin q))⟩
  | .inl (.inr (.inl _)) => ⟨DL.root⟩
  | .inl (.inr (.inr _)) => ⟨DR.root⟩
  | .inr (.inl (false, _, _)) => ⟨DL.root⟩
  | .inr (.inl (true, _, _)) => ⟨DR.root⟩
  | .inr (.inr (.inl _)) => ⟨DL.root⟩
  | .inr (.inr (.inr _)) => ⟨DR.root⟩

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The orthonormal coordinates of a key are indexed by a nonempty type. -/
theorem nonempty_S (k : EntranceTableKey D period phasePeriod DL DR) : Nonempty (E.S k) := by
  by_contra hS
  rw [not_nonempty_iff] at hS
  obtain ⟨i⟩ := nonempty_segmentIndex D DL DR C k
  have hJ : E.J k * (E.J k)ᴴ = 0 := by
    ext y z
    simp [Matrix.mul_apply]
  have iso := (entranceTableSegment D DL DR C k).packet.cut.isometry
  have h1 := E.range k
  rw [hJ] at h1
  have h2 : (entranceTableSegment D DL DR C k).packet.cut.chartᴴ *
      ((entranceTableSegment D DL DR C k).packet.cut.chart * (entranceTableSegment D DL DR C k).packet.cut.chartᴴ) *
        (entranceTableSegment D DL DR C k).packet.cut.chart = 1 := by
    rw [← Matrix.mul_assoc, iso, Matrix.one_mul, iso]
  rw [← h1, Matrix.mul_zero, Matrix.zero_mul] at h2
  have h3 := congrFun (congrFun h2 i) i
  simp at h3

/-- **Every old letter has positive dimension.** -/
theorem dim_pos (x : ℕ) (hx : x ∈ E.oldLetters) : 0 < E.dim x := by
  obtain ⟨k, rfl⟩ := (E.mem_oldLetters x).mp hx
  rw [E.dim_index k]
  obtain ⟨s⟩ := E.nonempty_S k
  exact Fin.pos ((E.eX k) s)

/-- **Bank currents with the same coordinate projection are equal**: a bank label is the occupied range of its
current, which is the range of the projection of its coordinates. -/
theorem bankLabel_eq_of_gram (s : Bool) (x x' : TableBank DL DR s)
    (h : E.bankChart s x * (E.bankChart s x)ᴴ = E.bankChart s x' * (E.bankChart s x')ᴴ) : x = x' := by
  cases s
  · rw [(E.bankChart_spec_left x).2, (E.bankChart_spec_left x').2] at h
    rw [← ActualCurrentBank.selected_label (show DL.Label from x),
      ← ActualCurrentBank.selected_label (show DL.Label from x'), ActualCurrentBank.label_eq_iff]
    unfold NativeBasedCurrentPlacement.occupiedRange
    rw [range_mulVecLin_eq_gram _ (L.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected x).iso
        (ActualCurrentBank.selected x).coiso _),
      range_mulVecLin_eq_gram _ (L.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected x').iso
        (ActualCurrentBank.selected x').coiso _), h]
  · rw [(E.bankChart_spec_right x).2, (E.bankChart_spec_right x').2] at h
    rw [← ActualCurrentBank.selected_label (show DR.Label from x),
      ← ActualCurrentBank.selected_label (show DR.Label from x'), ActualCurrentBank.label_eq_iff]
    unfold NativeBasedCurrentPlacement.occupiedRange
    rw [range_mulVecLin_eq_gram _ (T.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected x).iso
        (ActualCurrentBank.selected x).coiso _),
      range_mulVecLin_eq_gram _ (T.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected x').iso
        (ActualCurrentBank.selected x').coiso _), h]

/-- The span statement in the table coordinates, read in `ℂ`: the projection on `x'` fixes the coordinates of `x`. -/
theorem bankChart_proj (s : Bool) (x x' : TableBank DL DR s)
    (h : ∀ n, n < E.dim (E.bankN s x) → ∀ u v, u < q → v < q →
      ∑ n' : Fin (E.dim (E.bankN s x')), E.tableBankCoord s x' n'.val u v *
        ∑ u' : Fin q, ∑ v' : Fin q, star (E.tableBankCoord s x' n'.val u'.val v'.val) *
          E.tableBankCoord s x n u'.val v'.val = E.tableBankCoord s x n u v) :
    E.bankChart s x' * (E.bankChart s x')ᴴ * E.bankChart s x = E.bankChart s x := by
  ext w n
  have e := congrArg E.K.complexEmbedding (h n.val n.isLt w.1.val w.2.val w.1.isLt w.2.isLt)
  simp only [map_sum, map_mul, E.star_emb] at e
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  exact e

/-- **The transport through the dual letter returns the current** (Lemma 14.13: a dual letter uses
the transition of its genuine mate with reversed endpoints): for an old letter `y` and a current `N` of a
bank, `tr (y^v) (tr y N) = N`. The current `N` satisfies the range facts of the mate letter at `tr y N`
(`TransportLabel.RangeFacts.mate`), the output of those range facts is unique up to its span
(`TransportLabel.RangeFacts.proj_eq`, the letter having positive dimension), and a bank current is determined by
the span of its coordinates. -/
theorem letterTr_dual (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) (N : ℕ)
    (hN : N ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.letterTr (y.1, !y.2) (E.letterTr y N) = N := by
  obtain ⟨N₀, rfl⟩ := hN
  rw [E.letterTr_of_mem s y _ ⟨N₀, rfl⟩, E.shoreTr_bankLetter s y N₀]
  rw [E.letterTr_of_mem s (y.1, !y.2) _ ⟨_, rfl⟩, E.shoreTr_bankLetter s (y.1, !y.2)]
  congr 1
  set k := strandKey (C := C) y with hk
  have hk' : strandKey (C := C) (y.1, !y.2) = k := rfl
  rw [hk']
  have old : tableLetterIndex D DL DR k ∈ E.oldLetters := by rw [hk, E.index_strandKey y hy]; exact hy
  set N₁ := (E.letterRange s k y.2 N₀).choose with hN₁
  set N₂ := (E.letterRange s k (!y.2) N₁).choose with hN₂
  have spec₁ : TransportLabel.RangeFacts q (E.dim (tableLetterIndex D DL DR k))
      (E.pass s (tableLetterIndex D DL DR k, y.2)) (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod)
        DL DR s N₀)) (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N₁))
      (E.tableBankCoord s N₀) (E.tableBankCoord s N₁) := (E.letterRange s k y.2 N₀).choose_spec
  have spec₂ : TransportLabel.RangeFacts q (E.dim (tableLetterIndex D DL DR k))
      (E.pass s (tableLetterIndex D DL DR k, !y.2)) (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod)
        DL DR s N₁)) (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N₂))
      (E.tableBankCoord s N₁) (E.tableBankCoord s N₂) := (E.letterRange s k (!y.2) N₁).choose_spec
  have hmate : (fun j i a b => E.pass s (tableLetterIndex D DL DR k, y.2) i j b a) =
      E.pass s (tableLetterIndex D DL DR k, !y.2) := by
    funext j i a b
    exact (E.mate s (tableLetterIndex D DL DR k, y.2) old j i a b).symm
  have spec₁' := spec₁.mate ((E.magic s).selfAdjoint _ old)
  rw [hmate] at spec₁'
  have oldv : (tableLetterIndex D DL DR k, !y.2).1 ∈ E.oldLetters := old
  have sa := (E.magic s).selfAdjoint _ oldv
  have col : ∀ j k' i, j < q → k' < q → i < q → ∀ a b, a < E.dim (tableLetterIndex D DL DR k) →
      b < E.dim (tableLetterIndex D DL DR k) →
      ∑ c : Fin (E.dim (tableLetterIndex D DL DR k)), E.pass s (tableLetterIndex D DL DR k, !y.2) j i a c.val *
        E.pass s (tableLetterIndex D DL DR k, !y.2) k' i c.val b =
        if j = k' then E.pass s (tableLetterIndex D DL DR k, !y.2) j i a b else 0 :=
    fun j k' i hj hk hi a b ha hb => E.pass_colOrth s _ oldv j i k' a b hj hi hk ha hb
  have row := (E.magic s).row _ oldv
  have hd := E.dim_pos _ old
  have to₂ := fun n hn u v hu hv =>
    TransportLabel.RangeFacts.proj_eq sa col row hd spec₁' spec₂ n hn u v hu hv
  have to₀ := fun n hn u v hu hv =>
    TransportLabel.RangeFacts.proj_eq sa col row hd spec₂ spec₁' n hn u v hu hv
  refine E.bankLabel_eq_of_gram s N₂ N₀ ?_
  exact (gram_eq_of_mutual _ _ (E.bankChart_proj s N₀ N₂ to₂) (E.bankChart_proj s N₂ N₀ to₀)).symm

/-- **The transport through the dual of a word returns the current** (Lemma 14.13, finite description): for a word of
old letters and a current of a bank, `tr (X^v) (tr X N) = N`. -/
theorem trW_dualWord (s : Bool) : ∀ (X : Word), (∀ a ∈ X, a.1 ∈ E.oldLetters) → ∀ N : ℕ,
    N ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s →
    trW E.letterTr (WordNode.dualWord X) (trW E.letterTr X N) = N
  | [], _, _, _ => rfl
  | y :: X, hX, N, hN => by
      have hX' : ∀ a ∈ X, a.1 ∈ E.oldLetters := fun a ha => hX a (List.mem_cons_of_mem _ ha)
      rw [dualWord_cons, trW_append]
      change trW E.letterTr (WordNode.dualWord X) (E.letterTr (y.1, !y.2) (E.letterTr y (trW E.letterTr X N))) = N
      rw [E.letterTr_dual s y (hX y List.mem_cons_self) _ (E.trW_strandBank s X N hN)]
      exact trW_dualWord s X hX' N hN

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- **The field `transportedDual`** (Lemma 14.13 and its finite description): the transport through the dual of a word
of old letters returns the current of a vacuum. -/
theorem fold_transportedDual : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s, ∀ X : Word,
    (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → PathChain (I.replayTable FD typing).letterPath 1 X →
      trW E.letterTr (WordNode.dualWord X) (trW E.letterTr X (I.foldVacLetter ω)) = I.foldVacLetter ω := by
  intro s ω hω X hX _
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacLetter_vacuum]
  exact E.trW_dualWord s X hX _ ⟨M, rfl⟩

end EvenTableInputs


end SymPlGH.Record.Direct

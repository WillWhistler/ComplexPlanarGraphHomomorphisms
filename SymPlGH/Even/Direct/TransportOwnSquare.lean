module

public import SymPlGH.Even.Direct.TransportNatural

/-!
# The own square of a letter transport

See Section 14. Let `h_(z x)(b', b)`
be the blocks of the passage of the strand `A_s` through a letter `y` (output colour `z`, input colour `x`), with
orthogonal blocks in every row and every column. Lemma 14.13 passes the current through the letter by the passage from
the right, the inverse of `h`, whose block from `i` to `z` is `h_(i z)`; its cable through `End(A)` at the input
`e_b` sends `E_(a' b'')` to `Σ_(u,v) E_(u v) ⊗ h_(b'' v) h_(a' u) e_b` (`letterCable`). For two currents `M`, `N`
with coordinates `Mc`, `Nc` (matrices of `End(A)`) and the own blocks of Lemma 14.13,
`R_(z x)(a', a) = q conj(Mc a' (x, z)) Mc a (x, z)`, the letter transport `β(n, j; b, a)` (the `Nc`-coordinates
of the cable of `e_b ⊗ Mc a`, `letterTransport`) intertwines the passage of `A_s` through `y ⊗ M` with its
passage through `N ⊗ y` (`letterTransport_ownSquare`, the own square of Lemma 14.13), provided the cable maps
`y ⊗ M` into `N ⊗ y` (`rangeFwd`) and its adjoint maps `N ⊗ y` into `y ⊗ M` (`rangeBack`, the inverse transport of
Lemma 14.13). The proof is a computation with the orthogonality of the blocks in a row and in a column.

* `letterCable`, `letterTransport`, `letterTransport_ownSquare`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace TransportLabel

open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → K)

/-- **The cable of a letter** (for Lemma 14.13): the coefficient of `E_(u v) ⊗ e_j` in the cable of `e_b ⊗ X` through
`End(A)`, for the passage from the right with the blocks `h_(i z)`. -/
def letterCable (b : ℕ) (X : ℕ → ℕ → K) (u v j : ℕ) : K :=
  ∑ a' : Fin q, ∑ b'' : Fin q, (∑ c : Fin d, h b''.val v j c.val * h a'.val u c.val b) * X a'.val b''.val

/-- **The letter transport** (for Lemma 14.13): the `Nc`-coordinates of the cable of `e_b ⊗ Mc a`. -/
def letterTransport (Mc Nc : ℕ → ℕ → ℕ → K) (n j b a : ℕ) : K :=
  ∑ u : Fin q, ∑ v : Fin q, star (Nc n u.val v.val) * letterCable q d h b (Mc a) u.val v.val j

variable {q d h}

omit [StarRing K] in
/-- A threefold sum over `a, b, c` equals the sum in the reversed order `c, b, a`. -/
theorem sum_rev3_own {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → K) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [StarRing K] in
/-- A fourfold sum over `a, b, c, d` equals the sum in the cycled order `b, c, d, a`. -/
theorem sum_cycle4_own {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The own square of a letter transport** (Lemma 14.13, own strand). -/
theorem letterTransport_ownSquare {m m' : ℕ} (Mc Nc : ℕ → ℕ → ℕ → K) (RM RN : ℕ → ℕ → ℕ → ℕ → K)
    (colOrth : ∀ j k b''' b'' c, j < q → k < q → b''' < q → b'' < d → c < d →
      ∑ c' : Fin d, h j k b'' c'.val * h b''' k c'.val c = if j = b''' then h j k b'' c else 0)
    (rowOrth : ∀ k u i b₀ b, k < q → u < q → i < q → b₀ < d → b < d →
      ∑ c' : Fin d, h k u b₀ c'.val * h k i c'.val b = if u = i then h k u b₀ b else 0)
    (ownM : ∀ z x a' a, RM z x a' a = q * star (Mc a' x z) * Mc a x z)
    (ownN : ∀ z x n' n, RN z x n' n = q * star (Nc n' x z) * Nc n x z)
    (rangeFwd : ∀ b a u v j, b < d → a < m → u < q → v < q → j < d →
      ∑ n : Fin m', Nc n.val u v * letterTransport q d h Mc Nc n.val j b a = letterCable q d h b (Mc a) u v j)
    (rangeBack : ∀ n' b'' b₀ k j, n' < m' → b'' < d → b₀ < d → k < q → j < q →
      ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀ a₀.val * star (Mc a₀.val k j) =
        ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) * ∑ c : Fin d, h j v.val b'' c.val * h k u.val c.val b₀)
    (i j : ℕ) (hi : i < q) (hj : j < q) (n' b'' b a : ℕ) (hn' : n' < m') (hb'' : b'' < d) (hb : b < d) (ha : a < m) :
    ∑ n₀ : Fin m', ∑ b₀ : Fin d, (∑ k : Fin q, RN k.val i n' n₀.val * h j k.val b'' b₀.val) *
        letterTransport q d h Mc Nc n₀.val b₀.val b a =
      ∑ b₀ : Fin d, ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val *
        ∑ k : Fin q, h k.val i b₀.val b * RM j k.val a₀.val a := by
  -- both sides equal `q Σ_(v,k,c) conj(Nc n' (i, v)) Mc a (k, j) h_(j v)(b'', c) h_(k i)(c, b)`
  have left : ∑ n₀ : Fin m', ∑ b₀ : Fin d, (∑ k : Fin q, RN k.val i n' n₀.val * h j k.val b'' b₀.val) *
        letterTransport q d h Mc Nc n₀.val b₀.val b a =
      q * ∑ v : Fin q, ∑ k : Fin q, ∑ c : Fin d,
        star (Nc n' i v.val) * Mc a k.val j * (h j v.val b'' c.val * h k.val i c.val b) := by
    calc
      _ = q * ∑ v : Fin q, star (Nc n' i v.val) * ∑ b₀ : Fin d, h j v.val b'' b₀.val *
            ∑ n₀ : Fin m', Nc n₀.val i v.val * letterTransport q d h Mc Nc n₀.val b₀.val b a := by
        calc
          _ = ∑ n₀ : Fin m', ∑ b₀ : Fin d, ∑ v : Fin q, (q : K) * star (Nc n' i v.val) *
                (h j v.val b'' b₀.val * (Nc n₀.val i v.val * letterTransport q d h Mc Nc n₀.val b₀.val b a)) := by
            refine Finset.sum_congr rfl fun n₀ _ => Finset.sum_congr rfl fun b₀ _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ => by rw [ownN]; ring
          _ = ∑ v : Fin q, ∑ b₀ : Fin d, ∑ n₀ : Fin m', (q : K) * star (Nc n' i v.val) *
                (h j v.val b'' b₀.val * (Nc n₀.val i v.val * letterTransport q d h Mc Nc n₀.val b₀.val b a)) :=
            sum_rev3_own _
          _ = _ := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
      _ = q * ∑ v : Fin q, star (Nc n' i v.val) * ∑ b₀ : Fin d, h j v.val b'' b₀.val *
            letterCable q d h b (Mc a) i v.val b₀.val := by
        refine congrArg _ (Finset.sum_congr rfl fun v _ => congrArg _ (Finset.sum_congr rfl fun b₀ _ => ?_))
        rw [rangeFwd b a i v.val b₀.val hb ha hi v.isLt b₀.isLt]
      _ = _ := by
        refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
        simp only [letterCable, Finset.mul_sum, Finset.sum_mul]
        -- contract the column `v`
        have col : ∀ (k b''' : Fin q) (c : Fin d), ∑ b₀ : Fin d, h j v.val b'' b₀.val * h b'''.val v.val b₀.val c.val =
            if j = b'''.val then h j v.val b'' c.val else 0 :=
          fun k b''' c => colOrth j v.val b'''.val b'' c.val hj v.isLt b'''.isLt hb'' c.isLt
        calc
          _ = ∑ k : Fin q, ∑ b''' : Fin q, ∑ c : Fin d, star (Nc n' i v.val) *
                ((∑ b₀ : Fin d, h j v.val b'' b₀.val * h b'''.val v.val b₀.val c.val) * h k.val i c.val b *
                  Mc a k.val b'''.val) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b''' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun b₀ _ => by ring
          _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single ⟨j, hj⟩]
            · exact Finset.sum_congr rfl fun c _ => by rw [col k ⟨j, hj⟩ c]; simp; ring
            · intro b''' _ hne
              have : ¬ j = b'''.val := fun e => hne (Fin.ext e.symm)
              exact Finset.sum_eq_zero fun c _ => by rw [col k b''' c]; simp [this]
            · simp
  have right : ∑ b₀ : Fin d, ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val *
        ∑ k : Fin q, h k.val i b₀.val b * RM j k.val a₀.val a =
      q * ∑ v : Fin q, ∑ k : Fin q, ∑ c : Fin d,
        star (Nc n' i v.val) * Mc a k.val j * (h j v.val b'' c.val * h k.val i c.val b) := by
    calc
      _ = q * ∑ k : Fin q, Mc a k.val j * ∑ b₀ : Fin d, h k.val i b₀.val b *
            ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val * star (Mc a₀.val k.val j) := by
        calc
          _ = ∑ b₀ : Fin d, ∑ a₀ : Fin m, ∑ k : Fin q, (q : K) * Mc a k.val j *
                (h k.val i b₀.val b * (letterTransport q d h Mc Nc n' b'' b₀.val a₀.val * star (Mc a₀.val k.val j))) := by
            refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun a₀ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [ownM]; ring
          _ = ∑ k : Fin q, ∑ b₀ : Fin d, ∑ a₀ : Fin m, (q : K) * Mc a k.val j *
                (h k.val i b₀.val b * (letterTransport q d h Mc Nc n' b'' b₀.val a₀.val * star (Mc a₀.val k.val j))) := by
            rw [sum_rev3_own]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = _ := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
      _ = q * ∑ k : Fin q, Mc a k.val j * ∑ b₀ : Fin d, h k.val i b₀.val b *
            ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) * ∑ c : Fin d, h j v.val b'' c.val * h k.val u.val c.val b₀.val := by
        refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun b₀ _ => ?_))
        rw [rangeBack n' b'' b₀.val k.val j hn' hb'' b₀.isLt k.isLt hj]
      _ = q * ∑ k : Fin q, ∑ u : Fin q, ∑ v : Fin q, ∑ c : Fin d, Mc a k.val j * star (Nc n' u.val v.val) *
            h j v.val b'' c.val * (∑ b₀ : Fin d, h k.val u.val c.val b₀.val * h k.val i b₀.val b) := by
        refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
        simp only [Finset.mul_sum]
        rw [sum_cycle4_own]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun b₀ _ => by ring
      _ = q * ∑ k : Fin q, ∑ v : Fin q, ∑ c : Fin d, Mc a k.val j * star (Nc n' i v.val) *
            h j v.val b'' c.val * h k.val i c.val b := by
        refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
        simp only [fun (u : Fin q) (c : Fin d) => rowOrth k.val u.val i c.val b k.isLt u.isLt hi c.isLt hb]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro u _ hne
          have : ¬ u.val = i := fun e => hne (Fin.ext e)
          simp [this]
        · simp
      _ = _ := by
        refine congrArg _ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
  rw [left, right]

end TransportLabel

end SymPlGH.Record.Direct

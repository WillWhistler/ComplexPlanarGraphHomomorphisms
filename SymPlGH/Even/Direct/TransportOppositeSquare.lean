module

public import SymPlGH.Even.Direct.TransportOwnSquare

/-!
# The code square and the opposite square of a letter transport

Lemmas 14.13 and 14.24 (the square on the rail `A_s`
and its bent form on the rail `A_s^v` compose to the square of the cable through `End(A_s)`, whose restrictions to `M`
and `N` are the frame cables there). A code `P` of `p` colours passes the
strand `A` at a source by a passage `σ(f, c; y, x)` (the code entering at `y`, the strand at `x`, leaving at `c` and
`f`); its frame cable through a current with coordinates `Mc` is the restriction of the cable `X ↦ Σ_l B_(l y) X B_(l c)`
of the blocks `B_(c y)(f, x) = σ(f, c; y, x)` (`currentCode`). For a letter `y` with the blocks `h` of the strand and `g`
of the code, the cable identity of the letter for the code (`CodeCable`: the code passes the cable of `y` through
`End(A)`, with the passage `Bf` of the first source of `y` on the side of the transported current and `Bl` of the last
source on the side of the input current) and the two range facts give the code square of the letter transport
(`letterTransport_codeSquare`). The opposite strand is the code of `q` colours passing by the crossings `s_p`
(Lemma 14.13: the passage of the opposite strand through a current read at the source `p` is the restriction of the
cable
of `s_p`): its cable identity is `OppositeCable`, and the opposite square of the letter transport
(`letterTransport_oppositeSquare`) is the code square at `p = q`.

* `CodeCable`, `currentCode`, `letterTransport_codeSquare`.
* `OppositeCable`, `letterTransport_oppositeSquare`, `currentOpposite`, `stepNatural_opposite`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace TransportLabel

open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {q d p : ℕ}

omit [StarRing K] in
/-- Reordering ten sums: `(k, b₀, u, v, l, u', v', a', b₃, c) ↦ (u, v, a', b₃, k, l, u', v', b₀, c)`. -/
theorem sum_reorder_left {A B C D E F G H I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [Fintype F] [Fintype G] [Fintype H] [Fintype I] [Fintype J]
    (f : A → B → C → D → E → F → G → H → I → J → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f', ∑ g, ∑ h, ∑ i, ∑ j, f a b c d e f' g h i j =
      ∑ c, ∑ d, ∑ h, ∑ i, ∑ a, ∑ e, ∑ f', ∑ g, ∑ b, ∑ j, f a b c d e f' g h i j := by
  let eq : (A × B × C × D × E × F × G × H × I × J) ≃ (C × D × H × I × A × E × F × G × B × J) :=
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.1, p.2.2.2.2.1,
        p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2.2.2.2)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.1, p.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
        p.2.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p : A × B × C × D × E × F × G × H × I × J, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ p : C × D × H × I × A × E × F × G × B × J, f p.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.1 p.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.2.2.2 :=
      Fintype.sum_equiv eq _ _ fun _ => rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

omit [StarRing K] in
/-- Reordering ten sums: `(k, b₀, x, x', l, a', b₃, u, v, c) ↦ (u, v, a', b₃, k, l, x, x', c, b₀)`. -/
theorem sum_reorder_right {A B C D E F G H I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [Fintype F] [Fintype G] [Fintype H] [Fintype I] [Fintype J]
    (f : A → B → C → D → E → F → G → H → I → J → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f', ∑ g, ∑ h, ∑ i, ∑ j, f a b c d e f' g h i j =
      ∑ h, ∑ i, ∑ f', ∑ g, ∑ a, ∑ e, ∑ c, ∑ d, ∑ j, ∑ b, f a b c d e f' g h i j := by
  let eq : (A × B × C × D × E × F × G × H × I × J) ≃ (H × I × F × G × A × E × C × D × J × B) :=
    { toFun := fun p => (p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.1, p.2.2.2.2.1,
        p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.1,
        p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p : A × B × C × D × E × F × G × H × I × J, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ p : H × I × F × G × A × E × C × D × J × B, f p.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.2.2.2.2.1 :=
      Fintype.sum_equiv eq _ _ fun _ => rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

variable (q d p) in
/-- **The cable identity of a letter for a code** (Lemma 14.24 cabled on the two rails of `End(A)`), in entries: for
the
blocks `h` of the strand (`q` colours) and `g` of the code (`p` colours) through the letter, the passages `Bf` (first
source) and `Bl` (last source) of the code through the strand, read as blocks `B l y f x = σ(f, l; y, x)`. -/
def CodeCable (h g : ℕ → ℕ → ℕ → ℕ → K) (Bf Bl : ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  ∀ i j u v a' b''' b'' b, i < p → j < p → u < q → v < q → a' < q → b''' < q → b'' < d → b < d →
    ∑ k : Fin p, ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, Bf l.val i u u'.val * Bf l.val k.val v'.val v *
        ∑ b₀ : Fin d, ∑ c : Fin d, g j k.val b'' b₀.val * h b''' v'.val b₀.val c.val * h a' u'.val c.val b =
      ∑ k : Fin p, ∑ l : Fin p, ∑ x : Fin q, ∑ x' : Fin q, Bl l.val k.val x.val a' * Bl l.val j b''' x'.val *
        ∑ c : Fin d, ∑ b₀ : Fin d, h x'.val v b'' c.val * h x.val u c.val b₀.val * g k.val i b₀.val b

variable (q p) in
/-- **The frame cable of a code through a current** (Section 13): the restriction to the coordinates `coord M`
of the cable `X ↦ Σ_l B_(l y) X B_(l c)` of the passage `B` of the code through the strand, from the code colour `y` to
the code colour `c`. -/
def currentCode (B : ℕ → ℕ → ℕ → ℕ → K) (coord : ℕ → ℕ → ℕ → ℕ → K) (M c y a' a : ℕ) : K :=
  ∑ u : Fin q, ∑ v : Fin q, star (coord M a' u.val v.val) *
    ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, B l.val y u.val u'.val * coord M a u'.val v'.val * B l.val c v'.val v.val

/-- **The code square of a letter transport** (Lemma 14.24 for a transport, Lemma 14.13): with the frame cables of the
two
currents the restricted cables of the code passages `Bl` (input current, last source of `y`) and `Bf` (transported
current, first source), the cable identity of the letter for the code and the two range facts. -/
theorem letterTransport_codeSquare {m m' : ℕ} (h g : ℕ → ℕ → ℕ → ℕ → K) (Bf Bl : ℕ → ℕ → ℕ → ℕ → K)
    (Mc Nc : ℕ → ℕ → ℕ → K) (gM gN : ℕ → ℕ → ℕ → ℕ → K)
    (oppM : ∀ c y a' a, gM c y a' a = ∑ u : Fin q, ∑ v : Fin q, star (Mc a' u.val v.val) *
      ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, Bl l.val y u.val u'.val * Mc a u'.val v'.val * Bl l.val c v'.val v.val)
    (oppN : ∀ c y n' n, gN c y n' n = ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) *
      ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, Bf l.val y u.val u'.val * Nc n u'.val v'.val * Bf l.val c v'.val v.val)
    (cable : CodeCable q d p h g Bf Bl)
    (rangeFwd : ∀ b a u v j, b < d → a < m → u < q → v < q → j < d →
      ∑ n : Fin m', Nc n.val u v * letterTransport q d h Mc Nc n.val j b a = letterCable q d h b (Mc a) u v j)
    (rangeBack : ∀ n' b'' b₀ k j, n' < m' → b'' < d → b₀ < d → k < q → j < q →
      ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀ a₀.val * star (Mc a₀.val k j) =
        ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) * ∑ c : Fin d, h j v.val b'' c.val * h k u.val c.val b₀)
    (i j : ℕ) (hi : i < p) (hj : j < p) (n' b'' b a : ℕ) (hn' : n' < m') (hb'' : b'' < d) (hb : b < d) (ha : a < m) :
    ∑ n₀ : Fin m', ∑ b₀ : Fin d, (∑ k : Fin p, gN k.val i n' n₀.val * g j k.val b'' b₀.val) *
        letterTransport q d h Mc Nc n₀.val b₀.val b a =
      ∑ b₀ : Fin d, ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val *
        ∑ k : Fin p, g k.val i b₀.val b * gM j k.val a₀.val a := by
  -- the common form `Σ_(u,v,a',b''') conj N(u,v) M_a(a',b''') · coef`
  set NM : ℕ → ℕ → ℕ → ℕ → K := fun u v a' b''' => star (Nc n' u v) * Mc a a' b'''
  have left : ∑ n₀ : Fin m', ∑ b₀ : Fin d, (∑ k : Fin p, gN k.val i n' n₀.val * g j k.val b'' b₀.val) *
        letterTransport q d h Mc Nc n₀.val b₀.val b a =
      ∑ u : Fin q, ∑ v : Fin q, ∑ a' : Fin q, ∑ b''' : Fin q, NM u.val v.val a'.val b'''.val *
        (∑ k : Fin p, ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, Bf l.val i u.val u'.val * Bf l.val k.val v'.val v.val *
          ∑ b₀ : Fin d, ∑ c : Fin d, g j k.val b'' b₀.val * h b'''.val v'.val b₀.val c.val * h a'.val u'.val c.val b) := by
    -- move `n₀` innermost and use the forward range fact
    have inner : ∀ (k : Fin p) (b₀ : Fin d), ∑ n₀ : Fin m', gN k.val i n' n₀.val * letterTransport q d h Mc Nc n₀.val b₀.val b a =
        ∑ u : Fin q, ∑ v : Fin q, ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, star (Nc n' u.val v.val) *
          Bf l.val i u.val u'.val * Bf l.val k.val v'.val v.val * letterCable q d h b (Mc a) u'.val v'.val b₀.val := by
      intro k b₀
      simp only [oppN, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [← rangeFwd b a u'.val v'.val b₀.val hb ha u'.isLt v'.isLt b₀.isLt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n₀ _ => by ring
    calc
      _ = ∑ k : Fin p, ∑ b₀ : Fin d, g j k.val b'' b₀.val *
            ∑ n₀ : Fin m', gN k.val i n' n₀.val * letterTransport q d h Mc Nc n₀.val b₀.val b a := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum_rev3_own]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun n₀ _ => ?_
        ring
      _ = ∑ k : Fin p, ∑ b₀ : Fin d, ∑ u : Fin q, ∑ v : Fin q, ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q,
            ∑ a' : Fin q, ∑ b₃ : Fin q, ∑ c : Fin d, g j k.val b'' b₀.val * (star (Nc n' u.val v.val) *
              Bf l.val i u.val u'.val * Bf l.val k.val v'.val v.val *
              ((h b₃.val v'.val b₀.val c.val * h a'.val u'.val c.val b) * Mc a a'.val b₃.val)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b₀ _ => ?_
        rw [inner k b₀]
        simp only [letterCable, Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
        rw [sum_reorder_left]
        simp only [NM, Finset.mul_sum]
        repeat' refine Finset.sum_congr rfl fun _ _ => ?_
        ring
  have right : ∑ b₀ : Fin d, ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val *
        ∑ k : Fin p, g k.val i b₀.val b * gM j k.val a₀.val a =
      ∑ u : Fin q, ∑ v : Fin q, ∑ a' : Fin q, ∑ b₃ : Fin q, NM u.val v.val a'.val b₃.val *
        (∑ k : Fin p, ∑ l : Fin p, ∑ x : Fin q, ∑ x' : Fin q, Bl l.val k.val x.val a'.val * Bl l.val j b₃.val x'.val *
          ∑ c : Fin d, ∑ b₀ : Fin d, h x'.val v.val b'' c.val * h x.val u.val c.val b₀.val * g k.val i b₀.val b) := by
    have innerR : ∀ (k : Fin p) (b₀ : Fin d), ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val *
          gM j k.val a₀.val a =
        ∑ x : Fin q, ∑ x' : Fin q, (∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) *
            ∑ c : Fin d, h x'.val v.val b'' c.val * h x.val u.val c.val b₀.val) *
          ∑ l : Fin p, ∑ a' : Fin q, ∑ b₃ : Fin q, Bl l.val k.val x.val a'.val * Mc a a'.val b₃.val *
            Bl l.val j b₃.val x'.val := by
      intro k b₀
      conv_lhs => simp only [oppM, Finset.mul_sum]
      calc
        _ = ∑ x : Fin q, ∑ x' : Fin q, (∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val *
              star (Mc a₀.val x.val x'.val)) *
            ∑ l : Fin p, ∑ a' : Fin q, ∑ b₃ : Fin q, Bl l.val k.val x.val a'.val * Mc a a'.val b₃.val *
              Bl l.val j b₃.val x'.val := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun a₀ _ => by ring
        _ = _ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [rangeBack n' b'' b₀.val x.val x'.val hn' hb'' b₀.isLt x.isLt x'.isLt]
    calc
      _ = ∑ k : Fin p, ∑ b₀ : Fin d, g k.val i b₀.val b *
            ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val * gM j k.val a₀.val a := by
        simp only [Finset.mul_sum]
        rw [sum_rev3_own]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun a₀ _ => by ring
      _ = ∑ k : Fin p, ∑ b₀ : Fin d, ∑ x : Fin q, ∑ x' : Fin q, ∑ l : Fin p, ∑ a' : Fin q, ∑ b₃ : Fin q,
            ∑ u : Fin q, ∑ v : Fin q, ∑ c : Fin d, g k.val i b₀.val b * (star (Nc n' u.val v.val) *
              (h x'.val v.val b'' c.val * h x.val u.val c.val b₀.val) *
              (Bl l.val k.val x.val a'.val * Mc a a'.val b₃.val * Bl l.val j b₃.val x'.val)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b₀ _ => ?_
        rw [innerR k b₀]
        simp only [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
        rw [sum_reorder_right]
        simp only [NM, Finset.mul_sum]
        repeat' refine Finset.sum_congr rfl fun _ _ => ?_
        ring
  rw [left, right]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b₃ _ => ?_
  rw [cable i j u.val v.val a'.val b₃.val b'' b hi hj u.isLt v.isLt a'.isLt b₃.isLt hb'' hb]

/-- **The cable identity of a letter for the opposite strand** (Lemma 14.13, the two cubes cabled on the rails of
`End(A)`): the cable identity of the letter for the opposite strand read as a code of `q` colours, for the own blocks
`h` and the opposite blocks `g` of the letter and the crossings `Bf` (first source) and `Bl` (last source). -/
def OppositeCable (h g : ℕ → ℕ → ℕ → ℕ → K) (Bf Bl : ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  CodeCable q d q h g Bf Bl

/-- **The opposite square of a letter transport** (Lemma 14.13, opposite strand): with the opposite blocks of the
two currents the restricted cables of the crossings `Bl` (input current, last source of `y`) and `Bf` (transported
current, first source), the cable identity of the letter and the two range facts. -/
theorem letterTransport_oppositeSquare {m m' : ℕ} (h g : ℕ → ℕ → ℕ → ℕ → K) (Bf Bl : ℕ → ℕ → ℕ → ℕ → K)
    (Mc Nc : ℕ → ℕ → ℕ → K) (gM gN : ℕ → ℕ → ℕ → ℕ → K)
    (oppM : ∀ c y a' a, gM c y a' a = ∑ u : Fin q, ∑ v : Fin q, star (Mc a' u.val v.val) *
      ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q, Bl l.val y u.val u'.val * Mc a u'.val v'.val * Bl l.val c v'.val v.val)
    (oppN : ∀ c y n' n, gN c y n' n = ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) *
      ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q, Bf l.val y u.val u'.val * Nc n u'.val v'.val * Bf l.val c v'.val v.val)
    (cable : OppositeCable (q := q) (d := d) h g Bf Bl)
    (rangeFwd : ∀ b a u v j, b < d → a < m → u < q → v < q → j < d →
      ∑ n : Fin m', Nc n.val u v * letterTransport q d h Mc Nc n.val j b a = letterCable q d h b (Mc a) u v j)
    (rangeBack : ∀ n' b'' b₀ k j, n' < m' → b'' < d → b₀ < d → k < q → j < q →
      ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀ a₀.val * star (Mc a₀.val k j) =
        ∑ u : Fin q, ∑ v : Fin q, star (Nc n' u.val v.val) * ∑ c : Fin d, h j v.val b'' c.val * h k u.val c.val b₀)
    (i j : ℕ) (hi : i < q) (hj : j < q) (n' b'' b a : ℕ) (hn' : n' < m') (hb'' : b'' < d) (hb : b < d) (ha : a < m) :
    ∑ n₀ : Fin m', ∑ b₀ : Fin d, (∑ k : Fin q, gN k.val i n' n₀.val * g j k.val b'' b₀.val) *
        letterTransport q d h Mc Nc n₀.val b₀.val b a =
      ∑ b₀ : Fin d, ∑ a₀ : Fin m, letterTransport q d h Mc Nc n' b'' b₀.val a₀.val *
        ∑ k : Fin q, g k.val i b₀.val b * gM j k.val a₀.val a :=
  letterTransport_codeSquare h g Bf Bl Mc Nc gM gN oppM oppN cable rangeFwd rangeBack i j hi hj n' b'' b a hn' hb'' hb ha

/-- The blocks of the passage of the opposite strand through a current with the coordinates `coord M`, read with
the crossing `B` (Lemma 14.13): the restriction of the cable `X ↦ Σ_l B_(l y) X B_(l c)`, the frame cable `currentCode`
of
a code with `q` colours. -/
abbrev currentOpposite (B : ℕ → ℕ → ℕ → ℕ → K) (coord : ℕ → ℕ → ℕ → ℕ → K) (M c y a' a : ℕ) : K :=
  currentCode q q B coord M c y a' a

end TransportLabel

end SymPlGH.Record.Direct

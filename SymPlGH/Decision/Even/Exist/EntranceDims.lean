module

public import SymPlGH.Even.Direct.Seed.SeedEntrance
public import SymPlGH.Even.Direct.IslandOppositeCube

/-!
# The words of the entrance are not zero

Section 14 and Lemmas 14.13 and 14.20: the strings and the decoder
words of the vertex states of entrance coupons have nonzero dimension. The edge identity `γ_L(x) γ_R(y) κ(x, y) =
e · H_(xy)²` is not zero (the block of a Hadamard table has no zero entry), so the class vectors of the strings of
grade one are not zero; the junction `J(v_j) = v_1 ⊗ v_(j-1)` carries this to every grade (`exists_vec`); and the
vertex identity `c · f(a) · γ(a)^j · v_j(a)` carries it to the decoder word of a state whose field is not zero
(`prod_zword_pos`). A sum over the assignments of a word that is not zero has a valid assignment, so the word has
nonzero dimension (`prod_pos_of_valid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A word with a valid assignment has nonzero dimension. -/
theorem prod_pos_of_valid {dim : ℕ → ℕ} : ∀ {W : Word} {y : List ℕ}, Valid dim W y →
    0 < (W.map fun a => dim a.1).prod
  | [], [], _ => by simp
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 => by
      rw [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (Nat.zero_lt_of_lt h1) (prod_pos_of_valid h2)

/-- A sum over the assignments of a word that is not zero has a valid assignment with a nonzero term. -/
theorem exists_valid_of_sumOver_ne {K : Type} [AddCommMonoid K] {dim : ℕ → ℕ} :
    ∀ {W : Word} {f : List ℕ → K}, sumOver dim W f ≠ 0 → ∃ y, Valid dim W y ∧ f y ≠ 0
  | [], f, h => ⟨[], List.Forall₂.nil, h⟩
  | a :: W, f, h => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, hy, hy0⟩ := exists_valid_of_sumOver_ne hi
    exact ⟨i.val :: y, List.Forall₂.cons i.isLt hy, hy0⟩

namespace EntranceCoupons

variable {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'} {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (ent : EntranceCoupons T ι block field)

include ent in
/-- The block of the datum has no zero entry: it reads the Hadamard matrix of the table. -/
theorem block_ne {x y : ℕ} (hx : x < T.q) (hy : y < T.q) : block x y ≠ 0 := by
  intro h0
  have h := ent.hadamard x y hx hy
  rw [h0, map_zero] at h
  have e := hadamard_entry_norm T.hadamard ⟨x, hx⟩ ⟨y, hy⟩
  rw [← natEntry_fin_fin (H := T.H)] at e
  simp only at e
  rw [h, mul_zero] at e
  exact zero_ne_one e

/-- **The class vectors of the strings of grade one are not zero** (the edge identity). -/
theorem exists_vec_one (hq : 0 < T.q) (s : Bool) {x : ℕ} (hx : x < T.q) :
    ∃ y, Valid T.alphabet.dim (ent.str s 1) y ∧ ent.vec s 1 x y ≠ 0 := by
  have key : ∀ x y, x < T.q → y < T.q →
      (∃ w, Valid T.alphabet.dim (ent.str true 1) w ∧ ent.vec true 1 y w ≠ 0) ∧
        (∃ w', Valid T.alphabet.dim (ent.str false 1) w' ∧ ent.vec false 1 x w' ≠ 0) := by
    intro x y hx hy
    have h := ent.edgeValue x y hx hy
    have hne : ι (ent.econst * block x y ^ 2) ≠ 0 :=
      (map_ne_zero ι).mpr (mul_ne_zero ent.econst_ne (pow_ne_zero 2 (ent.block_ne hx hy)))
    rw [← h] at hne
    obtain ⟨w, hw, hw0⟩ := exists_valid_of_sumOver_ne (right_ne_zero_of_mul hne)
    obtain ⟨w', hw', hw'0⟩ := exists_valid_of_sumOver_ne hw0
    exact ⟨⟨w, hw, left_ne_zero_of_mul (left_ne_zero_of_mul hw'0)⟩, ⟨w', hw', right_ne_zero_of_mul hw'0⟩⟩
  cases s
  · exact (key x 0 hx hq).2
  · exact (key 0 x hq hx).1

/-- **The class vectors of the strings of every grade are not zero** (the junctions). -/
theorem exists_vec (hq : 0 < T.q) (s : Bool) : ∀ j, 1 ≤ j → j ≤ ent.N → ∀ x < T.q,
    ∃ y, Valid T.alphabet.dim (ent.str s j) y ∧ ent.vec s j x y ≠ 0 := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro h1 hj x hx
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ent.exists_vec_one hq s hx
    · obtain ⟨w, hw, hw0⟩ := ent.exists_vec_one hq s hx
      obtain ⟨y'', hy'', hy''0⟩ := ih (by omega) (by omega) x hx
      have hp : predGrade ent.N (j + 1) = j := by unfold predGrade; split_ifs <;> omega
      have h := ent.jnValue s (j + 1) h1 hj x hx w y'' hw (by rw [hp]; exact hy'')
      rw [hp] at h
      have hne : ent.vec s 1 x w * ent.vec s j x y'' ≠ 0 := mul_ne_zero hw0 hy''0
      rw [← h] at hne
      obtain ⟨y, hy, hy0⟩ := exists_valid_of_sumOver_ne hne
      exact ⟨y, hy, right_ne_zero_of_mul hy0⟩

/-- **The strings have nonzero dimension.** -/
theorem prod_str_pos (hq : 0 < T.q) (s : Bool) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ ent.N) :
    0 < ((ent.str s j).map fun a => T.alphabet.dim a.1).prod := by
  obtain ⟨y, hy, -⟩ := ent.exists_vec hq s j h1 hj 0 hq
  exact prod_pos_of_valid hy

/-- **The decoder word of a vertex state with a nonzero field has nonzero dimension** (the vertex identity). -/
theorem prod_zword_pos (hq : 0 < T.q) {s : Bool} {n : ℕ} (hn : n < ent.fieldCount s) {a : ℕ} (ha : a < T.q)
    (hf : field s n a ≠ 0) : 0 < ((ent.zword s n).map fun a => T.alphabet.dim a.1).prod := by
  obtain ⟨t, ht, ht0⟩ := ent.exists_vec hq s (ent.grade s n) (ent.grade_pos s n) (ent.grade_le s n) a ha
  have h := ent.vertexValue s n hn a ha t ht
  have hg : ent.gauge s a ≠ 0 := by
    intro h0
    have hp := ent.gauge_pow s a ha
    rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp ent.N_pos)] at hp
    exact zero_ne_one hp
  have hne : ι (ent.vconst s n) * ι (field s n a) * ent.gauge s a ^ ent.grade s n *
      ent.vec s (ent.grade s n) a t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr (ent.vconst_ne s n)) ((map_ne_zero ι).mpr hf))
      (pow_ne_zero _ hg)) ht0
  rw [← h] at hne
  obtain ⟨z, hz, -⟩ := exists_valid_of_sumOver_ne hne
  exact prod_pos_of_valid hz

end EntranceCoupons

end SymPlGH.Record.Direct

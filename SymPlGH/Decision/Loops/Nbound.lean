module

public import SymPlGH.Decision.Loops.Count
public import SymPlGH.Decision.Loops.Lattice
public import SymPlGH.Algorithm.Basic

/-!
# The derivation length of trivial loops (Section 44)

Section 44: if the row count of the loop is zero modulo the rows, integer coefficients expressing it as their
combination are taken by Smith reduction, enough transported relators with the opposite signs are inserted to
give literal zero counts, the returns are sorted by the preceding commutations and inverse pairs cancelled;
this gives an elementary derivation to the empty word. The coefficients are bounded by Cramer's rule on a
nonzero maximal minor (`exists_small_coeffs`); the number of distinct relators of length at most `ℓ` over the
`2 k²` letters is at most `(2k² + 1)^(ℓ+1)`. `Nbound k ℓ L` bounds the derivation of a trivial loop of length `L` on
every graph with at most `k` vertices and relators of length at most `ℓ`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph}

/-! ### Row norms -/

/-- The absolute edge counts of a word sum to at most its length. -/
theorem sum_abs_cntE (w : List g.Letter) : ∑ e : Fin g.nv × g.Pos, |cntE e w| ≤ w.length := by
  classical
  induction w with
  | nil => simp
  | cons a w ih =>
    have h1 : ∀ e : Fin g.nv × g.Pos, |cntE e (a :: w)| ≤ (if edgeOf a = e then 1 else 0) + |cntE e w| := by
      intro e
      rw [cntE_cons]
      refine (abs_add_le _ _).trans ?_
      split_ifs
      · obtain ⟨x, c, s⟩ := a; cases s <;> simp [sgn]
      · simp
    have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h1 e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at h2
    simp only [Finset.mem_univ, ite_true] at h2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

namespace SpanTree

variable {b : Fin g.nv} (T : SpanTree g b)

/-- The absolute tree counts of a word sum to at most its length. -/
theorem sum_abs_cnt (w : List g.Letter) : ∑ e, |T.cnt w e| ≤ w.length := by
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) (sum_abs_cntE w)
  unfold cnt; split_ifs <;> simp

/-- The absolute row of a relation sums to at most its length. -/
theorem sum_abs_row (r : List g.Letter) : ∑ e, |T.row r e| ≤ r.length := by
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) (T.sum_abs_cnt r)
  unfold row; split_ifs <;> simp

end SpanTree

/-! ### Counting -/

/-- The number of positions is at most the number of vertices (the parts are nonempty). -/
theorem card_pos_le (hc : g.Checks) : g.hL * g.hR ≤ g.nv := by
  have h := Fintype.card_le_of_surjective g.part fun c => hc.structural.1 c
  simpa using h

/-- There are `nv · hL · hR` edges. -/
theorem card_edge (g : LoopGraph) : Fintype.card (Fin g.nv × g.Pos) = g.nv * (g.hL * g.hR) := by simp

/-- There are `2 nv · hL · hR` letters. -/
theorem card_letter (g : LoopGraph) : Fintype.card g.Letter = g.nv * (g.hL * g.hR * 2) := by simp

/-- **There are at most `(N + 1)^(ℓ + 1)` distinct relators of length at most `ℓ`** over `N` letters. -/
theorem length_dedup_rels {ℓ : ℕ} (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) :
    g.rels.dedup.length ≤ (Fintype.card g.Letter + 1) ^ (ℓ + 1) := by
  classical
  let f : List g.Letter → (Fin (ℓ + 1) → Option g.Letter) := fun l i => l[i.val]?
  have hinj : ∀ l ∈ g.rels.dedup, ∀ l' ∈ g.rels.dedup, f l = f l' → l = l' := by
    intro l hl l' hl' h
    have h1 := hℓ l (List.mem_dedup.1 hl)
    have h2 := hℓ l' (List.mem_dedup.1 hl')
    apply List.ext_getElem?
    intro i
    by_cases hi : i < ℓ + 1
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hnd : (g.rels.dedup.map f).Nodup := (List.nodup_dedup g.rels).map_on hinj
  have := hnd.length_le_card
  simpa [Fintype.card_fun, Fintype.card_option] using this

/-! ### The bound -/

/-- `coefB` in natural numbers. -/
def coefN (m E ℓ V : ℕ) : ℕ := ℓ ^ E * (1 + V + m * ℓ ^ E * ℓ)

/-- The coefficient bound is the cast of its natural form. -/
theorem coefB_eq (m E ℓ V : ℕ) : coefB m E (ℓ : ℤ) (V : ℤ) = (coefN m E ℓ V : ℤ) := by
  simp [coefB, coefN]

/-- For `ℓ ≥ 1`, the coefficient bound `coefN` is monotone in all arguments. -/
theorem coefN_mono {m E ℓ V m' E' ℓ' V' : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ m') (hE : E ≤ E') (hl : ℓ ≤ ℓ')
    (hV : V ≤ V') : coefN m E ℓ V ≤ coefN m' E' ℓ' V' := by
  unfold coefN
  have p1 : ℓ ^ E ≤ ℓ' ^ E' :=
    (Nat.pow_le_pow_left hl E).trans (Nat.pow_le_pow_right (by omega) hE)
  have a := Nat.mul_le_mul (Nat.mul_le_mul hm p1) hl
  exact Nat.mul_le_mul p1 (Nat.add_le_add (Nat.add_le_add le_rfl hV) a)

/-- The cancellation step bound is monotone in both arguments. -/
theorem cancelStep_mono₂ {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    SpanTree.cancelStep m n ≤ SpanTree.cancelStep m' n' := by
  unfold SpanTree.cancelStep
  have := loopCost_mono (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hm) (Nat.mul_le_mul_left 2 hn)
  omega

/-- The cancellation cost is monotone in both arguments. -/
theorem cancelCost_mono₂ {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    SpanTree.cancelCost m n ≤ SpanTree.cancelCost m' n' :=
  Nat.mul_le_mul hm (cancelStep_mono₂ hm hn)

/-- The relation cost bound is monotone in all arguments. -/
theorem relCost_mono {n ℓ L S n' ℓ' L' S' : ℕ} (hn : n ≤ n') (hl : ℓ ≤ ℓ') (hL : L ≤ L') (hS : S ≤ S') :
    SpanTree.relCost n ℓ L S ≤ SpanTree.relCost n' ℓ' L' S' := by
  unfold SpanTree.relCost
  have h1 : L + S * (2 * n + ℓ) ≤ L' + S' * (2 * n' + ℓ') :=
    Nat.add_le_add hL (Nat.mul_le_mul hS (by omega))
  have := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hS (Nat.add_le_add_right hn 1))
    (Nat.mul_le_mul hn h1)) (cancelCost_mono₂ h1 hn)
  exact this

/-- The number of distinct relators allowed by `k` and `ℓ`. -/
def relBound (k ℓ : ℕ) : ℕ := (2 * k * k + 1) ^ (ℓ + 1)

/-- **The derivation length** for a trivial loop of length `L`, on graphs with at most `k` vertices and relators
of length at most `ℓ`. -/
def Nbound (k ℓ L : ℕ) : ℕ :=
  SpanTree.relCost k (max ℓ 1) L (relBound k ℓ * coefN (relBound k ℓ) (k * k) (max ℓ 1) L)

namespace SpanTree

variable {b : Fin g.nv} (T : SpanTree g b)

/-- **Small coefficients**: a count in the row lattice is a combination of rows with coefficients of total size
at most `m · coefN m E ℓ |w|`. -/
theorem exists_small {ℓ : ℕ} (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) {w : List g.Letter}
    (hin : T.InL (T.cnt w)) :
    ∃ c : Fin g.rels.dedup.length → ℤ, (∀ e, T.cnt w e = ∑ i, c i * T.row (g.rels.dedup.get i) e) ∧
      csize c ≤ g.rels.dedup.length *
        coefN g.rels.dedup.length (Fintype.card (Fin g.nv × g.Pos)) (max ℓ 1) w.length := by
  classical
  obtain ⟨y, hy⟩ := hin
  set E := Fintype.card (Fin g.nv × g.Pos)
  let eq := Fintype.equivFin (Fin g.nv × g.Pos)
  let R : Fin g.rels.dedup.length → Fin E → ℤ := fun i j => T.row (g.rels.dedup.get i) (eq.symm j)
  have hl1 : (1 : ℤ) ≤ ((max ℓ 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right ℓ 1
  have hR : ∀ i, ∑ j, |R i j| ≤ ((max ℓ 1 : ℕ) : ℤ) := by
    intro i
    have h1 : ∑ j, |R i j| = ∑ e, |T.row (g.rels.dedup.get i) e| :=
      Equiv.sum_comp eq.symm (fun e => |T.row (g.rels.dedup.get i) e|)
    rw [h1]
    refine (T.sum_abs_row _).trans ?_
    have := hℓ _ (List.mem_dedup.1 (List.get_mem g.rels.dedup i))
    exact_mod_cast this.trans (le_max_left ℓ 1)
  obtain ⟨x, hx, hxb⟩ := exists_small_coeffs R hl1 hR y
  have hV : ∑ j, |∑ i, y i * R i j| ≤ (w.length : ℤ) := by
    have h1 : ∑ j, |∑ i, y i * R i j| = ∑ e, |T.cnt w e| := by
      rw [← Equiv.sum_comp eq.symm (fun e => |T.cnt w e|)]
      exact Finset.sum_congr rfl fun j _ => by rw [hy]
    rw [h1]; exact T.sum_abs_cnt w
  refine ⟨x, fun e => ?_, ?_⟩
  · have := hx (eq e)
    simp only [R, Equiv.symm_apply_apply] at this
    rw [hy, this]
  · unfold csize
    have hb : ∀ i, (x i).natAbs ≤ coefN g.rels.dedup.length E (max ℓ 1) w.length := by
      intro i
      have h1 := hxb i
      have hVn : (0 : ℤ) ≤ ∑ j, |∑ i, y i * R i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨V, hVeq⟩ : ∃ V : ℕ, (V : ℤ) = ∑ j, |∑ i, y i * R i j| := ⟨_, Int.toNat_of_nonneg hVn⟩
      rw [← hVeq, coefB_eq] at h1
      have hVle : V ≤ w.length := by exact_mod_cast hVeq ▸ hV
      have h2 : (x i).natAbs ≤ coefN g.rels.dedup.length E (max ℓ 1) V := by
        have : ((x i).natAbs : ℤ) = |x i| := Int.natCast_natAbs (x i)
        exact_mod_cast this ▸ h1
      exact h2.trans (coefN_mono (le_max_right ℓ 1) le_rfl le_rfl le_rfl hVle)
    calc ∑ i, (x i).natAbs ≤ ∑ _i : Fin g.rels.dedup.length, coefN g.rels.dedup.length E (max ℓ 1) w.length :=
          Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp

/-- **Trivial loops have derivations of length at most `Nbound`** (Section 44). -/
theorem StepLe.nbound (hc : g.Checks) {k ℓ : ℕ} (hk : g.nv ≤ k) (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ)
    {w : List g.Letter} (hw : g.Path b b w) (hin : T.InL (T.cnt w)) :
    g.StepLe b b (Nbound k ℓ w.length) w [] := by
  obtain ⟨c, hcnt, hsize⟩ := T.exists_small hℓ hin
  have h := StepLe.of_InL T hc (fun r hr => (hℓ r hr).trans (le_max_left ℓ 1)) hw c hcnt
  refine h.mono (relCost_mono hk le_rfl le_rfl (hsize.trans ?_))
  have hm : g.rels.dedup.length ≤ relBound k ℓ := by
    refine (length_dedup_rels hℓ).trans (Nat.pow_le_pow_left ?_ _)
    rw [card_letter]
    have := card_pos_le hc
    have h1 : g.nv * (g.hL * g.hR * 2) ≤ k * (k * 2) := Nat.mul_le_mul hk (by omega)
    have h2 : k * (k * 2) = 2 * k * k := by rw [Nat.mul_comm k 2, ← Nat.mul_assoc, Nat.mul_comm k 2]
    omega
  have hE : Fintype.card (Fin g.nv × g.Pos) ≤ k * k := by
    rw [card_edge]; exact Nat.mul_le_mul hk ((card_pos_le hc).trans hk)
  exact Nat.mul_le_mul hm (coefN_mono (le_max_right ℓ 1) hm hE le_rfl le_rfl)

end SpanTree

/-! ### Primitive recursion -/

section Primrec

open SymPlGH.Algorithm

private theorem hpow : Primrec₂ (fun a b : ℕ => a ^ b) := primrec₂_natPow

variable {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ : α → ℕ}

/-- `loopCost` is primitive recursive in its arguments. -/
theorem loopCost_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => loopCost (f₁ a) (f₂ a) := by
  unfold loopCost
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 1602)
    (Primrec.nat_add.comp h₁ h₂)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3200) h₁) h₂))
    (Primrec.const 10)

/-- `SpanTree.cancelCost` is primitive recursive in its arguments. -/
theorem cancelCost_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) :
    Primrec fun a => SpanTree.cancelCost (f₁ a) (f₂ a) := by
  unfold SpanTree.cancelCost SpanTree.cancelStep
  have h2n := Primrec.nat_mul.comp (Primrec.const 2) h₂
  exact Primrec.nat_mul.comp h₁ (Primrec.nat_add.comp
    (loopCost_primrec' (Primrec.nat_mul.comp h2n h₁) h2n) h2n)

/-- `SpanTree.relCost` is primitive recursive in its arguments. -/
theorem relCost_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => SpanTree.relCost (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold SpanTree.relCost
  have hm := Primrec.nat_add.comp h₃ (Primrec.nat_mul.comp h₄
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h₁) h₂))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp h₄ (Primrec.succ.comp h₁))
    (Primrec.nat_mul.comp h₁ hm)) (cancelCost_primrec' hm h₁)

/-- `coefN` is primitive recursive in its arguments. -/
theorem coefN_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => coefN (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold coefN
  have hp := hpow.comp h₃ h₂
  exact Primrec.nat_mul.comp hp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) h₄)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp h₁ hp) h₃))

/-- `relBound` is primitive recursive in its arguments. -/
theorem relBound_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => relBound (f₁ a) (f₂ a) := by
  unfold relBound
  exact hpow.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) h₁) h₁))
    (Primrec.succ.comp h₂)

/-- **`Nbound` is primitive recursive.** -/
theorem Nbound_primrec : Primrec fun p : ℕ × ℕ × ℕ => Nbound p.1 p.2.1 p.2.2 := by
  unfold Nbound
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hl : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hl1 := Primrec.nat_max.comp hl (Primrec.const 1)
  have hr := relBound_primrec' hk hl
  exact relCost_primrec' hk hl1 hL (Primrec.nat_mul.comp hr
    (coefN_primrec' hr (Primrec.nat_mul.comp hk hk) hl1 hL))

end Primrec

end LoopGraph

end SymPlGH.Decision.Loops

module

public import SymPlGH.Paper.RealHadamard.MarksReduction

/-!
# Two-mark values of the twinned double

Colourings of the twinned double `M(H)` are a shore, a Hadamard index and a
twin bit at every vertex. Fix at most two pinned vertices with prescribed
colours, and allowed shores at every vertex. For a proper shore assignment the
weighted sum factors into the sum over the twin bits, which is `2` at a free
vertex of even degree, `0` at a free vertex of odd degree and a sign at a pin,
times the pinned sum over Hadamard indices of `∏ₑ H(a_left, a_right)`.

* With all shores prescribed (sorted mode), the value is `c ε` for an integer
  `c` independent of the pins and a sign `ε ∈ {0, 1, -1}`.
* With shores prescribed only at the pins (ordinary mode), the value is
  again `c ε`: the pinned sum depends on the shore assignment only through
  the pins, and the number of proper shore assignments extending prescribed
  shores at the pins is zero or one fixed number, since two proper shore
  assignments differ by a pattern constant along every edge.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

theorem isSign_prod {ι : Type} (s : Finset ι) (f : ι → ℤ) (h : ∀ i, IsSign (f i)) :
    IsSign (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsSign (fun _ _ ha hb => ha.mul hb) (Or.inr (Or.inl rfl))
    (fun i _ => h i)

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E]

/-- The weight of a twin bit: a pinned vertex `w` admits only the bit `β w`. -/
def bitPin (P : W → Bool) (β : W → Bool) (w : W) (u : Bool) : ℤ :=
  if P w then (if u = β w then 1 else 0) else 1

/-- The sum over the twin bits. -/
def bitFactor (G : MultiGraph W E) (P β : W → Bool) : ℤ :=
  ∏ w, ∑ u : Bool, bitPin P β w u * ((-1 : ℤ) ^ u.toNat) ^ degree G w

theorem sum_bits_pinned (G : MultiGraph W E) (P β : W → Bool) :
    ∑ b : W → Bool, (∏ w, bitPin P β w (b w)) *
        ∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat)) =
      bitFactor G P β := by
  have h1 : ∀ b : W → Bool,
      ∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat)) =
        ∏ v, ((-1 : ℤ) ^ (b v).toNat) ^ degree G v := by
    intro b
    simp only [pow_add, Finset.prod_mul_distrib]
    rw [prod_comp_endpoint G.src (fun v => (-1 : ℤ) ^ (b v).toNat),
      prod_comp_endpoint G.dst (fun v => (-1 : ℤ) ^ (b v).toNat),
      ← Finset.prod_mul_distrib]
    simp only [degree, pow_add]
  simp_rw [h1, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun w (u : Bool) =>
    bitPin P β w u * ((-1 : ℤ) ^ u.toNat) ^ degree G w)).symm

theorem bitFactor_eq (G : MultiGraph W E) (P β : W → Bool) :
    bitFactor G P β =
      (∏ w, if P w then (1 : ℤ) else if Even (degree G w) then 2 else 0) *
        ∏ w, if P w then ((-1 : ℤ) ^ (β w).toNat) ^ degree G w else 1 := by
  rw [bitFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [bitPin, Fintype.sum_bool]
  cases hP : P w
  · simp only [Bool.false_eq_true, ite_false, one_mul, Bool.toNat_true, Bool.toNat_false,
      pow_one, pow_zero, one_pow, mul_one]
    split_ifs with h
    · rw [h.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num
  · cases hb : β w <;> simp

theorem isSign_bitSigns (G : MultiGraph W E) (P β : W → Bool) :
    IsSign (∏ w, if P w then ((-1 : ℤ) ^ (β w).toNat) ^ degree G w else 1) := by
  refine isSign_prod _ _ fun w => ?_
  split_ifs
  · rcases neg_one_pow_eq_or ℤ ((β w).toNat * degree G w) with h | h
    · rw [← pow_mul, h]; exact Or.inr (Or.inl rfl)
    · rw [← pow_mul, h]; exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

/-- The weight of a full colour: an allowed-shore weight, a pinned index and a
pinned twin bit. -/
def fullWeight (α : W → Bool → ℤ) (P : W → Bool) (p : W → Fin q) (β : W → Bool) (w : W)
    (c : Colour q) : ℤ :=
  α w c.1 * pinWeight P p w c.2.1 * bitPin P β w c.2.2

/-- **The twin bits factor out.** -/
theorem fullValue_eq (G : MultiGraph W E) (H : Matrix (Fin q) (Fin q) ℤ) (α : W → Bool → ℤ)
    (P : W → Bool) (p : W → Fin q) (β : W → Bool) :
    ∑ g : W → Colour q, (∏ w, fullWeight α P p β w (g w)) *
        ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)) =
      ∑ side : W → Bool, (∏ w, α w (side w)) *
        (if G.ProperSide side then bitFactor G P β * weightedValue G H side (pinWeight P p)
          else 0) := by
  rw [Fintype.sum_equiv (colourSplit W q)
    (fun g => (∏ w, fullWeight α P p β w (g w)) * ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)))
    (fun t => (∏ w, fullWeight α P p β w (t.1 w, t.2.1 w, t.2.2 w)) *
      ∏ e, twinnedDouble H (t.1 (G.src e), t.2.1 (G.src e), t.2.2 (G.src e))
        (t.1 (G.dst e), t.2.1 (G.dst e), t.2.2 (G.dst e))) (fun σ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun side _ => ?_
  rw [Fintype.sum_prod_type]
  have hw : ∀ (a : W → Fin q) (b : W → Bool),
      ∏ w, fullWeight α P p β w (side w, a w, b w) =
        (∏ w, α w (side w)) * ((∏ w, pinWeight P p w (a w)) * ∏ w, bitPin P β w (b w)) := by
    intro a b
    simp only [fullWeight, Finset.prod_mul_distrib]
    ring
  by_cases hside : G.ProperSide side
  · rw [ite_eq_left hside]
    have hpt : ∀ (a : W → Fin q) (b : W → Bool), ∏ e,
        twinnedDouble H (side (G.src e), a (G.src e), b (G.src e))
          (side (G.dst e), a (G.dst e), b (G.dst e)) =
        (∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat))) *
          ∏ e, sidedFactor H side a (G.src e) (G.dst e) := by
      intro a b
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      simp only [twinnedDouble, ite_eq_right (hside e), sidedFactor]
    calc ∑ a : W → Fin q, ∑ b : W → Bool, (∏ w, fullWeight α P p β w (side w, a w, b w)) *
          ∏ e, twinnedDouble H (side (G.src e), a (G.src e), b (G.src e))
            (side (G.dst e), a (G.dst e), b (G.dst e))
        = ∑ a : W → Fin q, ∑ b : W → Bool, ((∏ w, α w (side w)) *
            ((∏ w, pinWeight P p w (a w)) * ∏ e, sidedFactor H side a (G.src e) (G.dst e))) *
            ((∏ w, bitPin P β w (b w)) *
              ∏ e, ((-1 : ℤ) ^ ((b (G.src e)).toNat + (b (G.dst e)).toNat))) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hw, hpt]
          ring
      _ = ∑ a : W → Fin q, ((∏ w, α w (side w)) *
            ((∏ w, pinWeight P p w (a w)) * ∏ e, sidedFactor H side a (G.src e) (G.dst e))) *
            bitFactor G P β := by
          simp_rw [← Finset.mul_sum, sum_bits_pinned]
      _ = _ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, weightedValue]
          ring
  · rw [ite_eq_right hside, mul_zero]
    simp only [MultiGraph.ProperSide, not_forall, not_not] at hside
    obtain ⟨e, he⟩ := hside
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e) ?_)
    simp [twinnedDouble, he]

/-- The free factor of the bit sum vanishes when a free degree is odd. -/
theorem freeBits_eq_zero {G : MultiGraph W E} {P : W → Bool}
    (h : ¬ ∀ w, P w = false → Even (degree G w)) :
    (∏ w, if P w then (1 : ℤ) else if Even (degree G w) then 2 else 0) = 0 := by
  push Not at h
  obtain ⟨w, hw, hodd⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw, hodd])

/-- **Sorted mode.** With every shore prescribed, the value on a plane graph
with at most two pins is `c ε`, with `c` independent of the pins. -/
theorem sorted_value_form (hH : IsRealHadamard H) [DecidableEq E] {G : MultiGraph W E}
    (hplane : G.IsPlane) (P : W → Bool)
    (hpins : (Finset.univ.filter fun w => P w = true).card ≤ 2) (side₀ : W → Bool) :
    ∃ c : ℤ, ∀ (p : W → Fin q) (β : W → Bool), ∃ ε, IsSign ε ∧
      ∑ g : W → Colour q,
        (∏ w, fullWeight (fun w s => if s = side₀ w then 1 else 0) P p β w (g w)) *
          ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)) = c * ε := by
  have hsum : ∀ (p : W → Fin q) (β : W → Bool),
      ∑ g : W → Colour q,
        (∏ w, fullWeight (fun w s => if s = side₀ w then 1 else 0) P p β w (g w)) *
          ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)) =
        if G.ProperSide side₀ then bitFactor G P β * weightedValue G H side₀ (pinWeight P p)
          else 0 := by
    intro p β
    rw [fullValue_eq, Fintype.sum_eq_single side₀]
    · simp
    · intro side hne
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw]), zero_mul]
  by_cases heven : ∀ w, P w = false → Even (degree G w)
  · obtain ⟨N, φ, -, hφs, hval⟩ := pinnedFlat_of_card_le hH _ G P le_rfl hplane hpins heven
    refine ⟨(∏ w, if P w then (1 : ℤ) else if Even (degree G w) then 2 else 0) * N,
      fun p β => ?_⟩
    rw [hsum]
    by_cases hs : G.ProperSide side₀
    · refine ⟨(∏ w, if P w then ((-1 : ℤ) ^ (β w).toNat) ^ degree G w else 1) * φ side₀ p,
        (isSign_bitSigns G P β).mul (hφs _ _), ?_⟩
      rw [ite_eq_left hs, hval side₀ hs p, bitFactor_eq]
      ring
    · exact ⟨0, Or.inl rfl, by rw [ite_eq_right hs, mul_zero]⟩
  · refine ⟨0, fun p β => ⟨0, Or.inl rfl, ?_⟩⟩
    rw [hsum, bitFactor_eq, freeBits_eq_zero heven]
    simp

/-- The number of proper shore assignments extending prescribed shores at the
pins. -/
def extensionCount (G : MultiGraph W E) (P σ : W → Bool) : ℤ :=
  ∑ side : W → Bool, if (∀ w, P w = true → side w = σ w) ∧ G.ProperSide side then 1 else 0

/-- Two proper shore assignments differ by a pattern that is constant along
every edge, so the number of proper extensions of prescribed shores at the pins
is zero or one fixed number. -/
theorem extensionCount_form (G : MultiGraph W E) (P : W → Bool) :
    ∃ K : ℤ, ∀ σ, extensionCount G P σ = 0 ∨ extensionCount G P σ = K := by
  by_cases h : ∃ σ₀, extensionCount G P σ₀ ≠ 0
  · obtain ⟨σ₀, h₀⟩ := h
    refine ⟨extensionCount G P σ₀, fun σ => ?_⟩
    by_cases hσ : extensionCount G P σ = 0
    · exact Or.inl hσ
    right
    have hex : ∀ τ, extensionCount G P τ ≠ 0 →
        ∃ side, (∀ w, P w = true → side w = τ w) ∧ G.ProperSide side := by
      intro τ hτ
      by_contra hn
      push Not at hn
      exact hτ (Finset.sum_eq_zero fun side _ => ite_eq_right fun h => hn side h.1 h.2)
    obtain ⟨s₁, hs₁, hp₁⟩ := hex σ hσ
    obtain ⟨s₀, hs₀, hp₀⟩ := hex σ₀ h₀
    let d : W → Bool := fun w => xor (s₁ w) (s₀ w)
    have hd : ∀ e, d (G.src e) = d (G.dst e) := by
      intro e
      have h1 := hp₁ e
      have h2 := hp₀ e
      simp only [d]
      revert h1 h2
      cases s₁ (G.src e) <;> cases s₁ (G.dst e) <;> cases s₀ (G.src e) <;>
        cases s₀ (G.dst e) <;> simp
    let T : (W → Bool) ≃ (W → Bool) :=
      { toFun := fun side w => xor (side w) (d w)
        invFun := fun side w => xor (side w) (d w)
        left_inv := fun side => by funext w; simp
        right_inv := fun side => by funext w; simp }
    unfold extensionCount
    refine Fintype.sum_equiv T _ _ fun side => ?_
    have hiff : ((∀ w, P w = true → side w = σ w) ∧ G.ProperSide side) ↔
        ((∀ w, P w = true → T side w = σ₀ w) ∧ G.ProperSide (T side)) := by
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨fun w hw => ?_, fun e => ?_⟩
        · simp only [T, Equiv.coe_fn_mk, d]
          rw [ha w hw, ← hs₁ w hw, ← hs₀ w hw]
          cases s₁ w <;> cases s₀ w <;> rfl
        · simp only [T, Equiv.coe_fn_mk]
          rw [hd e]
          have := hb e
          revert this
          cases side (G.src e) <;> cases side (G.dst e) <;> cases d (G.dst e) <;> simp
      · rintro ⟨ha, hb⟩
        refine ⟨fun w hw => ?_, fun e => ?_⟩
        · have h := ha w hw
          simp only [T, Equiv.coe_fn_mk, d] at h
          rw [← hs₀ w hw] at h
          rw [← hs₁ w hw]
          revert h
          cases side w <;> cases s₁ w <;> cases s₀ w <;> simp
        · have := hb e
          simp only [T, Equiv.coe_fn_mk] at this
          rw [hd e] at this
          revert this
          cases side (G.src e) <;> cases side (G.dst e) <;> cases d (G.dst e) <;> simp
    exact if_congr hiff rfl rfl
  · push Not at h
    exact ⟨0, fun σ => Or.inl (h σ)⟩

/-- **Ordinary mode.** With shores prescribed only at the pins, the value on a
plane graph with at most two pins is `c ε`, with `c` independent of the pins. -/
theorem ordinary_value_form (hH : IsRealHadamard H) [DecidableEq E] {G : MultiGraph W E}
    (hplane : G.IsPlane) (P : W → Bool)
    (hpins : (Finset.univ.filter fun w => P w = true).card ≤ 2) :
    ∃ c : ℤ, ∀ (σ : W → Bool) (p : W → Fin q) (β : W → Bool), ∃ ε, IsSign ε ∧
      ∑ g : W → Colour q,
        (∏ w, fullWeight (fun w s => if P w then (if s = σ w then 1 else 0) else 1)
          P p β w (g w)) * ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)) = c * ε := by
  obtain ⟨K, hK⟩ := extensionCount_form G P
  have hα : ∀ (σ side : W → Bool),
      (∏ w, (if P w then (if side w = σ w then (1 : ℤ) else 0) else 1)) =
        if ∀ w, P w = true → side w = σ w then 1 else 0 := by
    intro σ side
    split_ifs with h
    · exact Finset.prod_eq_one fun w _ => by
        by_cases hw : P w = true
        · simp [hw, h w hw]
        · simp [hw]
    · push Not at h
      obtain ⟨w, hw, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw, hne])
  by_cases heven : ∀ w, P w = false → Even (degree G w)
  · obtain ⟨N, φ, hφ, hφs, hval⟩ := pinnedFlat_of_card_le hH _ G P le_rfl hplane hpins heven
    refine ⟨(∏ w, if P w then (1 : ℤ) else if Even (degree G w) then 2 else 0) * N * K,
      fun σ p β => ?_⟩
    have hval' : ∑ g : W → Colour q,
        (∏ w, fullWeight (fun w s => if P w then (if s = σ w then 1 else 0) else 1)
          P p β w (g w)) * ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)) =
        bitFactor G P β * N * φ σ p * extensionCount G P σ := by
      rw [fullValue_eq, extensionCount, Finset.mul_sum]
      refine Finset.sum_congr rfl fun side _ => ?_
      rw [hα]
      by_cases hag : ∀ w, P w = true → side w = σ w
      · by_cases hs : G.ProperSide side
        · rw [ite_eq_left hag, ite_eq_left hs, ite_eq_left ⟨hag, hs⟩, hval side hs p,
            hφ side σ p p fun w hw => ⟨hag w hw, rfl⟩]
          ring
        · rw [ite_eq_right hs, ite_eq_right (show ¬
              ((∀ w, P w = true → side w = σ w) ∧ G.ProperSide side)
            from fun h => hs h.2)]
          ring
      · rw [ite_eq_right hag, ite_eq_right (show ¬
            ((∀ w, P w = true → side w = σ w) ∧ G.ProperSide side)
          from fun h => hag h.1)]
        ring
    rw [hval', bitFactor_eq]
    rcases hK σ with h0 | h0
    · exact ⟨0, Or.inl rfl, by rw [h0]; ring⟩
    · refine ⟨(∏ w, if P w then ((-1 : ℤ) ^ (β w).toNat) ^ degree G w else 1) * φ σ p,
        (isSign_bitSigns G P β).mul (hφs _ _), ?_⟩
      rw [h0]
      ring
  · refine ⟨0, fun σ p β => ⟨0, Or.inl rfl, ?_⟩⟩
    rw [fullValue_eq]
    refine (Finset.sum_eq_zero fun side _ => ?_).trans (by ring)
    rw [bitFactor_eq, freeBits_eq_zero heven]
    simp

end SymPlGH.Paper.RealHadamard

module

public import SymPlGH.Paper.RealHadamard.MarksEuler
public import SymPlGH.Paper.RealHadamard.PrefixSums

/-!
# The Euler reduction with at most two pinned vertices

Let `H` be a real Hadamard matrix of order `q`. For a multigraph with a proper
shore assignment and some vertices pinned to prescribed Hadamard indices,
consider the sum over all Hadamard indices agreeing with the pins of
`∏ₑ H(a_left, a_right)`. With at most two pins, a plane graph and all free
degrees even, the rules of the Euler reduction apply until no vertex is left:

* a parallel pair contributes one;
* a free isolated vertex contributes `q`, a pinned one contributes one;
* an edge joining two pins contributes the sign `H(p_left, p_right)`;
* summing a free vertex of degree two contributes `q [a_u = a_v]` and
  identifies its two neighbours, retaining a pin if present (two pins are
  compared and one is kept).

If none applies and a free vertex remains, every free degree is at least four
while the pins have positive degree, against Euler's bound
`∑ (4 - deg v) ≥ 8`. Hence the sum is `N · φ`, where `N` is an integer
independent of the shore assignment and of the pins, and `φ ∈ {0, 1, -1}`
depends only on the shores and indices at the pins.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- An integer in `{0, 1, -1}`. -/
def IsSign (x : ℤ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

theorem IsSign.mul {x y : ℤ} (hx : IsSign x) (hy : IsSign y) : IsSign (x * y) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [IsSign]

theorem isSign_entry (hH : IsRealHadamard H) (a b : Fin q) : IsSign (H a b) := by
  rcases hH.entry a b with h | h <;> simp [IsSign, h]

section Weighted

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- For a shore assignment and a weight on the Hadamard indices at every vertex,
the weighted sum over Hadamard indices of the product of the edge factors. -/
def weightedValue (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool)
    (wt : V → Fin q → ℤ) : ℤ :=
  ∑ a : V → Fin q, (∏ w, wt w (a w)) * ∏ e, sidedFactor H side a (G.src e) (G.dst e)

theorem weightedValue_eq_zero {G : MultiGraph V E} (side : V → Bool) {wt : V → Fin q → ℤ}
    {w : V} (hw : ∀ c, wt w c = 0) : weightedValue G H side wt = 0 :=
  Finset.sum_eq_zero fun a _ => by
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (hw (a w)), zero_mul]

theorem weightedValue_parallel (hH : IsRealHadamard H) [DecidableEq E]
    {G : MultiGraph V E} {side : V → Bool} (hside : G.ProperSide side) {e f : E} (hef : e ≠ f)
    (hsame : Joins G f (G.src e) (G.dst e)) (wt : V → Fin q → ℤ) :
    weightedValue G H side wt = weightedValue (deleteTwo G e f) H side wt := by
  unfold weightedValue
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_deleteTwo hH hside hef hsame a]

theorem weightedValue_isolated {G : MultiGraph V E} (side : V → Bool) {z : V}
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) (wt : V → Fin q → ℤ) :
    weightedValue G H side wt = (∑ c, wt z c) *
      weightedValue (deleteVertex G z hz) H (fun x => side x.1) (fun x => wt x.1) := by
  unfold weightedValue
  rw [Fintype.sum_equiv (splitOne z) _
    (fun p => (∏ w, wt w ((splitOne z).symm p w)) *
      ∏ e, sidedFactor H side ((splitOne z).symm p) (G.src e) (G.dst e))
    (fun a => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type]
  have hpt : ∀ (b : {x : V // x ≠ z} → Fin q) (c : Fin q),
      (∏ w, wt w ((splitOne z).symm (b, c) w)) *
        ∏ e, sidedFactor H side ((splitOne z).symm (b, c)) (G.src e) (G.dst e) =
      wt z c * ((∏ x : {x : V // x ≠ z}, wt x.1 (b x)) *
        ∏ e, sidedFactor H (fun x : {x : V // x ≠ z} => side x.1) b
          ((deleteVertex G z hz).src e) ((deleteVertex G z hz).dst e)) := by
    intro b c
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ z, mul_assoc]
    congr 1
    · simp [splitOne]
    congr 1
    · refine Finset.prod_congr rfl fun x _ => ?_
      simp [splitOne, x.2]
    · refine Finset.prod_congr rfl fun e _ => sidedFactor_congr rfl ?_ ?_
      · simp [splitOne, deleteVertex, (hz e).1]
      · simp [splitOne, deleteVertex, (hz e).2]
  simp_rw [hpt, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Summing a free vertex `z` of degree two, with neighbours `u ≠ v`, gives `q`
times the value after the identification of `v` with `u`, whose weight is the
product of the two weights. -/
theorem weightedValue_degreeTwo (hH : IsRealHadamard H) [DecidableEq E]
    {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) {z u v : V} {e₁ e₂ : E}
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) (wt : V → Fin q → ℤ) (hz : ∀ c, wt z c = 1) :
    weightedValue G H side wt =
      q * weightedValue (mergeAt G hinc hu huv) H (fun x => side x.1)
        (fun x c => if x.1 = u then wt u c * wt v c else wt x.1 c) := by
  unfold weightedValue
  rw [Fintype.sum_equiv (splitTwo z v hv) _
    (fun p => (∏ w, wt w ((splitTwo z v hv).symm p w)) *
      ∏ e, sidedFactor H side ((splitTwo z v hv).symm p) (G.src e) (G.dst e))
    (fun a => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  set bu : Fin q := b ⟨u, hu, huv⟩ with hbu
  have hw : ∀ d c, ∏ w, wt w ((splitTwo z v hv).symm (b, d, c) w) =
      wt v d * ∏ x : {x : V // x ≠ z ∧ x ≠ v}, wt x.1 (b x) := by
    intro d c
    rw [prod_eq_mul_mul_prod_ne hv.symm]
    have h1 : (splitTwo z v hv).symm (b, d, c) z = c := by simp [splitTwo]
    have h2 : (splitTwo z v hv).symm (b, d, c) v = d := by simp [splitTwo, hv]
    rw [h1, h2, hz, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [splitTwo, x.2.1, x.2.2]
  simp_rw [hw, ← Finset.mul_sum, sum_splitTwo_prod hH hside h₁ h₂ hinc hu hv huv b, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  have hx : ∀ x : {x : V // x ≠ z ∧ x ≠ v},
      (if x.1 = u then wt u (b x) * wt v (b x) else wt x.1 (b x)) =
        (if x = ⟨u, hu, huv⟩ then wt v bu else 1) * wt x.1 (b x) := by
    intro x
    by_cases hxu : x.1 = u
    · have : x = ⟨u, hu, huv⟩ := Subtype.ext hxu
      subst this
      simp [hbu, mul_comm]
    · have : x ≠ ⟨u, hu, huv⟩ := fun h => hxu (congrArg Subtype.val h)
      simp [hxu, this]
  rw [Finset.prod_congr rfl fun x _ => hx x, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Delete one edge occurrence. -/
def deleteOne (G : MultiGraph V E) (e : E) : MultiGraph V {x : E // x ≠ e} where
  src x := G.src x.1
  dst x := G.dst x.1

/-- An edge whose ends carry weights supported on single indices `cs` and `cd`
contributes its factor at these indices. -/
theorem weightedValue_deleteOne [DecidableEq E] (G : MultiGraph V E) (side : V → Bool) (e : E)
    (wt : V → Fin q → ℤ) (cs cd : Fin q)
    (hs : ∀ c, wt (G.src e) c ≠ 0 → c = cs) (hd : ∀ c, wt (G.dst e) c ≠ 0 → c = cd) :
    weightedValue G H side wt =
      (if side (G.src e) = false then H cs cd else H cd cs) *
        weightedValue (deleteOne G e) H side wt := by
  unfold weightedValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : (∏ w, wt w (a w)) = 0
  · rw [h0]; simp
  · have has : a (G.src e) = cs :=
      hs _ fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ _) h)
    have had : a (G.dst e) = cd :=
      hd _ fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ _) h)
    have hf : sidedFactor H side a (G.src e) (G.dst e) =
        if side (G.src e) = false then H cs cd else H cd cs := by
      simp only [sidedFactor, has, had]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ e, hf, mul_left_comm]
    rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem isPlane_deleteOne {G : MultiGraph V E} (h : G.IsPlane) (e : E) :
    (deleteOne G e).IsPlane :=
  h.of_injectiveGraphMap id Subtype.val Function.injective_id Subtype.val_injective
    (fun _ => rfl) (fun _ => rfl)

omit [Fintype V] in
theorem degree_deleteOne [DecidableEq E] (G : MultiGraph V E) (e : E) {w : V}
    (hs : G.src e ≠ w) (hd : G.dst e ≠ w) : degree (deleteOne G e) w = degree G w := by
  rw [degree_eq_sum, degree_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ e]
  simp only [incidence, hs, hd, ite_false, zero_add]
  rfl

end Weighted

section Pins

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The weight of a pin: a pinned vertex `w` admits only the index `p w`. -/
def pinWeight (P : V → Bool) (p : V → Fin q) (w : V) (c : Fin q) : ℤ :=
  if P w then (if c = p w then 1 else 0) else 1

omit [Fintype V] [DecidableEq V] in
theorem sum_pinWeight (P : V → Bool) (p : V → Fin q) (z : V) :
    ∑ c, pinWeight P p z c = if P z then 1 else (q : ℤ) := by
  unfold pinWeight
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem pinWeight_support {P : V → Bool} {p : V → Fin q} {w : V} (hw : P w = true) (c : Fin q)
    (h : pinWeight P p w c ≠ 0) : c = p w := by
  unfold pinWeight at h
  rw [ite_eq_left hw] at h
  by_contra hc
  exact h (ite_eq_right hc)

/-- **The form of a pinned sum.** There are an integer `N` and a sign `φ`
depending only on the shores and indices at the pins such that for every
proper shore assignment the pinned sum is `N φ`. -/
def PinnedFlat (H : Matrix (Fin q) (Fin q) ℤ) (G : MultiGraph V E) (P : V → Bool) : Prop :=
  ∃ (N : ℤ) (φ : (V → Bool) → (V → Fin q) → ℤ),
    (∀ s s' p p', (∀ w, P w = true → s w = s' w ∧ p w = p' w) → φ s p = φ s' p') ∧
    (∀ s p, IsSign (φ s p)) ∧
    ∀ side, G.ProperSide side → ∀ p, weightedValue G H side (pinWeight P p) = N * φ side p

theorem pinnedFlat_of_isEmpty [IsEmpty V] (G : MultiGraph V E) (P : V → Bool) :
    PinnedFlat H G P := by
  have : IsEmpty E := ⟨fun e => isEmptyElim (G.src e)⟩
  refine ⟨1, fun _ _ => 1, fun _ _ _ _ _ => rfl, fun _ _ => Or.inr (Or.inl rfl),
    fun side _ p => ?_⟩
  simp [weightedValue]

omit [DecidableEq V] in
theorem card_pins_le {V' : Type} [Fintype V'] (f : V' → V) (hf : Function.Injective f)
    (P' : V' → Bool) (P : V → Bool) (h : ∀ x, P' x = true → P (f x) = true) :
    (Finset.univ.filter fun x => P' x = true).card ≤
      (Finset.univ.filter fun w => P w = true).card :=
  Finset.card_le_card_of_injOn f
    (by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact h x hx)
    (by intro x _ y _ hxy; exact hf hxy)

end Pins

/-- **The Euler reduction with at most two pins.** On a plane multigraph with
at most two pinned vertices and all free degrees even, the pinned sum has the
form `N φ`. -/
theorem pinnedFlat_of_card_le (hH : IsRealHadamard H) (n : ℕ) :
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : MultiGraph V E) (P : V → Bool),
      Fintype.card V + Fintype.card E ≤ n → G.IsPlane →
      (Finset.univ.filter fun w => P w = true).card ≤ 2 →
      (∀ w, P w = false → Even (degree G w)) → PinnedFlat H G P := by
  induction n with
  | zero =>
    intro V E _ _ _ _ G P hn _ _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact pinnedFlat_of_isEmpty G P
  | succ n ih =>
    intro V E _ _ _ _ G P hn hplane hpins heven
    by_cases hbip : ∃ side, G.ProperSide side
    swap
    · exact ⟨0, fun _ _ => 0, fun _ _ _ _ _ => rfl, fun _ _ => Or.inl rfl,
        fun side hs => absurd ⟨side, hs⟩ hbip⟩
    obtain ⟨s₀, hs₀⟩ := hbip
    -- a parallel pair
    by_cases hpar : ∃ e f, e ≠ f ∧ Joins G f (G.src e) (G.dst e)
    · obtain ⟨e, f, hef, hsame⟩ := hpar
      have hc := card_ne_and_ne_add_two hef
      have hev : ∀ w, P w = false → Even (degree (deleteTwo G e f) w) := by
        intro w hw
        have h := heven w hw
        rw [degree_deleteTwo G hef hsame w] at h
        exact (Nat.even_add.mp h).mpr (even_two_mul _)
      obtain ⟨N, φ, hφ, hφs, hval⟩ := ih (deleteTwo G e f) P (by omega)
        (isPlane_deleteTwo hplane e f) hpins hev
      exact ⟨N, φ, hφ, hφs, fun side hside p => by
        rw [weightedValue_parallel hH hside hef hsame]
        exact hval side (fun x => hside x.1) p⟩
    have hpar' : ∀ e f, e ≠ f → ¬ Joins G f (G.src e) (G.dst e) :=
      fun e f hef h => hpar ⟨e, f, hef, h⟩
    -- an isolated vertex
    by_cases hiso : ∃ z, ∀ e, G.src e ≠ z ∧ G.dst e ≠ z
    · obtain ⟨z, hz⟩ := hiso
      have hc := card_ne_add_one z
      have hev : ∀ w, (fun x : {x : V // x ≠ z} => P x.1) w = false →
          Even (degree (deleteVertex G z hz) w) := by
        intro w hw
        rw [degree_deleteVertex]
        exact heven w.1 hw
      obtain ⟨N, φ, hφ, hφs, hval⟩ := ih (deleteVertex G z hz) (fun x => P x.1) (by omega)
        (isPlane_deleteVertex hplane z hz)
        ((card_pins_le Subtype.val Subtype.val_injective _ P fun _ h => h).trans hpins) hev
      refine ⟨(if P z then 1 else (q : ℤ)) * N, fun s p => φ (fun x => s x.1) (fun x => p x.1),
        fun s s' p p' h => hφ _ _ _ _ fun w hw => h w.1 hw, fun s p => hφs _ _,
        fun side hside p => ?_⟩
      have h1 := weightedValue_isolated (H := H) side hz (pinWeight P p)
      rw [sum_pinWeight] at h1
      rw [h1, mul_assoc]
      congr 1
      exact hval (fun x => side x.1) (fun e => hside e) (fun x => p x.1)
    have hiso' : ∀ v, degree G v ≠ 0 :=
      fun v h => hiso ⟨v, (degree_eq_zero_iff G v).mp h⟩
    -- an edge joining two pins
    by_cases hpp : ∃ e, P (G.src e) = true ∧ P (G.dst e) = true
    · obtain ⟨e, hse, hde⟩ := hpp
      have hc := card_ne_add_one e
      have hev : ∀ w, P w = false → Even (degree (deleteOne G e) w) := by
        intro w hw
        have hs : G.src e ≠ w := fun h => by rw [h] at hse; rw [hse] at hw; cases hw
        have hd : G.dst e ≠ w := fun h => by rw [h] at hde; rw [hde] at hw; cases hw
        rw [degree_deleteOne G e hs hd]
        exact heven w hw
      obtain ⟨N, φ, hφ, hφs, hval⟩ := ih (deleteOne G e) P (by omega)
        (isPlane_deleteOne hplane e) hpins hev
      refine ⟨N, fun s p => (if s (G.src e) = false then H (p (G.src e)) (p (G.dst e))
          else H (p (G.dst e)) (p (G.src e))) * φ s p, ?_, ?_, ?_⟩
      · intro s s' p p' h
        beta_reduce
        have h1 := h _ hse
        have h2 := h _ hde
        rw [h1.1, h1.2, h2.2, hφ s s' p p' h]
      · intro s p
        refine IsSign.mul ?_ (hφs s p)
        split_ifs
        · exact isSign_entry hH _ _
        · exact isSign_entry hH _ _
      · intro side hside p
        rw [weightedValue_deleteOne G side e _ (p (G.src e)) (p (G.dst e))
          (pinWeight_support hse) (pinWeight_support hde),
          hval side (fun x => hside x.1) p]
        ring
    have hpp' : ∀ e, P (G.src e) = false ∨ P (G.dst e) = false := by
      intro e
      by_contra h
      push Not at h
      exact hpp ⟨e, by simpa using h.1, by simpa using h.2⟩
    -- a free vertex of degree two
    by_cases hd2 : ∃ z, P z = false ∧ degree G z = 2
    · obtain ⟨z, hPz, hz2⟩ := hd2
      obtain ⟨u, v, e₁, e₂, h₁, h₂, hinc, hu, hv, huv⟩ := exists_degreeTwo_data hs₀ hpar' hz2
      have he := edges_ne_of_joins h₁ h₂ hu hv huv
      have hcv := card_ne_and_ne_add_two hv.symm
      have hce := card_ne_and_ne_add_two he
      let P' : {x : V // x ≠ z ∧ x ≠ v} → Bool := fun x => if x.1 = u then (P u || P v) else P x.1
      let p' : (V → Fin q) → {x : V // x ≠ z ∧ x ≠ v} → Fin q :=
        fun p x => if x.1 = u ∧ P v = true then p v else p x.1
      let s' : (V → Bool) → {x : V // x ≠ z ∧ x ≠ v} → Bool :=
        fun s x => if x.1 = u ∧ P v = true then s v else s x.1
      have hev : ∀ w, P' w = false → Even (degree (mergeAt G hinc hu huv) w) := by
        intro w hw
        have hdeg := degree_mergeAt G h₁ h₂ hinc hu hv huv w
        by_cases hwu : w.1 = u
        · simp only [P', hwu, ite_true, Bool.or_eq_false_iff] at hw hdeg
          have h := Nat.even_add.mpr (iff_of_true (heven u hw.1) (heven v hw.2))
          rw [← hdeg] at h
          exact (Nat.even_add.mp h).mpr even_two
        · simp only [P', hwu, ite_false, add_zero] at hw hdeg
          rw [hdeg]
          exact heven w.1 hw
      have hpins' : (Finset.univ.filter fun x => P' x = true).card ≤ 2 := by
        refine (card_pins_le (fun x => if x.1 = u ∧ P u = false then v else x.1) ?_ P' P ?_).trans
          hpins
        · intro x y hxy
          simp only at hxy
          split_ifs at hxy with h1 h2 h2
          · exact Subtype.ext (h1.1.trans h2.1.symm)
          · exact absurd hxy.symm y.2.2
          · exact absurd hxy x.2.2
          · exact Subtype.ext hxy
        · intro x hx
          show P (if x.1 = u ∧ P u = false then v else x.1) = true
          simp only [P'] at hx
          by_cases hxu : x.1 = u
          · rw [ite_eq_left hxu] at hx
            by_cases hPu : P u = false
            · rw [ite_eq_left ⟨hxu, hPu⟩]
              simpa [hPu] using hx
            · rw [ite_eq_right (fun h => hPu h.2), hxu]
              simpa using hPu
          · rw [ite_eq_right hxu] at hx
            rw [ite_eq_right (fun h => hxu h.1)]
            exact hx
      obtain ⟨N, φ, hφ, hφs, hval⟩ := ih (mergeAt G hinc hu huv) P' (by omega)
        (isPlane_mergeAt hplane h₁ h₂ hinc hu hv huv) hpins' hev
      refine ⟨q * N, fun s p => (if P u = true ∧ P v = true ∧ p u ≠ p v then 0 else 1) *
          φ (s' s) (p' p), ?_, ?_, ?_⟩
      · intro s t p p₂ h
        beta_reduce
        have hc : (P u = true ∧ P v = true ∧ p u ≠ p v) ↔
            (P u = true ∧ P v = true ∧ p₂ u ≠ p₂ v) := by
          constructor
          · rintro ⟨a, b, c⟩; exact ⟨a, b, by rw [← (h u a).2, ← (h v b).2]; exact c⟩
          · rintro ⟨a, b, c⟩; exact ⟨a, b, by rw [(h u a).2, (h v b).2]; exact c⟩
        rw [if_congr hc rfl rfl]
        congr 1
        refine hφ _ _ _ _ fun x hx => ?_
        simp only [s', p']
        by_cases h1 : x.1 = u ∧ P v = true
        · simp only [ite_eq_left h1]
          exact h v h1.2
        · simp only [ite_eq_right h1]
          refine h x.1 ?_
          simp only [P'] at hx
          by_cases hxu : x.1 = u
          · rw [ite_eq_left hxu] at hx
            have : P v = false := by simpa using fun h' => h1 ⟨hxu, h'⟩
            rw [this, Bool.or_false] at hx
            rw [hxu]; exact hx
          · rwa [ite_eq_right hxu] at hx
      · intro s p
        refine IsSign.mul ?_ (hφs _ _)
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · intro side hside p
        have hsuv := side_eq_of_joins hside h₁ h₂
        beta_reduce
        rw [weightedValue_degreeTwo hH hside h₁ h₂ hinc hu hv huv _
          (fun c => by simp [pinWeight, hPz])]
        by_cases hbad : P u = true ∧ P v = true ∧ p u ≠ p v
        · rw [ite_eq_left hbad, weightedValue_eq_zero (w := ⟨u, hu, huv⟩) _ (fun c => ?_)]
          · ring
          · simp only [ite_true, pinWeight, hbad.1, hbad.2.1]
            split_ifs with h1 h2
            · exact absurd (h1.symm.trans h2) hbad.2.2
            · ring
            · ring
            · ring
        · rw [ite_eq_right hbad]
          have hwt : (fun (x : {x : V // x ≠ z ∧ x ≠ v}) c =>
              if x.1 = u then pinWeight P p u c * pinWeight P p v c else pinWeight P p x.1 c) =
              pinWeight P' (p' p) := by
            funext x c
            simp only [pinWeight, P', p']
            by_cases hxu : x.1 = u
            · simp only [hxu, ite_true, true_and]
              cases hPu : P u <;> cases hPv : P v <;> simp
              have : p u = p v := by
                by_contra h
                exact hbad ⟨hPu, hPv, h⟩
              rw [this]
              split_ifs <;> simp
            · simp [hxu]
          rw [hwt, hval _ (properSide_mergeAt hside h₁ h₂ hinc hu huv) (p' p)]
          have hφe : φ (fun x => side x.1) (p' p) = φ (s' side) (p' p) := by
            refine hφ _ _ _ _ fun x _ => ⟨?_, rfl⟩
            simp only [s']
            split_ifs with h1
            · rw [h1.1]; exact hsuv
            · rfl
          rw [hφe]
          ring
    -- no rule applies
    rcases isEmpty_or_nonempty V with hV | hV
    · exact pinnedFlat_of_isEmpty G P
    exfalso
    have hfree : ∀ w, P w = false → 4 ≤ degree G w := by
      intro w hw
      obtain ⟨k, hk⟩ := heven w hw
      have h0 := hiso' w
      have h2 : degree G w ≠ 2 := fun h => hd2 ⟨w, hw, h⟩
      omega
    have hend : ∀ e, 2 ≤ degree G (G.src e) ∨ 2 ≤ degree G (G.dst e) := by
      intro e
      rcases hpp' e with h | h
      · exact Or.inl ((hfree _ h).trans' (by norm_num))
      · exact Or.inr ((hfree _ h).trans' (by norm_num))
    have heu := sum_degree_add_eight_le hplane hs₀ hpar' hiso' hend
    have hlow : ∑ _w : V, 4 ≤ ∑ w, (degree G w + 3 * (if P w = true then 1 else 0)) := by
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : P w = true
      · have := hiso' w
        simp only [hw, ite_true]
        omega
      · have hw' : P w = false := by simpa using hw
        have := hfree w hw'
        simp only [hw]
        omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at hlow
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlow
    omega

end SymPlGH.Paper.RealHadamard

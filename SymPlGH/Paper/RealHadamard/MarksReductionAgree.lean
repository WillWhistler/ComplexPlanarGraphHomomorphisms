module

public import SymPlGH.Paper.RealHadamard.MarksReduction

/-!
# The Euler reduction with two pins on one side

A refinement of `pinnedFlat_of_card_le`. Let `H` be a real Hadamard matrix,
and take a plane multigraph with at most two pinned vertices and all free
degrees even. For the proper shore assignments that put all pins on one
shore, the pinned sum over Hadamard indices of `∏ₑ H(a_left, a_right)` is a
number `N` independent of the pins, or `N` times the indicator that the pins
carry one index. No edge can join two pins on one shore, so no entry of `H`
at the pins survives the reduction; the only factor that depends on the pins
is the indicator recorded when a free vertex of degree two between the two
pins is summed and the pins are merged.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

section Agree

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- All pinned vertices carry one index. -/
def PinIndicesAgree (P : V → Bool) (p : V → Fin q) : Prop :=
  ∀ x y, P x = true → P y = true → p x = p y

omit [Fintype V] [DecidableEq V] in
theorem pinIndicesAgree_of_unique {P : V → Bool} (p : V → Fin q)
    (h : ∀ x y, P x = true → P y = true → x = y) : PinIndicesAgree P p :=
  fun x y hx hy => by rw [h x y hx hy]

omit [Fintype V] [DecidableEq V] in
/-- Agreement of the pins is read through a map that is onto the pins. -/
theorem pinIndicesAgree_iff_of_map {V' : Type} (f : V' → V) {P : V → Bool} {P' : V' → Bool}
    {p : V → Fin q} {p' : V' → Fin q} (hP : ∀ x, P' x = P (f x)) (hp : ∀ x, p' x = p (f x))
    (hsurj : ∀ w, P w = true → ∃ x, f x = w) : PinIndicesAgree P' p' ↔ PinIndicesAgree P p := by
  constructor
  · intro h x y hx hy
    obtain ⟨x', rfl⟩ := hsurj x hx
    obtain ⟨y', rfl⟩ := hsurj y hy
    rw [← hp, ← hp]
    exact h x' y' (by rw [hP]; exact hx) (by rw [hP]; exact hy)
  · intro h x y hx hy
    rw [hp, hp]
    exact h _ _ (by rw [← hP]; exact hx) (by rw [← hP]; exact hy)

omit [DecidableEq V] in
/-- With at most two pins, two pins different from a third pin are equal. -/
theorem pins_eq_of_card_le_two {P : V → Bool}
    (hpins : (Finset.univ.filter fun w => P w = true).card ≤ 2) {z x y : V}
    (hz : P z = true) (hx : P x = true) (hy : P y = true) (hxz : x ≠ z) (hyz : y ≠ z) :
    x = y := by
  classical
  by_contra hxy
  have hsub : ({z, x, y} : Finset V) ⊆ Finset.univ.filter fun w => P w = true := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simpa
  have hcard : ({z, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxz.symm, hyz.symm]), Finset.card_pair hxy]
  have := Finset.card_le_card hsub
  omega

open Classical in
/-- **The form of a pinned sum with the pins on one shore.** There are an
integer `N` and a flag `b` such that for every proper shore assignment that
puts all pins on one shore the pinned sum is `0` if `b` holds and the pins
carry different indices, and `N` otherwise. -/
def PinnedAgree (H : Matrix (Fin q) (Fin q) ℤ) (G : MultiGraph V E) (P : V → Bool) : Prop :=
  ∃ (N : ℤ) (b : Bool), ∀ side, G.ProperSide side →
    (∀ x y, P x = true → P y = true → side x = side y) → ∀ p,
      weightedValue G H side (pinWeight P p) = if b = true ∧ ¬ PinIndicesAgree P p then 0 else N

theorem pinnedAgree_of_isEmpty [IsEmpty V] (G : MultiGraph V E) (P : V → Bool) :
    PinnedAgree H G P := by
  have : IsEmpty E := ⟨fun e => isEmptyElim (G.src e)⟩
  refine ⟨1, false, fun side _ _ p => ?_⟩
  simp [weightedValue]

end Agree

/-- **The Euler reduction with two pins on one shore.** On a plane multigraph
with at most two pinned vertices and all free degrees even, the pinned sum has
the form of `PinnedAgree`. -/
theorem pinnedAgree_of_card_le (hH : IsRealHadamard H) (n : ℕ) :
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : MultiGraph V E) (P : V → Bool),
      Fintype.card V + Fintype.card E ≤ n → G.IsPlane →
      (Finset.univ.filter fun w => P w = true).card ≤ 2 →
      (∀ w, P w = false → Even (degree G w)) → PinnedAgree H G P := by
  classical
  induction n with
  | zero =>
    intro V E _ _ _ _ G P hn _ _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact pinnedAgree_of_isEmpty G P
  | succ n ih =>
    intro V E _ _ _ _ G P hn hplane hpins heven
    by_cases hbip : ∃ side, G.ProperSide side
    swap
    · exact ⟨0, false, fun side hs => absurd ⟨side, hs⟩ hbip⟩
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
      obtain ⟨N, b, hval⟩ := ih (deleteTwo G e f) P (by omega)
        (isPlane_deleteTwo hplane e f) hpins hev
      exact ⟨N, b, fun side hside hsh p => by
        rw [weightedValue_parallel hH hside hef hsame]
        exact hval side (fun x => hside x.1) hsh p⟩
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
      obtain ⟨N, b, hval⟩ := ih (deleteVertex G z hz) (fun x => P x.1) (by omega)
        (isPlane_deleteVertex hplane z hz)
        ((card_pins_le Subtype.val Subtype.val_injective _ P fun _ h => h).trans hpins) hev
      refine ⟨(if P z then 1 else (q : ℤ)) * N, b && !P z, fun side hside hsh p => ?_⟩
      have h1 := weightedValue_isolated (H := H) side hz (pinWeight P p)
      rw [sum_pinWeight] at h1
      have h2 := hval (fun x => side x.1) (fun e => hside e) (fun x y hx hy => hsh _ _ hx hy)
        (fun x => p x.1)
      rw [h1, show (fun x : {x : V // x ≠ z} => pinWeight P p x.1) =
        pinWeight (fun x : {x : V // x ≠ z} => P x.1) (fun x => p x.1) from rfl, h2]
      cases hPz : P z
      · have hiff : PinIndicesAgree (fun x : {x : V // x ≠ z} => P x.1) (fun x => p x.1) ↔
            PinIndicesAgree P p :=
          pinIndicesAgree_iff_of_map Subtype.val (fun _ => rfl) (fun _ => rfl)
            (fun w hw => ⟨⟨w, fun h => by rw [h, hPz] at hw; cases hw⟩, rfl⟩)
        simp only [Bool.not_false, Bool.and_true, hiff]
        split_ifs <;> ring
      · have hag : PinIndicesAgree (fun x : {x : V // x ≠ z} => P x.1) (fun x => p x.1) :=
          pinIndicesAgree_of_unique _ fun x y hx hy =>
            Subtype.ext (pins_eq_of_card_le_two hpins hPz hx hy x.2 y.2)
        simp [hag]
    have hiso' : ∀ v, degree G v ≠ 0 :=
      fun v h => hiso ⟨v, (degree_eq_zero_iff G v).mp h⟩
    -- an edge joining two pins: no shore assignment puts both on one shore
    by_cases hpp : ∃ e, P (G.src e) = true ∧ P (G.dst e) = true
    · obtain ⟨e, hse, hde⟩ := hpp
      exact ⟨0, false, fun side hside hsh p => absurd (hsh _ _ hse hde) (hside e)⟩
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
      obtain ⟨N, b, hval⟩ := ih (mergeAt G hinc hu huv) P' (by omega)
        (isPlane_mergeAt hplane h₁ h₂ hinc hu hv huv) hpins' hev
      refine ⟨q * N, (P u && P v) || b, fun side hside hsh p => ?_⟩
      have hsuv := side_eq_of_joins hside h₁ h₂
      -- the merged pins lie on one shore
      have hsh' : ∀ x y, P' x = true → P' y = true → side x.1 = side y.1 := by
        have hrep : ∀ x, P' x = true → ∃ w, P w = true ∧ side w = side x.1 := by
          intro x hx
          simp only [P'] at hx
          by_cases hxu : x.1 = u
          · rw [ite_eq_left hxu, Bool.or_eq_true] at hx
            rcases hx with hx | hx
            · exact ⟨u, hx, by rw [hxu]⟩
            · exact ⟨v, hx, by rw [hxu, hsuv]⟩
          · rw [ite_eq_right hxu] at hx
            exact ⟨x.1, hx, rfl⟩
        intro x y hx hy
        obtain ⟨w, hw, hsw⟩ := hrep x hx
        obtain ⟨w', hw', hsw'⟩ := hrep y hy
        rw [← hsw, ← hsw']
        exact hsh w w' hw hw'
      rw [weightedValue_degreeTwo hH hside h₁ h₂ hinc hu hv huv _
        (fun c => by simp [pinWeight, hPz])]
      by_cases hbad : P u = true ∧ P v = true ∧ p u ≠ p v
      · rw [weightedValue_eq_zero (w := ⟨u, hu, huv⟩) _ (fun c => ?_), mul_zero,
          ite_eq_left ⟨by simp [hbad.1, hbad.2.1], fun hag => hbad.2.2 (hag u v hbad.1 hbad.2.1)⟩]
        simp only [ite_true, pinWeight, hbad.1, hbad.2.1]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hbad.2.2
        · ring
        · ring
        · ring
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
      rw [hwt, hval _ (properSide_mergeAt hside h₁ h₂ hinc hu huv) hsh' (p' p)]
      by_cases hPuv : P u = true ∧ P v = true
      · have hpuv : p u = p v := by
          by_contra h
          exact hbad ⟨hPuv.1, hPuv.2, h⟩
        -- every pin is `u` or `v`
        have honly : ∀ x, P x = true → x = u ∨ x = v := by
          intro x hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr (pins_eq_of_card_le_two hpins hPuv.1 hx hPuv.2 hxu (Ne.symm huv))
        have hag : PinIndicesAgree P p := by
          intro x y hx hy
          rcases honly x hx with rfl | rfl <;> rcases honly y hy with rfl | rfl
          · rfl
          · exact hpuv
          · exact hpuv.symm
          · rfl
        have hag' : PinIndicesAgree P' (p' p) := by
          refine pinIndicesAgree_of_unique _ fun x y hx hy => ?_
          have hxu : ∀ x : {x : V // x ≠ z ∧ x ≠ v}, P' x = true → x.1 = u := by
            intro x hx
            by_contra hxu
            simp only [P', ite_eq_right hxu] at hx
            rcases honly x.1 hx with h | h
            · exact hxu h
            · exact x.2.2 h
          exact Subtype.ext ((hxu x hx).trans (hxu y hy).symm)
        simp [hag, hag']
      · have hb : ((P u && P v) || b) = b := by
          have h0 : (P u && P v) = false := by
            cases hPu : P u <;> cases hPv : P v <;> first | rfl | exact absurd ⟨hPu, hPv⟩ hPuv
          rw [h0, Bool.false_or]
        have hiff : PinIndicesAgree P' (p' p) ↔ PinIndicesAgree P p := by
          refine pinIndicesAgree_iff_of_map (fun x => if x.1 = u ∧ P v = true then v else x.1)
            (fun x => ?_) (fun x => ?_) (fun w hw => ?_)
          · simp only [P']
            by_cases hxu : x.1 = u
            · cases hPv : P v <;> simp [hxu, hPv]
            · simp [hxu]
          · simp only [p']
            split_ifs <;> rfl
          · by_cases hwv : w = v
            · subst hwv
              refine ⟨⟨u, hu, huv⟩, ?_⟩
              simp [hw]
            · have hwz : w ≠ z := fun h => by rw [h, hPz] at hw; cases hw
              refine ⟨⟨w, hwz, hwv⟩, ?_⟩
              have : ¬ (w = u ∧ P v = true) := fun h => hPuv ⟨h.1 ▸ hw, h.2⟩
              simp only [ite_eq_right this]
        rw [hb]
        simp only [hiff]
        split_ifs <;> ring
    -- no rule applies
    rcases isEmpty_or_nonempty V with hV | hV
    · exact pinnedAgree_of_isEmpty G P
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

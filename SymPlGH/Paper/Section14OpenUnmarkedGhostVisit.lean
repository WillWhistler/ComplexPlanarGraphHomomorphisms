module

public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# A visited ghost joins the cups on its two sides (proof of Theorem 14.10)

When a string visits a ghost (a chain of strips over an empty equality tensor), the ghost gets one more strip, with
the entering side `x` and the leaving side `y`, and the cups before and after it join the leaving side `a` of the
visit before it to `x` and `y` to the entering side `b` of the visit after it. Capping the ghost sums over the names
of its legs with its cups: the cup of the new strip joins `y` to `x` (`CTree.cupInd_strip`), and the sum over `x` and
`y` of the three cups is the one cup joining `a` to `b` (`sumVars_merge_cups`). So the visit of a ghost, capped, is
the visit that passes it by.

* `sumVars_joinVal`: summing over names joined to other names sets them to those.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- Two lists of names joined at an assignment: the first name of each, then the rest. -/
theorem joinVal_cons (m n : ℕ) (u v : List ℕ) (ℓ : ℕ → ℕ) :
    joinVal (m :: u) (n :: v) ℓ = (if ℓ m = ℓ n then 1 else 0) * joinVal u v ℓ := by
  unfold joinVal
  simp only [List.map_cons, List.cons.injEq]
  by_cases h₁ : ℓ m = ℓ n <;> by_cases h₂ : u.map ℓ = v.map ℓ <;> simp [h₁, h₂]

/-- An assignment changed off the names of a list reads the list alike. -/
theorem map_update_of_not_mem {u : List ℕ} {n : ℕ} (hn : n ∉ u) (ℓ : ℕ → ℕ) (a : ℕ) :
    u.map (Function.update ℓ n a) = u.map ℓ :=
  List.map_congr_left fun m hm => Function.update_of_ne (by rintro rfl; exact hn hm) _ _

/-- **Summing over names joined to other names sets them to those**: the sum over the names `N` (distinct, apart
from `u`, each value of `u` in the range of its name) of the cup joining `u` to `N` times `G` is `G` with `N` set
to the values of `u`. -/
theorem sumVars_joinVal (rng : ℕ → ℕ) : ∀ (N u : List ℕ) (G : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ), N.Nodup →
    (∀ n ∈ u, n ∉ N) → ∀ (hlen : u.length = N.length),
    (∀ j (h : j < N.length), ℓ (u[j]'(by rw [hlen]; exact h)) < rng N[j]) →
    sumVars rng N (fun ℓ₁ => joinVal u N ℓ₁ * G ℓ₁) ℓ = G (assign ℓ N (u.map ℓ))
  | [], [], G, ℓ, _, _, _, _ => by simp [sumVars, joinVal, assign]
  | n :: N, m :: u, G, ℓ, hnd, hdis, hlen, hr => by
    have hn : n ∉ N := (List.nodup_cons.mp hnd).1
    have hmN : m ∉ n :: N := hdis m List.mem_cons_self
    have hmn : m ≠ n := fun e => hmN (e ▸ List.mem_cons_self)
    have hnu : n ∉ u := fun h => hdis n (List.mem_cons_of_mem _ h) List.mem_cons_self
    have hr₀ : ℓ m < rng n := hr 0 (by simp)
    simp only [sumVars]
    rw [Finset.sum_eq_single (⟨ℓ m, hr₀⟩ : Fin (rng n))]
    · have key : ∀ ℓ₁, Visits rng N (Function.update ℓ n (ℓ m)) ℓ₁ →
          joinVal (m :: u) (n :: N) ℓ₁ * G ℓ₁ = joinVal u N ℓ₁ * G ℓ₁ := by
        intro ℓ₁ hv
        rw [joinVal_cons]
        have e₁ : ℓ₁ n = ℓ m := by rw [hv.2 n hn, Function.update_self]
        have e₂ : ℓ₁ m = ℓ m := by
          rw [hv.2 m (fun h => hmN (List.mem_cons_of_mem _ h)), Function.update_of_ne hmn]
        simp [e₁, e₂]
      rw [sumVars_congr_on rng N _ _ _ key]
      rw [sumVars_joinVal rng N u G _ (List.nodup_cons.mp hnd).2
        (fun k hk hkN => hdis k (List.mem_cons_of_mem _ hk) (List.mem_cons_of_mem _ hkN)) (by simpa using hlen)
        (fun j h => by
          have := hr (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this
          rw [Function.update_of_ne (by intro e; apply hnu; rw [← e]; exact List.getElem_mem _)]
          exact this)]
      simp only [List.map_cons, assign, map_update_of_not_mem hnu]
    · intro b _ hb
      have hb' : b.val ≠ ℓ m := fun e => hb (Fin.ext e)
      have key : ∀ ℓ₁, Visits rng N (Function.update ℓ n b.val) ℓ₁ →
          joinVal (m :: u) (n :: N) ℓ₁ * G ℓ₁ = 0 * G ℓ₁ := by
        intro ℓ₁ hv
        rw [joinVal_cons]
        have e₁ : ℓ₁ n = b.val := by rw [hv.2 n hn, Function.update_self]
        have e₂ : ℓ₁ m = ℓ m := by
          rw [hv.2 m (fun h => hmN (List.mem_cons_of_mem _ h)), Function.update_of_ne hmn]
        rw [e₁, e₂, ite_eq_right_iff.mpr (fun e => absurd e.symm hb')]
        ring
      rw [sumVars_congr_on rng N _ _ _ key, sumVars_mul_left]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen

/-- Two concatenations with first parts of one length are equal exactly when the parts are. -/
theorem append_eq_append_iff_of_length {α : Type} {a b c d : List α} (h : a.length = c.length) :
    a ++ b = c ++ d ↔ a = c ∧ b = d :=
  ⟨fun e => List.append_inj e h, fun ⟨e₁, e₂⟩ => e₁ ▸ e₂ ▸ rfl⟩

/-- **The cups of a ghost with one more strip**: the cup of the new strip, joining its second side to its first side
reversed, times the cups of the ghost. -/
theorem CTree.cupInd_strip (W : Word) (x y : List ℕ) (g : CTree)
    (hg : g.ghostSecond.length = g.ghostFirst.length) (ℓ : ℕ → ℕ) :
    (CTree.strip W x y g).cupInd ℓ = joinVal y x.reverse ℓ * g.cupInd ℓ := by
  unfold CTree.cupInd joinVal
  simp only [CTree.ghostFirst, CTree.ghostSecond, List.map_append, List.reverse_append, List.map_reverse]
  have l₁ : (g.ghostSecond.map ℓ).length = ((g.ghostFirst.map ℓ).reverse).length := by simp [hg]
  by_cases h₁ : g.ghostSecond.map ℓ = (g.ghostFirst.map ℓ).reverse <;>
    by_cases h₂ : y.map ℓ = (x.map ℓ).reverse <;> simp [append_eq_append_iff_of_length l₁, h₁, h₂]

/-- An assignment set on some names reads the other names alike. -/
theorem assign_of_not_mem' (base : ℕ → ℕ) : ∀ (ns l : List ℕ) {m : ℕ}, m ∉ ns → assign base ns l m = base m
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | n :: ns, a :: l, m, h => by
    simp only [assign]
    rw [assign_of_not_mem' _ ns l (fun h' => h (List.mem_cons_of_mem _ h')),
      Function.update_of_ne (by rintro rfl; exact h List.mem_cons_self)]

/-- An assignment set on distinct names reads them as set. -/
theorem map_assign_self (base : ℕ → ℕ) : ∀ (ns l : List ℕ), ns.Nodup → l.length = ns.length →
    ns.map (assign base ns l) = l
  | [], [], _, _ => rfl
  | n :: ns, a :: l, hnd, hl => by
    simp only [List.map_cons, assign]
    have hn : n ∉ ns := (List.nodup_cons.mp hnd).1
    rw [assign_of_not_mem' _ ns l hn, Function.update_self,
      map_assign_self _ ns l (List.nodup_cons.mp hnd).2 (by simpa using hl)]
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

/-- **A visited ghost joins the cups on its two sides** (proof of Theorem 14.10): summing over the entering side `x`
and the leaving side `y` of the visit (distinct names, apart from the neighbouring sides `a` and `b` and from what
`F` reads), the cup joining `a` to `x`, the cup of the new strip joining `y` to `x` and the cup joining `y` to `b`
give the one cup joining `a` to `b`. -/
theorem sumVars_merge_cups (rng : ℕ → ℕ) {a b x y : List ℕ} (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hnd : (x ++ y).Nodup) (ha : ∀ n ∈ a, n ∉ x ++ y) (hb : ∀ n ∈ b, n ∉ x ++ y)
    (hx : x.length = a.length) (hy : y.length = a.length)
    (hrx : ∀ j (h : j < x.length), ℓ (a.reverse[j]'(by simp; omega)) < rng x[j])
    (hry : x.reverse.map rng = y.map rng)
    (hF : ∀ ℓ₁, (∀ n, n ∉ x ++ y → ℓ₁ n = ℓ n) → F ℓ₁ = F ℓ) :
    sumVars rng (x ++ y) (fun ℓ₁ => joinVal a x.reverse ℓ₁ * joinVal y x.reverse ℓ₁ * joinVal y b ℓ₁ * F ℓ₁) ℓ =
      joinVal a b ℓ * F ℓ := by
  have hxn : x.Nodup := (List.nodup_append.mp hnd).1
  have hyn : y.Nodup := (List.nodup_append.mp hnd).2.1
  have hxy : ∀ n ∈ x, n ∉ y := fun n hn hn' => (List.nodup_append.mp hnd).2.2 n hn n hn' rfl
  rw [sumVars_append]
  -- the inner sum over `y` sets `y` to `x` reversed
  have inner : ∀ ℓ₁, Visits rng x ℓ ℓ₁ →
      sumVars rng y (fun ℓ₂ => joinVal a x.reverse ℓ₂ * joinVal y x.reverse ℓ₂ * joinVal y b ℓ₂ * F ℓ₂) ℓ₁ =
        joinVal a x.reverse ℓ₁ * joinVal x.reverse b ℓ₁ * F ℓ := by
    intro ℓ₁ hv
    have e : ∀ ℓ₂, sumVars rng y (fun ℓ₃ => joinVal a x.reverse ℓ₃ * joinVal y x.reverse ℓ₃ * joinVal y b ℓ₃ *
        F ℓ₃) ℓ₂ = sumVars rng y (fun ℓ₃ => joinVal x.reverse y ℓ₃ *
          (joinVal a x.reverse ℓ₃ * joinVal y b ℓ₃ * F ℓ₃)) ℓ₂ := fun ℓ₂ =>
      sumVars_congr rng y _ _ ℓ₂ fun ℓ₃ => by
        have : joinVal y x.reverse ℓ₃ = joinVal x.reverse y ℓ₃ := by
          unfold joinVal
          by_cases h : y.map ℓ₃ = x.reverse.map ℓ₃
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h)]
        rw [this]; ring
    rw [e, sumVars_joinVal rng y x.reverse _ ℓ₁ hyn (fun n hn hny => hxy n (List.mem_reverse.mp hn) hny)
      (by rw [List.length_reverse, hx, hy]) (fun j h => by
        have hj : j < x.reverse.length := by rw [List.length_reverse, hx, ← hy]; exact h
        have h₁ := hv.1 _ (List.mem_reverse.mp (List.getElem_mem hj))
        have h₂ : (x.reverse.map rng)[j]'(by simpa using hj) = (y.map rng)[j]'(by simpa using h) := by
          simp only [hry]
        simp only [List.getElem_map] at h₂
        rw [← h₂]; exact h₁)]
    have hya : ∀ n ∈ x.reverse ++ a ++ b, n ∉ y := by
      intro n hn hny
      rcases List.mem_append.mp hn with hn | hn
      · rcases List.mem_append.mp hn with hn | hn
        · exact hxy n (List.mem_reverse.mp hn) hny
        · exact ha n hn (List.mem_append_right _ hny)
      · exact hb n hn (List.mem_append_right _ hny)
    have m₁ : y.map (assign ℓ₁ y (x.reverse.map ℓ₁)) = x.reverse.map ℓ₁ :=
      map_assign_self _ _ _ hyn (by rw [List.length_map, List.length_reverse, hx, hy])
    have keep : ∀ u : List ℕ, (∀ n ∈ u, n ∉ y) → u.map (assign ℓ₁ y (x.reverse.map ℓ₁)) = u.map ℓ₁ :=
      fun u hu => List.map_congr_left fun n hn => assign_of_not_mem' _ _ _ (hu n hn)
    have hFa : F (assign ℓ₁ y (x.reverse.map ℓ₁)) = F ℓ := hF _ fun n hn => by
      rw [assign_of_not_mem' _ _ _ (fun h => hn (List.mem_append_right _ h)),
        hv.2 n (fun h => hn (List.mem_append_left _ h))]
    unfold joinVal
    rw [m₁, keep x.reverse (fun n hn => hya n (List.mem_append_left _ (List.mem_append_left _ hn))),
      keep a (fun n hn => hya n (List.mem_append_left _ (List.mem_append_right _ hn))),
      keep b (fun n hn => hya n (List.mem_append_right _ hn)), hFa]
  rw [sumVars_congr_on rng x _ _ ℓ inner]
  -- the outer sum over `x` sets `x` to `a` reversed
  have e : ∀ ℓ₁, joinVal a x.reverse ℓ₁ * joinVal x.reverse b ℓ₁ * F ℓ =
      joinVal a.reverse x ℓ₁ * (joinVal x.reverse b ℓ₁ * F ℓ) := fun ℓ₁ => by
    have : joinVal a x.reverse ℓ₁ = joinVal a.reverse x ℓ₁ := by
      unfold joinVal
      simp only [List.map_reverse]
      by_cases h : a.map ℓ₁ = (x.map ℓ₁).reverse
      · rw [if_pos h, if_pos (by rw [h, List.reverse_reverse])]
      · rw [if_neg h, if_neg (fun h' => h (by rw [← h', List.reverse_reverse]))]
    rw [this]; ring
  rw [sumVars_congr rng x _ _ ℓ e, sumVars_joinVal rng x a.reverse _ ℓ hxn
    (fun n hn hnx => ha n (List.mem_reverse.mp hn) (List.mem_append_left _ hnx)) (by rw [List.length_reverse, hx])
    (fun j h => hrx j h)]
  have m₁ : x.map (assign ℓ x (a.reverse.map ℓ)) = a.reverse.map ℓ :=
    map_assign_self _ _ _ hxn (by rw [List.length_map, List.length_reverse, hx])
  have kb : b.map (assign ℓ x (a.reverse.map ℓ)) = b.map ℓ :=
    List.map_congr_left fun n hn => assign_of_not_mem' _ _ _ (fun h => hb n hn (List.mem_append_left _ h))
  unfold joinVal
  rw [List.map_reverse, m₁, kb, List.map_reverse, List.reverse_reverse]

module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOrbit

/-!
# Moving one item along a face (proof of Theorem 14.10, `The diagram`)

The reading of a face listed by a cycle of the face walk keeps its value up to the starting point when one item is
moved from the end of the entry of a dart `u` to the start of the entry of the dart `v` reached from `u` by the
inverse walk, the entries between being empty (`move_cyc`); when `v = u` the item goes round the face.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Decision.Even.Open

variable {α D : Type}

theorem CycEq.snoc_cons (P : List α) (x : α) : CycEq (P ++ [x]) (x :: P) :=
  ⟨1, by rw [List.rotate_cons_succ, List.rotate_zero]⟩

theorem flatten_map_nil_of {β : Type} (E : β → List α) {M : List β} (h : ∀ w ∈ M, E w = []) :
    (M.map E).flatten = [] :=
  List.flatten_eq_nil_iff.mpr fun l hl => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
    exact h w hw

theorem orbitInv_mem (p : Equiv.Perm D) (n : ℕ) (w : D) {y : D} (hy : y ∈ orbitInv p n w) :
    ∃ k < n, y = (p⁻¹ ^ k) w := by
  unfold orbitInv at hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  exact ⟨k, List.mem_range.mp hk, rfl⟩

theorem IsCycleList.orbitInv_nodup {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {w : D} (hw : w ∈ l) :
    (orbitInv p l.length w).Nodup := by
  obtain ⟨s, hs⟩ := IsCycleList.reverse_rotate_orbit h hw
  rw [← hs]
  exact (List.nodup_rotate).mpr (List.nodup_reverse.mpr h.nodup)

/-- **Moving one item along a face**: the item `x` read last in the entry of `u` is read first in the entry of the
dart `v = (p⁻¹)^(t+1) u` instead, all entries strictly between being empty; the reading is the same up to the
starting point. -/
theorem move_cyc [DecidableEq D] {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) (E₁ E₂ : D → List α)
    {u : D} {t : ℕ} {x : α}
    (hu : u ∈ l → (E₁ u).getLast? = some x ∧ ∀ s, 1 ≤ s → s ≤ t → E₁ ((p⁻¹ ^ s) u) = [])
    (hE : ∀ w ∈ l, E₂ w = (if w = (p⁻¹ ^ (t + 1)) u then [x] else []) ++
      (if w = u then (E₁ u).dropLast else E₁ w)) :
    CycEq ((l.map E₁).reverse.flatten) ((l.map E₂).reverse.flatten) := by
  by_cases hul : u ∈ l
  · obtain ⟨hx, hmid⟩ := hu hul
    set n := l.length with hn
    have hn0 : 0 < n := h.length_pos
    have hE₁u : E₁ u = (E₁ u).dropLast ++ [x] := by
      have hne : E₁ u ≠ [] := fun h' => by rw [h'] at hx; cases hx
      have hl := List.getLast?_eq_getLast hne
      rw [hx, Option.some.injEq] at hl
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [← hl]
    -- the entries strictly between are fewer than the face
    have htn : t < n := by
      by_contra hc
      have := hmid n hn0 (by omega)
      rw [IsCycleList.inv_pow_length h hul] at this
      rw [this] at hx
      cases hx
    have hO := IsCycleList.orbitInv_nodup h hul
    refine CycEq.trans (orbit_cyc h hul E₁).symm (CycEq.trans ?_ (orbit_cyc h hul E₂))
    have hsplit : orbitInv p n u = u :: (orbitInv p t (p⁻¹ u) ++ orbitInv p (n - (t + 1)) ((p⁻¹ ^ (t + 1)) u)) := by
      rw [show n = 1 + (t + (n - (t + 1))) by omega, orbitInv_succ, orbitInv_add]
      congr 3
      all_goals first | omega | (rw [← Equiv.Perm.mul_apply, ← pow_succ])
    have hmidE : ∀ w ∈ orbitInv p t (p⁻¹ u), E₁ w = [] := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := orbitInv_mem p t _ hw
      rw [← Equiv.Perm.mul_apply, ← pow_succ]
      exact hmid (k + 1) (by omega) (by omega)
    have mem_of_eq : ∀ {y z : D} {S : List D}, y = z → y ∈ S → z ∈ S := fun e h => e ▸ h
    rw [hsplit] at hO ⊢
    obtain ⟨hu₁, hO'⟩ := List.nodup_cons.mp hO
    rcases Nat.lt_or_ge (t + 1) n with hlt | hge
    · -- the dart `v` lies after the dart `u`
      obtain ⟨v, hv⟩ : ∃ v, v = (p⁻¹ ^ (t + 1)) u := ⟨_, rfl⟩
      have hR : orbitInv p (n - (t + 1)) ((p⁻¹ ^ (t + 1)) u) =
          v :: orbitInv p (n - (t + 2)) (p⁻¹ v) := by
        rw [show n - (t + 1) = 1 + (n - (t + 2)) by omega, orbitInv_succ, hv]
      rw [hR] at hO' hu₁ ⊢
      rw [← hv] at hE
      have hd := List.nodup_append.mp hO'
      have hvM : v ∉ orbitInv p t (p⁻¹ u) := fun hm => hd.2.2 _ hm _ List.mem_cons_self rfl
      have hvR : v ∉ orbitInv p (n - (t + 2)) (p⁻¹ v) := (List.nodup_cons.mp hd.2.1).1
      have huv : v ≠ u := fun e => hu₁ (List.mem_append_right _ (List.mem_cons.mpr (Or.inl e.symm)))
      have hmemM : ∀ w ∈ orbitInv p t (p⁻¹ u), w ∈ l := fun w hw => by
        obtain ⟨k, -, rfl⟩ := orbitInv_mem p t _ hw
        rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact IsCycleList.inv_pow_mem h hul _
      have hmemR : ∀ w ∈ orbitInv p (n - (t + 2)) (p⁻¹ v), w ∈ l := fun w hw => by
        obtain ⟨k, -, rfl⟩ := orbitInv_mem p _ _ hw
        rw [← Equiv.Perm.mul_apply, ← pow_succ, hv, ← Equiv.Perm.mul_apply, ← pow_add]
        exact IsCycleList.inv_pow_mem h hul _
      have hvl : v ∈ l := by rw [hv]; exact IsCycleList.inv_pow_mem h hul _
      apply CycEq.of_eq
      simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append]
      rw [hE u hul, hE v hvl, if_neg huv.symm, if_pos rfl, if_pos rfl, if_neg huv]
      rw [List.map_congr_left (l := orbitInv p t (p⁻¹ u)) (f := E₂) (g := E₁) (fun w hw => by
        rw [hE w (hmemM w hw), if_neg (fun (e : w = v) => hvM (mem_of_eq e hw)), if_neg (fun (e : w = u) => hu₁ (mem_of_eq e (List.mem_append_left _ hw)))]
        rfl)]
      rw [List.map_congr_left (l := orbitInv p (n - (t + 2)) (p⁻¹ v)) (f := E₂) (g := E₁) (fun w hw => by
        rw [hE w (hmemR w hw), if_neg (fun (e : w = v) => hvR (mem_of_eq e hw)),
          if_neg (fun (e : w = u) => hu₁ (mem_of_eq e (List.mem_append_right _ (List.mem_cons_of_mem _ hw))))]
        rfl)]
      rw [flatten_map_nil_of E₁ hmidE]
      conv_lhs => rw [hE₁u]
      simp
    · -- the dart `v` is `u`: the item goes round the face
      have ht : t + 1 = n := by omega
      have hvu : (p⁻¹ ^ (t + 1)) u = u := by rw [ht]; exact IsCycleList.inv_pow_length h hul
      have hR : orbitInv p (n - (t + 1)) ((p⁻¹ ^ (t + 1)) u) = [] := by
        rw [show n - (t + 1) = 0 by omega]; rfl
      rw [hR, List.append_nil] at hO' hu₁ ⊢
      have hmemM : ∀ w ∈ orbitInv p t (p⁻¹ u), w ∈ l := fun w hw => by
        obtain ⟨k, -, rfl⟩ := orbitInv_mem p t _ hw
        rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact IsCycleList.inv_pow_mem h hul _
      have hmid₂ : ∀ w ∈ orbitInv p t (p⁻¹ u), E₂ w = [] := by
        intro w hw
        rw [hE w (hmemM w hw), hvu, if_neg (fun (e : w = u) => hu₁ (mem_of_eq e hw)), if_neg (fun (e : w = u) => hu₁ (mem_of_eq e hw))]
        exact hmidE w hw
      simp only [List.map_cons, List.flatten_cons]
      rw [flatten_map_nil_of E₁ hmidE, flatten_map_nil_of E₂ hmid₂, hE u hul, hvu, if_pos rfl, if_pos rfl]
      simp only [List.append_nil]
      conv_lhs => rw [hE₁u]
      exact CycEq.snoc_cons _ x
  · -- the dart `u` is off the face, and so is `v`
    have hvl : (p⁻¹ ^ (t + 1)) u ∉ l := by
      intro hm
      apply hul
      have hpow : ∀ k (w : D), w ∈ l → (p ^ k) w ∈ l := by
        intro k
        induction k with
        | zero => intro w hw; simpa using hw
        | succ k ih => intro w hw; rw [pow_succ', Equiv.Perm.mul_apply]; exact h.apply_mem (ih w hw)
      have := hpow (t + 1) _ hm
      rwa [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply] at this
    apply CycEq.of_eq
    congr 2
    apply List.map_congr_left
    intro w hw
    rw [hE w hw, if_neg (fun (e : w = (p⁻¹ ^ (t + 1)) u) => hvl (e ▸ hw)), if_neg (fun (e : w = u) => hul (e ▸ hw))]
    rfl

end SymPlGH.Paper.Section14Record

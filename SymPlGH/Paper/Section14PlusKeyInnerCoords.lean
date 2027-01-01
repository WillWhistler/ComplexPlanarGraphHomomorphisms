module

public import SymPlGH.Paper.Section14PlusKeyInnerBody
public import SymPlGH.Paper.Section14PlusDiscFamilySymbolic

/-!
# The coordinates of the fronts of the discs of a construction (C1) (proof of Lemma 14.36)

The coordinates of the front of every disc of the pruned family are fixed from the outermost disc inwards
(`frontVarsOf`); the list of a disc of the pruned family, with its coordinates, lies in the list of the outermost disc
(`frontVarsOf_sub`). So at a disc of a construction (C1) of the pruned family, the coordinates looked up at the
positions of the discs of its body are those the construction gives them from the coordinates looked up at the disc
(`frontVarsAt_body`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

section Coords

variable {W A : Type} (wl : List W → ℕ) (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)

/-- Every position of the list of a disc at `p` extends `p`. -/
theorem prefix_of_mem_frontVarsOf (p : List Step) (fr : List ℕ) (δ : Disc W A) {y : List Step × List ℕ}
    (hy : y ∈ frontVarsOf wl leaf capV p fr δ) : ∃ r, y.1 = p ++ r := by
  have h := List.mem_map_of_mem (f := Prod.fst) hy
  rw [map_fst_frontVarsOf] at h
  obtain ⟨e, -, he⟩ := List.mem_map.mp h
  exact ⟨e.2, he.symm⟩

/-- The positions of the pruned family after the disc itself are not empty. -/
theorem ne_nil_of_mem_tail_discPruned (d : Disc W A) {e : Disc W A × List Step}
    (he : e ∈ (discPrunedFamily leaf d).tail) : e.2 ≠ [] := by
  have hnd := nodup_discPrunedFamily leaf d
  obtain ⟨rest, hrest⟩ : ∃ rest, discPrunedFamily leaf d = (d, []) :: rest := by
    cases d with
    | «local» q l b => cases l <;> exact ⟨_, rfl⟩
    | wrap => exact ⟨_, rfl⟩
    | bend => exact ⟨_, rfl⟩
    | pairing => exact ⟨_, rfl⟩
    | bendFront => exact ⟨_, rfl⟩
  rw [hrest] at hnd he
  rw [List.map_cons, List.nodup_cons] at hnd
  intro h0
  exact hnd.1 (List.mem_map.mpr ⟨e, he, h0⟩)

mutual
/-- **The list of a disc of the pruned family lies in the list of the outermost disc**, at some coordinates. -/
theorem frontVarsOf_sub : ∀ (p : List Step) (fr : List ℕ) (Δ : Disc W A) (e : Disc W A × List Step),
    e ∈ discPrunedFamily leaf Δ → ∃ fr', ∀ y ∈ frontVarsOf wl leaf capV (p ++ e.2) fr' e.1,
      y ∈ frontVarsOf wl leaf capV p fr Δ
  | p, fr, .local q none b, e, he => by
      simp only [discPrunedFamily, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨fr, fun y hy => by simpa using hy⟩
      · obtain ⟨fr', h⟩ := bodyFrontVarsOf_sub p _ b e he
        exact ⟨fr', fun y hy => List.mem_cons_of_mem _ (h y hy)⟩
  | p, fr, .local q (some l) b, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨fr, fun y hy => by simpa using hy⟩
      · obtain ⟨fr', h⟩ := bodyFrontVarsOf_sub (p ++ [Step.compR]) _ b e' he'
        refine ⟨fr', fun y hy => List.mem_cons_of_mem _ (h y ?_)⟩
        simpa using hy
  | p, fr, .wrap q X chi d, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨fr, fun y hy => by simpa using hy⟩
      · obtain ⟨fr', h⟩ := frontVarsOf_sub (p ++ wrapSteps) _ d e' he'
        refine ⟨fr', fun y hy => List.mem_cons_of_mem _ (h y ?_)⟩
        simpa [wrapSteps] using hy
  | p, fr, .bend X, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact ⟨fr, fun y hy => by simpa using hy⟩
  | p, fr, .pairing d L Y R a, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨fr, fun y hy => by simpa using hy⟩
      · change ∃ fr', ∀ y ∈ frontVarsOf wl leaf capV (p ++ Step.compL :: e'.2) fr' e'.1, y ∈ _ :: _
        split_ifs at he' ⊢ with hl
        · obtain ⟨fr', h⟩ := frontVarsOf_sub (p ++ [Step.compL]) (pairFront (wl L)
            (fr.take (dFrontLen wl (.pairing d L Y R a))) (capV p (.pairing d L Y R a))) d e'
            (List.mem_of_mem_tail he')
          refine ⟨fr', fun y hy => List.mem_cons_of_mem _ ?_⟩
          have hy' : y ∈ frontVarsOf wl leaf capV ((p ++ [Step.compL]) ++ e'.2) fr' e'.1 := by simpa using hy
          have hin := h y hy'
          obtain ⟨hd, hhd⟩ := frontVarsOf_head wl leaf capV (p ++ [Step.compL]) (pairFront (wl L)
            (fr.take (dFrontLen wl (.pairing d L Y R a))) (capV p (.pairing d L Y R a))) d
          rw [hhd] at hin ⊢
          rcases List.mem_cons.mp hin with h0 | h0
          · exfalso
            obtain ⟨r, hr⟩ := prefix_of_mem_frontVarsOf wl leaf capV _ fr' e'.1 hy'
            rw [h0] at hr
            have hne := ne_nil_of_mem_tail_discPruned leaf d he'
            have := congrArg List.length hr
            simp only [List.length_append] at this
            have : e'.2.length = 0 := by omega
            exact hne (List.length_eq_zero_iff.mp this)
          · exact h0
        · obtain ⟨fr', h⟩ := frontVarsOf_sub (p ++ [Step.compL]) _ d e' he'
          refine ⟨fr', fun y hy => List.mem_cons_of_mem _ (h y ?_)⟩
          simpa using hy
  | p, fr, .bendFront q d X, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨fr, fun y hy => by simpa using hy⟩
      · obtain ⟨fr', h⟩ := frontVarsOf_sub (p ++ bendFrontSteps) _ d e' he'
        refine ⟨fr', fun y hy => List.mem_cons_of_mem _ (h y ?_)⟩
        simpa [bendFrontSteps] using hy

theorem bodyFrontVarsOf_sub : ∀ (p : List Step) (fr : List ℕ) (b : Body W A) (e : Disc W A × List Step),
    e ∈ bodyPrunedFamily leaf b → ∃ fr', ∀ y ∈ frontVarsOf wl leaf capV (p ++ e.2) fr' e.1,
      y ∈ bodyFrontVarsOf wl leaf capV p fr b
  | _, _, .nil, _, he => by simp [bodyPrunedFamily] at he
  | p, fr, .disc d r, e, he => by
      simp only [bodyPrunedFamily, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · obtain ⟨fr', h⟩ := frontVarsOf_sub (p ++ [Step.tens_l]) fr d e' he'
        refine ⟨fr', fun y hy => List.mem_append_left _ (h y ?_)⟩
        simpa using hy
      · obtain ⟨fr', h⟩ := bodyFrontVarsOf_sub (p ++ [Step.tens_r]) (fr.drop (dFrontLen wl d)) r e' he'
        refine ⟨fr', fun y hy => List.mem_append_right _ (h y ?_)⟩
        simpa using hy
  | p, fr, .leg w r, e, he => by
      simp only [bodyPrunedFamily, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      obtain ⟨fr', h⟩ := bodyFrontVarsOf_sub (p ++ [Step.tens_r]) (fr.drop (wl w)) r e' he'
      exact ⟨fr', fun y hy => h y (by simpa using hy)⟩
end

/-- Looking up a key of a list with distinct keys gives its entry. -/
theorem lookup_eq_of_mem {β : Type} : ∀ {l : List (List Step × β)} {k : List Step} {b : β},
    (l.map Prod.fst).Nodup → (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => by simp at h
  | (a, c) :: l, k, b, hnd, h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp [List.lookup]
      · have hk : k ∈ l.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h
        have hka : k ≠ a := fun e => hnd.1 (e ▸ hk)
        have : (k == a) = false := by simpa [beq_iff_eq] using hka
        simp only [List.lookup, this]
        exact lookup_eq_of_mem hnd.2 h

/-- **At a disc of a construction (C1) of the pruned family, the coordinates looked up at the positions of the discs of
its body are those the construction gives them** from the coordinates looked up at the disc. -/
theorem frontVarsAt_body (Δ : Disc W A) {pt : List W} {l : Term W A} {b : Body W A} {p : List Step}
    (hm : (Disc.local pt (some l) b, p) ∈ discPrunedFamily leaf Δ) :
    ∀ y ∈ bodyFrontVarsOf List.length leaf capV (p ++ [Step.compR]) (((frontVarsOf List.length leaf capV [] []
        Δ).lookup p).getD []) b,
      ((frontVarsOf List.length leaf capV [] [] Δ).lookup y.1).getD [] = y.2 := by
  have hnd : ((frontVarsOf List.length leaf capV [] [] Δ).map Prod.fst).Nodup := by
    rw [map_fst_frontVarsOf_nil]
    exact nodup_discPrunedFamily leaf Δ
  obtain ⟨fr', h⟩ := frontVarsOf_sub List.length leaf capV [] [] Δ _ hm
  have hp : ((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD [] = fr'.take (bFrontLen List.length b) := by
    rw [lookup_eq_of_mem (b := fr'.take (bFrontLen List.length b)) hnd (h _ (by simp [frontVarsOf]))]
    rfl
  intro y hy
  rw [hp] at hy
  rw [lookup_eq_of_mem hnd (h y (by simp only [List.nil_append, frontVarsOf]; exact List.mem_cons_of_mem _ hy))]
  rfl

end Coords

end SymPlGH.Paper.Section14Record

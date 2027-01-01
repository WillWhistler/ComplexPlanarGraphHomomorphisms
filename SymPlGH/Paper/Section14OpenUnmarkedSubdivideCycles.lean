module

public import SymPlGH.Paper.Section14OpenUnmarkedSubdivide
public import SymPlGH.Decision.Even.Open.CycleReturn

/-!
# Cycle lists under the subdivision of an edge

A cycle list of a permutation read through an injection is a cycle list of a permutation that agrees with it on the
list (`IsCycleList.map_on`). Inserting two new elements after one element `x` of a cycle list gives a cycle list of a
permutation that agrees with the old one off `x` and runs from `x` through the two new elements to the successor
of `x` (`IsCycleList.insAfter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open List

variable {α β : Type} [DecidableEq β]

omit [DecidableEq β] in
theorem IsCycleList.map_on {p : Equiv.Perm α} {q : Equiv.Perm β} {L : List α} (h : IsCycleList p L) (ι : α → β)
    (hι : Function.Injective ι) (hq : ∀ z ∈ L, q (ι z) = ι (p z)) : IsCycleList q (L.map ι) := by
  refine ⟨by simpa using h.1, h.2.1.map hι, fun i hi => ?_⟩
  have hi' : i < L.length := by simpa using hi
  simp only [List.getElem_map]
  rw [hq _ (List.getElem_mem hi'), h.2.2 i hi']
  simp

theorem insAfter_split (ι : α → β) (hι : Function.Injective ι) {P Q : List α} {x : α}
    (hnd : (P ++ x :: Q).Nodup) (ys : List β) :
    Subdivide.insAfter (ι x) ys ((P ++ x :: Q).map ι) = P.map ι ++ ι x :: (ys ++ Q.map ι) := by
  have hP : x ∉ P := fun h => (List.nodup_middle.mp hnd |> List.nodup_cons.mp).1 (List.mem_append_left _ h)
  have hQ : x ∉ Q := fun h => (List.nodup_middle.mp hnd |> List.nodup_cons.mp).1 (List.mem_append_right _ h)
  have e : ∀ R : List α, x ∉ R → Subdivide.insAfter (ι x) ys (R.map ι) = R.map ι := by
    intro R hR
    induction R with
    | nil => rfl
    | cons z R ih =>
      have hz : ι z ≠ ι x := fun e => hR (by rw [hι e]; exact List.mem_cons_self)
      simp only [Subdivide.insAfter, List.map_cons, List.flatMap_cons, hz, ite_false] at ih ⊢
      rw [ih (fun h => hR (List.mem_cons_of_mem _ h))]
      rfl
  have e₂ := e P hP
  have e₃ := e Q hQ
  simp only [Subdivide.insAfter] at e₂ e₃ ⊢
  simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, e₂, e₃, ite_true]
  rfl

/-- **Two new elements inserted after an element of a cycle list.** -/
theorem IsCycleList.insAfter {p : Equiv.Perm α} {q : Equiv.Perm β} {L : List α} (h : IsCycleList p L)
    (ι : α → β) (hι : Function.Injective ι) {x : α} (hx : x ∈ L) {y₁ y₂ : β} (hy : y₁ ≠ y₂)
    (hy₁ : ∀ z, ι z ≠ y₁) (hy₂ : ∀ z, ι z ≠ y₂)
    (hq : ∀ z ∈ L, z ≠ x → q (ι z) = ι (p z)) (h₁ : q (ι x) = y₁) (h₂ : q y₁ = y₂) (h₃ : q y₂ = ι (p x)) :
    IsCycleList q (Subdivide.insAfter (ι x) [y₁, y₂] (L.map ι)) := by
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hx
  have hnd := h.nodup
  rw [insAfter_split ι hι hnd]
  have hm := List.nodup_middle.mp hnd
  have hxPQ : x ∉ P ++ Q := (List.nodup_cons.mp hm).1
  have hP : ∀ z ∈ P, z ≠ x := fun z hz e => hxPQ (List.mem_append_left _ (e ▸ hz))
  have hQ : ∀ z ∈ Q, z ≠ x := fun z hz e => hxPQ (List.mem_append_right _ (e ▸ hz))
  obtain ⟨-, -, hch, hwr⟩ := isCycleList_iff_isChain.mp h
  rw [isCycleList_iff_isChain]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · -- nodup
    have hmap : ((P ++ x :: Q).map ι).Nodup := hnd.map hι
    rw [List.map_append, List.map_cons] at hmap
    rw [List.nodup_append] at hmap ⊢
    obtain ⟨hPn, hxQ, hdis⟩ := hmap
    refine ⟨hPn, ?_, ?_⟩
    · rw [List.nodup_cons] at hxQ ⊢
      refine ⟨?_, ?_⟩
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        refine ⟨fun e => hy₁ x e, fun e => hy₂ x e, fun z _ e => hxQ.1 (List.mem_map.mpr ⟨z, ‹_›, e⟩)⟩
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_map, not_or,
          not_exists, not_and]
        exact ⟨⟨hy, fun z _ e => hy₁ z e⟩, fun z _ e => hy₂ z e, hxQ.2⟩
    · intro u hu v hv
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | rfl | rfl | ⟨w, hw, rfl⟩
      · exact hdis _ hu _ List.mem_cons_self
      · exact hy₁ z
      · exact hy₂ z
      · exact hdis _ hu _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hw))
  · -- the chain
    have hc₁ : (P ++ [x]).IsChain (fun u v => p u = v) := by
      have := (List.isChain_append.mp (show ((P ++ [x]) ++ Q).IsChain _ by simpa using hch)).1
      exact this
    have hc₂ : (x :: Q).IsChain (fun u v => p u = v) := (List.isChain_split.mp hch).2
    have hP' : ((P ++ [x]).map ι).IsChain (fun u v => q u = v) := by
      rw [List.isChain_map]
      rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc₁ ⊢
      intro u v l₁ l₂ e
      have huP : u ∈ P := by
        have : (P ++ [x]).dropLast = (l₁ ++ u :: v :: l₂).dropLast := by rw [e]
        rw [List.dropLast_concat] at this
        rw [this]
        simp
      rw [hq u (List.mem_append_left _ huP) (hP u huP), hc₁ e]
    have hQ' : (y₁ :: y₂ :: Q.map ι).IsChain (fun u v => q u = v) := by
      refine List.isChain_cons_cons.mpr ⟨h₂, ?_⟩
      cases Q with
      | nil => exact List.isChain_singleton _
      | cons w Q =>
        refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
        · rw [h₃, (List.isChain_cons_cons.mp hc₂).1]
        · rw [← List.map_cons, List.isChain_map]
          have hc₃ := (List.isChain_cons_cons.mp hc₂).2
          rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc₃ ⊢
          intro u v l₁ l₂ e
          have hu : u ∈ w :: Q := by rw [e]; simp
          rw [hq u (List.mem_append_right _ (List.mem_cons_of_mem _ hu)) (hQ u hu), hc₃ e]
    have e : P.map ι ++ ι x :: ([y₁, y₂] ++ Q.map ι) = (P ++ [x]).map ι ++ (y₁ :: y₂ :: Q.map ι) := by simp
    rw [e, List.isChain_append]
    refine ⟨hP', hQ', ?_⟩
    intro u hu v hv
    simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.mem_def, Option.some.injEq] at hu
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
    rw [← hu, ← hv, h₁]
  · -- the wrap
    intro u hu v hv
    have e₁ : P.map ι ++ ι x :: ([y₁, y₂] ++ Q.map ι) = ((P ++ [x]).map ι) ++ (y₁ :: y₂ :: Q.map ι) := by simp
    rw [e₁] at hu hv
    rw [List.head?_append, List.head?_map] at hv
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, (P ++ [x]).head? = some w₀ := by
      cases P with
      | nil => exact ⟨x, rfl⟩
      | cons z P => exact ⟨z, rfl⟩
    rw [hw₀] at hv
    simp only [Option.map_some, Option.some_or, Option.mem_def, Option.some.injEq] at hv
    have hL₀ : w₀ ∈ (P ++ x :: Q).head? := by
      rw [show P ++ x :: Q = (P ++ [x]) ++ Q by simp, List.head?_append, hw₀]; rfl
    cases Q with
    | nil =>
      have hu' : u = y₂ := by simpa [List.getLast?_append] using hu.symm
      rw [hu', h₃, ← hv, hwr x (by simp) w₀ hL₀]
    | cons w Q =>
      obtain ⟨z, hz⟩ : ∃ z, (w :: Q).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have hu' : u = ι z := by
        have h₄ : (y₂ :: (w :: Q).map ι).getLast? = some (ι z) := by
          rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, hz]; rfl
        rw [List.getLast?_append, List.getLast?_cons_cons, h₄] at hu
        simpa using hu.symm
      have hzQ : z ∈ w :: Q := List.mem_of_getLast? hz
      have hzL : z ∈ (P ++ x :: w :: Q).getLast? := by
        rw [List.getLast?_append, List.getLast?_cons_cons, hz]; rfl
      rw [hu', hq z (List.mem_append_right _ (List.mem_cons_of_mem _ hzQ)) (hQ z hzQ), ← hv, hwr z hzL w₀ hL₀]

end SymPlGH.Decision.Even.Open

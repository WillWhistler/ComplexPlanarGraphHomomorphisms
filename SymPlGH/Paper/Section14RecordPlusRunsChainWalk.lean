module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Relation
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# A walk along a path of a graph of degree two (Section 14.10, Lemma 14.47; Lemma 14.23)

In a graph in which every vertex has at most two neighbours, given for every vertex a list of its neighbours, each
with a label, the walk that from a vertex `cur`, reached from `prev`, goes on to the first listed neighbour other than
`prev` (`degWalk`) follows every path without repeated vertices that starts at `cur` and avoids `prev`
(`degWalk_path`): it stops at the first vertex where the stopping test answers, with the labels of the edges of the
path before the answer.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section Walk

variable {α σ : Type} [DecidableEq α] (N : α → List (α × σ))

/-- **The walk along a graph of degree two**: from `cur`, reached from `prev`, stop with `stop cur` if it answers,
and otherwise go on to the first listed neighbour other than `prev`, recording its label; at most `fuel` steps. -/
def degWalk (stop : α → Option (List σ)) : ℕ → α → α → Option (List σ)
  | 0, _, _ => none
  | fuel + 1, prev, cur =>
      match stop cur with
      | some tail => some tail
      | none =>
          match (N cur).find? (fun e => decide (e.1 ≠ prev)) with
          | some e => (degWalk stop fuel cur e.1).map (e.2 :: ·)
          | none => none

/-- **A chain of listed edges** from `x` to `y`, with the labels `ls`. -/
def ListedChain : α → List σ → α → Prop
  | x, [], y => x = y
  | x, s :: ls, y => ∃ z, (z, s) ∈ N x ∧ ListedChain z ls y

variable {N}

/-- **The walk follows a path.** Let every listed neighbour be adjacent (`Adj`), and no vertex have three distinct
adjacent vertices. A path `cur = v₀, v₁, …, v_k` of listed neighbours without repeated vertices, adjacent to `prev`
at its start, with `v₁ ≠ prev`, along which the stopping test is silent before `v_k` and answers
`tail` at `v_k`, is followed by the walk with enough fuel. -/
theorem degWalk_path (Adj : α → α → Prop) (hsymm : ∀ x y, Adj x y → Adj y x)
    (hsound : ∀ x y s, (y, s) ∈ N x → Adj x y)
    (hdeg : ∀ x y₁ y₂ y₃, Adj x y₁ → Adj x y₂ → Adj x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    (stop : α → Option (List σ)) (tail : List σ) :
    ∀ (path : List α) (prev cur last : α) (fuel : ℕ), (cur :: path).Nodup → prev ∉ path.take 1 →
      Adj prev cur → (cur :: path).IsChain (fun x y => ∃ s, (y, s) ∈ N x) → (cur :: path).getLast (List.cons_ne_nil _ _) = last →
      (∀ v ∈ (cur :: path).dropLast, stop v = none) → stop last = some tail → path.length < fuel →
      ∃ ls, degWalk N stop fuel prev cur = some (ls ++ tail) ∧ ListedChain N cur ls last ∧ ls.length = path.length
  | [], prev, cur, last, fuel, _, _, _, _, hlast, _, hstop, hfuel => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      simp only [List.getLast_singleton] at hlast
      subst hlast
      refine ⟨[], ?_, rfl, rfl⟩
      simp only [degWalk, hstop, List.nil_append]
  | v :: path, prev, cur, last, fuel, hnd, hprev, hadj, hch, hlast, hsil, hstop, hfuel => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      obtain ⟨s, hs⟩ := (List.isChain_cons_cons.mp hch).1
      have hcv : Adj cur v := hsound _ _ _ hs
      have hch' : (v :: path).IsChain (fun x y => ∃ s, (y, s) ∈ N x) := (List.isChain_cons_cons.mp hch).2
      have hsc : stop cur = none := hsil cur (by simp)
      have hnd' : (v :: path).Nodup := (List.nodup_cons.mp hnd).2
      have hcur : cur ∉ v :: path := (List.nodup_cons.mp hnd).1
      have hvp : v ≠ prev := fun h => hprev (by simp [h])
      -- the walk goes on to `v`
      have hfind : ∀ e, (N cur).find? (fun e => decide (e.1 ≠ prev)) = some e → e.1 = v := by
        intro e he
        have hm := List.mem_of_find?_eq_some he
        have hne : e.1 ≠ prev := by simpa using List.find?_some he
        have hce := hsound _ _ _ hm
        rcases hdeg cur prev v e.1 (hsymm _ _ hadj) hcv hce with h | h | h
        · exact absurd h.symm hvp
        · exact absurd h.symm hne
        · exact h.symm
      obtain ⟨e, he⟩ : ∃ e, (N cur).find? (fun e => decide (e.1 ≠ prev)) = some e := by
        cases h : (N cur).find? (fun e => decide (e.1 ≠ prev)) with
        | some e => exact ⟨e, rfl⟩
        | none =>
            have := List.find?_eq_none.mp h (v, s) hs
            simp [hvp] at this
      have hev := hfind e he
      obtain ⟨ls, hw, hc, hl⟩ := degWalk_path Adj hsymm hsound hdeg stop tail path cur v last f hnd'
        (fun h => hcur (List.mem_cons_of_mem _ (List.mem_of_mem_take h))) hcv hch' (by simpa using hlast)
        (fun w hw => hsil w (by
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hw))
        hstop (by simp at hfuel; omega)
      refine ⟨e.2 :: ls, ?_, ⟨v, by rw [← hev]; exact List.mem_of_find?_eq_some he, hc⟩, by simp [hl]⟩
      simp only [degWalk, hsc, he]
      rw [hev, hw]
      rfl

/-- **What the walk returns is a chain of listed edges to a vertex where the stopping test answers.** -/
theorem degWalk_sound (stop : α → Option (List σ)) : ∀ (fuel : ℕ) (prev cur : α) (ls : List σ),
    degWalk N stop fuel prev cur = some ls →
      ∃ ls₁ v tail, ls = ls₁ ++ tail ∧ ListedChain N cur ls₁ v ∧ stop v = some tail
  | 0, _, _, _, h => by simp [degWalk] at h
  | fuel + 1, prev, cur, ls, h => by
      simp only [degWalk] at h
      cases hs : stop cur with
      | some tail =>
          rw [hs] at h
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨[], cur, _, by simp, rfl, hs⟩
      | none =>
          rw [hs] at h
          cases hf : (N cur).find? (fun e => decide (e.1 ≠ prev)) with
          | none => rw [hf] at h; cases h
          | some e =>
              rw [hf] at h
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨ls', h1, rfl⟩ := h
              obtain ⟨ls₁, v, tail, rfl, hc, hv⟩ := degWalk_sound stop fuel cur e.1 ls' h1
              exact ⟨e.2 :: ls₁, v, tail, rfl, ⟨e.1, List.mem_of_find?_eq_some hf, hc⟩, hv⟩

end Walk

end SymPlGH.Paper.Section14Record

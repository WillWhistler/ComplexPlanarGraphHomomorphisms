module

public import SymPlGH.Decision.Loops.Graph

/-!
# Counting elementary steps (Section 44)

Section 44: for fixed graph vertices `s,t` an elementary step is between paths from `s` to `t`: split the path
at a vertex `v`, insert a listed relator based at `v` or a round trip along an edge starting there, or reverse
such an insertion. Derivations between paths from `s` to `t` can be reversed
one for one (`StepIn.symm`), composed with added counts (`StepIn.trans`) and performed inside any context
of paths (`StepIn.context`). A path followed by its inverse deletes in as many steps as it has letters
(`StepIn.mul_inv`), a relator at its base deletes in one step (`StepIn.rel`), and a substitution `A → B`
justified by the relator `B⁻¹ A` (the literal string `A B⁻¹` of the text in product order) costs `|B| + 1`
steps (`StepIn.subst'`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph}

/-- Inverting a letter twice gives it back. -/
theorem inv1_inv1 (a : g.Letter) : g.inv1 (g.inv1 a) = a := by
  obtain ⟨x, c, b⟩ := a; simp [inv1]

/-- The inverse of the empty word is empty. -/
theorem inv_nil : g.inv [] = [] := rfl

/-- The inverse of `a :: w` is the inverse of `w` followed by the inverse of `a`. -/
theorem inv_cons (a : g.Letter) (w : List g.Letter) : g.inv (a :: w) = g.inv w ++ [g.inv1 a] := by
  simp [inv]

/-- The inverse of a concatenation is the concatenation of the inverses in reverse order. -/
theorem inv_append (u v : List g.Letter) : g.inv (u ++ v) = g.inv v ++ g.inv u := by
  simp [inv]

/-- Inverting a word twice gives it back. -/
theorem inv_inv (w : List g.Letter) : g.inv (g.inv w) = w := by
  simp [inv, List.map_reverse, List.map_map, Function.comp_def, inv1_inv1]

/-- The inverse word has the length of the word. -/
theorem length_inv (w : List g.Letter) : (g.inv w).length = w.length := by simp [inv]

/-- The source of the inverse letter is the target of the letter. -/
theorem src_inv1 (a : g.Letter) : g.src (g.inv1 a) = g.tgt a := by
  obtain ⟨x, c, b⟩ := a; cases b <;> simp [src, tgt, inv1]

/-- The target of the inverse letter is the source of the letter. -/
theorem tgt_inv1 (a : g.Letter) : g.tgt (g.inv1 a) = g.src a := by
  obtain ⟨x, c, b⟩ := a; cases b <;> simp [src, tgt, inv1]

/-! ### Paths -/

/-- The empty word is a path from every vertex to itself. -/
theorem Path.nil (s : Fin g.nv) : g.Path s s [] := rfl

/-- A letter is a path from its source to its target. -/
theorem Path.single {a : g.Letter} : g.Path (g.src a) (g.tgt a) [a] := ⟨rfl, rfl⟩

/-- Paths concatenate. -/
theorem Path.append : ∀ {s y t : Fin g.nv} {u v : List g.Letter}, g.Path s y u → g.Path y t v →
    g.Path s t (u ++ v)
  | s, y, t, [], v, hu, hv => by
    have : s = y := hu
    subst this; exact hv
  | s, y, t, a :: u, v, ⟨h1, h2⟩, hv => ⟨h1, Path.append h2 hv⟩

/-- A path along a concatenation splits at a middle vertex. -/
theorem Path.split : ∀ {s t : Fin g.nv} {u v : List g.Letter}, g.Path s t (u ++ v) →
    ∃ y, g.Path s y u ∧ g.Path y t v
  | s, t, [], v, h => ⟨s, rfl, h⟩
  | s, t, a :: u, v, ⟨h1, h2⟩ => by
    obtain ⟨y, hy1, hy2⟩ := Path.split h2
    exact ⟨y, ⟨h1, hy1⟩, hy2⟩

/-- A path from a given start ends at a unique vertex. -/
theorem Path.unique : ∀ {s t t' : Fin g.nv} {w : List g.Letter}, g.Path s t w → g.Path s t' w → t = t'
  | s, t, t', [], h, h' => by
    have e1 : s = t := h
    have e2 : s = t' := h'
    rw [← e1, ← e2]
  | s, t, t', a :: w, ⟨_, h⟩, ⟨_, h'⟩ => Path.unique h h'

/-- The inverse of a path is a path in the opposite direction. -/
theorem Path.inv : ∀ {s t : Fin g.nv} {w : List g.Letter}, g.Path s t w → g.Path t s (g.inv w)
  | s, t, [], h => by
    have : s = t := h
    subst this; rfl
  | s, t, a :: w, ⟨h1, h2⟩ => by
    rw [inv_cons]
    refine Path.append (Path.inv h2) ⟨by rw [src_inv1], ?_⟩
    show g.tgt (g.inv1 a) = s
    rw [tgt_inv1, h1]

/-! ### Derivations -/

/-- The left word of a bounded step chain is a path. -/
theorem StepIn.path_left : ∀ {s t : Fin g.nv} {N : ℕ} {u v : List g.Letter}, g.StepIn s t N u v → g.Path s t u
  | _, _, 0, _, _, h => h.2
  | _, _, _ + 1, _, _, h => h.1

/-- The right word of a bounded step chain is a path. -/
theorem StepIn.path_right : ∀ {s t : Fin g.nv} {N : ℕ} {u v : List g.Letter}, g.StepIn s t N u v →
    g.Path s t v
  | _, _, 0, _, _, h => h.1 ▸ h.2
  | _, _, _ + 1, _, _, ⟨_, _, _, h⟩ => StepIn.path_right h

/-- Every path reaches itself in zero steps. -/
theorem StepIn.refl {s t : Fin g.nv} {u : List g.Letter} (h : g.Path s t u) : g.StepIn s t 0 u u :=
  ⟨rfl, h⟩

/-- A single step between paths is a bounded step chain of length one. -/
theorem StepIn.single {s t : Fin g.nv} {u v : List g.Letter} (h : g.Step u v) (hu : g.Path s t u)
    (hv : g.Path s t v) : g.StepIn s t 1 u v := ⟨hu, v, h, rfl, hv⟩

/-- Bounded step chains compose, adding their lengths. -/
theorem StepIn.trans : ∀ {s t : Fin g.nv} {N M : ℕ} {u v w : List g.Letter}, g.StepIn s t N u v →
    g.StepIn s t M v w → g.StepIn s t (N + M) u w
  | _, _, 0, M, u, v, w, h₁, h₂ => by
    obtain ⟨e, -⟩ := h₁
    subst e; simpa using h₂
  | _, _, N + 1, M, u, v, w, ⟨hu, x, hx, h₁⟩, h₂ => by
    rw [show N + 1 + M = (N + M) + 1 by omega]
    exact ⟨hu, x, hx, StepIn.trans h₁ h₂⟩

/-- A single step is symmetric. -/
theorem Step.symm {u v : List g.Letter} (h : g.Step u v) : g.Step v u := by
  cases h with
  | insRel u v r hr => exact Step.delRel u v r hr
  | delRel u v r hr => exact Step.insRel u v r hr
  | insPair u v a => exact Step.delPair u v a
  | delPair u v a => exact Step.insPair u v a

/-- Bounded step chains are symmetric. -/
theorem StepIn.symm : ∀ {s t : Fin g.nv} {N : ℕ} {u v : List g.Letter}, g.StepIn s t N u v →
    g.StepIn s t N v u
  | _, _, 0, u, v, ⟨e, h⟩ => by subst e; exact ⟨rfl, h⟩
  | _, _, N + 1, u, v, ⟨hu, x, hx, h⟩ =>
    StepIn.trans (StepIn.symm h) (StepIn.single hx.symm (StepIn.path_left h) hu)

/-- A single step is preserved by a word context. -/
theorem Step.context {u v : List g.Letter} (h : g.Step u v) (p q : List g.Letter) :
    g.Step (p ++ u ++ q) (p ++ v ++ q) := by
  cases h with
  | insRel u v r hr => simpa [List.append_assoc] using Step.insRel (p ++ u) (v ++ q) r hr
  | delRel u v r hr => simpa [List.append_assoc] using Step.delRel (p ++ u) (v ++ q) r hr
  | insPair u v a => simpa [List.append_assoc] using Step.insPair (g := g) (p ++ u) (v ++ q) a
  | delPair u v a => simpa [List.append_assoc] using Step.delPair (g := g) (p ++ u) (v ++ q) a

/-- Bounded step chains are preserved by a path context. -/
theorem StepIn.context : ∀ {s t s' t' : Fin g.nv} {N : ℕ} {u v : List g.Letter}, g.StepIn s t N u v →
    ∀ {p q : List g.Letter}, g.Path s' s p → g.Path t t' q → g.StepIn s' t' N (p ++ u ++ q) (p ++ v ++ q)
  | _, _, _, _, 0, u, v, ⟨e, h⟩, p, q, hp, hq => by
    subst e; exact ⟨rfl, Path.append (Path.append hp h) hq⟩
  | _, _, _, _, N + 1, u, v, ⟨hu, x, hx, h⟩, p, q, hp, hq =>
    ⟨Path.append (Path.append hp hu) hq, p ++ x ++ q, hx.context p q, StepIn.context h hp hq⟩

/-- **A path followed by its inverse deletes in as many steps as it has letters.** -/
theorem StepIn.mul_inv : ∀ {s y : Fin g.nv} (w : List g.Letter), g.Path s y w →
    g.StepIn s s w.length (w ++ g.inv w) []
  | s, y, [], h => by
    have : s = y := h
    subst this; exact ⟨rfl, rfl⟩
  | s, y, a :: w, ⟨h1, h2⟩ => by
    rw [inv_cons, List.length_cons]
    have ha : g.Path s (g.tgt a) [a] := ⟨h1, rfl⟩
    have hb : g.Path (g.tgt a) s [g.inv1 a] :=
      ⟨by rw [src_inv1], by show g.tgt (g.inv1 a) = s; rw [tgt_inv1, h1]⟩
    have h3 := StepIn.context (StepIn.mul_inv w h2) ha hb
    have h4 : g.StepIn s s 1 ([] ++ [a, g.inv1 a] ++ []) ([] ++ []) :=
      StepIn.single (Step.delPair [] [] a) (by simpa using Path.append ha hb) rfl
    have := StepIn.trans h3 (by simpa using h4)
    simpa [List.append_assoc] using this

/-- The inverse of a path followed by the path reduces to the empty word within its length. -/
theorem StepIn.inv_mul {s y : Fin g.nv} (w : List g.Letter) (h : g.Path s y w) :
    g.StepIn y y w.length (g.inv w ++ w) [] := by
  have := StepIn.mul_inv (g.inv w) (Path.inv h)
  rwa [inv_inv, length_inv] at this

/-- A relator at its base deletes in one step. -/
theorem StepIn.rel {s : Fin g.nv} {r : List g.Letter} (hr : r ∈ g.rels) (h : g.Path s s r) :
    g.StepIn s s 1 r [] := by
  have := StepIn.single (s := s) (t := s) (Step.delRel (g := g) [] [] r hr) (by simpa using h) rfl
  simpa using this

/-- **A substitution justified by a relator in product order**: from `A`, `|B| + 1` steps lead to `B` when
`B⁻¹ A` (traversal order) is a relator: insert `B B⁻¹` in front, then delete `B⁻¹ A`. -/
theorem StepIn.subst' {A B : List g.Letter} {x z : Fin g.nv} (hA : g.Path x z A) (hB : g.Path x z B)
    (h : g.inv B ++ A ∈ g.rels) : g.StepIn x z (B.length + 1) A B := by
  have h1 : g.StepIn x z B.length ([] ++ [] ++ A) ([] ++ (B ++ g.inv B) ++ A) :=
    StepIn.context (StepIn.symm (StepIn.mul_inv B hB)) (rfl : g.Path x x []) hA
  have hr : g.Path z z (g.inv B ++ A) := Path.append (Path.inv hB) hA
  have h2 : g.StepIn x z 1 (B ++ (g.inv B ++ A) ++ []) (B ++ [] ++ []) :=
    StepIn.context (StepIn.rel h hr) hB (rfl : g.Path z z [])
  have := StepIn.trans h1 (by simpa [List.append_assoc] using h2)
  simpa [List.append_assoc] using this

end LoopGraph

end SymPlGH.Decision.Loops

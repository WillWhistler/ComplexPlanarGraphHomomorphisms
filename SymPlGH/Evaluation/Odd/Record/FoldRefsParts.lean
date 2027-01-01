module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegPreFacts
public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs

/-!
# The definitions of the fold name earlier definitions, from the facts of the parts

Lemma 14.36, with the quotient lemma of Section 12.

The definitions of the fold are the fibres of the readings of the labels followed by the further definitions in parts
(`restListProgram`). When every part has the facts of the fold at its start, every piece of every definition names an
earlier definition and every fibre an earlier definition (`foldRefsAt_fibres_restList`, read at the index of the
definition by `FoldRefsAt.zero_refs` and `FoldRefsAt.zero_fibres`).

An entry of a list sorted by a key is the entry of its key: if the images of the entries under a map are sorted by a
key, an index at which the image is that of an entry `y` holds `y` (`getElem_eq_of_map_pairwise`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)

section Refs

variable {r : ℕ}

/-- **Definitions naming earlier definitions from the index `0` name definitions before their own index**: the
pieces. -/
theorem FoldRefsAt.zero_refs {l : FoldDefs r} (h : FoldRefsAt 0 l) :
    ∀ i (hi : i < l.length), ∀ pc ∈ l[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i := by
  intro i hi pc hpc
  obtain ⟨e, hj⟩ := h.1 i hi pc hpc
  exact ⟨e, fun j hj' => by have := hj j hj'; omega⟩

/-- **Definitions naming earlier definitions from the index `0` name definitions before their own index**: the
fibres. -/
theorem FoldRefsAt.zero_fibres {l : FoldDefs r} (h : FoldRefsAt 0 l) :
    ∀ i (hi : i < l.length), ∀ ref ∈ l[i].2, ref.1 < i := by
  intro i hi ref href
  have := h.2 i hi ref href
  omega

variable {I : Type} {eI : BitEncoding I} {n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q}
  {dom : (Fin n → Fin q) → Prop} {lab : ℕ → (Fin n → Fin q) → Fin r} {pre : FoldDefs r}

/-- **The fibres of the readings followed by parts with the facts of the fold at their starts name earlier
definitions only** (Section 12; `preFacts_restList`, `foldRefsAt_fibreDefs`): the part `k` starts after the fibres
and the parts before it. -/
theorem foldRefsAt_fibres_restList {A : Type} (code : A → Fin r) (rds : List (ℕ × List A))
    (ps : List (Program I (FoldDefs r) eI (foldDefsBits r))) (i : I)
    (hP : ∀ k (hk : k < ps.length), PreFacts op dom lab pre
      ((fibreDefs code rds).length + ((ps.take k).map fun p => p.run i).flatten.length) (ps[k].run i)) :
    FoldRefsAt 0 (fibreDefs code rds ++ (restListProgram ps).run i) := by
  have H : PreFacts op dom lab pre (fibreDefs code rds).length (ps.map fun p => p.run i).flatten := by
    refine preFacts_restList (ps.map fun p => p.run i) (fibreDefs code rds).length fun k hk => ?_
    have hk' : k < ps.length := by simpa using hk
    rw [← List.map_take, List.getElem_map]
    exact hP k hk'
  refine (foldRefsAt_fibreDefs code rds).append ?_
  rw [Nat.zero_add, restListProgram_run]
  exact H.fold_refs_at

end Refs

section Sorted

/-- **An entry of a list whose images are sorted by a key is the entry at the index of its image**: if the images of
the entries of `l` under `f` are strictly sorted by `key`, `y ∈ l` and the image at the index `i` is `f y`, then the
entry at `i` is `y`. -/
theorem getElem_eq_of_map_pairwise {α β : Type _} (f : α → β) (key : β → ℕ) {l : List α}
    (hl : l.Pairwise fun a b => key (f a) < key (f b)) {y : α} (hy : y ∈ l) {i : ℕ} (hi : i < (l.map f).length)
    (he : (l.map f)[i] = f y) : ∃ h : i < l.length, l[i] = y := by
  have hi' : i < l.length := by simpa using hi
  refine ⟨hi', ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hk : key (f l[i]) = key (f l[j]) := by
    rw [← he, List.getElem_map]
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := List.pairwise_iff_getElem.mp hl i j hi' hj h
    omega
  · subst h; rfl
  · have := List.pairwise_iff_getElem.mp hl j i hj hi' h
    omega

end Sorted

end SymPlGH.Evaluation.Odd.Record

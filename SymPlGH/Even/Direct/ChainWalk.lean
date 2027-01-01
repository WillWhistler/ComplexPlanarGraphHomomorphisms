module

public import SymPlGH.Even.Direct.CrossStep

/-!
# The words of a bundled strip are based at the source one

Lemma 14.21 (every old word of a strip chains its source paths
from the source one back to it) and Lemma 14.23 (one strip on the concatenated word
of a bundle). The source paths of a concatenation chain through the middle source, and those of the
genuine dual run backwards; so the concatenated word of crossings whose words are based at one is
based at one, and its letters are old.

* `PathWalk`, `pathChain_iff_walk`, `PathWalk.append`, `PathWalk.dual`.
* `pathChain_crossWord`, `old_crossWord`.
* `linkNodes_append_single`, `linkLegs_append_single`, `linkEnd_append_single`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The source paths of the letters of a word chain from the source `s` to the source `e`. -/
def PathWalk (letterPath : ℕ → ℕ × ℕ) : ℕ → Word → ℕ → Prop
  | s, [], e => s = e
  | s, a :: w, e => (letterPathOf letterPath a).1 = s ∧ PathWalk letterPath (letterPathOf letterPath a).2 w e

/-- A path chain from `s` is a path walk from `s` to `1`. -/
theorem pathChain_iff_walk (letterPath : ℕ → ℕ × ℕ) :
    ∀ (s : ℕ) (W : Word), PathChain letterPath s W ↔ PathWalk letterPath s W 1
  | s, [] => by simp [PathChain,PathWalk,eq_comm]
  | s, a :: w => by
      simp only [PathChain,PathWalk]
      rw [pathChain_iff_walk letterPath _ w]

/-- Path walks compose by concatenating their words. -/
theorem PathWalk.append (letterPath : ℕ → ℕ × ℕ) :
    ∀ {s m e : ℕ} {U : Word} (V : Word), PathWalk letterPath s U m → PathWalk letterPath m V e →
      PathWalk letterPath s (U ++ V) e
  | _, _, _, [], _, hU, hV => by simp only [PathWalk] at hU; subst hU; exact hV
  | _, _, _, a :: U, V, hU, hV => ⟨hU.1,PathWalk.append letterPath V hU.2 hV⟩

/-- The dual word of a path walk is a path walk in the opposite direction. -/
theorem PathWalk.dual (letterPath : ℕ → ℕ × ℕ) :
    ∀ {s e : ℕ} (W : Word), PathWalk letterPath s W e → PathWalk letterPath e (WordNode.dualWord W) s
  | _, _, [], h => by simp only [PathWalk] at h; subst h; simp [WordNode.dualWord,PathWalk]
  | s, e, x :: W, h => by
      have dual : WordNode.dualWord (x :: W) = WordNode.dualWord W ++ [(x.1,!x.2)] := by
        simp [WordNode.dualWord]
      rw [dual]
      refine PathWalk.append letterPath _ (PathWalk.dual letterPath W h.2) ?_
      have flip : letterPathOf letterPath (x.1,!x.2) = (letterPathOf letterPath x).swap := by
        unfold letterPathOf
        cases x.2 <;> simp
      simp only [PathWalk,flip,Prod.fst_swap,Prod.snd_swap,h.1,and_self]

/-- The crossing word of ribbons whose words are path chains from `1` is a path chain from `1`. -/
theorem pathChain_crossWord (letterPath : ℕ → ℕ × ℕ) (word : ℕ → Word) :
    ∀ ξ : List (ℕ × Bool), (∀ e ∈ ξ.map Prod.fst, PathChain letterPath 1 (word e)) →
      PathChain letterPath 1 (crossWord word ξ)
  | [], _ => by simp [crossWord,PathChain]
  | (e,b) :: ξ, h => by
      have ih := (pathChain_iff_walk letterPath 1 _).mp (pathChain_crossWord letterPath word ξ
        fun e' he' => h e' (by simp [he']))
      have he := (pathChain_iff_walk letterPath 1 _).mp (h e (by simp))
      rw [pathChain_iff_walk]
      simp only [crossWord,List.flatMap_cons] at ih ⊢
      refine PathWalk.append letterPath _ ?_ ih
      unfold portWord
      cases b
      · simpa using he
      · simpa using PathWalk.dual letterPath _ he

/-- The crossing word of ribbons with old letters has old letters. -/
theorem old_crossWord (oldLetters : List ℕ) (word : ℕ → Word) (ξ : List (ℕ × Bool))
    (h : ∀ e ∈ ξ.map Prod.fst, ∀ a ∈ word e, a.1 ∈ oldLetters) : ∀ a ∈ crossWord word ξ, a.1 ∈ oldLetters := by
  intro a ha
  obtain ⟨p,hp,y,hy,eq⟩ := mem_crossWord word ξ a ha
  rw [← eq]
  exact h p.1 (List.mem_map_of_mem hp) y hy

/-- The link nodes of a chain with one more link end with the strip node of that link. -/
theorem linkNodes_append_single (label : ℕ) (y₁ y₂ next : ℕ) :
    ∀ (prev : ℕ) (links : List StripLink),
      linkNodes label prev (links ++ [(y₁,y₂,next,true)]) =
        linkNodes label prev links ++ [stripNode label (linkEnd prev links) y₁ y₂ next]
  | _, [] => by simp [linkNodes,linkEnd]
  | prev, (a,b,c,d) :: rest => by
      simp only [List.cons_append,linkNodes,linkEnd]
      rw [linkNodes_append_single label y₁ y₂ next c rest]

/-- The legs of a chain with one more link end with its next leg. -/
theorem linkLegs_append_single (y₁ y₂ next : ℕ) (fr : Bool) :
    ∀ (prev : ℕ) (links : List StripLink),
      linkLegs prev (links ++ [(y₁,y₂,next,fr)]) = linkLegs prev links ++ [next]
  | _, [] => by simp [linkLegs]
  | prev, (a,b,c,d) :: rest => by
      simp only [List.cons_append,linkLegs]
      rw [linkLegs_append_single y₁ y₂ next fr c rest]

/-- The end of a chain with one more link is its next leg. -/
theorem linkEnd_append_single (y₁ y₂ next : ℕ) (fr : Bool) :
    ∀ (prev : ℕ) (links : List StripLink), linkEnd prev (links ++ [(y₁,y₂,next,fr)]) = next
  | _, [] => rfl
  | _, (_,_,c,_) :: rest => linkEnd_append_single y₁ y₂ next fr c rest

end SymPlGH.Record.Direct

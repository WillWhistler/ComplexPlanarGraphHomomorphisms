module

public import SymPlGH.Even.Direct.Connect

/-!
# The clearing of the two host intervals of a white bigon

See Theorem 14.10. In each
of the two black faces of a white bigon the deleted corner passes the fringe leaves between it and the
surviving corner (`passOpt`, the corner pass of Lemma 14.8): the leaves leave the disk of the bigon across
the stem of the deleted corner, which gets one bundled strip. Afterwards the four corners of the bigon
are adjacent on the two host paths, the input of Theorem 14.10.

* `chainWords_congr`.
* `ReplayTable.bigonClear`, `ReplayTable.bigonClear_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A chain of strips keeps its words when its leg ribbons and `Y` ribbons keep theirs. -/
theorem chainWords_congr (word word' : ℕ → Word) (old : List ℕ) (path : ℕ → ℕ × ℕ) (x prev : ℕ)
    (links : List StripLink) (same : ∀ e ∈ linkLegs prev links ++ chainYs links, word' e = word e)
    (h : ChainWords word old path x prev links) : ChainWords word' old path x prev links := by
  have ys : ∀ l ∈ links, word' l.1 = word l.1 ∧ word' l.2.1 = word l.2.1 := fun l hl =>
    ⟨same _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)),
      same _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))⟩
  refine ⟨fun e he => by rw [same e (List.mem_append_left _ he)]; exact h.1 e he,fun l hl => ?_⟩
  rw [(ys l hl).1,(ys l hl).2]
  exact h.2 l hl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The chain names of a snoc are the chain names followed by those of the last link. -/
theorem chainYs_snoc (L : List StripLink) (l : StripLink) :
    chainYs (L ++ [l]) = chainYs L ++ [l.1,l.2.1] := by
  simp [chainYs]

/-- The ribbons a pass deletes or renames: none when the path is empty, else the host ribbon after the
corner and the inner ribbons of the path. -/
def passCut (fs : List FringeLeaf) (h : ℕ) : List ℕ := if fs = [] then [] else h :: pathInternal fs
/-- The ribbons created by a pass. -/
def passFresh (σ : ℕ → ℕ) (fs : List FringeLeaf) (g B B' : ℕ) : List ℕ := (fs.flatMap leafOld).map σ ++ [g,B,B']


end ReplayTable

end SymPlGH.Record.Direct

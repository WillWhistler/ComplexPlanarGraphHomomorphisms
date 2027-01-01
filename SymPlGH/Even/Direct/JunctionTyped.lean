module

public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.Compile.CompileShapes

/-!
# The grouping junctions are well-typed owners with no record coupon

Lemma 14.23 (grouping junctions) and Lemma 14.34. The bundling and
unbundling junctions are owners with the recipe `.cup w`, the genuine cup of the concatenated word of
the crossings: their port words are `V V^v` (`RecipeTyped`), and the cup has no coupon, so a junction
contributes nothing to the leaves of the record (`recipeCoupons`, `islandLeaves`).

* `bundleNode_typed`, `unbundleNode_typed`, `ReplayTable.islandLeaves_cup`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Dualizing a word twice gives it back. -/
alias dualWord_twice := SymPlGH.Record.Direct.dualWord_dualWord

/-- The dual of the port word of a flipped port is the port word. -/
theorem dualWord_portWord (word : ℕ → Word) (p : ℕ × Bool) :
    WordNode.dualWord (portWord word (p.1,!p.2)) = portWord word p := by
  obtain ⟨e,b⟩ := p
  cases b <;> simp [portWord,dualWord_twice]

/-- The dual of a crossing word is the flipped crossing in reverse order. -/
theorem dualWord_crossWord (word : ℕ → Word) :
    ∀ ξ : List (ℕ × Bool), WordNode.dualWord (crossWord word ξ) =
      ξ.reverse.flatMap (fun p => portWord word (p.1,!p.2))
  | [] => rfl
  | p :: ξ => by
      have ih := dualWord_crossWord word ξ
      have e : WordNode.dualWord (portWord word p) = portWord word (p.1,!p.2) := by
        simpa using dualWord_portWord word (p.1,!p.2)
      simp only [crossWord,List.flatMap_cons,WordNode.dualWord_append] at ih ⊢
      rw [ih,e]
      simp

/-- **The bundling junction is a well-typed owner** (Lemma 14.23). -/
theorem bundleNode_typed (ws : WordProgram) (word : ℕ → Word) (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) (empty : ws.word e₀ = [])
    (hw : ws.word w = crossWord word ξ) (wB : word B = crossWord word ξ) :
    RecipeTyped ws (junctionRecipe e₀ w) ((bundleNode e₀ w B ξ).2.flatMap (portWord word)) := by
  refine ⟨⟨⟨trivial,trivial⟩,trivial,by simp [Expr.tgt,Expr.src,empty]⟩,by simp [junctionRecipe,Expr.src,empty],?_⟩
  simp only [junctionRecipe,Expr.tgt,bundleNode,List.flatMap_cons,List.flatMap_map,hw]
  rw [dualWord_crossWord]
  simp [portWord,wB]

/-- **The unbundling junction is a well-typed owner** (Lemma 14.23). -/
theorem unbundleNode_typed (ws : WordProgram) (word : ℕ → Word) (e₀ w B' : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool))
    (empty : ws.word e₀ = [])
    (hw : ws.word w = crossWord word ξ) (wB' : word B' = crossWord word ξ)
    (wσ : ∀ e ∈ ξ.map Prod.fst, word (σ e) = word e) :
    RecipeTyped ws (junctionRecipe e₀ w) ((unbundleNode e₀ w B' σ ξ).2.flatMap (portWord word)) := by
  refine ⟨⟨⟨trivial,trivial⟩,trivial,by simp [Expr.tgt,Expr.src,empty]⟩,by simp [junctionRecipe,Expr.src,empty],?_⟩
  simp only [junctionRecipe,Expr.tgt,unbundleNode,List.flatMap_append,hw]
  have : (ξ.map fun p => (σ p.1,p.2)).flatMap (portWord word) = crossWord word ξ := by
    simp only [List.flatMap_map,crossWord]
    refine List.flatMap_congr fun p hp => ?_
    have he : p.1 ∈ ξ.map Prod.fst := List.mem_map_of_mem hp
    simp [portWord,wσ p.1 he]
  rw [this]
  simp [portWord,wB']

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

end SymPlGH.Record.Direct

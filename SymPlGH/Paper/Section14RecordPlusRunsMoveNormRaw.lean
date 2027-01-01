module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts

/-!
# The steps of the normal form of the merged tree of a contraction (proof of Lemma 14.8)

The merged tree of a contraction is the crossing `K₀` by the string of the moved interval above the tree of `x`,
beside the tree of `x'` (`m2Raw`), or the two trees side by side (`m2Merge`). When the two trees are in normal form
(or legs that end nowhere), the normal form makes no step inside them: its steps are those of the crossing `K₀` over
the tree of `x` (`RTree.crossOn`), at most one, a merging with a crossing at its root, an absorption into a readout
leaf at its root, or the removal of `K₀` on a leg that ends nowhere (`norm_m2Raw_steps`, `crossOn_steps`); the trees
side by side make no step (`norm_m2Merge_nil_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem RForest.norm_single {t : RTree} (h : t.VertexNormal) (s : WordProgram × ℕ) :
    RForest.norm (.cons t .nil) s = (t.spliceOne, s, []) := by
  simp [RForest.norm, RTree.norm_vertexNormal h]

/-- **The steps of the normal form of the merged tree** are those of the crossing `K₀` over the tree of `x`. -/
theorem norm_m2Raw_steps {tx tx' : RTree} (hx : tx.VertexNormal) (hx' : tx'.VertexNormal) (K₀ Y : ℕ)
    (s : WordProgram × ℕ) :
    ((m2Raw K₀ Y tx tx').norm s).2.2 = (RTree.crossOn K₀ Y false tx s).2.2 := by
  simp [m2Raw, RTree.norm, RForest.norm, RTree.norm_vertexNormal hx, RTree.norm_vertexNormal hx']

/-- **The trees side by side make no step.** -/
theorem norm_m2Merge_nil_steps {tx tx' : RTree} (hx : tx.VertexNormal) (hx' : tx'.VertexNormal) (K₀ Y : ℕ)
    (s : WordProgram × ℕ) :
    ((m2Merge [] K₀ Y tx tx').norm s).2.2 = [] := by
  simp [m2Merge, RTree.norm, RForest.norm, RTree.norm_vertexNormal hx, RTree.norm_vertexNormal hx']

/-- **The steps of a crossing over a tree in normal form**: a removal on a leg that ends nowhere, a merging with a
crossing at the root, an absorption into a readout leaf at the root, or none. -/
theorem crossOn_steps (key p : ℕ) (inv : Bool) (t : RTree) (s : WordProgram × ℕ) :
    (t = .equality .nil ∧ (RTree.crossOn key p inv t s).2.2 = [.stub key p inv]) ∨
    (∃ k₂ p₂ inv₂ c₂, t = .crossing k₂ p₂ inv₂ c₂ ∧ (RTree.crossOn key p inv t s).2.2 =
      [.merge s.2 key k₂ (crossWord s.1 p inv).length (crossWord s.1 p₂ inv₂).length
        (mergeNodes s.1 p inv p₂ inv₂).1]) ∨
    (∃ kr k z d, t = .readout kr k z d ∧ (RTree.crossOn key p inv t s).2.2 =
      [.absorb s.2 key kr (crossWord s.1 p inv).length (s.1.word z).length (s.1.length + 2)]) ∨
    (RTree.crossOn key p inv t s).2.2 = [] := by
  match t with
  | .equality .nil => exact .inl ⟨rfl, rfl⟩
  | .equality (.cons _ _) => exact .inr (.inr (.inr rfl))
  | .crossing k₂ p₂ inv₂ c₂ => exact .inr (.inl ⟨k₂, p₂, inv₂, c₂, rfl, rfl⟩)
  | .readout kr k z d => exact .inr (.inr (.inl ⟨kr, k, z, d, rfl, rfl⟩))
  | .corner _ => exact .inr (.inr (.inr rfl))

end SymPlGH.Paper.Section14Record

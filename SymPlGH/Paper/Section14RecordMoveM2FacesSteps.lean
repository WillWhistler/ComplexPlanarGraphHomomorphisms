module

public import SymPlGH.Paper.Section14RecordMoveM2Trees
public import SymPlGH.Paper.Section14RecordMoveM2FacesFuse

/-!
# The steps of the normal form of the merged tree (Lemma 14.8)

The trees of `x` and `x'` re-rooted are in normal form, so the normal form of the merged tree `m2Raw` makes only the
steps of the crossing by `Y` over the tree of `x` (`m2Raw_norm_steps`): none, the merge with a crossing at the root of
the tree of `x`, or the absorption into a readout leaf there (`m2Raw_steps_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The steps of the normal form of the merged tree** are those of the crossing by `Y` over the tree of `x`. -/
theorem m2Raw_norm_steps (K₀ Y : ℕ) (tx tx' : RTree) (s : WordProgram × ℕ) (h : tx.Normal) (h' : tx'.Normal) :
    ((m2Raw K₀ Y tx tx').norm s).2.2 = (RTree.crossOn K₀ Y false tx s).2.2 := by
  simp only [m2Raw, RTree.norm, RForest.norm, RTree.norm_of_normal tx s h, List.nil_append]
  rw [RTree.norm_of_normal tx' _ h']
  simp

/-- **The three cases of the steps**: with `K₁` the next fresh key, no step; the merge of `K₀` with the crossing `k₂`
at the root of the tree of `x`; or the absorption of `K₀` into the readout leaf `kr` there. -/
theorem m2Raw_steps_cases (K₀ Y : ℕ) (tx tx' : RTree) (s : WordProgram × ℕ) (h : tx.Normal) (h' : tx'.Normal)
    (hne : tx ≠ .equality .nil) :
    ((m2Raw K₀ Y tx tx').norm s).2.2 = [] ∧ tx.NotCrossingOrReadout ∨
      (∃ k₂ p₂ inv₂ c₂, tx = .crossing k₂ p₂ inv₂ c₂ ∧ ((m2Raw K₀ Y tx tx').norm s).2.2 =
        [.merge s.2 K₀ k₂ (crossWord s.1 Y false).length (crossWord s.1 p₂ inv₂).length
          (mergeNodes s.1 Y false p₂ inv₂).1]) ∨
      (∃ kr k z dd, tx = .readout kr k z dd ∧ ((m2Raw K₀ Y tx tx').norm s).2.2 =
        [.absorb s.2 K₀ kr (crossWord s.1 Y false).length (s.1.word z).length (s.1.length + 2)]) := by
  rw [m2Raw_norm_steps K₀ Y tx tx' s h h']
  match tx, hne with
  | .equality .nil, hne => exact absurd rfl hne
  | .equality (.cons t rest), _ => exact Or.inl ⟨rfl, trivial⟩
  | .corner c, _ => exact Or.inl ⟨rfl, trivial⟩
  | .crossing k₂ p₂ inv₂ c₂, _ => exact Or.inr (Or.inl ⟨k₂, p₂, inv₂, c₂, rfl, rfl⟩)
  | .readout kr k z dd, _ => exact Or.inr (Or.inr ⟨kr, k, z, dd, rfl, rfl⟩)

end SymPlGH.Paper.Section14Record

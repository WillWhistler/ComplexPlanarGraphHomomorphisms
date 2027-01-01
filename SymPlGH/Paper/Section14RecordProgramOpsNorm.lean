module

public import SymPlGH.Paper.Section14RecordProgramOpsFoldRun
public import SymPlGH.Paper.Section14RecordNormMerged

/-!
# The normal form of a tree as a fold (proof of Lemma 14.23, `Trees`)

The normal form of a tree (`RTree.norm`) is a fold of the tree (`FoldAlg.tree`): the value at a node is its normal
form, the trees it contributes to the further legs of an equality tensor above it (`RTree.spliceOne`), and the steps
made; the threaded state is the program and the next fresh key. The rules (`normEqF`, `normCrossF`, `normReadoutF`,
`normCornerF`): an equality tensor collapses the trees its legs contribute; a crossing goes over the normal form of
its child (`RTree.crossOn`); the leaves stay. The trees a normal form contributes never have an equality tensor at
their root (`norm_spliceOne_notEquality`), so a collapsed list of them is what the collapsed tree contributes
(`collapse_spliceOne`). A fold with these rules is the normal form (`tree_norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- A value of the fold of the normal form: the tree, what it contributes to an equality tensor above, the steps. -/
abbrev NormV := (RTree × List RTree) × List NormStep

/-- The threaded state of the normal form: the program and the next fresh key. -/
abbrev NormS := WordProgram × ℕ

/-- The rule at an equality tensor: collapse the trees its legs contribute. -/
def normEqF (vs : List NormV) (s : NormS) : NormV × NormS :=
  (((RTree.collapse (vs.map fun v => v.1.2).flatten, (vs.map fun v => v.1.2).flatten), (vs.map Prod.snd).flatten), s)

/-- The rule at a crossing: the crossing over the normal form of its child. -/
def normCrossF (f : ℕ × ℕ × Bool) (v : NormV) (s : NormS) : NormV × NormS :=
  ((((RTree.crossOn f.1 f.2.1 f.2.2 v.1.1 s).1, (RTree.crossOn f.1 f.2.1 f.2.2 v.1.1 s).1.spliceOne),
    v.2 ++ (RTree.crossOn f.1 f.2.1 f.2.2 v.1.1 s).2.2), (RTree.crossOn f.1 f.2.1 f.2.2 v.1.1 s).2.1)

/-- The rule at a readout leaf. -/
def normReadoutF (f : ℕ × ℕ × ℕ × ℕ) (s : NormS) : NormV × NormS :=
  (((.readout f.1 f.2.1 f.2.2.1 f.2.2.2, [.readout f.1 f.2.1 f.2.2.1 f.2.2.2]), []), s)

/-- The rule at a corner leaf. -/
def normCornerF (c : ℕ) (s : NormS) : NormV × NormS := (((.corner c, [.corner c]), []), s)

/-! ## The trees a normal form contributes -/

theorem spliceOne_of_notEquality {t : RTree} (h : t.NotEquality) : t.spliceOne = [t] := by
  cases t with
  | equality cs => exact h.elim
  | _ => rfl

/-- **A collapsed list of trees without an equality tensor at their roots contributes the list.** -/
theorem collapse_spliceOne : ∀ l : List RTree, (∀ x ∈ l, x.NotEquality) → (RTree.collapse l).spliceOne = l
  | [], _ => rfl
  | [t], h => spliceOne_of_notEquality (h t (List.mem_singleton_self t))
  | t :: u :: ts, _ => RForest.trees_ofTrees _

theorem crossOn_spliceOne_notEquality (key p : ℕ) (inv : Bool) (t : RTree) (s : NormS) :
    ∀ x ∈ (RTree.crossOn key p inv t s).1.spliceOne, x.NotEquality := by
  intro x hx
  rcases t with ⟨_ | ⟨_, _⟩⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | _ <;>
    simp [RTree.crossOn, RTree.spliceOne, RForest.trees] at hx <;> subst hx <;> trivial

mutual
/-- **The trees a normal form contributes have no equality tensor at their roots.** -/
theorem norm_spliceOne_notEquality : ∀ (t : RTree) (s : NormS), ∀ x ∈ (t.norm s).1.spliceOne, x.NotEquality
  | .equality cs, s => by
      have h := forest_norm_notEquality cs s
      simp only [RTree.norm]
      rw [collapse_spliceOne _ h]
      exact h
  | .crossing key p inv c, s => by
      simp only [RTree.norm]
      exact crossOn_spliceOne_notEquality key p inv _ _
  | .readout _ _ _ _, s => by intro x hx; simp [RTree.norm, RTree.spliceOne] at hx; subst hx; trivial
  | .corner _, s => by intro x hx; simp [RTree.norm, RTree.spliceOne] at hx; subst hx; trivial

theorem forest_norm_notEquality : ∀ (cs : RForest) (s : NormS), ∀ x ∈ (cs.norm s).1, x.NotEquality
  | .nil, s => by simp [RForest.norm]
  | .cons t rest, s => by
      intro x hx
      simp only [RForest.norm, List.mem_append] at hx
      rcases hx with hx | hx
      · exact norm_spliceOne_notEquality t s x hx
      · exact forest_norm_notEquality rest _ x hx
end

/-! ## The fold is the normal form -/

namespace FoldAlg

variable {eV : BitEncoding NormV} {eS : BitEncoding NormS} (A : FoldAlg NormV NormS eV eS)

/-- The rules of a fold are those of the normal form. -/
structure IsNorm : Prop where
  eq : ∀ vs s, A.eqP.run (vs, s) = normEqF vs s
  cross : ∀ f v s, A.crossProgram.run (f, v, s) = normCrossF f v s
  readout : ∀ f s, A.readoutP.run (f, s) = normReadoutF f s
  corner : ∀ c s, A.cornerP.run (c, s) = normCornerF c s

variable {A}

mutual
/-- **A fold with the rules of the normal form is the normal form.** -/
theorem tree_norm (h : A.IsNorm) : ∀ (t : RTree) (s : NormS),
    A.tree t s = ((((t.norm s).1, (t.norm s).1.spliceOne), (t.norm s).2.2), (t.norm s).2.1)
  | .equality cs, s => by
      obtain ⟨h1, h2, h3⟩ := forest_norm h cs s
      rw [tree, h.eq, normEqF, h1, h2, h3]
      simp only [RTree.norm]
      rw [collapse_spliceOne _ (forest_norm_notEquality cs s)]
  | .crossing key p inv c, s => by
      rw [tree, tree_norm h c s, h.cross, normCrossF]
      rfl
  | .readout key k p d, s => by rw [tree, h.readout]; rfl
  | .corner c, s => by rw [tree, h.corner]; rfl

/-- The folds of the further legs: what they contribute, their steps and the state are those of the normal form. -/
theorem forest_norm (h : A.IsNorm) : ∀ (cs : RForest) (s : NormS),
    ((A.forest cs s).1.map fun v => v.1.2).flatten = (cs.norm s).1 ∧
      ((A.forest cs s).1.map Prod.snd).flatten = (cs.norm s).2.2 ∧ (A.forest cs s).2 = (cs.norm s).2.1
  | .nil, s => by simp [forest, RForest.norm]
  | .cons t rest, s => by
      obtain ⟨h1, h2, h3⟩ := forest_norm h rest (A.tree t s).2
      rw [tree_norm h t s] at h1 h2 h3
      simp only [forest, RForest.norm, List.map_cons, List.flatten_cons]
      rw [tree_norm h t s]
      exact ⟨by rw [h1], by rw [h2], h3⟩
end

end FoldAlg

end SymPlGH.Paper.Section14Record

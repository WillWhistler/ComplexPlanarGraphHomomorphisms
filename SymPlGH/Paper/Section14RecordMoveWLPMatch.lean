module

public import SymPlGH.Paper.Section14RecordMoveWLPTrees

/-!
# Matching trees with renamed legs (Lemma 14.23)

A renaming of the legs commutes with the cleaning of a tree (`CTree.clean_mapLegs`) and keeps the structure of a
record tree against a state tree (`CTree.Merged.mapLegs`); so a state tree and a record tree that match still match
after the same renaming of their legs (`CTree.Matches.mapLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open (CTree CForest OpenKit)

variable (σ : ℕ → ℕ)

theorem CTree.isEmptyCopy_mapLegs : ∀ t : CTree, (t.mapLegs σ).isEmptyCopy = t.isEmptyCopy
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ _ => rfl
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.collapse_mapLegs : ∀ cs : CForest, (cs.mapLegs σ).collapse = cs.collapse.mapLegs σ
  | .nil => rfl
  | .cons _ .nil => rfl
  | .cons _ (.cons _ _) => rfl

mutual
/-- **A renaming of the legs commutes with the cleaning of a tree.** -/
theorem CTree.clean_mapLegs : ∀ t : CTree, (t.mapLegs σ).clean = t.clean.mapLegs σ
  | .copy cs => by
    simp only [CTree.mapLegs, CTree.clean, CForest.clean_mapLegs cs, CForest.collapse_mapLegs]
  | .strip W a b c => by
    simp only [CTree.mapLegs, CTree.clean, CTree.clean_mapLegs c, List.map_eq_nil_iff]
    split <;> rfl
  | .decoder _ _ => rfl
  | .leaf _ => rfl

/-- A renaming of the legs commutes with the cleaning of a forest. -/
theorem CForest.clean_mapLegs : ∀ cs : CForest, (cs.mapLegs σ).clean = cs.clean.mapLegs σ
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.mapLegs, CForest.clean, CTree.clean_mapLegs t, CTree.isEmptyCopy_mapLegs,
      CForest.clean_mapLegs rest]
    split <;> rfl
end

/-- The stack with the legs of its sides renamed. -/
def stackMap (ps : StripStack) : StripStack := ps.map fun x => (x.1, x.2.1.map σ, x.2.2.map σ)

theorem stackOn_mapLegs (C : CTree) :
    ∀ ps : StripStack, (stackOn ps C).mapLegs σ = stackOn (stackMap σ ps) (C.mapLegs σ)
  | [] => rfl
  | (W, a, b) :: ps => by
    simp only [stackOn, CTree.mapLegs, stackMap, List.map_cons]
    rw [stackOn_mapLegs C ps]
    rfl

theorem stackWord_map : ∀ ps : StripStack, stackWord (stackMap σ ps) = stackWord ps
  | [] => rfl
  | (W, a, b) :: ps => by
    have := stackWord_map ps
    simp only [stackMap, List.map_cons, stackWord] at this ⊢
    rw [this]

theorem stackA_map : ∀ ps : StripStack, stackA (stackMap σ ps) = (stackA ps).map σ
  | [] => rfl
  | (W, a, b) :: ps => by
    have := stackA_map ps
    simp only [stackMap, List.map_cons, stackA, List.map_append] at this ⊢
    rw [this]

theorem stackB_map : ∀ ps : StripStack, stackB (stackMap σ ps) = (stackB ps).map σ
  | [] => rfl
  | (W, a, b) :: ps => by
    have := stackB_map ps
    simp only [stackMap, List.map_cons, stackB, List.map_append] at this ⊢
    rw [this]

theorem sidesOK_map {ps : StripStack} (h : SidesOK ps) : SidesOK (stackMap σ ps) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa using h y hy

theorem forestApp_mapLegs :
    ∀ xs ys : CForest, (forestApp xs ys).mapLegs σ = forestApp (xs.mapLegs σ) (ys.mapLegs σ)
  | .nil, _ => rfl
  | .cons t rest, ys => by simp only [forestApp, CForest.mapLegs, forestApp_mapLegs rest ys]

mutual
/-- **A renaming of the legs keeps the structure of a record tree against a state tree.** -/
theorem CTree.Merged.mapLegs : ∀ {t T : CTree}, CTree.Merged t T → CTree.Merged (t.mapLegs σ) (T.mapLegs σ)
  | _, _, .leaf k => .leaf k
  | _, _, .decoder d a => .decoder d (a.map σ)
  | _, _, .strip ps c C hne hs h => by
    have e : (CTree.strip (stackWord ps) (stackA ps) (stackB ps) c).mapLegs σ =
        .strip (stackWord (stackMap σ ps)) (stackA (stackMap σ ps)) (stackB (stackMap σ ps)) (c.mapLegs σ) := by
      rw [stackWord_map, stackA_map, stackB_map]; rfl
    rw [e, stackOn_mapLegs]
    exact .strip _ _ _ (by simpa [stackMap] using hne) (sidesOK_map σ hs) (CTree.Merged.mapLegs h)
  | _, _, .copy cs CS h => .copy _ _ (CForest.MergedF.mapLegs h)

/-- A renaming of the legs keeps the structure of a record forest against a state forest. -/
theorem CForest.MergedF.mapLegs : ∀ {cs CS : CForest}, CForest.MergedF cs CS →
    CForest.MergedF (cs.mapLegs σ) (CS.mapLegs σ)
  | _, _, .nil => .nil
  | _, _, .cons t T ts TS h hs => .cons _ _ _ _ (CTree.Merged.mapLegs h) (CForest.MergedF.mapLegs hs)
  | _, _, .splice cs inner rest hne h => by
    have h' := CForest.MergedF.mapLegs h
    rw [forestApp_mapLegs] at h'
    exact .splice _ _ _ (by cases inner <;> simp_all [CForest.mapLegs]) h'
end

/-- **A state tree and a record tree that match still match after the same renaming of their legs.** -/
theorem CTree.Matches.mapLegs {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Matches Kt s T t) :
    CTree.Matches Kt s (T.mapLegs σ) (t.mapLegs σ) :=
  ⟨h.1.mapLegs σ, by rw [CTree.clean_mapLegs]; exact h.2.mapLegs σ⟩

end SymPlGH.Paper.Section14Record

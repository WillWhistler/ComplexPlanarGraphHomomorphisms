module

public import SymPlGH.Paper.Section14RecordMoveDetachedSmall
public import SymPlGH.Paper.Section14RecordMoveWLP

/-!
# The unshaded doubled leaf keeps the detached trees small (Lemma 14.11, Lemma 14.23)

The move at an unshaded doubled leaf (`wlpStep`) writes the program and the expressions of the emitted vector
(`LeafEmission`, (B5)) and then the content of the face beyond with its stored form (`wlpContent`): rotations,
the juxtaposition with the gathering map of the kit and a closing, none of which writes a detached tree. The emitted
vector is made of the operations on base-vector forms and writes no detached tree either (`LeafEmission.NoDetached`;
only the doubled leaf with a shaded bigon detaches a tree, (B6)). So the move writes no detached tree
(`noNewDetached_wlpStep`) and keeps the detached trees small (`wlpStep_moveSpecDetached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The emitted vector writes no detached tree**: no node of its expressions is the box of a detached tree. -/
def LeafEmission.NoDetached (lk : LeafEmission) : Prop :=
  ∀ (r : Record) (d : ℕ), ∀ e ∈ lk.exprs r d, e.isDet = false

section Content

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem noNewDetached_wlpRotStep (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fm : BVForm)
    (l : List (ℕ × Bool)) : s.NoNewDetached (wlpRotStep ops s fm l).1 := by
  cases l with
  | nil => exact Record.NoNewDetached.refl s
  | cons x l =>
    exact (Record.NoNewDetached.of_exprs_eq (r' := ({ s with program := _ } : Record)) rfl).trans
      (Record.noNewDetached_pushExprs _ _ (rotateNodes_isDet ops _ _ _ _))

theorem noNewDetached_wlpJuxtStep (ops : KitFormOps K Kt letters bank Gen) (s : Record) (f₁ f₂ : BVForm) :
    s.NoNewDetached (wlpJuxtStep ops s f₁ f₂).1 := by
  unfold wlpJuxtStep
  simp only
  refine (Record.NoNewDetached.of_exprs_eq (r' := ({ s with program := _ } : Record)) rfl).trans
    (Record.noNewDetached_pushExprs _ _ ?_)
  intro e he
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; rfl
  · exact juxtNodes_isDet _ _ _ _ _ e he

theorem noNewDetached_wlpCloseStep (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    s.NoNewDetached (wlpCloseStep s fm pos U).1 := by
  cases U with
  | none => exact Record.NoNewDetached.refl s
  | some x =>
    obtain ⟨_, p, inv⟩ := x
    have h₀ : s.NoNewDetached (if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)) := by
      split
      · exact Record.NoNewDetached.refl s
      · exact Record.NoNewDetached.of_exprs_eq rfl
    refine h₀.trans (Record.noNewDetached_pushExprs _ _ ?_)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

/-- **The content of the face beyond writes no detached tree** when the emitted vector writes none. -/
theorem noNewDetached_wlpContent (ops : KitFormOps K Kt letters bank Gen) {lk : LeafEmission}
    (hlk : lk.NoDetached) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    r.NoNewDetached (wlpContent ops lk r d U new).1 := by
  unfold wlpContent
  simp only
  have h₀ : r.NoNewDetached
      ({ r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d } : Record) :=
    Record.NoNewDetached.of_append rfl (hlk r d)
  exact (((h₀.trans (noNewDetached_wlpRotStep ops _ _ _)).trans (noNewDetached_wlpJuxtStep ops _ _ _)).trans
    (noNewDetached_wlpCloseStep _ _ _ _)).trans (noNewDetached_wlpRotStep ops _ _ _)

/-- **The move at an unshaded doubled leaf writes no detached tree** when the emitted vector writes none. -/
theorem noNewDetached_wlpStep (ops : KitFormOps K Kt letters bank Gen) {lk : LeafEmission} (hlk : lk.NoDetached)
    (r : Record) (d : ℕ) (r' : Record) (h : wlpStep ops lk r d = some r') : r.NoNewDetached r' := by
  unfold wlpStep at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    exact fun e he hd => noNewDetached_wlpContent ops hlk r d _ _ e he hd

end Content

section Spec

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf keeps the detached trees small** (Lemma 14.11, Lemma 14.23), for an emitted vector
that writes no detached tree. -/
theorem wlpStep_moveSpecDetached {Kf : RecordKit} {Ktf : OpenKit} {lettersf : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps Kf Ktf lettersf bank Gen) {lk : LeafEmission} (hlk : lk.NoDetached) :
    MoveSpecDetached D K Kt letters decs PM .unshadedLeaf (wlpStep ops lk) :=
  moveSpecDetached_of_noNewDetached D K Kt letters decs PM _ _ (noNewDetached_wlpStep ops hlk)

end Spec

end SymPlGH.Paper.Section14Record

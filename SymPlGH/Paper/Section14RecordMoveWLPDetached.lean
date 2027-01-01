module

public import SymPlGH.Paper.Section14RecordMoveDetachedSmallWLP
public import SymPlGH.Paper.Section14RecordMoveWLPAssembly
public import SymPlGH.Paper.Section14RecordMoveDetachedSmallWB
public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The record operation of the unshaded doubled leaf keeps the detached trees small (Lemma 14.11, Lemma 14.23)

The clearing of a vertex (`Record.clearVertex`) appends only cups to the expressions (`noNewDetached_clearVertex`);
the move (`wlpStep`) writes no detached tree when the emitted vector writes none (`noNewDetached_wlpStep`); the
subdivision keeps the expressions and the contraction writes rotations, cups and closings (`noNewDetached_m2Op`); the
normal form of the trees keeps the expressions. So the record operation `wlpOp` writes no detached tree
(`wlpOp_noNewDetached`) and keeps the detached trees small (`wlpOp_moveSpecDetached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The clearing appends cups -/

/-- Placing cups appends nodes that are no detached trees. -/
theorem placeCups_exprs : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ more, (placeCups s cups).1 = s.1 ++ more ∧ ∀ e ∈ more, e.isDet = false
  | [], s => ⟨[], by simp [placeCups], by simp⟩
  | c :: cups, s => by
    have h₁ : ∃ m, (placeOneCup s c).1 = s.1 ++ m ∧ ∀ e ∈ m, e.isDet = false := by
      unfold placeOneCup
      split
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl
      · refine ⟨_, rfl, ?_⟩
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; rfl
    obtain ⟨m, hm, hmd⟩ := h₁
    obtain ⟨m', hm', hmd'⟩ := placeCups_exprs cups (placeOneCup s c)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (placeCups (placeOneCup s c) cups).1 = _
      rw [hm', hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hmd e he
      · exact hmd' e he

/-- The faces after the clearing append nodes that are no detached trees. -/
theorem clearFaces_exprs (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ more, (clearFaces r ws x secs fs s).2.1 = s.1 ++ more ∧ ∀ e ∈ more, e.isDet = false
  | [], s => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s => by
    obtain ⟨m, hm, hmd⟩ := placeCups_exprs (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
    obtain ⟨m', hm', hmd'⟩ := clearFaces_exprs r ws x secs fs
      ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
        (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
    refine ⟨m ++ m', ?_, ?_⟩
    · show (clearFaces r ws x secs fs _).2.1 = _
      rw [hm']
      simp only at hm
      rw [hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hmd e he
      · exact hmd' e he

/-- **The clearing of a vertex writes no detached tree.** -/
theorem noNewDetached_clearVertex (r : Record) (x : ℕ) : r.NoNewDetached (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact Record.NoNewDetached.refl r
  · rename_i ch gp ws _
    obtain ⟨m, hm, hmd⟩ := clearFaces_exprs r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    intro e he hd
    have he' : e ∈ r.exprs ++ m := by rw [← hm]; exact he
    rcases List.mem_append.mp he' with h | h
    · exact h
    · exact absurd hd (by rw [hmd e h]; decide)

/-- **The clearing before the unshaded doubled leaf writes no detached tree.** -/
theorem noNewDetached_wlpClear (r : Record) (d : ℕ) : r.NoNewDetached (wlpClear r d) :=
  noNewDetached_clearVertex r _

/-! ## The contraction writes no detached tree -/

/-- **The contraction writes no detached tree**: it writes rotations, cups and closings. -/
theorem noNewDetached_m2Op {K : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt' letters' bank Gen) (r : Record) (d : ℕ) (r' : Record)
    (h : m2Op ops r d = some r') : r.NoNewDetached r' := by
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  -- the rotation
  have h₁ : r.NoNewDetached (m2RotStage ops r d) := by
    unfold m2RotStage
    split
    · unfold Record.rotFace
      split
      · exact Record.NoNewDetached.of_exprs_eq rfl
      · rename_i fm _
        refine Record.NoNewDetached.of_append (Record.pushExprs_exprs _ _) fun e he => ?_
        simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · cases fm.right <;> rfl
        · cases fm.left <;> rfl
        all_goals rfl
    · exact Record.NoNewDetached.refl r
  -- the core
  have h₂' : (m2RotStage ops r d).NoNewDetached r₂ := by
    refine Record.NoNewDetached.of_append (by rw [m2Core_exprs h₂, List.append_assoc]) fun e he => ?_
    rcases List.mem_append.mp he with he | he <;> exact cupChain_isDet _ _ _ _ _ e he
  -- the closing
  have h₃ : r₂.NoNewDetached (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂) := by
    intro e he hd
    unfold m2CloseStage at he
    split at he
    · rcases List.mem_append.mp he with he | he
      · exact he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> cases hd
    · exact he
  exact (h₁.trans h₂').trans h₃

/-! ## The record operation -/

/-- **The unshaded doubled leaf on records writes no detached tree** when the emitted vector writes none and the
normal form writes none. -/
theorem wlpOp_noNewDetached {K : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt' letters' bank Gen) {lk : LeafEmission} (hlk : lk.NoDetached)
    {normRec' : Record → Record} (hnorm : ∀ r : Record, r.NoNewDetached (normRec' r)) (r : Record) (d : ℕ) (r' : Record)
    (h : wlpOp ops lk normRec' r d = some r') : r.NoNewDetached r' := by
  unfold wlpOp at h
  split at h
  · -- the residual configuration: the subdivision, the move, the normal form and the contraction
    obtain ⟨r₄, h₄, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold wlpResidualOp at h₄
    cases hs : wlpStep ops lk ((wlpClear r d).wlpSub d) d with
    | none => rw [hs] at h₄; exact absurd h₄ (by simp)
    | some r₂ =>
      rw [hs, Option.map_some, Option.bind_some] at h₄
      have hsub : (wlpClear r d).NoNewDetached ((wlpClear r d).wlpSub d) :=
        Record.NoNewDetached.of_exprs_eq rfl
      have hdead : r₂.NoNewDetached (wlpDead ((wlpClear r d).wlpSub d) d r₂) := fun e he _ => by
        rwa [(wlpDead_fields (r := (wlpClear r d).wlpSub d) (d := d) (r' := r₂)).2.2.2.1] at he
      exact (((((noNewDetached_wlpClear r d).trans hsub).trans (noNewDetached_wlpStep ops hlk _ d r₂ hs)).trans
        hdead).trans ((hnorm _).trans (noNewDetached_m2Op ops _ _ r₄ h₄))).trans (hnorm _)
  · cases hs : wlpStep ops lk (wlpClear r d) d with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some r₂ =>
      rw [hs, Option.map_some, Option.map_some, Option.some.injEq] at h
      subst h
      have hdead : r₂.NoNewDetached (wlpDead (wlpClear r d) d r₂) := fun e he _ => by
        rwa [(wlpDead_fields (r := wlpClear r d) (d := d) (r' := r₂)).2.2.2.1] at he
      exact (((noNewDetached_wlpClear r d).trans (noNewDetached_wlpStep ops hlk _ d r₂ hs)).trans hdead).trans
        (hnorm _)

section Spec

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf on records keeps the detached trees small** (Lemma 14.11, Lemma 14.23), for an
emitted vector that writes no detached tree and a normal form that writes none. -/
theorem wlpOp_moveSpecDetached' {Kf : RecordKit} {Ktf : OpenKit} {lettersf : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps Kf Ktf lettersf bank Gen) {lk : LeafEmission} (hlk : lk.NoDetached)
    {normRec' : Record → Record} (hnorm : ∀ r : Record, r.NoNewDetached (normRec' r)) :
    MoveSpecDetached D K Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec') :=
  moveSpecDetached_of_noNewDetached D K Kt letters decs PM _ _ (wlpOp_noNewDetached ops hlk hnorm)

/-- **The unshaded doubled leaf on records with the normal form of the trees keeps the detached trees small.** -/
theorem wlpOp_moveSpecDetached {Kf : RecordKit} {Ktf : OpenKit} {lettersf : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps Kf Ktf lettersf bank Gen) {lk : LeafEmission} (hlk : lk.NoDetached) :
    MoveSpecDetached D K Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) :=
  wlpOp_moveSpecDetached' D K Kt letters decs PM ops hlk noNewDetached_normRec

end Spec

end SymPlGH.Paper.Section14Record

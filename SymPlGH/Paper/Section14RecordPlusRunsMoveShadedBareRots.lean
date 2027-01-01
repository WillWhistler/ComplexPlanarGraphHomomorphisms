module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBare

/-!
# Rotations of a content on the expansions (proof of Lemma 14.23)

A rotation of the content of a face (`Record.rotFace`, `Record.rotItemFace`, `Record.rotItems`) takes, in every
well-typed record that extends the record after it, the expansion of the old content with its target items to that of
the new content by rotations `rotE` alone (`SbRot`), each of which makes the expression larger (`sizeOf_lt_of_sbRot`).
A rotation past a nonempty list of items, of a content whose form is found, makes at least one of them
(`Record.FaceRotE.rotItems`). Every step of a content makes its expression larger (`sizeOf_lt_of_sbStep`), so after a
rotation past a nonempty list of items the expansion of a content is not the old one.

The leaves of a rotation read the ports of the rotated content and of its target items (`leavesIn_rotE`): when these
are renamed ports of an old program, so are those of the rotated content (`SbRot.leavesIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## Rotations on the expansions -/

/-- **A rotation of an expansion with its target items** by its first `k` letters. -/
def SbRot (ws : WordProgram) (a b : CExpr P.R.signature × List Item) : Prop :=
  ∃ k cY cC, splitItems ws k a.2 = some (cY, cC) ∧
    b = (Cat.rotE ws a.1 (Cat.ports ws cY) (Cat.ports ws cC), cC ++ cY)

/-- **A step of the content of the face `fi` by rotations**: as `Record.FaceStepE`, the expansions moving by rotations
alone; when `st` holds the expression grows. -/
structure Record.FaceRotE (s s' : Record) (fi : ℕ) (st : Prop) : Prop where
  ext : s.Extends s'
  faces : s'.faces.length = s.faces.length
  other : ∀ j, j ≠ fi → s'.contentOf j = s.contentOf j
  nodes : ∀ h ∈ s'.forms, h.node < s'.exprs.length
  exp : ∀ R : Record, s'.Extends R → R.WellTyped K → ∀ x t, Record.ExpAt Cat K R (s.contentOf fi) x t →
    ∃ x' t', Relation.ReflTransGen (SbRot Cat R.program) (x, t) (x', t') ∧ (st → sizeOf x < sizeOf x') ∧
      Record.ExpAt Cat K R (s'.contentOf fi) x' t'

variable {Cat K}

theorem sizeOf_lt_rotE (ws : WordProgram) (x : CExpr P.R.signature) (Y C : List (ℕ × Bool)) :
    sizeOf x < sizeOf (Cat.rotE ws x Y C) := by
  simp only [PlusCatalogue.rotE, CExpr.comp.sizeOf_spec, CExpr.tensor.sizeOf_spec]
  omega

theorem sizeOf_lt_of_sbRot {ws : WordProgram} {a b : CExpr P.R.signature × List Item} (h : SbRot Cat ws a b) :
    sizeOf a.1 < sizeOf b.1 := by
  obtain ⟨k, cY, cC, -, rfl⟩ := h
  exact sizeOf_lt_rotE ws a.1 _ _

theorem sizeOf_le_of_sbRots {ws : WordProgram} {a b : CExpr P.R.signature × List Item}
    (h : Relation.ReflTransGen (SbRot Cat ws) a b) : sizeOf a.1 ≤ sizeOf b.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans ih (le_of_lt (sizeOf_lt_of_sbRot h))

/-- **Every step of a content makes its expression larger.** -/
theorem sizeOf_lt_of_sbStep {ws : WordProgram} {a b : CExpr P.R.signature × List Item} (h : SbStep Cat ws a b) :
    sizeOf a.1 < sizeOf b.1 := by
  cases h with
  | rot k h => exact sizeOf_lt_rotE ws _ _ _
  | cup p n h => simp only [CExpr.comp.sizeOf_spec]; omega
  | close pos p hp h₁ h₂ hw => simp only [CExpr.comp.sizeOf_spec]; omega

theorem sizeOf_le_of_sbSteps {ws : WordProgram} {a b : CExpr P.R.signature × List Item}
    (h : SbSteps Cat ws a b) : sizeOf a.1 ≤ sizeOf b.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans ih (le_of_lt (sizeOf_lt_of_sbStep h))

theorem sbSteps_of_sbRots {ws : WordProgram} {a b : CExpr P.R.signature × List Item}
    (h : Relation.ReflTransGen (SbRot Cat ws) a b) : SbSteps Cat ws a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨k, cY, cC, hs, rfl⟩ := hab
    exact ih.tail (SbStep.rot k hs)

namespace Record.FaceRotE

theorem idle {s : Record} (fi : ℕ) (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) :
    Record.FaceRotE Cat K s s fi False :=
  ⟨Record.extends_refl_mg s, rfl, fun _ _ => rfl, hn,
    fun _ _ _ x t h => ⟨x, t, Relation.ReflTransGen.refl, False.elim, h⟩⟩

theorem andThen {s s' s'' : Record} {fi : ℕ} {st₁ st₂ : Prop} (h₁ : Record.FaceRotE Cat K s s' fi st₁)
    (h₂ : Record.FaceRotE Cat K s' s'' fi st₂) : Record.FaceRotE Cat K s s'' fi (st₁ ∨ st₂) := by
  refine ⟨h₁.ext.trans_mg h₂.ext, h₂.faces.trans h₁.faces, fun j hj => (h₂.other j hj).trans (h₁.other j hj),
    h₂.nodes, fun R hR hT x t hx => ?_⟩
  obtain ⟨x₁, t₁, s₁, g₁, h₁'⟩ := h₁.exp R (h₂.ext.trans_mg hR) hT x t hx
  obtain ⟨x₂, t₂, s₂, g₂, h₂'⟩ := h₂.exp R hR hT x₁ t₁ h₁'
  have l₁ := sizeOf_le_of_sbRots s₁
  have l₂ := sizeOf_le_of_sbRots s₂
  refine ⟨x₂, t₂, s₁.trans s₂, fun hst => ?_, h₂'⟩
  rcases hst with hst | hst
  · have := g₁ hst; simp only at l₂; omega
  · have := g₂ hst; simp only at l₁; omega

theorem weaken {s s' : Record} {fi : ℕ} {st st' : Prop} (h : Record.FaceRotE Cat K s s' fi st) (hw : st' → st) :
    Record.FaceRotE Cat K s s' fi st' := by
  refine ⟨h.ext, h.faces, h.other, h.nodes, fun R hR hT x t hx => ?_⟩
  obtain ⟨x', t', s₁, g, h'⟩ := h.exp R hR hT x t hx
  exact ⟨x', t', s₁, fun h₀ => g (hw h₀), h'⟩

/-- The rotation steps are steps. -/
theorem faceStepE {s s' : Record} {fi : ℕ} {st : Prop} (h : Record.FaceRotE Cat K s s' fi st) :
    Record.FaceStepE Cat K s s' fi := by
  refine ⟨h.ext, h.faces, h.other, h.nodes, fun R hR hT x t hx => ?_⟩
  obtain ⟨x', t', s₁, -, h'⟩ := h.exp R hR hT x t hx
  exact ⟨x', t', sbSteps_of_sbRots s₁, h'⟩

end Record.FaceRotE

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation of a content** by rotations, growing it when its form is found. -/
theorem Record.FaceRotE.rotFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi p k : ℕ) :
    Record.FaceRotE Cat K s (s.rotFace ops fi p k) fi (s.Found fi ∧ fi < s.faces.length) := by
  unfold Record.rotFace
  split
  · next hfm =>
    refine (Record.FaceRotE.idle fi hn).weaken (fun h => ?_)
    have h1 := h.1
    unfold Record.Found at h1; rw [hfm] at h1; cases h1
  · next fm hfm =>
    have hnode := Record.find?_node_eq hfm
    have hfmn : fm.node < s.exprs.length := hn fm (List.mem_of_find?_eq_some hfm)
    set N := rotateNodes ops s fm p k
    set n := s.exprs.length
    have hlen : (s.pushExprs N).exprs.length = n + 5 := by
      rw [Record.pushExprs_length]; rfl
    have hfl : (s.pushExprs N).faces = s.faces := pushExprs_faces s N
    refine ⟨⟨⟨[], ?_⟩, ⟨N, Record.pushExprs_exprs s N⟩⟩, ?_, fun j hj => ?_, fun h hh => ?_, ?_⟩
    · show (s.pushExprs N).program = _; rw [Record.pushExprs_program, List.append_nil]
    · show ((s.pushExprs N).setContent fi (n + 4)).faces.length = _
      rw [Record.setContent_faces_length, hfl]
    · show ((s.pushExprs N).setContent fi (n + 4)).contentOf j = _
      rw [Record.setContent_contentOf, if_neg (fun h => hj h.1)]
      unfold Record.contentOf; rw [hfl]
    · show h.node < (s.pushExprs N).exprs.length
      rw [hlen]
      simp only [Record.setForm, List.mem_map] at hh
      obtain ⟨g, hg, rfl⟩ := hh
      split
      · show n + 4 < n + 5; omega
      · rw [show ((s.pushExprs N).setContent fi (n + 4)).forms = s.forms from pushExprs_forms s N] at hg
        have := hn g hg; omega
    · intro R hR hT x t hx
      show ∃ x' t', _ ∧ _ ∧ Record.ExpAt Cat K R (((s.pushExprs N).setContent fi (n + 4)).contentOf fi) x' t'
      rw [Record.setContent_contentOf]
      split
      · have he : (s.pushExprs N).exprs[n + 4]? = some (.rotate fm.node k) := pushExprs_getElem? s N 4 _ rfl
        rw [← hnode] at hx
        obtain ⟨cY, cC, hs, hl, hp⟩ := plusAt_rotate Cat K hT (hR.getElem?_mg he) (by omega) hx.1 hx.2
        exact ⟨_, _, Relation.ReflTransGen.single ⟨k, cY, cC, hs, rfl⟩, fun _ => sizeOf_lt_rotE _ _ _ _, hp, hl⟩
      · next hc =>
        refine ⟨x, t, Relation.ReflTransGen.refl, fun h => absurd ⟨rfl, h.2⟩ hc, ?_⟩
        unfold Record.contentOf; rw [hfl]; exact hx

/-- A node pushed to the program keeps the contents. -/
theorem Record.FaceRotE.pushWord {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi : ℕ)
    (w : WordNode ℕ ℕ) : Record.FaceRotE Cat K s (s.pushWord w) fi False :=
  ⟨⟨⟨[w], rfl⟩, ⟨[], by simp [Record.pushWord]⟩⟩, rfl, fun _ _ => rfl, hn,
    fun R _ _ x t hx => ⟨x, t, Relation.ReflTransGen.refl, False.elim, hx⟩⟩

/-- **A rotation of a content past an item**, growing it when its form is found. -/
theorem Record.FaceRotE.rotItemFace {s : Record} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length) (fi : ℕ)
    (it : Item) : Record.FaceRotE Cat K s (s.rotItemFace ops fi it) fi (s.Found fi ∧ fi < s.faces.length) := by
  rcases it with ⟨p, b⟩ | a
  · cases b
    · exact ((Record.FaceRotE.pushWord hn fi _).andThen
        (Record.FaceRotE.rotFace ops (s := s.pushWord (.dual p)) hn fi _ _)).weaken (fun h => .inr h)
    · exact Record.FaceRotE.rotFace ops hn fi _ _
  · exact ((Record.FaceRotE.pushWord hn fi _).andThen
      (Record.FaceRotE.rotFace ops (s := s.pushWord (.letter a.1 (!a.2))) hn fi _ _)).weaken (fun h => .inr h)

/-- **Rotations of a content past items**, growing it when the items are not none and its form is found. -/
theorem Record.FaceRotE.rotItems (fi : ℕ) : ∀ (its : List Item) {s : Record},
    (∀ h ∈ s.forms, h.node < s.exprs.length) → fi < s.faces.length →
      Record.FaceRotE Cat K s (Record.rotItems ops fi its s) fi (its ≠ [] ∧ s.Found fi)
  | [], _, hn, _ => (Record.FaceRotE.idle fi hn).weaken (fun h => h.1 rfl)
  | it :: its, s, hn, hfi => by
    have h₁ := Record.FaceRotE.rotItemFace (Cat := Cat) (K := K) ops hn fi it
    exact (h₁.andThen (Record.FaceRotE.rotItems fi its h₁.nodes (by rw [h₁.faces]; exact hfi))).weaken
      (fun h => .inl ⟨h.2, hfi⟩)

end Steps

/-! ## The leaves of a rotation -/

section Leaves

variable (ws : WordProgram) (σ : ℕ → ℕ)

/-- **The ports of a list lie in the image of `σ`.** -/
def wordPortsIn (W : List (ℕ × Bool)) : Prop := ∀ p ∈ W, ∃ a, p.1 = σ a

/-- **The ports of the leaves of an expression lie in the image of `σ`.** -/
def LeavesIn (c : CExpr P.R.signature) : Prop :=
  ∀ o, ∀ e ∈ leavesFrom c o, ∀ bp ∈ leafPorts ws e.2, ∃ a, bp.2.1 = σ a

variable {ws σ}

theorem wordPortsIn.append {W₁ W₂ : List (ℕ × Bool)} (h₁ : wordPortsIn σ W₁) (h₂ : wordPortsIn σ W₂) : wordPortsIn σ (W₁ ++ W₂) :=
  fun p hp => (List.mem_append.mp hp).elim (h₁ p) (h₂ p)

theorem wordPortsIn.dual {W : List (ℕ × Bool)} (h : wordPortsIn σ W) : wordPortsIn σ (dualPorts W) := by
  intro p hp
  unfold dualPorts at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q (List.mem_reverse.mp hq)

theorem LeavesIn.comp {f g : CExpr P.R.signature} (hf : LeavesIn ws σ f) (hg : LeavesIn ws σ g) :
    LeavesIn ws σ (.comp f g) := by
  intro o e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf o e he
  · exact hg _ e he

theorem LeavesIn.tensor {f g : CExpr P.R.signature} (hf : LeavesIn ws σ f) (hg : LeavesIn ws σ g) :
    LeavesIn ws σ (.tensor f g) := by
  intro o e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf o e he
  · exact hg _ e he

theorem LeavesIn.of_comp_left {f g : CExpr P.R.signature} (h : LeavesIn ws σ (.comp f g)) : LeavesIn ws σ f :=
  fun o e he => h o e (by simp only [leavesFrom, List.mem_append]; exact .inl he)

theorem LeavesIn.of_tensor_left {f g : CExpr P.R.signature} (h : LeavesIn ws σ (.tensor f g)) :
    LeavesIn ws σ f :=
  fun o e he => h o e (by simp only [leavesFrom, List.mem_append]; exact .inl he)

theorem leavesIn_identity {w : ℕ × Bool} (hw : ∃ a, w.1 = σ a) : LeavesIn ws σ (CExpr.identity w : CExpr P.R.signature) := by
  intro o e he bp hbp
  simp only [leavesFrom, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  simp only [leafPorts, List.mem_singleton] at hbp
  subst hbp
  exact hw

theorem leavesIn_cup {w : ℕ × Bool} (hw : ∃ a, w.1 = σ a) : LeavesIn ws σ (CExpr.cup w : CExpr P.R.signature) := by
  intro o e he bp hbp
  simp only [leavesFrom, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  simp only [leafPorts, List.mem_singleton] at hbp
  subst hbp
  exact hw

theorem leavesIn_cap {w : ℕ × Bool} (hw : ∃ a, w.1 = σ a) : LeavesIn ws σ (CExpr.cap w : CExpr P.R.signature) := by
  intro o e he bp hbp
  simp only [leavesFrom, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  simp only [leafPorts, List.mem_singleton] at hbp
  subst hbp
  exact hw

variable (hE : ∃ a, Cat.emptyAddr ws = σ a)
include hE

theorem leavesIn_idPorts : ∀ W : List (ℕ × Bool), wordPortsIn σ W → LeavesIn ws σ (Cat.idPorts ws W)
  | [], _ => leavesIn_identity hE
  | [p], h => leavesIn_identity (h p (List.mem_singleton_self p))
  | p :: q :: ps, h =>
    LeavesIn.tensor (leavesIn_identity (h p List.mem_cons_self))
      (leavesIn_idPorts (q :: ps) (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem leavesIn_cupPorts : ∀ W : List (ℕ × Bool), wordPortsIn σ W → LeavesIn ws σ (Cat.cupPorts ws W)
  | [], _ => leavesIn_identity hE
  | [p], h => leavesIn_cup (h p (List.mem_singleton_self p))
  | p :: q :: ps, h => by
    have hp := h p List.mem_cons_self
    exact LeavesIn.comp (leavesIn_cup hp) (LeavesIn.tensor (leavesIn_identity hp)
      (LeavesIn.tensor (leavesIn_cupPorts (q :: ps) (fun x hx => h x (List.mem_cons_of_mem _ hx)))
        (leavesIn_identity (w := (p.1, !p.2)) hp)))

theorem leavesIn_capPorts : ∀ W : List (ℕ × Bool), wordPortsIn σ W → LeavesIn ws σ (Cat.capPorts ws W)
  | [], _ => leavesIn_identity hE
  | [p], h => leavesIn_cap (h p (List.mem_singleton_self p))
  | p :: q :: ps, h => by
    have hp := h p List.mem_cons_self
    have hr : wordPortsIn σ (q :: ps) := fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact LeavesIn.comp (LeavesIn.tensor (leavesIn_idPorts hE _ hr.dual)
      (LeavesIn.tensor (leavesIn_cap hp) (leavesIn_idPorts hE _ hr))) (leavesIn_capPorts (q :: ps) hr)

/-- **The leaves of a rotation read the ports of the content and of the rotated ports.** -/
theorem leavesIn_rotE {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)} (hx : LeavesIn ws σ x)
    (hY : wordPortsIn σ Y) (hC : wordPortsIn σ C) : LeavesIn ws σ (Cat.rotE ws x Y C) :=
  LeavesIn.comp (leavesIn_cupPorts hE _ hY.dual)
    (LeavesIn.comp (LeavesIn.tensor (leavesIn_idPorts hE _ hY.dual) (LeavesIn.tensor hx (leavesIn_idPorts hE _ hY)))
      (LeavesIn.tensor (leavesIn_capPorts hE _ hY) (leavesIn_idPorts hE _ (hC.append hY))))

omit hE in
theorem ports_append_rots (l₁ l₂ : List Item) : Cat.ports ws (l₁ ++ l₂) = Cat.ports ws l₁ ++ Cat.ports ws l₂ := by
  simp [PlusCatalogue.ports]

/-- **A rotation keeps the leaves and the target items reading renamed ports.** -/
theorem SbRot.leavesIn {a b : CExpr P.R.signature × List Item} (h : SbRot Cat ws a b) (hx : LeavesIn ws σ a.1)
    (ht : wordPortsIn σ (Cat.ports ws a.2)) : LeavesIn ws σ b.1 ∧ wordPortsIn σ (Cat.ports ws b.2) := by
  obtain ⟨k, cY, cC, hs, rfl⟩ := h
  have e := splitItems_append (ws := ws) k a.2 cY cC hs
  rw [e, ports_append_rots] at ht
  have hY : wordPortsIn σ (Cat.ports ws cY) := fun p hp => ht p (List.mem_append_left _ hp)
  have hC : wordPortsIn σ (Cat.ports ws cC) := fun p hp => ht p (List.mem_append_right _ hp)
  exact ⟨leavesIn_rotE hE hx hY hC, by rw [ports_append_rots]; exact hC.append hY⟩

theorem SbRots.leavesIn {a b : CExpr P.R.signature × List Item} (h : Relation.ReflTransGen (SbRot Cat ws) a b)
    (hx : LeavesIn ws σ a.1) (ht : wordPortsIn σ (Cat.ports ws a.2)) :
    LeavesIn ws σ b.1 ∧ wordPortsIn σ (Cat.ports ws b.2) := by
  induction h with
  | refl => exact ⟨hx, ht⟩
  | tail _ h ih => exact h.leavesIn hE ih.1 ih.2

end Leaves

end SymPlGH.Paper.Section14Record

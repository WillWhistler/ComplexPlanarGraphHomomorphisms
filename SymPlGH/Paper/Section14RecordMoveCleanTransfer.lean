module

public import SymPlGH.Paper.Section14OpenUnmarkedGhostRoots
public import SymPlGH.Paper.Section14RecordTreeClean

/-!
# What the cleaning of a state keeps (Lemma 14.23)

After a move the state is cleaned: its ghosts removed (`OState.dropGhosts`), its ghost roots wrapped
(`OState.wrapRoot`), and its ghosts removed again (`OState.clean₃`). The cleaning keeps the map, the colouring, the
black faces, the pieces, the corner names, the corners and the letters (`clean₃_kept`); every vertex record keeps
its root and its darts, and a root tree without ghosts that is not a ghost root is kept (`clean₃_verts`); on every
dart the fringe trees without ghost children are kept, except that on a dart of a black face the fringe trees that are
ghosts are removed (`clean₃_fringes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit)

namespace OState

/-- **The cleaning of a state after a move**: its ghosts removed, its ghost roots wrapped, its ghosts removed
again. -/
def clean₃ (st : OState D) : OState D := ((st.dropGhosts Kt).wrapRoot).dropGhosts Kt

end OState

/-! ## The vertex records -/

/-- A vertex record kept by a removal of ghosts: the same root and darts, and the same tree when it had no ghost. -/
def VKept (v w : VRec D) : Prop := w.root = v.root ∧ w.ds = v.ds ∧ (v.tree.hasGhost = false → w.tree = v.tree)

theorem VKept.trans {u v w : VRec D} (h₁ : VKept u v) (h₂ : VKept v w) : VKept u w :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun h => by rw [h₂.2.2 (by rw [h₁.2.2 h]; exact h), h₁.2.2 h]⟩

theorem forall₂_vkept_trans : ∀ {l₁ l₂ l₃ : List (VRec D)}, List.Forall₂ VKept l₁ l₂ → List.Forall₂ VKept l₂ l₃ →
    List.Forall₂ VKept l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h₁.trans h₂) (forall₂_vkept_trans t₁ t₂)

theorem forall₂_vkept_refl : ∀ l : List (VRec D), List.Forall₂ VKept l l
  | [] => .nil
  | v :: l => .cons ⟨rfl, rfl, fun _ => rfl⟩ (forall₂_vkept_refl l)

theorem forall₂_ghostVerts : ∀ vs : List (VRec D), List.Forall₂ VKept vs (ghostVerts vs)
  | [] => .nil
  | v :: vs => by
    unfold ghostVerts
    split
    · rename_i h
      exact .cons ⟨rfl, rfl, fun h' => by rw [h] at h'; exact absurd h' (by decide)⟩ (forall₂_vkept_refl vs)
    · exact .cons ⟨rfl, rfl, fun _ => rfl⟩ (forall₂_ghostVerts vs)

theorem forall₂_dropGhost (st : OState D) : List.Forall₂ VKept st.verts (st.dropGhost Kt).verts := by
  unfold OState.dropGhost
  split
  · exact forall₂_ghostVerts st.verts
  · cases st.ghostEdge with
    | none => exact forall₂_vkept_refl _
    | some e => exact forall₂_vkept_refl _

theorem forall₂_dropGhosts_iter : ∀ (n : ℕ) (st : OState D),
    List.Forall₂ VKept st.verts ((OState.dropGhost Kt)^[n] st).verts
  | 0, st => forall₂_vkept_refl _
  | n + 1, st => by
    rw [Function.iterate_succ_apply]
    exact forall₂_vkept_trans (forall₂_dropGhost Kt st) (forall₂_dropGhosts_iter n _)

/-- **Removing every ghost keeps every vertex record**, with its tree when it had no ghost. -/
theorem forall₂_dropGhosts (st : OState D) : List.Forall₂ VKept st.verts (st.dropGhosts Kt).verts :=
  forall₂_dropGhosts_iter Kt _ st

/-! ## The fringes -/

/-- Not a ghost. -/
def notGhostF (f : Bool × CTree) : Bool := !f.2.isGhost

/-- A fringe kept by a removal of ghosts, when it had no ghost children: the same trees that are not ghosts, and no
ghost children. -/
def FKept (L L' : List (Bool × CTree)) : Prop :=
  (∀ f ∈ L, f.2.hasGhost = false) → L'.filter notGhostF = L.filter notGhostF ∧ ∀ f ∈ L', f.2.hasGhost = false

theorem FKept.trans {L₁ L₂ L₃ : List (Bool × CTree)} (h₁ : FKept L₁ L₂) (h₂ : FKept L₂ L₃) : FKept L₁ L₃ :=
  fun h => by
    obtain ⟨a₁, b₁⟩ := h₁ h
    obtain ⟨a₂, b₂⟩ := h₂ b₁
    exact ⟨a₂.trans a₁, b₂⟩

theorem fkept_fringeDrop : ∀ L : List (Bool × CTree), FKept L (fringeDrop L)
  | [], _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | f :: fs, h => by
    have hf := h f List.mem_cons_self
    have hfs : ∀ g ∈ fs, g.2.hasGhost = false := fun g hg => h g (List.mem_cons_of_mem _ hg)
    unfold fringeDrop
    split
    · rename_i hg
      refine ⟨?_, hfs⟩
      rw [List.filter_cons_of_neg (by simp [notGhostF, hg])]
    · rename_i hg
      split
      · rename_i hh; rw [hf] at hh; exact absurd hh (by decide)
      · obtain ⟨a, b⟩ := fkept_fringeDrop fs hfs
        refine ⟨?_, ?_⟩
        · have hp : notGhostF f = true := by simp [notGhostF, hg]
          rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp, a]
        · intro g hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact hf
          · exact b g hg'

theorem fkept_refl (L : List (Bool × CTree)) : FKept L L := fun h => ⟨rfl, h⟩

theorem fkept_dropGhost (st : OState D) (e : D) : FKept (st.fringes e) ((st.dropGhost Kt).fringes e) := by
  unfold OState.dropGhost
  split
  · exact fkept_refl _
  · cases st.ghostEdge with
    | none => exact fkept_refl _
    | some e' =>
      show FKept (st.fringes e) (Function.update st.fringes e' (fringeDrop (st.fringes e')) e)
      by_cases he : e = e'
      · subst he; rw [Function.update_self]; exact fkept_fringeDrop _
      · rw [Function.update_of_ne he]; exact fkept_refl _

theorem fringes_dropGhost_of_not (st : OState D) {e : D} (he : e ∉ st.blacks.flatten) :
    (st.dropGhost Kt).fringes e = st.fringes e := by
  unfold OState.dropGhost
  split
  · rfl
  · cases hg : st.ghostEdge with
    | none => rfl
    | some e' =>
      show Function.update st.fringes e' (fringeDrop (st.fringes e')) e = _
      have hne : e ≠ e' := fun h => he (h ▸ (ghostEdge_some hg).1)
      rw [Function.update_of_ne hne]

theorem fkept_dropGhosts_iter (e : D) : ∀ (n : ℕ) (st : OState D),
    FKept (st.fringes e) (((OState.dropGhost Kt)^[n] st).fringes e)
  | 0, st => fkept_refl _
  | n + 1, st => by
    rw [Function.iterate_succ_apply]
    exact (fkept_dropGhost Kt st e).trans (fkept_dropGhosts_iter e n _)

theorem fringes_dropGhosts_iter_of_not (e : D) : ∀ (n : ℕ) (st : OState D), e ∉ st.blacks.flatten →
    ((OState.dropGhost Kt)^[n] st).fringes e = st.fringes e
  | 0, _, _ => rfl
  | n + 1, st, he => by
    rw [Function.iterate_succ_apply]
    have hb : (st.dropGhost Kt).blacks = st.blacks := (dropGhost_kept Kt st).2.1
    rw [fringes_dropGhosts_iter_of_not e n _ (by rw [hb]; exact he), fringes_dropGhost_of_not Kt st he]

/-- **Removing every ghost of a fringe without ghost children** removes its ghosts on a black face and keeps it
elsewhere. -/
theorem fringes_dropGhosts (st : OState D) (e : D) (h : ∀ f ∈ st.fringes e, f.2.hasGhost = false) :
    (st.dropGhosts Kt).fringes e =
      if e ∈ st.blacks.flatten then (st.fringes e).filter notGhostF else st.fringes e := by
  split_ifs with he
  · obtain ⟨a, -⟩ := fkept_dropGhosts_iter Kt e (ghostSize st) st h
    rw [← a]
    change (st.dropGhosts Kt).fringes e = ((st.dropGhosts Kt).fringes e).filter notGhostF
    have hng := (dropGhosts_noGhost Kt st).2 e (by rw [(dropGhosts_kept Kt st).2.1]; exact he)
    symm
    rw [List.filter_eq_self]
    intro f hf
    have : fringeHasGhost f = false := by
      by_contra hc
      have : ((st.dropGhosts Kt).fringes e).any fringeHasGhost = true :=
        List.any_eq_true.mpr ⟨f, hf, by simpa using hc⟩
      rw [hng] at this; exact absurd this (by decide)
    simp only [fringeHasGhost, Bool.or_eq_false_iff] at this
    simp [notGhostF, this.1]
  · exact fringes_dropGhosts_iter_of_not Kt e _ st he

/-! ## The cleaning -/

theorem dropGhosts_colour (st : OState D) (y : D) :
    (st.dropGhosts Kt).C.shore y = st.C.shore y ∧ (st.dropGhosts Kt).C.faceColour y = st.C.faceColour y := by
  have key : ∀ (n : ℕ) (s : OState D), ((OState.dropGhost Kt)^[n] s).C.shore y = s.C.shore y ∧
      ((OState.dropGhost Kt)^[n] s).C.faceColour y = s.C.faceColour y := by
    intro n
    induction n with
    | zero => intro s; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply]
      have h₁ : (s.dropGhost Kt).C.shore y = s.C.shore y ∧ (s.dropGhost Kt).C.faceColour y = s.C.faceColour y := by
        by_cases hc : s.verts.any (fun v => v.tree.hasGhost) = true
        · have e : s.dropGhost Kt = s.dropGhost₁ Kt := by unfold OState.dropGhost; rw [if_pos hc]
          rw [e]; exact ⟨rfl, rfl⟩
        · cases hge : s.ghostEdge with
          | none =>
            have e : s.dropGhost Kt = s := by unfold OState.dropGhost; rw [if_neg hc, hge]
            rw [e]; exact ⟨rfl, rfl⟩
          | some e' =>
            have e : s.dropGhost Kt = s.dropFringe₁ Kt e' := by unfold OState.dropGhost; rw [if_neg hc, hge]
            rw [e]; exact ⟨rfl, rfl⟩
      exact ⟨(ih _).1.trans h₁.1, (ih _).2.trans h₁.2⟩
  exact key _ st

/-- **The cleaning keeps** the map, the black faces, the pieces, the corner names, the corners, the letters and the
colouring. -/
theorem clean₃_kept (st : OState D) : (st.clean₃ Kt).S = st.S ∧ (st.clean₃ Kt).blacks = st.blacks ∧
    (st.clean₃ Kt).pieces = st.pieces ∧ (st.clean₃ Kt).cname = st.cname ∧ (st.clean₃ Kt).corners = st.corners ∧
    (st.clean₃ Kt).ltr = st.ltr ∧ (∀ y, (st.clean₃ Kt).C.shore y = st.C.shore y) ∧
    ∀ y, (st.clean₃ Kt).C.faceColour y = st.C.faceColour y := by
  obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩ := dropGhosts_kept Kt st
  obtain ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩ := dropGhosts_kept Kt (st.dropGhosts Kt).wrapRoot
  refine ⟨a₂.trans a₁, b₂.trans b₁, c₂.trans c₁, d₂.trans d₁, e₂.trans e₁, f₂.trans f₁, fun y => ?_, fun y => ?_⟩
  · exact ((dropGhosts_colour Kt _ y).1.trans (dropGhosts_colour Kt st y).1)
  · exact ((dropGhosts_colour Kt _ y).2.trans (dropGhosts_colour Kt st y).2)

/-- **The cleaning keeps every vertex record**, with its tree when it has no ghost and is not a ghost root. -/
theorem clean₃_verts (st : OState D) :
    List.Forall₂ (fun v w : VRec D => w.root = v.root ∧ w.ds = v.ds ∧
      (v.tree.hasGhost = false → v.tree.wrapGhost = v.tree → w.tree = v.tree)) st.verts (st.clean₃ Kt).verts := by
  have h₁ := forall₂_dropGhosts Kt st
  have h₃ := forall₂_dropGhosts Kt (st.dropGhosts Kt).wrapRoot
  unfold OState.clean₃
  revert h₃
  generalize ((st.dropGhosts Kt).wrapRoot.dropGhosts Kt).verts = l₃
  intro h₃
  have hw : (st.dropGhosts Kt).wrapRoot.verts = (st.dropGhosts Kt).verts.map fun v => ⟨v.root, v.ds, v.tree.wrapGhost⟩ :=
    rfl
  rw [hw] at h₃
  revert h₁ h₃
  generalize (st.dropGhosts Kt).verts = l₂
  generalize st.verts = l₁
  intro h₁
  induction h₁ generalizing l₃ with
  | nil => intro h₃; cases h₃; exact .nil
  | @cons v w l₁ l₂ hvw _ ih =>
    intro h₃
    cases h₃ with
    | cons hu h₃' =>
      refine .cons ⟨?_, ?_, fun hg hwg => ?_⟩ (ih _ h₃')
      · rw [hu.1, hvw.1]
      · rw [hu.2.1, hvw.2.1]
      · have e₁ := hvw.2.2 hg
        have : (⟨w.root, w.ds, w.tree.wrapGhost⟩ : VRec D).tree.hasGhost = false := by
          show w.tree.wrapGhost.hasGhost = false
          rw [e₁, hwg]; exact hg
        rw [hu.2.2 this]
        show w.tree.wrapGhost = v.tree
        rw [e₁, hwg]

/-- **The cleaning of a fringe without ghost children**: its ghosts removed on a black face, kept elsewhere. -/
theorem clean₃_fringes (st : OState D) (e : D) (h : ∀ f ∈ st.fringes e, f.2.hasGhost = false) :
    (st.clean₃ Kt).fringes e =
      if e ∈ st.blacks.flatten then (st.fringes e).filter notGhostF else st.fringes e := by
  have h₁ := fringes_dropGhosts Kt st e h
  have hb : ((st.dropGhosts Kt).wrapRoot).blacks = st.blacks := (dropGhosts_kept Kt st).2.1
  have hfr : ((st.dropGhosts Kt).wrapRoot).fringes e = (st.dropGhosts Kt).fringes e := rfl
  have h₂ : ∀ f ∈ ((st.dropGhosts Kt).wrapRoot).fringes e, f.2.hasGhost = false := by
    rw [hfr, h₁]
    split_ifs
    · intro f hf; exact h f (List.mem_of_mem_filter hf)
    · exact h
  unfold OState.clean₃
  rw [fringes_dropGhosts Kt _ e h₂, hb, hfr, h₁]
  split_ifs with he
  · rw [List.filter_filter]
    congr 1
    funext f
    simp
  · rfl

/-- **The cleaning keeps the fringe of a dart off the black faces.** -/
theorem clean₃_fringes_of_not (st : OState D) {e : D} (he : e ∉ st.blacks.flatten) :
    (st.clean₃ Kt).fringes e = st.fringes e := by
  have hb : ((st.dropGhosts Kt).wrapRoot).blacks = st.blacks := (dropGhosts_kept Kt st).2.1
  unfold OState.clean₃
  rw [show ((st.dropGhosts Kt).wrapRoot.dropGhosts Kt).fringes e = ((st.dropGhosts Kt).wrapRoot).fringes e from
    fringes_dropGhosts_iter_of_not Kt e _ _ (by rw [hb]; exact he)]
  exact fringes_dropGhosts_iter_of_not Kt e _ st he

/-! ## Trees whose ghosts are empty equality tensors -/

mutual
/-- **No strip of the tree runs over a ghost**: the subtree of every strip is not a ghost and does not clean to an
empty equality tensor; so every ghost of the tree is an empty equality tensor. -/
def CTree.NoGhostStrip : CTree → Prop
  | .copy cs => CForest.NoGhostStripF cs
  | .strip _ _ _ c => c.isGhost = false ∧ c.clean.isEmptyCopy = false ∧ CTree.NoGhostStrip c
  | .decoder _ _ => True
  | .leaf _ => True

/-- No strip of the forest runs over a ghost. -/
def CForest.NoGhostStripF : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.NoGhostStrip t ∧ CForest.NoGhostStripF rest
end

/-- A ghost without ghost strips is an empty equality tensor. -/
theorem CTree.eq_nil_of_isGhost : ∀ {t : CTree}, t.NoGhostStrip → t.isGhost = true → t = .copy .nil
  | .copy .nil, _, _ => rfl
  | .copy (.cons _ _), _, h => by simp [CTree.isGhost] at h
  | .strip _ _ _ c, hn, h => by
    have h' : c.isGhost = true := h
    have hc : c.isGhost = false := hn.1
    rw [hc] at h'; cases h'
  | .decoder _ _, _, h => by simp [CTree.isGhost] at h
  | .leaf _, _, h => by simp [CTree.isGhost] at h

/-- A ghost cleans to a ghost. -/
theorem CTree.isGhost_clean : ∀ {t : CTree}, t.isGhost = true → t.clean.isGhost = true
  | .copy .nil, _ => rfl
  | .copy (.cons _ _), h => by simp [CTree.isGhost] at h
  | .strip W a b c, h => by
    simp only [CTree.isGhost] at h
    simp only [CTree.clean]
    split
    · exact CTree.isGhost_clean h
    · exact CTree.isGhost_clean (t := c) h
  | .decoder _ _, h => by simp [CTree.isGhost] at h
  | .leaf _, h => by simp [CTree.isGhost] at h

mutual
/-- **A tree without ghost strips cleans to a ghost only when it cleans to an empty equality tensor.** -/
theorem CTree.clean_nil_of_ghost : ∀ {t : CTree}, t.NoGhostStrip → t.clean.isGhost = true → t.clean = .copy .nil
  | .copy cs, hn, h => by
    simp only [CTree.clean_copy] at h ⊢
    exact CForest.collapse_nil_of_ghost hn h
  | .strip W a b c, hn, h => by
    simp only [CTree.clean] at h ⊢
    split at h
    · rw [if_pos (by assumption)]; exact CTree.clean_nil_of_ghost hn.2.2 h
    · rename_i hW
      simp only [CTree.isGhost] at h
      have := CTree.clean_nil_of_ghost hn.2.2 h
      have h2 : c.clean.isEmptyCopy = false := hn.2.1
      rw [this] at h2
      exact absurd h2 (by simp [CTree.isEmptyCopy])
  | .decoder _ _, _, h => by simp [CTree.clean, CTree.isGhost] at h
  | .leaf _, _, h => by simp [CTree.clean, CTree.isGhost] at h

theorem CForest.collapse_nil_of_ghost : ∀ {cs : CForest}, cs.NoGhostStripF → cs.clean.collapse.isGhost = true →
    cs.clean.collapse = .copy .nil
  | .nil, _, _ => rfl
  | .cons t rest, hn, h => by
    simp only [CForest.clean] at h ⊢
    split at h
    · rw [if_pos (by assumption)]; exact CForest.collapse_nil_of_ghost hn.2 h
    · rename_i ht
      rw [if_neg ht] at *
      cases hr : rest.clean with
      | nil =>
        rw [hr] at h
        simp only [CForest.collapse] at h
        have := CTree.clean_nil_of_ghost hn.1 h
        rw [this] at ht; exact absurd rfl ht
      | cons u us =>
        rw [hr] at h
        simp [CForest.collapse, CTree.isGhost] at h
end

theorem isEmptyCopy_nil : (CTree.copy .nil).isEmptyCopy = true := rfl

mutual
/-- **Removing the first ghost of a tree without ghost strips keeps its cleaned tree**, and keeps it without ghost
strips. -/
theorem CTree.dropGhost_noGhostStrip : ∀ {t : CTree}, t.NoGhostStrip →
    t.dropGhost.clean = t.clean ∧ t.dropGhost.NoGhostStrip
  | .copy cs, hn => by
    obtain ⟨h₁, h₂⟩ := CForest.dropGhost_noGhostStrip (cs := cs) hn
    exact ⟨by simp only [CTree.dropGhost, CTree.clean_copy, h₁], h₂⟩
  | .strip W a b c, hn => by
    obtain ⟨h₁, h₂⟩ := CTree.dropGhost_noGhostStrip hn.2.2
    have hg : c.dropGhost.isGhost = false := by
      cases hc : c.dropGhost.isGhost
      · rfl
      · have := CTree.clean_nil_of_ghost h₂ (CTree.isGhost_clean hc)
        rw [h₁] at this
        have h2 : c.clean.isEmptyCopy = false := hn.2.1
        rw [this] at h2
        exact absurd h2 (by simp [CTree.isEmptyCopy])
    refine ⟨?_, hg, by rw [h₁]; exact hn.2.1, h₂⟩
    simp only [CTree.dropGhost, CTree.clean, h₁]
  | .decoder _ _, _ => ⟨rfl, trivial⟩
  | .leaf _, _ => ⟨rfl, trivial⟩

theorem CForest.dropGhost_noGhostStrip : ∀ {cs : CForest}, cs.NoGhostStripF →
    cs.dropGhost.clean = cs.clean ∧ cs.dropGhost.NoGhostStripF
  | .nil, _ => ⟨rfl, trivial⟩
  | .cons t rest, hn => by
    simp only [CForest.dropGhost]
    split
    · rename_i hg
      have := CTree.eq_nil_of_isGhost hn.1 hg
      subst this
      exact ⟨by simp [CForest.clean, CTree.clean_copy, CForest.collapse, isEmptyCopy_nil], hn.2⟩
    · split
      · obtain ⟨h₁, h₂⟩ := CTree.dropGhost_noGhostStrip hn.1
        exact ⟨by simp only [CForest.clean, h₁], h₂, hn.2⟩
      · obtain ⟨h₁, h₂⟩ := CForest.dropGhost_noGhostStrip hn.2
        exact ⟨by simp only [CForest.clean, h₁], hn.1, h₂⟩
end

/-- A tree without ghost strips is not wrapped. -/
theorem CTree.wrapGhost_of_noGhostStrip {t : CTree} (h : t.NoGhostStrip) : t.wrapGhost = t := by
  cases t with
  | strip W a b c => simp [CTree.wrapGhost, h.1]
  | _ => rfl

/-- A vertex record kept up to cleaning by a removal of ghosts, when its tree has no ghost strip. -/
def VClean (v w : VRec D) : Prop :=
  w.root = v.root ∧ w.ds = v.ds ∧ (v.tree.NoGhostStrip → w.tree.clean = v.tree.clean ∧ w.tree.NoGhostStrip)

theorem VClean.trans {u v w : VRec D} (h₁ : VClean u v) (h₂ : VClean v w) : VClean u w :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun h => by
    obtain ⟨a, b⟩ := h₁.2.2 h
    obtain ⟨c, e⟩ := h₂.2.2 b
    exact ⟨c.trans a, e⟩⟩

theorem forall₂_vclean_trans : ∀ {l₁ l₂ l₃ : List (VRec D)}, List.Forall₂ VClean l₁ l₂ → List.Forall₂ VClean l₂ l₃ →
    List.Forall₂ VClean l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h₁.trans h₂) (forall₂_vclean_trans t₁ t₂)

theorem forall₂_vclean_refl : ∀ l : List (VRec D), List.Forall₂ VClean l l
  | [] => .nil
  | v :: l => .cons ⟨rfl, rfl, fun h => ⟨rfl, h⟩⟩ (forall₂_vclean_refl l)

theorem forall₂_ghostVerts_clean : ∀ vs : List (VRec D), List.Forall₂ VClean vs (ghostVerts vs)
  | [] => .nil
  | v :: vs => by
    unfold ghostVerts
    split
    · exact .cons ⟨rfl, rfl, fun h => CTree.dropGhost_noGhostStrip h⟩ (forall₂_vclean_refl vs)
    · exact .cons ⟨rfl, rfl, fun h => ⟨rfl, h⟩⟩ (forall₂_ghostVerts_clean vs)

theorem forall₂_dropGhost_clean (st : OState D) : List.Forall₂ VClean st.verts (st.dropGhost Kt).verts := by
  by_cases hc : st.verts.any (fun v => v.tree.hasGhost) = true
  · have e : st.dropGhost Kt = st.dropGhost₁ Kt := by unfold OState.dropGhost; rw [if_pos hc]
    rw [e]; exact forall₂_ghostVerts_clean st.verts
  · cases hge : st.ghostEdge with
    | none =>
      have e : st.dropGhost Kt = st := by unfold OState.dropGhost; rw [if_neg hc, hge]
      rw [e]; exact forall₂_vclean_refl _
    | some e' =>
      have e : st.dropGhost Kt = st.dropFringe₁ Kt e' := by unfold OState.dropGhost; rw [if_neg hc, hge]
      rw [e]; exact forall₂_vclean_refl _

theorem forall₂_dropGhosts_clean_iter : ∀ (n : ℕ) (st : OState D),
    List.Forall₂ VClean st.verts ((OState.dropGhost Kt)^[n] st).verts
  | 0, st => forall₂_vclean_refl _
  | n + 1, st => by
    rw [Function.iterate_succ_apply]
    exact forall₂_vclean_trans (forall₂_dropGhost_clean Kt st) (forall₂_dropGhosts_clean_iter n _)

/-- **The cleaning keeps every vertex record, with its cleaned tree when its tree has no ghost strip.** -/
theorem clean₃_verts_clean (st : OState D) : List.Forall₂ VClean st.verts (st.clean₃ Kt).verts := by
  have h₁ := forall₂_dropGhosts_clean_iter Kt (ghostSize st) st
  have h₃ := forall₂_dropGhosts_clean_iter Kt (ghostSize (st.dropGhosts Kt).wrapRoot) (st.dropGhosts Kt).wrapRoot
  have h₂ : List.Forall₂ VClean (st.dropGhosts Kt).verts ((st.dropGhosts Kt).wrapRoot).verts := by
    show List.Forall₂ VClean (st.dropGhosts Kt).verts
      ((st.dropGhosts Kt).verts.map fun v => (⟨v.root, v.ds, v.tree.wrapGhost⟩ : VRec D))
    generalize (st.dropGhosts Kt).verts = l
    induction l with
    | nil => exact .nil
    | cons v l ih =>
      exact .cons ⟨rfl, rfl, fun h => by
        show v.tree.wrapGhost.clean = v.tree.clean ∧ v.tree.wrapGhost.NoGhostStrip
        rw [CTree.wrapGhost_of_noGhostStrip h]; exact ⟨rfl, h⟩⟩ ih
  exact forall₂_vclean_trans (forall₂_vclean_trans h₁ h₂) h₃

/-! ## A cleaned state is clean -/

mutual
/-- A tree without ghosts that is not a ghost does not clean to an empty equality tensor. -/
theorem CTree.clean_ne_nil : ∀ {t : CTree}, t.hasGhost = false → t.isGhost = false → t.clean.isEmptyCopy = false
  | .copy .nil, _, h => by simp [CTree.isGhost] at h
  | .copy (.cons u rest), hg, _ => by
    simp only [CTree.hasGhost, CForest.hasGhost, Bool.or_eq_false_iff] at hg
    have hu := CTree.clean_ne_nil hg.1.2 hg.1.1
    simp only [CTree.clean_copy, CForest.clean, hu, Bool.false_eq_true, ↓reduceIte]
    cases rest.clean with
    | nil => simpa [CForest.collapse] using hu
    | cons _ _ => rfl
  | .strip W a b c, hg, hi => by
    simp only [CTree.hasGhost] at hg
    simp only [CTree.isGhost] at hi
    simp only [CTree.clean]
    split
    · exact CTree.clean_ne_nil hg hi
    · rfl
  | .decoder _ _, _, _ => rfl
  | .leaf _, _, _ => rfl
end

mutual
/-- **A tree without ghosts that is not a ghost has no ghost strip.** -/
theorem CTree.noGhostStrip_of : ∀ {t : CTree}, t.hasGhost = false → t.isGhost = false → t.NoGhostStrip
  | .copy cs, hg, _ => CForest.noGhostStrip_of (cs := cs) hg
  | .strip _ _ _ c, hg, hi => by
    simp only [CTree.hasGhost] at hg
    simp only [CTree.isGhost] at hi
    exact ⟨hi, CTree.clean_ne_nil hg hi, CTree.noGhostStrip_of hg hi⟩
  | .decoder _ _, _, _ => trivial
  | .leaf _, _, _ => trivial

theorem CForest.noGhostStrip_of : ∀ {cs : CForest}, CForest.hasGhost cs = false → cs.NoGhostStripF
  | .nil, _ => trivial
  | .cons u rest, hg => by
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at hg
    exact ⟨CTree.noGhostStrip_of hg.1.2 hg.1.1, CForest.noGhostStrip_of hg.2⟩
end

theorem forall₂_mem_left_m2d {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ b ∈ m, ∃ a ∈ l, R a b
  | [], [], .nil, _, h => by simp at h
  | a :: _, _ :: _, .cons h₁ h₂, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h₁⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_left_m2d h₂ b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- **A clean state**: no ghosts, and no root tree with a ghost strip (a root may be an empty equality tensor). -/
def OState.Clean (st : OState D) : Prop := NoGhost st ∧ ∀ v ∈ st.verts, v.tree.NoGhostStrip

/-- A root kept by a removal of ghosts, or a wrapped ghost root becoming an empty equality tensor. -/
def VWrap (v w : VRec D) : Prop :=
  (v.tree.hasGhost = false → w.tree = v.tree) ∧
    ∀ g, v.tree = .copy (.cons g .nil) → g.isGhost = true → w.tree = v.tree ∨ w.tree = .copy .nil

theorem VWrap.trans {u v w : VRec D} (h₁ : VWrap u v) (h₂ : VWrap v w) : VWrap u w := by
  refine ⟨fun h => by rw [h₂.1 (by rw [h₁.1 h]; exact h), h₁.1 h], fun g hu hg => ?_⟩
  rcases h₁.2 g hu hg with e | e
  · rcases h₂.2 g (e.trans hu) hg with e' | e'
    · exact Or.inl (e'.trans e)
    · exact Or.inr e'
  · exact Or.inr ((h₂.1 (by rw [e]; rfl)).trans e)

theorem forall₂_vwrap_trans : ∀ {l₁ l₂ l₃ : List (VRec D)}, List.Forall₂ VWrap l₁ l₂ → List.Forall₂ VWrap l₂ l₃ →
    List.Forall₂ VWrap l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h₁.trans h₂) (forall₂_vwrap_trans t₁ t₂)

theorem forall₂_vwrap_refl : ∀ l : List (VRec D), List.Forall₂ VWrap l l
  | [] => .nil
  | v :: l => .cons ⟨fun _ => rfl, fun _ _ _ => Or.inl rfl⟩ (forall₂_vwrap_refl l)

theorem forall₂_ghostVerts_wrap : ∀ vs : List (VRec D), List.Forall₂ VWrap vs (ghostVerts vs)
  | [] => .nil
  | v :: vs => by
    unfold ghostVerts
    split
    · rename_i h
      refine .cons ⟨fun h' => by rw [h] at h'; exact absurd h' (by decide), fun g hv hg => Or.inr ?_⟩
        (forall₂_vwrap_refl vs)
      show v.tree.dropGhost = _
      rw [hv]; simp [CTree.dropGhost, CForest.dropGhost, hg]
    · exact .cons ⟨fun _ => rfl, fun _ _ _ => Or.inl rfl⟩ (forall₂_ghostVerts_wrap vs)

theorem forall₂_dropGhost_wrap (st : OState D) : List.Forall₂ VWrap st.verts (st.dropGhost Kt).verts := by
  by_cases hc : st.verts.any (fun v => v.tree.hasGhost) = true
  · have e : st.dropGhost Kt = st.dropGhost₁ Kt := by unfold OState.dropGhost; rw [if_pos hc]
    rw [e]; exact forall₂_ghostVerts_wrap st.verts
  · cases hge : st.ghostEdge with
    | none =>
      have e : st.dropGhost Kt = st := by unfold OState.dropGhost; rw [if_neg hc, hge]
      rw [e]; exact forall₂_vwrap_refl _
    | some e' =>
      have e : st.dropGhost Kt = st.dropFringe₁ Kt e' := by unfold OState.dropGhost; rw [if_neg hc, hge]
      rw [e]; exact forall₂_vwrap_refl _

theorem forall₂_dropGhosts_wrap_iter : ∀ (n : ℕ) (st : OState D),
    List.Forall₂ VWrap st.verts ((OState.dropGhost Kt)^[n] st).verts
  | 0, st => forall₂_vwrap_refl _
  | n + 1, st => by
    rw [Function.iterate_succ_apply]
    exact forall₂_vwrap_trans (forall₂_dropGhost_wrap Kt st) (forall₂_dropGhosts_wrap_iter n _)

/-- **The cleaning of a state after a move is clean.** -/
theorem clean_clean₃ (st : OState D) : (st.clean₃ Kt).Clean := by
  refine ⟨dropGhosts_noGhost Kt _, ?_⟩
  have h₃ := forall₂_dropGhosts_wrap_iter Kt (ghostSize (st.dropGhosts Kt).wrapRoot) (st.dropGhosts Kt).wrapRoot
  have hng₁ := (dropGhosts_noGhost Kt st).1
  have hng₃ := (dropGhosts_noGhost Kt ((st.dropGhosts Kt).wrapRoot)).1
  intro w hw
  obtain ⟨u, hu, hrel⟩ := forall₂_mem_left_m2d h₃ w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  have hvg := hng₁ v hv
  have hwg := hng₃ w hw
  rcases v.tree.wrapGhost_cases with e | e
  · have hkeep : w.tree = v.tree.wrapGhost := hrel.1 (by show v.tree.wrapGhost.hasGhost = false; rw [e]; exact hvg)
    rw [hkeep, e]
    cases hgh : v.tree.isGhost
    · exact CTree.noGhostStrip_of hvg hgh
    · cases ht : v.tree with
      | copy cs =>
        cases cs with
        | nil => trivial
        | cons _ _ => rw [ht] at hgh; simp [CTree.isGhost] at hgh
      | strip W a b c =>
        rw [ht] at e hgh
        simp only [CTree.isGhost] at hgh
        simp [CTree.wrapGhost, hgh] at e
      | decoder _ _ => rw [ht] at hgh; simp [CTree.isGhost] at hgh
      | leaf _ => rw [ht] at hgh; simp [CTree.isGhost] at hgh
  · have hg : v.tree.isGhost = true := by
      cases hv' : v.tree with
      | strip W a b c =>
        rw [hv'] at e
        simp only [CTree.wrapGhost] at e
        split at e
        · simpa [CTree.isGhost] using (by assumption : c.isGhost = true)
        · cases e
      | copy _ => rw [hv'] at e; cases e
      | decoder _ _ => rw [hv'] at e; cases e
      | leaf _ => rw [hv'] at e; cases e
    rcases hrel.2 v.tree (by show v.tree.wrapGhost = _; exact e) hg with e' | e'
    · exfalso
      have : w.tree.hasGhost = true := by
        rw [show w.tree = v.tree.wrapGhost from e', e]
        simp [CTree.hasGhost, CForest.hasGhost, hg]
      rw [hwg] at this; exact absurd this (by decide)
    · rw [e']; trivial

end SymPlGH.Decision.Even.Open

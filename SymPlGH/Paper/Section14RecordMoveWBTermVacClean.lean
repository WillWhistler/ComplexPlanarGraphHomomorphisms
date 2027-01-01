module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonStage
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The cleaning after the vacuum step of a term (proof of Theorem 14.10)

When every root tree of a state is a COPY vertex or has no ghost strip, removing its ghosts leaves no ghost root, so
the cleaning after a move (`OState.clean₃`) is the removal of its ghosts (`clean₃_eq_dropGhosts`). The vacuum step of
a term at a cleared white bigon keeps this for the strip of the state, so its cleaning is similar to the vacuum step
read by names on the canonical cleaned state (`OState.wbVacStage_clean₃_some`), or to the canonical cleaned state
without an `L` current (`OState.wbVacStage_clean₃_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A tree whose root is a COPY vertex. -/
def CTree.IsCopyRoot : CTree → Prop
  | .copy _ => True
  | _ => False

/-- **A root tree that cannot become a ghost root**: a COPY vertex, or a tree with no ghost strip. -/
def CTree.RootSafe (t : CTree) : Prop := t.NoGhostStrip ∨ t.IsCopyRoot

theorem CTree.rootSafe_dropGhost {t : CTree} (h : t.RootSafe) : t.dropGhost.RootSafe := by
  rcases h with h | h
  · exact Or.inl (CTree.dropGhost_noGhostStrip h).2
  · right
    cases t with
    | copy cs => trivial
    | strip _ _ _ _ => exact h.elim
    | decoder _ _ => exact h.elim
    | leaf _ => exact h.elim

theorem CTree.wrapGhost_of_rootSafe {t : CTree} (h : t.RootSafe) : t.wrapGhost = t := by
  rcases h with h | h
  · exact CTree.wrapGhost_of_noGhostStrip h
  · cases t with
    | copy cs => rfl
    | strip _ _ _ _ => exact h.elim
    | decoder _ _ => exact h.elim
    | leaf _ => exact h.elim

theorem rootSafe_ghostVerts : ∀ {vs : List (VRec D)}, (∀ v ∈ vs, v.tree.RootSafe) →
    ∀ w ∈ ghostVerts vs, w.tree.RootSafe
  | [], _, w, hw => by simp [ghostVerts] at hw
  | v :: vs, h, w, hw => by
    unfold ghostVerts at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact CTree.rootSafe_dropGhost (h v List.mem_cons_self)
      · exact h w (List.mem_cons_of_mem _ hw)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact h w List.mem_cons_self
      · exact rootSafe_ghostVerts (fun u hu => h u (List.mem_cons_of_mem _ hu)) w hw

theorem rootSafe_dropGhost (Kt : OpenKit) {st : OState D} (h : ∀ v ∈ st.verts, v.tree.RootSafe) :
    ∀ v ∈ (st.dropGhost Kt).verts, v.tree.RootSafe := by
  by_cases hc : st.verts.any (fun v => v.tree.hasGhost) = true
  · have e : st.dropGhost Kt = st.dropGhost₁ Kt := by unfold OState.dropGhost; rw [if_pos hc]
    rw [e]; exact rootSafe_ghostVerts h
  · cases hge : st.ghostEdge with
    | none =>
      have e : st.dropGhost Kt = st := by unfold OState.dropGhost; rw [if_neg hc, hge]
      rw [e]; exact h
    | some e' =>
      have e : st.dropGhost Kt = st.dropFringe₁ Kt e' := by unfold OState.dropGhost; rw [if_neg hc, hge]
      rw [e]; exact h

theorem rootSafe_dropGhost_iter (Kt : OpenKit) : ∀ (n : ℕ) {st : OState D}, (∀ v ∈ st.verts, v.tree.RootSafe) →
    ∀ v ∈ ((OState.dropGhost Kt)^[n] st).verts, v.tree.RootSafe
  | 0, _, h => h
  | n + 1, _, h => by
    rw [Function.iterate_succ_apply]
    exact rootSafe_dropGhost_iter Kt n (rootSafe_dropGhost Kt h)

/-- **No ghost root after the ghosts are removed**: wrapping the ghost roots keeps the state. -/
theorem wrapRoot_dropGhosts_of_rootSafe (Kt : OpenKit) {st : OState D} (h : ∀ v ∈ st.verts, v.tree.RootSafe) :
    (st.dropGhosts Kt).wrapRoot = st.dropGhosts Kt := by
  have hw : ∀ v ∈ (st.dropGhosts Kt).verts, v.tree.wrapGhost = v.tree := fun v hv =>
    CTree.wrapGhost_of_rootSafe (rootSafe_dropGhost_iter Kt _ h v hv)
  generalize st.dropGhosts Kt = X at hw ⊢
  have e : X.verts.map (fun v => (⟨v.root, v.ds, v.tree.wrapGhost⟩ : VRec D)) = X.verts := by
    conv_rhs => rw [← List.map_id X.verts]
    refine List.map_congr_left fun v hv => ?_
    rw [hw v hv]
    rfl
  unfold OState.wrapRoot
  rw [e]

/-- **The cleaning after a move is the removal of the ghosts** when every root tree is a COPY vertex or has no ghost
strip. -/
theorem clean₃_eq_dropGhosts (Kt : OpenKit) {st : OState D} (h : ∀ v ∈ st.verts, v.tree.RootSafe) :
    st.clean₃ Kt = st.dropGhosts Kt := by
  unfold OState.clean₃
  rw [wrapRoot_dropGhosts_of_rootSafe Kt h]
  show (OState.dropGhost Kt)^[ghostSize (st.dropGhosts Kt)] (st.dropGhosts Kt) = _
  exact Function.iterate_fixed (dropGhost_of_noGhost Kt (dropGhosts_noGhost Kt st)) _

section Stage

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
  {d : D}

/-- **The strip of the state after the vacuum step of a term keeps the safe roots.** -/
theorem OState.wbVacStage_rootSafe {c : OState D} {dsy : List D} {psx psy : StripStack} {resty : List CTree}
    {τ : NFTerm} (hc : ∀ v ∈ c.verts, (CTree.stripMarks v.tree).RootSafe)
    (hy : (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ c.verts) :
    ∀ v ∈ (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.strip.verts, v.tree.RootSafe := by
  intro v hv
  unfold OState.wbVacStage at hv
  split at hv
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hc u hu
  · rename_i M _
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    set c' := c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac) with hc'
    have hsp := listSplit_spec (l := c'.verts) (a := c'.wbRecQ d dsy psy resty) hy
    simp only [OState.vacNext, OState.vacExit, OState.vacExit₁, List.mem_append, List.mem_cons] at hu
    rcases hu with hu | rfl | hu
    · exact hc u (by
        show u ∈ c'.verts
        rw [hsp]; exact List.mem_append_left _ hu)
    · exact Or.inr trivial
    · exact hc u (by
        show u ∈ c'.verts
        rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu))

/-- **The vacuum step of a term with an `L` current `M`**: its cleaning after a move is similar to the vacuum step,
read by names, on the canonical cleaned state with the disk `[φ d, d]` holding the state of the term. -/
theorem OState.wbVacStage_clean₃_some (laws : KitLaws Kt letters decs)
    (wl : WhiteLaws Kt decs PM bank vac GenMap) {c : OState D} {dsx dsy : List D} {psx psy : StripStack}
    {restx resty : List CTree} {τ : NFTerm} {M : Letter} (hM : τ.A = some M)
    (hs : OpenInv Kt letters decs PM (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)))
    (h : WBAt (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)) d)
    (hx : (⟨d, c.S.left⁻¹ d :: c.S.left⁻¹ (c.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (c.cname (c.S.left⁻¹ (c.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ c.verts)
    (hy : (⟨facePerm c.S d, c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (c.cname (c.S.left⁻¹ (c.S.right d)))) :: resty))⟩ : VRec D) ∈ c.verts)
    (fr₁ : c.fringes (c.S.right d) = []) (fr₂ : c.fringes (c.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm c.S d, d], τ.state Kt.dim vac⟩ : WRec D) ∈
      (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).whites)
    (hg : GenMap τ.word (c.legWord (stackFirst psx ++ stackFirst psy)) τ.J) (hB : ∀ N ∈ τ.B, bank true N)
    (hA : ∀ N ∈ τ.A, bank false N) {ds₀ : List D} (hp : c.pieces = [.face ds₀])
    (hc : ∀ v ∈ c.verts, (CTree.stripMarks v.tree).RootSafe) :
    ((OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.strip.clean₃ Kt).Similar Kt.dim
      ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacCanon Kt
        (listSplit c.verts ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).wbRecQ d dsy psy resty)).1
        (listSplit c.verts ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).wbRecQ d dsy psy resty)).2
        (facePerm c.S d) (c.S.right d :: c.S.left⁻¹ (c.S.right d) :: dsy)
        ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).wbRecQ d dsy psy resty).tree
        (c.S.left⁻¹ (c.S.right d)) M ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).1
        ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).vacNames M).2 (wbVacMap Kt.dim vac τ) vac
        [facePerm c.S d, d]) := by
  rw [clean₃_eq_dropGhosts Kt (OState.wbVacStage_rootSafe hc hy)]
  exact OState.wbVacStage_clean_some laws wl hM hs h hx hy fr₁ fr₂ hw hg hB hA hp

/-- **The vacuum step of a term without an `L` current**: its cleaning after a move is similar to the canonical
cleaned state with the disk `[φ d, d]` holding the state of the term. -/
theorem OState.wbVacStage_clean₃_none {c : OState D} {dsy : List D}
    {psx psy : StripStack} {resty : List CTree} {τ : NFTerm} (hM : τ.A = none)
    (hs : OpenInv Kt letters decs PM (c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac))) {ds₀ : List D}
    (hp : c.pieces = [.face ds₀]) (hc : ∀ v ∈ c.verts, (CTree.stripMarks v.tree).RootSafe) :
    ((OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.strip.clean₃ Kt).Similar Kt.dim
      ((c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac)).canon Kt) := by
  have e : (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1 =
      c.withDisk [facePerm c.S d, d] (τ.state Kt.dim vac) := by
    unfold OState.wbVacStage
    split <;> simp_all
  have hr : ∀ v ∈ (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.strip.verts, v.tree.RootSafe := by
    rw [e]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hc u hu
  rw [clean₃_eq_dropGhosts Kt hr]
  exact OState.wbVacStage_clean_none (letters := letters) (decs := decs) hM hs hp

end Stage

end SymPlGH.Decision.Even.Open

module

public import SymPlGH.Paper.Section14OpenUnmarkedGhostsDisk
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The records kept by the cleaning (Lemma 14.23)

The cleaning of a state after a move (`OState.clean₃`) keeps a vertex record whose root COPY vertex has a first child
without ghosts, with that first child (`mem_clean₃_first`); it keeps every vertex record with its root and darts
(`mem_clean₃_root`), and the darts of the inner white faces (`whites_ds_clean₃`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit)

section First

variable {ch : CTree} (hc₁ : ch.isGhost = false) (hc₂ : ch.hasGhost = false)

include hc₁ hc₂ in
theorem mem_dropGhost_first {st : OState D} {r : D} {ds : List D} {rest : CForest}
    (h : (⟨r, ds, .copy (.cons ch rest)⟩ : VRec D) ∈ st.verts) :
    ∃ rest', (⟨r, ds, .copy (.cons ch rest')⟩ : VRec D) ∈ (st.dropGhost Kt).verts := by
  unfold OState.dropGhost
  split
  · exact ghostVerts_keep hc₁ hc₂ h
  · cases st.ghostEdge with
    | none => exact ⟨rest, h⟩
    | some e => exact ⟨rest, h⟩

include hc₁ hc₂ in
theorem mem_dropGhosts_iter_first : ∀ (n : ℕ) {st : OState D} {r : D} {ds : List D} {rest : CForest},
    (⟨r, ds, .copy (.cons ch rest)⟩ : VRec D) ∈ st.verts →
    ∃ rest', (⟨r, ds, .copy (.cons ch rest')⟩ : VRec D) ∈ ((OState.dropGhost Kt)^[n] st).verts
  | 0, _, _, _, rest, h => ⟨rest, h⟩
  | n + 1, st, r, ds, rest, h => by
    rw [Function.iterate_succ_apply]
    obtain ⟨rest₁, h₁⟩ := mem_dropGhost_first Kt hc₁ hc₂ h
    exact mem_dropGhosts_iter_first n h₁

include hc₁ hc₂ in
/-- **The cleaning keeps a record whose root COPY vertex has a first child without ghosts**, with that child. -/
theorem mem_clean₃_first {st : OState D} {r : D} {ds : List D} {rest : CForest}
    (h : (⟨r, ds, .copy (.cons ch rest)⟩ : VRec D) ∈ st.verts) :
    ∃ rest', (⟨r, ds, .copy (.cons ch rest')⟩ : VRec D) ∈ (st.clean₃ Kt).verts := by
  obtain ⟨rest₁, h₁⟩ := mem_dropGhosts_iter_first Kt hc₁ hc₂ (ghostSize st) h
  have h₂ : (⟨r, ds, .copy (.cons ch rest₁)⟩ : VRec D) ∈ (st.dropGhosts Kt).wrapRoot.verts :=
    List.mem_map.mpr ⟨_, h₁, rfl⟩
  exact mem_dropGhosts_iter_first Kt hc₁ hc₂ _ h₂

end First

/-- **The cleaning keeps every record with its root and its darts.** -/
theorem mem_clean₃_root {st : OState D} {v : VRec D} (h : v ∈ st.verts) :
    ∃ w ∈ (st.clean₃ Kt).verts, w.root = v.root ∧ w.ds = v.ds := by
  suffices H : ∀ {l₁ l₂ : List (VRec D)}, List.Forall₂ VClean l₁ l₂ → v ∈ l₁ → ∃ w ∈ l₂, w.root = v.root ∧ w.ds = v.ds from
    H (clean₃_verts_clean Kt st) h
  intro l₁ l₂ hf h
  induction hf with
  | nil => simp at h
  | cons hab _ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab.1, hab.2.1⟩
    · obtain ⟨w, hw, e⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

theorem whites_ds_dropGhost (st : OState D) : (st.dropGhost Kt).whites.map (·.ds) = st.whites.map (·.ds) := by
  unfold OState.dropGhost
  split
  · simp only [OState.dropGhost₁, List.map_map]; rfl
  · cases st.ghostEdge with
    | none => rfl
    | some e => simp only [OState.dropFringe₁, List.map_map]; rfl

theorem whites_ds_dropGhosts_iter : ∀ (n : ℕ) (st : OState D),
    ((OState.dropGhost Kt)^[n] st).whites.map (·.ds) = st.whites.map (·.ds)
  | 0, _ => rfl
  | n + 1, st => by
    rw [Function.iterate_succ_apply, whites_ds_dropGhosts_iter n, whites_ds_dropGhost]

/-- **The cleaning keeps the darts of the inner white faces.** -/
theorem whites_ds_clean₃ (st : OState D) : (st.clean₃ Kt).whites.map (·.ds) = st.whites.map (·.ds) := by
  unfold OState.clean₃
  rw [show ((st.dropGhosts Kt).wrapRoot.dropGhosts Kt).whites.map (·.ds) =
    (st.dropGhosts Kt).wrapRoot.whites.map (·.ds) from whites_ds_dropGhosts_iter Kt _ _]
  exact whites_ds_dropGhosts_iter Kt _ _

end SymPlGH.Decision.Even.Open

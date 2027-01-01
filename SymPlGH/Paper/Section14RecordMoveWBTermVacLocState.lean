module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacSiteState

/-!
# The unshaded bigon on records: the sides of the crossing above the leaf of `Q`, from a described state (Theorem 14.10)

The legs of the items of the trees of a record describing a state are the legs of the state, so they are distinct
(`vac_tree_legs_nodup`). The tree of the vertex of the root `ρ` matches the record tree, which starts with the crossing
above the leaf of `Q` (`VacTop`); so the white corners beside `kb = L⁻² ρ` hold its near and far legs
(`vac_corner_segs`), and the sides stand where `VacLocC` puts them at every dart of every face (`vac_locC_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

theorem vac_ctrees_eq (r : Record) (nm : Naming) : r.ctrees nm = r.rtrees.map (RTree.toCTree r.program nm) := by
  simp [Record.ctrees, Record.rtrees, List.map_append, List.map_flatMap, Function.comp_def]

section Loc

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt}

/-- **The legs of the items of the trees of a record describing a state are distinct.** -/
theorem vac_tree_legs_nodup (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t)
    (hs : StageInv K letters r) : (readingLegs r.program nm (r.rtrees.flatMap RTree.ritems)).Nodup := by
  have key : ∀ L : List RTree, (∀ u ∈ L, u.ReadoutsFit r.program) →
      readingLegs r.program nm (L.flatMap RTree.ritems) = (L.map (RTree.toCTree r.program nm)).flatMap CTree.legs := by
    intro L hL
    induction L with
    | nil => rfl
    | cons u L ih =>
      rw [List.flatMap_cons, vac_readingLegs_app, ih fun x hx => hL x (List.mem_cons_of_mem _ hx),
        RTree.readingLegs_ritems r.program nm u (hL u List.mem_cons_self)]
      simp
  have h₁ : readingLegs r.program nm (r.rtrees.flatMap RTree.ritems) = (r.ctrees nm).flatMap CTree.legs := by
    rw [vac_ctrees_eq]; exact key _ fun u hu' => hs.fit u hu'
  rw [h₁]
  exact (hD.2.2.2.2.1.nodup_iff).mp hu.legs_nodup

/-- **The sides of the crossing above the leaf of `Q` stand where `VacLocC` puts them**, at every dart of every face
of a record describing a state, from the tree of the vertex of `ρ`. -/
theorem vac_locC_state (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t) (hs : StageInv K letters r)
    {v : VRec Dt} (hv : v ∈ t.verts) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees)
    (hm : CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) {κ p k : ℕ}
    (htop : VacTop w.2 κ p k) (hkb : t.black (t.S.left⁻¹ (t.S.left⁻¹ v.root)) = true) :
    ∀ x : Dt, (∃ f ∈ r.faces, (e x).val ∈ f.1) →
      VacLocC r nm κ p v.root (t.S.left⁻¹ (t.S.left⁻¹ v.root))
        (t.deco.fringeLegs (t.S.right (t.S.left⁻¹ (t.S.left⁻¹ v.root)))) x (r.vacEntryOf (e x).val) := by
  set kb := t.S.left⁻¹ (t.S.left⁻¹ v.root) with hkbd
  have hLL : t.S.left (t.S.left kb) = v.root := by simp [hkbd]
  -- the tree reads the near legs, the leaf and the far legs
  obtain ⟨X, hX⟩ := vac_items_of_shape r.program nm (b := false) htop
  have hit : v.tree.items = _ := hm.1.1.trans hX
  obtain ⟨hsA, hk, hsB, hne⟩ := vac_corner_segs hu hv hkb hit
  have hwr : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  -- the two darts lie in faces
  have hcol : ∀ x, t.black x = true → t.C.faceColour x = false := fun x hx => by
    have h2 := t.black_leftInv x
    rw [hx] at h2
    have h3 : t.black (t.S.left⁻¹ x) = t.C.faceColour x := by
      show t.C.faceColour (t.S.left (t.S.left⁻¹ x)) = _
      simp
    rw [← h3, h2]; rfl
  have hρ : t.black v.root = true :=
    hu.records.rootBlack _ (List.mem_map_of_mem (f := fun v : VRec Dt => (v.root, v.ds)) hv)
  have hW : ∃ f ∈ r.faces, (e (t.S.left (t.S.left kb))).val ∈ f.1 := by
    rw [hLL]; exact vac_white_dart_face hu hD (hcol _ hρ)
  have hK : ∃ f ∈ r.faces, (e kb).val ∈ f.1 := vac_white_dart_face hu hD (hcol _ hkb)
  have hWk : t.S.left (t.S.left kb) ≠ kb := by rw [hLL]; exact fun h => hne h.symm
  have hfr := fringeLegs_stretch hD.2.1.2.2.2.2.2.2.1 (fun u hu' => hs.fit u hu') (t.S.right kb)
  have hright : r.graph.right.getD (e kb) 0 = (e (t.S.right kb)).val := (hD.2.1.2.1 kb).symm
  have := vac_locC_all (t := t) hs (vac_tree_legs_nodup hu hD hs) hwr htop hW hK hWk
    (vac_entries_state hu hD hs.facesNodup.1 hs.facesNodup.2.1)
    (by rw [show t.S.left kb = t.S.left⁻¹ v.root by simp [hkbd]]; exact hsA) hsB
    (fun x hx => by
      have := hu.seg_legs _ (by
        rw [show t.black (t.S.left⁻¹ kb) = !t.black kb from t.black_leftInv kb, hkb]; rfl) x hx
      exact this) hfr hright
  rw [hLL] at this
  exact this

end Loc

end SymPlGH.Paper.Section14Record

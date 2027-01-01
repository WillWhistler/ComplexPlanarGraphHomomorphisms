module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesReadout
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesKeep
public import SymPlGH.Paper.Section14RecordMoveShadedTrees

/-!
# The inputs of the grafts of a shaded bigon from the diagram (Lemma 14.9, proof of Lemma 14.23)

At a shaded bigon of a record that describes an unmarked state, with the dart `e₁` of the bigon numbered `sbE₁ d`,
the fringes of the state on the two darts of the bigon are the hanging trees `FJ`, `FI` of the inputs of the grafts
(`SBGraftIn`), for any new legs of the right numbers (`sbGraftIn_of_denotes`). A hanging tree in normal form without
corner leaves has a contour (`RTree.contour_ne_nil_of_normal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A tree in normal form without corner leaves has a contour.** -/
theorem RTree.contour_ne_nil_of_normal : ∀ t : RTree, t.Normal → t.corners = 0 → t.contour ≠ []
  | .equality .nil, h, _ => by
    obtain ⟨h1, -⟩ := h
    exact absurd h1 (by simp [RForest.length])
  | .equality (.cons t rest), h, hc => by
    obtain ⟨-, ⟨hne, -⟩, -⟩ := h
    have hct : t.corners = 0 := by
      simp only [RTree.corners, RForest.corners] at hc; omega
    simp only [RTree.contour, RForest.contour]
    intro he
    have ht : t.contour = [] := (List.append_eq_nil_iff.mp he).1
    cases t with
    | equality _ => exact hne
    | crossing _ _ _ _ => simp [RTree.contour] at ht
    | readout _ _ _ _ => simp [RTree.contour] at ht
    | corner _ => simp [RTree.corners] at hct
  | .crossing _ _ _ _, _, _ => by simp [RTree.contour]
  | .readout _ _ _ _, _, _ => by simp [RTree.contour]
  | .corner _, _, hc => by simp [RTree.corners] at hc

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- The trees of a stretch are trees of the record. -/
theorem stretch_mem_trees (r : Record) {i : ℕ} {f : Bool × RTree} (hf : f ∈ (r.stretches.lookup i).getD []) :
    f.2 ∈ r.trees ∧ f.2 ∈ r.rtrees := by
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at hf; simp at hf
  | some l =>
    rw [hl, Option.getD_some] at hf
    have hm : f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd :=
      List.mem_flatMap.mpr ⟨_, mem_of_lookup' hl, List.mem_map_of_mem hf⟩
    exact ⟨List.mem_append_right _ hm, List.mem_append_right _ hm⟩

/-- **The inputs of the grafts of a shaded bigon from the diagram**: the fringes of the state on the darts `φ e₁`
and `e₁` of the bigon are the hanging trees of the inputs, for any new legs of the right numbers. -/
theorem sbGraftIn_of_denotes (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {d : ℕ} {e₁ : D} (he₁ : (e e₁).val = r.graph.sbE₁ d) (hb : st.C.faceColour e₁ = true)
    (hne : facePerm st.S e₁ ≠ e₁)
    (hfree : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, g.2.corners = 0)
    (hnorm : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, g.2.Normal)
    {zpx zpy zLx zLy : List ℕ} (lzpx : zpx.length = (intervalLegs (st.fringes e₁)).length)
    (lzpy : zpy.length = (intervalLegs (st.fringes e₁)).length)
    (lzLx : zLx.length = (lLegs (st.fringes (facePerm st.S e₁) ++ st.fringes e₁)).length)
    (lzLy : zLy.length = (lLegs (st.fringes (facePerm st.S e₁) ++ st.fringes e₁)).length) :
    SBGraftIn Kt r d nm zpx zpy zLx zLy (st.fringes (facePerm st.S e₁)) (st.fringes e₁) := by
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, -, -, hFr, -⟩, -, hrd, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hJ : (r.sbParts d).J = (r.stretches.lookup (e (facePerm st.S e₁)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
    rw [hF, he₁]; rfl
  have hI : (r.sbParts d).I = (r.stretches.lookup (e e₁).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
    rw [he₁]
  have hmem : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2 ∈ r.trees ∧ f.2 ∈ r.rtrees := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · rw [hJ] at hf; exact stretch_mem_trees r hf
    · rw [hI] at hf; exact stretch_mem_trees r hf
  have hfr : FrMatch Kt r.program nm (st.fringes (facePerm st.S e₁) ++ st.fringes e₁)
      ((r.sbParts d).J ++ (r.sbParts d).I) := by
    rw [hJ, hI]
    exact FrMatch.append (hFr _) (hFr _)
  have hok : ∀ f ∈ st.fringes (facePerm st.S e₁) ++ st.fringes e₁,
      f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = f.2.legs.map st.ltr := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ⟨(hu.fringe_ok _ f hf).2.1, (hu.fringe_ok _ f hf).2.2.1⟩
    · exact ⟨(hu.fringe_ok _ f hf).2.1, (hu.fringe_ok _ f hf).2.2.1⟩
  have hb₂ : st.C.faceColour (facePerm st.S e₁) = true := by rw [st.C.colourAtFace]; exact hb
  have hbl₁ : e₁ ∈ st.blacks.flatten := (mem_blacks_iff_m2d hu _).mpr hb
  have hbl₂ : facePerm st.S e₁ ∈ st.blacks.flatten := (mem_blacks_iff_m2d hu _).mpr hb₂
  have hnd : (st.deco.fringeLegs (facePerm st.S e₁) ++ st.deco.fringeLegs e₁).Nodup := by
    have h₀ := objLegs_nodup_sb hu
    unfold OState.objLegs at h₀
    have h₂ := (List.nodup_append.mp (List.nodup_append.mp h₀).1).2.1
    have hp := (List.nodup_flatMap.mp h₂).1
    refine List.nodup_append.mpr ⟨hp _ hbl₂, hp _ hbl₁, fun x hx z hz hxz => ?_⟩
    subst hxz
    exact fringeLegs_disjoint hu hbl₂ hbl₁ hne hx hz
  refine
    { backward := hrun.backward
      wordsNonempty := hrun.wordsNonempty
      hang := ⟨fun f hf => hrun.treesBelow _ (hmem f hf).1,
        fun f hf => RTree.contour_ne_nil_of_normal _ (hnorm f hf) (hfree f hf)⟩
      keys := fun f hf κ hκ => Record.keys_lt_sbKeyBound r _ (hmem f hf).1 κ hκ
      readout := FrMatch.readoutWords hfr hok (fun g hg => hrun.fit _ (hmem g hg).1)
        (fun g hg o ho => hrd _ (hmem g hg).2 o ho)
      frJ := by rw [hJ]; exact hFr _
      frI := by rw [hI]; exact hFr _
      wf := fun f hf => by rw [(hok f hf).2]; simp
      nodup := by rw [stretchLegs_append, hJ, hI, stretchLegs_lookup hd, stretchLegs_lookup hd]; exact hnd
      lzpx := lzpx
      lzpy := lzpy
      lzLx := lzLx
      lzLy := lzLy }

/-- **The legs of a vertex tree of the state are no legs of the hanging trees of the bigon.** -/
theorem sb_vert_legs_free (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} {e₁ : D}
    (he₁ : (e e₁).val = r.graph.sbE₁ d) (hb : st.C.faceColour e₁ = true) {v : VRec D} (hv : v ∈ st.verts)
    {t : CTree} (hit : v.tree.items = t.items) :
    ∀ x ∈ t.legs, x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
  intro x hx hxJI
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hJ : (r.sbParts d).J = (r.stretches.lookup (e (facePerm st.S e₁)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
    rw [hF, he₁]; rfl
  have hI : (r.sbParts d).I = (r.stretches.lookup (e e₁).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
    rw [he₁]
  rw [stretchLegs_append, hJ, hI, stretchLegs_lookup hd, stretchLegs_lookup hd] at hxJI
  have hxv : x ∈ v.tree.legs := by rw [CTree.legs_eq_items, hit, ← CTree.legs_eq_items]; exact hx
  have hb₂ : st.C.faceColour (facePerm st.S e₁) = true := by rw [st.C.colourAtFace]; exact hb
  rcases List.mem_append.mp hxJI with h | h
  · exact vert_fringe_disjoint hu hv ((mem_blacks_iff_m2d hu _).mpr hb₂) hxv h
  · exact vert_fringe_disjoint hu hv ((mem_blacks_iff_m2d hu _).mpr hb) hxv h

theorem ygTree_leaves_nil (Kt : OpenKit) : ∀ (fs : List (Bool × CTree)) (zs zLs : List ℕ),
    (∀ f ∈ fs, f.2.leaves = []) → (ygTree Kt fs zs zLs).leaves = []
  | [], _, _, _ => by simp [ygTree, CTree.leaves, CForest.leaves]
  | f :: fs, zs, zLs, h => by
    have hf := h f List.mem_cons_self
    have ih := fun zs zLs => ygTree_leaves_nil Kt fs zs zLs fun g hg => h g (List.mem_cons_of_mem _ hg)
    unfold ygTree
    split
    · simp [CTree.leaves, CForest.leaves, CTree.leaves_mapLegs, hf, ih]
    · simp [CTree.leaves, ih]

theorem ofList_leaves_nil : ∀ L : List CTree, (∀ t ∈ L, t.leaves = []) → (CForest.ofList L).leaves = []
  | [], _ => rfl
  | t :: L, h => by
    simp only [CForest.ofList, CForest.leaves, h t List.mem_cons_self, List.nil_append]
    exact ofList_leaves_nil L fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem xgTree_leaves_nil (WI : Word) (zI zpx : List ℕ) (fs : List (Bool × CTree)) (ρ : ℕ → ℕ)
    (h : ∀ f ∈ fs, f.2.leaves = []) : (xgTree WI zI zpx fs ρ).leaves = [] := by
  simp only [xgTree, xgCopy, CTree.leaves]
  refine ofList_leaves_nil _ fun t ht => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
  rw [CTree.leaves_mapLegs]
  exact h f (List.mem_filter.mp hf).1

end SymPlGH.Paper.Section14Record

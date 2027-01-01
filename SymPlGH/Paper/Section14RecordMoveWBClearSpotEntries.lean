module

public import SymPlGH.Paper.Section14RecordMoveWBClearSpotSides

/-!
# The near and far sides of the crossing of the pass in the entries (proof of Theorem 14.10, `Clearing`)

For a record describing an unmarked state with the invariant, a black corner `k` and a crossing directly above its
corner leaf: the near side ends the entry of `L (L k)` in its face (`spot_near`), and the far side follows the items
of the stretch of `R k` in the entry of `k` (`spot_far`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem spot_right_facePerm_inv (S : PermutationSystem Dt) (w : Dt) : S.right ((facePerm S)⁻¹ w) = S.left⁻¹ w := by
  simp [facePerm, mul_inv_rev, Equiv.Perm.mul_apply]

section Sides

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)
include hD hu hS

/-- The crossing above the corner leaf of `k`: its tree, the vertex of the state it describes, and its string. -/
theorem spot_crossing {k : Dt} (hb : st.black k = true) {κ p : ℕ} {inv : Bool}
    (hfnd : r.passFound (e k).val = some (κ, p, inv)) :
    ∃ w ∈ r.vertexTrees, w.2.cornerCrossing (st.cname k) = some (κ, p, inv) ∧ p < r.program.length ∧
      ∃ u ∈ st.verts, u.tree.items = (w.2.toCTree r.program nm).items := by
  obtain ⟨w, hw, hcc, -, hp⟩ := passFound_spec hS hfnd
  have hcn : r.passCn (e k).val = st.cname k := (hD.2.1.2.2.2.2.1 k hb).symm
  rw [hcn] at hcc
  obtain ⟨vs, hvp, hvf⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨u, hu₀, -, hM⟩ := forall₂_mem_right_ex hvf hw
  exact ⟨w, hw, hcc, hp, u, hvp.subset hu₀, hM.1.1⟩

omit hD hu in
theorem face_facts {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    f.1.Nodup ∧ (∀ i ∈ f.1, i < r.graph.count) ∧ f.2.1.length = f.1.length :=
  ⟨(List.nodup_flatMap.mp hS.facesNodup.1).1 f hf, hS.facesNodup.2.1 f hf, hS.facesNodup.2.2 f hf⟩

/-- **The near side of the crossing above the corner leaf of `k` ends the entry of `L (L k)`.** -/
theorem spot_near {k : Dt} (hb : st.black k = true) {κ p : ℕ} {inv : Bool}
    (hfnd : r.passFound (e k).val = some (κ, p, inv)) :
    ∃ f ∈ r.faces, r.passB (e k).val ∈ f.1 ∧ ∃ l, faceItems f (r.passB (e k).val) = l ++ [⟨κ, some false, p⟩] := by
  obtain ⟨w, hw, hcc, hp, u, hu₁, hit⟩ := spot_crossing hD hu hS hb hfnd
  have hwp : r.program.word p ≠ [] := hS.wordsNonempty p hp
  have hpos : 0 < (crossWord r.program p inv).length := by
    rw [length_crossWord]; exact List.length_pos_of_ne_nil hwp
  obtain ⟨hnearS, -⟩ := corner_sides hu hu₁ hb hit hcc hpos
  have hbcol : st.C.faceColour (st.S.left (st.S.left k)) = false := by
    have : st.black (st.S.left k) = false := by rw [black_left, hb]; rfl
    exact this
  obtain ⟨f, hf, hbf, dsf, R, rd, hm, hc⟩ := spot_faceMatch hD hu hbcol
  have hpB : r.passB (e k).val = (e (st.S.left (st.S.left k))).val := by
    unfold Record.passB; rw [spot_L hD, spot_L hD]
  obtain ⟨hnd, hlt, hlen⟩ := face_facts hS hf
  rw [hpB]
  refine ⟨f, hf, hbf, ?_⟩
  have hent := faceMatch_entry e hm hc hnd hlt hlen hbf
  have hL : readingLegs r.program nm (faceItems f (e (st.S.left (st.S.left k))).val) =
      st.deco.fringeLegs (st.S.right (st.S.left (st.S.left k))) ++ itemLegs (st.seg (st.S.left k)) := by
    have h := congrArg itemLegs hent
    rw [itemLegs_map_inl, itemLegs_entry] at h
    rw [← h]
    show st.deco.fringeLegs (st.S.right (st.S.left (st.S.left k))) ++
      itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ (st.S.left (st.S.left k))))) = _
    rw [spot_right_facePerm_inv]
    simp
  have hseg := itemLegs_of_getLast hnearS
  have hne : itemLegs (st.seg (st.S.left k)) ≠ [] := by
    intro h; rw [h] at hseg; simp at hseg
  have hlast : (readingLegs r.program nm (faceItems f (e (st.S.left (st.S.left k))).val)).getLast? =
      some ((names nm κ nearSide 0 (crossWord r.program p inv).length).getLast?.getD 0) := by
    rw [hL, List.getLast?_append_of_ne_nil _ hne, hseg]
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  have hwr : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨-, hnear, -⟩ := RTree.cornerCrossing_items r.program nm _ w.2 hcc
  have hg : (⟨κ, some false, p⟩ : RItem) ∈ r.treeItems := List.mem_flatMap.mpr ⟨w.2, hwr, hnear⟩
  have hn : (names nm κ nearSide 0 (crossWord r.program p inv).length).getLast?.getD 0 ∈
      (⟨κ, some false, p⟩ : RItem).legs r.program nm := by
    have hne' : names nm κ nearSide 0 (crossWord r.program p inv).length ≠ [] := by
      intro h; have := length_names nm κ nearSide 0 (crossWord r.program p inv).length
      rw [h] at this; simp at this; omega
    obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne')
    rw [hm']
    have hmem := List.mem_of_getLast? hm'
    simp only [Option.getD_some]
    show m ∈ names nm κ nearSide 0 (r.program.word p).length
    rw [← length_crossWord r.program p inv]
    exact hmem
  have hl : ∀ it ∈ faceItems f (e (st.S.left (st.S.left k))).val, it ∈ r.treeItems := fun it h =>
    hS.itemsOfTrees it (mem_allItems hf hbf hnd hlen h)
  exact last_of_legs r.program nm hTnd hTL (fun it h => (hTw it h).2) hl hg hn hlast

/-- **The far side of the crossing above the corner leaf of `k` follows the items of the stretch of `R k` in the
entry of `k`.** -/
theorem spot_far {k : Dt} (hb : st.black k = true) {κ p : ℕ} {inv : Bool}
    (hfnd : r.passFound (e k).val = some (κ, p, inv)) :
    ∃ f ∈ r.faces, (e k).val ∈ f.1 ∧ ∃ l, (faceItems f (e k).val).drop (r.passNR (e k).val) = ⟨κ, some true, p⟩ :: l := by
  obtain ⟨w, hw, hcc, hp, u, hu₁, hit⟩ := spot_crossing hD hu hS hb hfnd
  have hwp : r.program.word p ≠ [] := hS.wordsNonempty p hp
  have hpos : 0 < (crossWord r.program p inv).length := by
    rw [length_crossWord]; exact List.length_pos_of_ne_nil hwp
  obtain ⟨-, hfarS⟩ := corner_sides hu hu₁ hb hit hcc hpos
  obtain ⟨f, hf, hkf, dsf, R, rd, hm, hc⟩ := spot_faceMatch hD hu (black_dart_white hb)
  obtain ⟨hnd, hlt, hlen⟩ := face_facts hS hf
  refine ⟨f, hf, hkf, ?_⟩
  have hent := faceMatch_entry e hm hc hnd hlt hlen hkf
  have hL : readingLegs r.program nm (faceItems f (e k).val) =
      st.deco.fringeLegs (st.S.right k) ++ itemLegs (st.seg (st.S.left⁻¹ k)) := by
    have h := congrArg itemLegs hent
    rw [itemLegs_map_inl, itemLegs_entry] at h
    rw [← h]
    show st.deco.fringeLegs (st.S.right k) ++ itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ k))) = _
    rw [spot_right_facePerm_inv]
  obtain ⟨t, ht⟩ := stretch_prefix hS hf hkf
  have hfit : ∀ g ∈ r.stretchOf (e (st.S.right k)).val, g.2.ReadoutsFit r.program := fun g hg =>
    hS.fit _ (stretchOf_trees _ g hg)
  have hR : readingLegs r.program nm (r.stretchItems (r.graph.R (e k).val)) = st.deco.fringeLegs (st.S.right k) := by
    rw [spot_R hD]
    show readingLegs r.program nm (intervalItems (r.stretchOf (e (st.S.right k)).val)) = _
    rw [readingLegs_intervalItems r.program nm _ hfit]
    exact (fringeLegs_of_matches r.program nm (hD.2.1.2.2.2.2.2.2.1 (st.S.right k))).symm
  have hLt : readingLegs r.program nm t = itemLegs (st.seg (st.S.left⁻¹ k)) := by
    rw [← ht] at hL
    unfold readingLegs at hL hR ⊢
    rw [List.flatMap_append] at hL
    rw [hR] at hL
    exact List.append_cancel_left hL
  have hdrop : (faceItems f (e k).val).drop (r.passNR (e k).val) = t := by
    rw [← ht]
    exact List.drop_left
  rw [hdrop]
  obtain ⟨rest, hrest⟩ := itemLegs_of_head hfarS
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  have hwr : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨-, -, hfar⟩ := RTree.cornerCrossing_items r.program nm _ w.2 hcc
  have hg : (⟨κ, some true, p⟩ : RItem) ∈ r.treeItems := List.mem_flatMap.mpr ⟨w.2, hwr, hfar⟩
  have hl : ∀ it ∈ t, it ∈ r.treeItems := fun it h =>
    hS.itemsOfTrees it (mem_allItems hf hkf hnd hlen (by rw [← ht]; exact List.mem_append_right _ h))
  have hhd : (names nm κ farSide 0 (crossWord r.program p inv).length).head?.getD 0 = nm κ farSide 0 := by
    obtain ⟨m, hm'⟩ : ∃ m, (crossWord r.program p inv).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hm']
    simp [names, List.range_succ_eq_map]
  have hLg : readingLegs r.program nm t = nm (⟨κ, some true, p⟩ : RItem).key (⟨κ, some true, p⟩ : RItem).sideCode 0 ::
      rest := by
    rw [hLt, hrest, hhd]; rfl
  obtain ⟨l', hl'⟩ := head_of_legs r.program nm hTnd hTL (fun it h => (hTw it h).2) hl hg hLg
  exact ⟨l', hl'⟩

/-- **The place of the pass read off the state**: every fact of `PassSpot` but the listing of the face of `R (L k)`
and `L (L k)`, which is the listing of the record. -/
theorem passSpot_of_state {k : Dt} (hb : st.black k = true) (hne : st.S.right k ≠ st.S.left k)
    (hfr : ∀ f ∈ st.fringes (st.S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = st.legWord f.2.legs)
    (hw : intervalWord Kt (st.fringes (st.S.left k)) ≠ []) {v : VRec Dt} (hv : v ∈ st.verts)
    (hl : st.cname k ∈ v.tree.leaves)
    (hface : ∃ f ∈ r.faces, ∃ pre post : List ℕ, f.1 = pre ++ r.passA (e k).val :: r.passB (e k).val :: post) :
    PassSpot r (e k).val := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := spot_code hD hb hne
  exact { k_lt := h₁, lk_lt := h₂, R_inv := h₃, Rk_ne := h₄, shaded_Rk := h₅, shaded_Lk := h₆, a_ne := h₇
          pieces_ne := spot_pieces_ne hD hS hfr hw
          corner_once := fun _ => spot_corner_once hD hu.leaves_nodup hb hv hl
          face_k := spot_face hD hu (black_dart_white hb)
          face_a := hface
          near := fun _ _ _ h => spot_near hD hu hS hb h
          far := fun _ _ _ h => spot_far hD hu hS hb h }

end Sides

end SymPlGH.Paper.Section14Record

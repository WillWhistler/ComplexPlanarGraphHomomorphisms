module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafApplies
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesShape

/-!
# What the shaded doubled leaf reads off a record of the run (Lemma 14.9(b), proof of Lemma 14.23)

A record that describes an unmarked open state, at a dart where the shaded doubled leaf applies, has the shape that
the record operation reads (`SLShape`): the two ends `x`, `y` of the bigon (one of them the leaf) have distinct
vertex trees; the corners after which the trees are re-rooted are corner leaves unless they are roots; the hanging
trees of the bigon have no corner leaf and are in normal form; the stretches on the four removed darts are those of
the two edges of the bigon; and an end of degree two (the leaf, or both ends in the final digon) is recorded from its
corner in the bigon, its only black corner, and its tree has no corner leaf (`slShape_of_denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **What the shaded doubled leaf reads off the record** at the dart `d`. -/
structure SLShape (r : Record) (d : ℕ) : Prop where
  ix_lt : (r.sbParts d).ix < r.vertexTrees.length
  iy_lt : (r.sbParts d).iy < r.vertexTrees.length
  ix_ne : (r.sbParts d).ix ≠ (r.sbParts d).iy
  rootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
    r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
      (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames
  rootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
    r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
      (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames
  hangFree : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, g.2.corners = 0
  hangNormal : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, g.2.Normal
  removed : ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).Perm
    ((r.sbParts d).J ++ (r.sbParts d).I)
  closedX : r.graph.slClosedX d = true →
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) ∧
      (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.corners = 0
  closedY : r.graph.slClosedY d = true →
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) ∧
      (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.corners = 0

section Translate

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A vertex record whose darts other than the root are white has a tree without corner leaves.** -/
theorem sl_leaves_nil {st : OState Dt} (hu : UInv Kt letters decs PM st) {v : VRec Dt} (hv : v ∈ st.verts)
    (hds : ∀ y ∈ v.ds, st.black y = false) : v.tree.leaves = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
  rw [CTree.leaves_eq_items, hu.items v hv, List.mem_filterMap] at hk
  obtain ⟨a, ha, hka⟩ := hk
  obtain ⟨y, hy, ha⟩ : ∃ y ∈ v.ds, a ∈ st.cornerItems y := by simpa using ha
  unfold OState.cornerItems at ha
  rw [_root_.if_neg (by rw [hds y hy]; decide)] at ha
  obtain ⟨n, rfl⟩ := hu.seg_legs y (hds y hy) a ha
  simp at hka

/-- **The bigon of a shaded doubled leaf**: the dart numbered `sbE₁ d` is the dart of the bigon at its end on the
shore `L`, the bigon is a face of two darts in a black face, and the dart numbered `d` is the tip of the leaf. -/
theorem sl_bigon_of_applies {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} (ha : Applies r .shadedLeaf d) :
    ∃ y y₁, LeafAt st.S st.OuterP (fun _ => False) y ∧ (e y).val = d ∧
      TwoDartCycle (facePerm st.S) y₁ ∧ st.C.faceColour y₁ = true ∧ st.C.shore y₁ = false ∧
      (e y₁).val = r.graph.sbE₁ d ∧ ¬ st.OuterP y₁ ∧
      ((st.C.shore y = false ∧ y₁ = y) ∨ (st.C.shore y = true ∧ y₁ = facePerm st.S y)) := by
  obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, hS, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, -⟩, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hfy : facePerm st.S y = st.S.right (st.S.left y) := hy.2.2.1
  have hff : facePerm st.S (facePerm st.S y) = y := by
    rw [hfy]
    show st.S.left (st.S.right (st.S.right (st.S.left y))) = y
    rw [st.C.pairInvolutive]
    exact hy.1.second_to_first
  have hne : facePerm st.S y ≠ y := by
    intro h
    have := congrArg st.C.shore h
    rw [hfy, st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hs : st.C.shore y <;> simp [hs] at this
  have two : TwoDartCycle (facePerm st.S) y := ⟨hne.symm, rfl, hff⟩
  have hshf : st.C.shore (facePerm st.S y) = !st.C.shore y := by
    rw [hfy, st.C.shoreAcrossEdge, st.C.shoreAtVertex]
  have hout : ¬ st.OuterP y := hy.2.2.2
  have hcyc := uinv_outer_cycle hu hp
  by_cases hs : st.C.shore y = false
  · refine ⟨y, y, hy, hyd, two, hcol, hs, ?_, hout, .inl ⟨hs, rfl⟩⟩
    rw [hyd, DartCode.sbE₁, if_neg (by rw [← hyd, ← hS, hs]; decide)]
  · have hs' : st.C.shore y = true := by simpa using hs
    refine ⟨y, facePerm st.S y, hy, hyd, two.next, by rw [st.C.colourAtFace]; exact hcol, by rw [hshf, hs']; rfl,
      ?_, ?_, .inr ⟨hs', rfl⟩⟩
    · rw [hF, hyd, DartCode.sbE₁, if_pos (by rw [← hyd, ← hS, hs'])]
    · rintro ⟨L, hL', hzL⟩
      apply hout
      refine ⟨L, hL', ?_⟩
      rw [hp] at hL'
      simp only [facePieces, List.mem_singleton] at hL'
      subst hL'
      rw [← hff]
      exact hcyc.apply_mem hzL

/-- At a vertex of degree two, every dart on the cycle of a dart is the dart or the next one. -/
theorem sl_sameCycle_two {st : OState Dt} {a z : Dt} (h2 : st.S.left (st.S.left a) = a)
    (h : st.S.left.SameCycle a z) : z = a ∨ z = st.S.left a := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  subst hk
  clear h
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    · exact .inr rfl
    · exact .inl h2

/-- **An end of degree two of the bigon** is recorded from its corner in the bigon and has no corner leaf. -/
theorem sl_closed_end {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {a P : Dt} (ha : st.C.faceColour a = true)
    (h2 : st.S.left (st.S.left a) = a) (hLP : st.S.left P = a) {i : ℕ}
    (hi : ∃ v ∈ st.verts, a ∈ v.root :: v.ds ∧ (e v.root).val = (r.vertexTrees.getD i (0, .equality .nil)).1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.vertexTrees.getD i (0, .equality .nil)).2.toCTree r.program nm)) :
    (r.vertexTrees.getD i (0, .equality .nil)).1 = (e P).val ∧ (r.vertexTrees.getD i (0, .equality .nil)).2.corners = 0 := by
  obtain ⟨v, hv, hav, hr, hM⟩ := hi
  have hPa : P = st.S.left a := st.S.left.injective (by rw [hLP, h2])
  have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hmem : ∀ z ∈ v.root :: v.ds, z = a ∨ z = st.S.left a := fun z hz =>
    sl_sameCycle_two h2 (Equiv.Perm.sameCycle_inv.mp (hcyc.sameCycle_of_mem hav hz))
  have hba : st.black a = false := by
    unfold OState.black
    rw [st.C.colour_at_next_vertex, ha]; rfl
  have hroot_black : st.black v.root = true := hu.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hroot : v.root = P := by
    rcases hmem v.root List.mem_cons_self with h | h
    · rw [h, hba] at hroot_black; exact absurd hroot_black (by decide)
    · rw [h, hPa]
  refine ⟨by rw [← hr, hroot], ?_⟩
  have hds : ∀ z ∈ v.ds, st.black z = false := by
    intro z hz
    have hzr : z ≠ v.root := fun h => (List.nodup_cons.mp hcyc.nodup).1 (h ▸ hz)
    rcases hmem z (List.mem_cons_of_mem _ hz) with h | h
    · rw [h]; exact hba
    · exact absurd (h.trans (hPa.symm.trans hroot.symm)) hzr
  rw [RTree.corners_eq_length, ← RTree.leaves_toCTree r.program nm, ← hM.1.leaves, sl_leaves_nil hu hv hds]
  rfl

end Translate

/-! ## The shape -/

section Shape

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **What the shaded doubled leaf reads off a record that describes an unmarked state**, at a dart where it
applies. -/
theorem slShape_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedLeaf d) : SLShape r d := by
  obtain ⟨y, y₁, hy, hyd, two, hcol, -, he₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, hS, hC, hN, -, hFr, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  set y₂ := facePerm st.S y₁ with hy₂
  have he₂ : (e y₂).val = r.graph.sbE₂ d := by rw [hy₂, hF, he₁]; rfl
  have hyy : facePerm st.S y₂ = y₁ := two.second_to_first
  set P := st.S.right y₂ with hP
  set Q := st.S.right y₁ with hQ
  have heP : (e P).val = r.graph.sbP d := by rw [hP, hR, he₂]; rfl
  have heQ : (e Q).val = r.graph.sbQ d := by rw [hQ, hR, he₁]; rfl
  have hLP : st.S.left P = y₁ := hyy
  have h_lq : st.S.left Q = y₂ := rfl
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  set zx := st.S.left⁻¹ (st.S.left⁻¹ P) with hzx
  set zy := st.S.left⁻¹ (st.S.left⁻¹ Q) with hzy
  have hezx : (e zx).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by rw [← heP, hLinv, hLinv]
  have hezy : (e zy).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by rw [← heQ, hLinv, hLinv]
  have hcol₂ : st.C.faceColour y₂ = true := by rw [hy₂, st.C.colourAtFace]; exact hcol
  have hbP : st.black P = true := by unfold OState.black; rw [hLP]; exact hcol
  have hbQ : st.black Q = true := by unfold OState.black; rw [h_lq]; exact hcol₂
  have hwhite : ∀ z, st.black z = true → st.black (st.S.left⁻¹ (st.S.left⁻¹ z)) = true := by
    intro z hz
    unfold OState.black at hz ⊢
    rw [show st.S.left (st.S.left⁻¹ (st.S.left⁻¹ z)) = st.S.left⁻¹ z by simp]
    have h1 := st.C.colour_at_next_vertex (st.S.left⁻¹ z)
    rw [show st.S.left (st.S.left⁻¹ z) = z by simp] at h1
    rw [st.C.colour_at_next_vertex z, h1] at hz
    simpa using hz
  have hbzx : st.black zx = true := hwhite P hbP
  have hbzy : st.black zy = true := hwhite Q hbQ
  obtain ⟨hix, vx, hvx, hy₁vx, hrx, hMx⟩ := sb_findIdx_spec hd hu y₁
  obtain ⟨hiy, vy, hvy, hy₂vy, hry, hMy⟩ := sb_findIdx_spec hd hu y₂
  have hixe : (r.sbParts d).ix =
      r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y₁))) := by
    show r.vertexTrees.findIdx _ = _
    rw [he₁]
  have hiye : (r.sbParts d).iy =
      r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y₂))) := by
    show r.vertexTrees.findIdx _ = _
    rw [he₂]
  rw [← hixe] at hix hrx hMx
  rw [← hiye] at hiy hry hMy
  have hcycx : IsCycleList st.S.left⁻¹ (vx.root :: vx.ds) :=
    hu.records.vertCycle (vx.root, vx.ds) (List.mem_map.mpr ⟨vx, hvx, rfl⟩)
  have hcycy : IsCycleList st.S.left⁻¹ (vy.root :: vy.ds) :=
    hu.records.vertCycle (vy.root, vy.ds) (List.mem_map.mpr ⟨vy, hvy, rfl⟩)
  have memx : ∀ z, st.S.left.SameCycle y₁ z → z ∈ vx.root :: vx.ds := fun z hz =>
    hcycx.mem_of_sameCycle hy₁vx (Equiv.Perm.sameCycle_inv.mpr hz)
  have memy : ∀ z, st.S.left.SameCycle y₂ z → z ∈ vy.root :: vy.ds := fun z hz =>
    hcycy.mem_of_sameCycle hy₂vy (Equiv.Perm.sameCycle_inv.mpr hz)
  have sPx : st.S.left.SameCycle y₁ P := ⟨-1, by rw [← hLP]; simp⟩
  have sQy : st.S.left.SameCycle y₂ Q := ⟨-1, by rw [← h_lq]; simp⟩
  have s1 : ∀ z, st.S.left.SameCycle z (st.S.left⁻¹ z) := fun z => ⟨-1, by simp [zpow_neg]⟩
  have sZx : st.S.left.SameCycle y₁ zx := (sPx.trans (s1 _)).trans (s1 _)
  have sZy : st.S.left.SameCycle y₂ zy := (sQy.trans (s1 _)).trans (s1 _)
  have hleafx : ∀ w, st.black w = true → st.S.left.SameCycle y₁ w →
      (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames.count (r.graph.sbCname (e w).val) =
        if w = vx.root then 0 else 1 := by
    intro w hw hs
    rw [← RTree.leaves_toCTree r.program nm, ← hMx.1.leaves]
    unfold DartCode.sbCname
    rw [← hN w hw]
    exact sb_leaves_count hu hvx hw (memx w hs)
  have hleafy : ∀ w, st.black w = true → st.S.left.SameCycle y₂ w →
      (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames.count (r.graph.sbCname (e w).val) =
        if w = vy.root then 0 else 1 := by
    intro w hw hs
    rw [← RTree.leaves_toCTree r.program nm, ← hMy.1.leaves]
    unfold DartCode.sbCname
    rw [← hN w hw]
    exact sb_leaves_count hu hvy hw (memy w hs)
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hrootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames := by
    intro hne
    have hne' : zx ≠ vx.root := fun h => hne (by rw [← hrx, ← hezx, h])
    have := hleafx zx hbzx sZx
    rw [_root_.if_neg hne', hezx] at this
    exact List.count_pos_iff.mp (by omega)
  have hrootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames := by
    intro hne
    have hne' : zy ≠ vy.root := fun h => hne (by rw [← hry, ← hezy, h])
    have := hleafy zy hbzy sZy
    rw [_root_.if_neg hne', hezy] at this
    exact List.count_pos_iff.mp (by omega)
  -- the degrees of the two ends
  have hside : r.graph.slSide d = st.C.shore y := by
    unfold DartCode.slSide; rw [← hyd, hS]
  have hfinal : r.graph.slFinal d = true → st.S.left (st.S.left (st.S.right y)) = st.S.right y := by
    intro h
    unfold DartCode.slFinal at h
    have h' : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := of_decide_eq_true h
    apply hinj
    show (e (st.S.left (st.S.left (st.S.right y)))).val = (e (st.S.right y)).val
    rw [hL, hL, hR, hyd]
    exact h'
  have hleafdeg : st.S.left (st.S.left y) = y := hy.1.second_to_first
  have hfy : facePerm st.S y = st.S.right (st.S.left y) := hy.2.2.1
  have hfy' : facePerm st.S y = st.S.left (st.S.right y) := rfl
  have hdegX : r.graph.slClosedX d = true → st.S.left (st.S.left y₁) = y₁ := by
    intro h
    unfold DartCode.slClosedX at h
    rcases hcase with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · exact hleafdeg
    · rw [hside, hs] at h
      have hfin := hfinal (by simpa using h)
      rw [hfy']; rw [hfin]
  have hdegY : r.graph.slClosedY d = true → st.S.left (st.S.left y₂) = y₂ := by
    intro h
    unfold DartCode.slClosedY at h
    rcases hcase with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · rw [hside, hs] at h
      have hfin := hfinal (by simpa using h)
      rw [hy₂, hfy']; rw [hfin]
    · show st.S.left (st.S.left (facePerm st.S (facePerm st.S y))) = facePerm st.S (facePerm st.S y)
      have hff : facePerm st.S (facePerm st.S y) = y := by
        rw [hfy]
        show st.S.left (st.S.right (st.S.right (st.S.left y))) = y
        rw [st.C.pairInvolutive]; exact hleafdeg
      rw [hff]; exact hleafdeg
  -- record facts of the bigon
  have hdlt : d < r.graph.count := ha.1
  have hFd : r.graph.F d = (e (facePerm st.S y)).val := by rw [hF, hyd]
  have hFF : r.graph.F (r.graph.F d) = d := by
    rw [hFd, ← hF, ← hyd]
    congr 2
    rw [hfy]
    show st.S.left (st.S.right (st.S.right (st.S.left y))) = y
    rw [st.C.pairInvolutive]; exact hleafdeg
  have hFne : r.graph.F d ≠ d := by
    rw [hFd, ← hyd]
    intro h
    have h' := hinj _ _ h
    have := congrArg st.C.shore h'
    rw [hfy, st.C.shoreAcrossEdge, st.C.shoreAtVertex] at this
    cases hs : st.C.shore y <;> simp [hs] at this
  refine ⟨hix, hiy, ?_, hrootX, hrootY, ?_, ?_, ?_, ?_, ?_⟩
  · intro hxy
    have hroot : vx.root = vy.root := hinj _ _ (by rw [hrx, hry, hxy])
    have hv := uinv_vert_unique hu hvx hvy List.mem_cons_self (by rw [hroot]; exact List.mem_cons_self)
    subst hv
    have h₁ : st.S.left.SameCycle vx.root y₁ :=
      Equiv.Perm.sameCycle_inv.mp (hcycx.sameCycle_of_mem List.mem_cons_self hy₁vx)
    have h₂ : st.S.left.SameCycle vx.root y₂ :=
      Equiv.Perm.sameCycle_inv.mp (hcycx.sameCycle_of_mem List.mem_cons_self hy₂vy)
    have hs := shore_of_sameCycle_left (h₁.symm.trans h₂)
    rw [hy₂, st.C.shore_at_next_face] at hs
    cases h : st.C.shore y₁ <;> simp [h] at hs
  · intro g hg
    have hfree : ∀ y : Dt, ∀ g ∈ (r.stretches.lookup (e y).val).getD [], g.2.corners = 0 := by
      intro y g hg
      obtain ⟨f, hf, hR⟩ := exists_forall₂_left_of_mem (hFr y) g hg
      have h0 := (hu.fringe_ok y f hf).1
      rw [RTree.corners_eq_length, ← RTree.leaves_toCTree r.program nm, ← hR.2.1.leaves, h0]
      rfl
    rcases List.mem_append.mp hg with hg | hg
    · have : (r.sbParts d).J = (r.stretches.lookup (e y₂).val).getD [] := by rw [he₂]; rfl
      rw [this] at hg; exact hfree y₂ g hg
    · have : (r.sbParts d).I = (r.stretches.lookup (e y₁).val).getD [] := by rw [he₁]; rfl
      rw [this] at hg; exact hfree y₁ g hg
  · intro g hg
    have hnorm : ∀ i : ℕ, ∀ g ∈ (r.stretches.lookup i).getD [], g.2.Normal := by
      intro i g hg
      cases hl : r.stretches.lookup i with
      | none => rw [hl] at hg; simp at hg
      | some l =>
        rw [hl] at hg
        exact hrun.normal.2 _ (mem_of_lookup' hl) g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hnorm _ g hg
    · exact hnorm _ g hg
  · have hne : r.graph.sbE₁ d ≠ r.graph.sbE₂ d := by
      rw [← he₁, ← he₂]
      intro h
      exact two.1 (hinj _ _ h)
    refine filter_flatMap_perm_two (ubKeep r.graph d) hne r.stretches hrun.stretchesKeyed.1 fun s hs => ?_
    have hsh := hrun.stretchesShaded s hs
    have hpair : ({r.graph.sbE₁ d, r.graph.sbE₂ d} : Set ℕ) = {d, r.graph.F d} := by
      unfold DartCode.sbE₂ DartCode.sbE₁
      split
      · rw [hFF]; exact Set.pair_comm _ _
      · rfl
    have hRw : ∀ z : Dt, r.graph.shaded.getD (r.graph.R (e z).val) false = !(st.C.faceColour z) := by
      intro z
      show r.graph.shaded.getD (r.graph.right.getD (e z) 0) false = _
      rw [← hR, ← hC, st.C.colourAcrossEdge]
    have hcolset : ∀ z : Dt, (e z).val = r.graph.sbE₁ d ∨ (e z).val = r.graph.sbE₂ d →
        st.C.faceColour z = true := by
      intro z hz
      rcases hz with hz | hz
      · rw [← he₁] at hz; rw [hinj _ _ hz]; exact hcol
      · rw [← he₂] at hz; rw [hinj _ _ hz]; exact hcol₂
    have hdset : d = r.graph.sbE₁ d ∨ d = r.graph.sbE₂ d := by
      have : d ∈ ({r.graph.sbE₁ d, r.graph.sbE₂ d} : Set ℕ) := by rw [hpair]; simp
      simpa using this
    have hFset : r.graph.F d = r.graph.sbE₁ d ∨ r.graph.F d = r.graph.sbE₂ d := by
      have : r.graph.F d ∈ ({r.graph.sbE₁ d, r.graph.sbE₂ d} : Set ℕ) := by rw [hpair]; simp
      simpa using this
    have hRd : s.1 ≠ r.graph.R d := by
      intro h
      rw [h, ← hyd, hRw, hcolset y (by rw [hyd]; exact hdset)] at hsh
      exact Bool.false_ne_true hsh
    have hRFd : s.1 ≠ r.graph.R (r.graph.F d) := by
      intro h
      rw [h, hFd, hRw, hcolset _ (by rw [← hFd]; exact hFset)] at hsh
      exact Bool.false_ne_true hsh
    rw [Bool.eq_false_iff, ne_eq, ubKeep_iff]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      apply h
      refine ⟨fun h' => ?_, fun h' => ?_, hRd, hRFd⟩
      · rcases hdset with h₁ | h₁ <;> [exact hc.1 (h'.trans h₁); exact hc.2 (h'.trans h₁)]
      · rcases hFset with h₁ | h₁ <;> [exact hc.1 (h'.trans h₁); exact hc.2 (h'.trans h₁)]
    · rintro (h | h) ⟨h₁, h₂, -, -⟩
      · rcases hdset with h' | h' <;> rcases hFset with h'' | h''
        all_goals first
          | exact h₁ (h.trans h'.symm)
          | exact h₂ (h.trans h''.symm)
          | (exact absurd (h'.trans h''.symm) (fun e => hFne (e.symm)))
      · rcases hdset with h' | h' <;> rcases hFset with h'' | h''
        all_goals first
          | exact h₁ (h.trans h'.symm)
          | exact h₂ (h.trans h''.symm)
          | (exact absurd (h'.trans h''.symm) (fun e => hFne (e.symm)))
  · intro h
    obtain ⟨h₁, h₂⟩ := sl_closed_end hd hu hcol (hdegX h) hLP ⟨vx, hvx, hy₁vx, hrx, hMx⟩
    refine ⟨?_, h₂⟩
    rw [h₁, ← hezx]
    congr 2
    have h2 := hdegX h
    have hPa : P = st.S.left y₁ := st.S.left.injective (by rw [hLP, h2])
    rw [hzx, hPa, show st.S.left⁻¹ (st.S.left y₁) = y₁ by simp]
    apply st.S.left.injective
    simp [h2]
  · intro h
    obtain ⟨h₁, h₂⟩ := sl_closed_end hd hu hcol₂ (hdegY h) h_lq ⟨vy, hvy, hy₂vy, hry, hMy⟩
    refine ⟨?_, h₂⟩
    rw [h₁, ← hezy]
    congr 2
    have h2 := hdegY h
    have hQa : Q = st.S.left y₂ := st.S.left.injective (by rw [h_lq, h2])
    rw [hzy, hQa, show st.S.left⁻¹ (st.S.left y₂) = y₂ by simp]
    apply st.S.left.injective
    simp [h2]

end Shape

end SymPlGH.Paper.Section14Record

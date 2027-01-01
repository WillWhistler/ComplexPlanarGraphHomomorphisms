module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesShape

/-!
# The graft corner of an end of degree at least four (Lemma 14.9, proof of Lemma 14.23)

At an end of a shaded bigon of degree at least four (the corner two steps back from the graft corner is another
corner), the tree of the end, re-rooted at that corner, has the graft corner exactly once among its corner leaves
(`sb_rerooted_count`, `sb_cornerP_of_deg`, `sb_cornerQ_of_deg`). The shaded bigon has this at both ends; the shaded
doubled leaf at its hub.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A black corner of a vertex, re-rooted at the black corner two steps back**, when that is another corner: the
re-rooted tree of the vertex has the first corner exactly once among its corner leaves. -/
theorem sb_rerooted_count {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (y z : Dt) (hz : st.black z = true)
    (hsz : st.S.left.SameCycle y z) (hzr : st.black (st.S.left⁻¹ (st.S.left⁻¹ z)) = true)
    (hne : st.S.left⁻¹ (st.S.left⁻¹ z) ≠ z) :
    (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.vertexTrees.findIdx
        fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y))) (0, .equality .nil))
      (e (st.S.left⁻¹ (st.S.left⁻¹ z))).val).1.2.cornerNames.count (r.graph.sbCname (e z).val) = 1 := by
  set zr := st.S.left⁻¹ (st.S.left⁻¹ z) with hzrd
  obtain ⟨-, v, hv, hyv, hr, hM⟩ := sb_findIdx_spec hd hu y
  have hd' := hd
  obtain ⟨-, ⟨-, -, -, -, hN, -⟩, -⟩ := hd'
  have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have mem : ∀ w, st.S.left.SameCycle y w → w ∈ v.root :: v.ds := fun w hw =>
    hcyc.mem_of_sameCycle hyv (Equiv.Perm.sameCycle_inv.mpr hw)
  have s1 : ∀ w, st.S.left.SameCycle w (st.S.left⁻¹ w) := fun w => ⟨-1, by simp [zpow_neg]⟩
  have szr : st.S.left.SameCycle y zr := (hsz.trans (s1 _)).trans (s1 _)
  have hbr : st.black v.root = true := hu.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  set i := r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y))
  have hleaf : ∀ w, st.black w = true → st.S.left.SameCycle y w →
      (r.vertexTrees.getD i (0, .equality .nil)).2.cornerNames.count (r.graph.sbCname (e w).val) =
        if w = v.root then 0 else 1 := by
    intro w hw hs
    rw [← RTree.leaves_toCTree r.program nm, ← hM.1.leaves]
    unfold DartCode.sbCname
    rw [← hN w hw]
    exact sb_leaves_count hu hv hw (mem w hs)
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hcn : ∀ a b : Dt, st.black a = true → st.black b = true →
      r.graph.sbCname (e a).val = r.graph.sbCname (e b).val → a = b := by
    intro a b ha hb h
    unfold DartCode.sbCname at h
    rw [← hN a ha, ← hN b hb] at h
    exact hu.cname_inj a b ha hb h
  have hroot : (r.vertexTrees.getD i (0, .equality .nil)).1 ≠ (e zr).val →
      r.graph.sbCname (e zr).val ∈ (r.vertexTrees.getD i (0, .equality .nil)).2.cornerNames := by
    intro hne'
    have hne'' : zr ≠ v.root := fun h => hne' (by rw [← hr, h])
    have := hleaf zr hzr szr
    rw [_root_.if_neg hne''] at this
    exact List.count_pos_iff.mp (by omega)
  refine sb_count_one r.graph r.sbKeyBound _ _ _ hroot (fun h => hne (hcn zr z hzr hz h)) ?_ ?_
  · rw [hleaf z hz hsz, ← hr]
    by_cases hwr : z = v.root
    · rw [_root_.if_pos hwr, _root_.if_pos (by rw [hwr])]
    · rw [_root_.if_neg hwr, _root_.if_neg (fun h => hwr (hcn z v.root hz hbr h.symm))]
  · intro h h'
    rw [← hr] at h h'
    have hvz : v.root = zr := hinj _ _ h
    rw [← hvz] at hne
    exact hne (hcn _ z hbr hz h')

theorem black_leftInv_two {st : OState Dt} {z : Dt} (hz : st.black z = true) :
    st.black (st.S.left⁻¹ (st.S.left⁻¹ z)) = true := by
  unfold OState.black at hz ⊢
  rw [show st.S.left (st.S.left⁻¹ (st.S.left⁻¹ z)) = st.S.left⁻¹ z by simp]
  have h1 := st.C.colour_at_next_vertex (st.S.left⁻¹ z)
  rw [show st.S.left (st.S.left⁻¹ z) = z by simp] at h1
  rw [st.C.colour_at_next_vertex z, h1] at hz
  simpa using hz

/-- **The graft corner `P_x` at the end `x` of degree at least four** is a corner leaf exactly once of the re-rooted
tree of `x`. -/
theorem sb_cornerP_of_deg {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} {y₁ : Dt}
    (two : TwoDartCycle (facePerm st.S) y₁) (hcol : st.C.faceColour y₁ = true)
    (he₁ : (e y₁).val = r.graph.sbE₁ d)
    (hdeg : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S y₁))) ≠ st.S.right (facePerm st.S y₁)) :
    (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1 := by
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  set P := st.S.right (facePerm st.S y₁) with hP
  have heP : (e P).val = r.graph.sbP d := by rw [hP, hR]; show _ = r.graph.R (r.graph.F _); rw [← he₁, ← hF]; rfl
  have hLP : st.S.left P = y₁ := two.second_to_first
  have hbP : st.black P = true := by unfold OState.black; rw [hLP]; exact hcol
  have hsP : st.S.left.SameCycle y₁ P := ⟨-1, by rw [← hLP]; simp⟩
  have h := sb_rerooted_count hd hu y₁ P hbP hsP (black_leftInv_two hbP) hdeg
  show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.vertexTrees.findIdx
    fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₁ d))) (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).1.2.cornerNames.count _ = 1
  rw [← he₁, ← heP, hLinv, hLinv]
  exact h

/-- **The graft corner `Q_y` at the end `y` of degree at least four** is a corner leaf exactly once of the re-rooted
tree of `y`. -/
theorem sb_cornerQ_of_deg {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} {y₁ : Dt}
    (hcol : st.C.faceColour y₁ = true) (he₁ : (e y₁).val = r.graph.sbE₁ d)
    (hdeg : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right y₁)) ≠ st.S.right y₁) :
    (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1 := by
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  set Q := st.S.right y₁ with hQ
  have heQ : (e Q).val = r.graph.sbQ d := by rw [hQ, hR]; show _ = r.graph.R _; rw [← he₁]; rfl
  have he₂ : (e (facePerm st.S y₁)).val = r.graph.sbE₂ d := by rw [hF, he₁]; rfl
  have h_lq : st.S.left Q = facePerm st.S y₁ := rfl
  have hcol₂ : st.C.faceColour (facePerm st.S y₁) = true := by rw [st.C.colourAtFace]; exact hcol
  have hbQ : st.black Q = true := by unfold OState.black; rw [h_lq]; exact hcol₂
  have hsQ : st.S.left.SameCycle (facePerm st.S y₁) Q := ⟨-1, by rw [← h_lq]; simp⟩
  have h := sb_rerooted_count hd hu (facePerm st.S y₁) Q hbQ hsQ (black_leftInv_two hbQ) hdeg
  show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.vertexTrees.findIdx
    fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₂ d))) (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).1.2.cornerNames.count _ = 1
  rw [← he₂, ← heQ, hLinv, hLinv]
  exact h

end SymPlGH.Paper.Section14Record

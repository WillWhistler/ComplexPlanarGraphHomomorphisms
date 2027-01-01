module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeFaces

/-!
# The unshaded bigon on records: the trees, stretches and darts the merge reads (Theorem 14.10)

For a record describing an unmarked state with the invariant, at the dart `d` of a white bigon `[d, φ d]`: the roots
of the vertex trees are distinct and those of the records of the state are among them (`mg_roots_nodup`,
`mg_root_mem`), the darts of the faces of the record are unshaded (`mg_face_white`), the stretches of the four darts of
the two edges of the bigon are empty (`mg_dropped`), and every face of the record other than the disk has only
surviving darts (`mg_kept`).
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

section Trees

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)

include hD hu in
/-- **The roots of the vertex trees of the record are distinct.** -/
theorem mg_roots_nodup : (r.vertexTrees.map Prod.fst).Nodup := by
  obtain ⟨vs, hp, hf⟩ := hD.2.1.2.2.2.2.2.1
  have key : ∀ (l : List (VRec Dt)) (m : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm)) l m →
      m.map Prod.fst = l.map fun v => (e v.root).val := by
    intro l m h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, h.1]
  rw [key vs r.vertexTrees hf]
  have h1 : (vs.map VRec.root).Nodup := (hp.map VRec.root).nodup_iff.mpr (roots_nodup_mg _ hu.records.vertNodup)
  have : (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val := by simp
  rw [this]
  exact h1.map fun a b h => e.injective (Fin.ext h)

include hD in
/-- **The root of a record of the state is the root of a vertex tree.** -/
theorem mg_root_mem {v : VRec Dt} (hv : v ∈ st.verts) : (e v.root).val ∈ r.vertexTrees.map Prod.fst := by
  obtain ⟨vs, hp, hf⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨w, hw, h, -⟩ := forall₂_right_of_mem_mg hf (hp.symm.subset hv)
  exact List.mem_map.mpr ⟨w, hw, h.symm⟩

include hD hu in
/-- **The darts of the faces of the record are unshaded.** -/
theorem mg_face_white {F : List ℕ × List (List RItem) × ℕ} (hF : F ∈ r.faces) {x : Dt} (hx : (e x).val ∈ F.1) :
    st.C.faceColour x = false := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, ws, hwp, hwf⟩, -⟩ := hD
  rw [hfaces] at hF
  rcases List.mem_cons.mp hF with rfl | hF
  · obtain ⟨-, j, -, hj, -⟩ := hfo
    have hxL : x ∈ ds₀ := by rw [hj, List.mem_rotate, mem_dartsOf]; exact hx
    exact (hu.records.outerCycle ds₀ (by rw [hp₀]; exact List.mem_singleton_self _)).2 x hxL
  · obtain ⟨w, hw, hfw⟩ := forall₂_right_of_mem_mg hwf hF
    obtain ⟨-, j, -, hj, -⟩ := hfw
    have hxL : x ∈ w.ds := by rw [hj, List.mem_rotate, mem_dartsOf]; exact hx
    exact (hu.records.whiteCycle w.ds (List.mem_map_of_mem (hwp.subset hw))).2 x hxL

include hD hS in
/-- **The stretches of the two edges of the bigon are empty**: the stretches lie on shaded darts, and the shaded
darts of the two edges carry no fringes. -/
theorem mg_dropped (d : Dt) (hdw : st.C.faceColour d = false) (hφw : st.C.faceColour (facePerm st.S d) = false)
    (fr₁ : st.fringes (st.S.right d) = []) (fr₂ : st.fringes (st.S.right (facePerm st.S d)) = []) :
    ∀ s ∈ r.stretches, ubKeep r.graph (e d).val s.1 = false → s.2 = [] := by
  intro s hs hk
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0 := hD.2.1.2.1
  have hC : ∀ x, st.C.faceColour x = r.graph.shaded.getD (e x) false := hD.2.1.2.2.2.1
  have hfr := hD.2.1.2.2.2.2.2.2.1
  have hsh := hS.stretchesShaded s hs
  have hlk := lookup_of_mem_mg hS.stretchesKeyed.1 hs
  have hF : r.graph.F (e d).val = (e (facePerm st.S d)).val := DartCode.F_enum e hL hR d
  have hRd : r.graph.R (e d).val = (e (st.S.right d)).val := (hR d).symm
  have hRF : r.graph.R (r.graph.F (e d).val) = (e (st.S.right (facePerm st.S d))).val := by
    rw [hF]; exact (hR _).symm
  have empty : ∀ x, st.fringes x = [] → (e x).val = s.1 → s.2 = [] := fun x hx hxs => by
    have h := hfr x
    rw [hx, hxs, hlk] at h
    exact List.forall₂_nil_left_iff.mp h
  have hk' : ¬ (s.1 ≠ (e d).val ∧ s.1 ≠ r.graph.F (e d).val ∧ s.1 ≠ r.graph.R (e d).val ∧
      s.1 ≠ r.graph.R (r.graph.F (e d).val)) := fun h => by
    rw [(ubKeep_iff _ _ _).mpr h] at hk; exact absurd hk (by decide)
  by_cases h₁ : s.1 = (e d).val
  · rw [h₁, ← hC, hdw] at hsh; exact absurd hsh (by decide)
  by_cases h₂ : s.1 = r.graph.F (e d).val
  · rw [h₂, hF, ← hC, hφw] at hsh; exact absurd hsh (by decide)
  by_cases h₃ : s.1 = r.graph.R (e d).val
  · exact empty _ fr₁ (by rw [h₃, hRd])
  by_cases h₄ : s.1 = r.graph.R (r.graph.F (e d).val)
  · exact empty _ fr₂ (by rw [h₄, hRF])
  exact absurd ⟨h₁, h₂, h₃, h₄⟩ hk'

include hD hu hS in
/-- **Every face of the record other than the disk has only surviving darts.** -/
theorem mg_kept (d : Dt) (hdw : st.C.faceColour d = false)
    (hRd : st.C.faceColour (st.S.right d) = true) (hRφ : st.C.faceColour (st.S.right (facePerm st.S d)) = true) :
    ∀ j (hj : j < r.faces.length), j ≠ r.faceIdx (e d).val → ∀ x ∈ (r.faces[j]'hj).1,
      ubKeep r.graph (e d).val x = true := by
  intro j hj hjD x hx
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0 := hD.2.1.2.1
  have hnd := hS.facesNodup.1
  have hFj : r.faces[j] ∈ r.faces := List.getElem_mem hj
  have hxlt : x < r.graph.count := hS.facesNodup.2.1 _ hFj x hx
  set y := e.symm ⟨x, hxlt⟩ with hy
  have hey : (e y).val = x := by simp [hy]
  have hyw : st.C.faceColour y = false := mg_face_white hD hu hFj (by rw [hey]; exact hx)
  obtain ⟨fD, hfD, hifD, dsD, RD, rdD, hmD, hcD⟩ := spot_faceMatch hD hu hdw
  obtain ⟨hDlt, hDget⟩ := faces_findIdx_getD (([], [], 0) : List ℕ × List (List RItem) × ℕ) r.faces hnd fD hfD _ hifD
  have hφD : (e (facePerm st.S d)).val ∈ fD.1 := by
    obtain ⟨-, k, -, hk, -⟩ := hmD
    have hd : d ∈ dsD := by rw [hk, List.mem_rotate, mem_dartsOf]; exact hifD
    have := hcD.apply_mem hd
    rw [hk, List.mem_rotate, mem_dartsOf] at this
    exact this
  have hfDidx : r.faces[r.faceIdx (e d).val]'hDlt = fD := by
    rw [← hDget]; exact (List.getD_eq_getElem _ _ hDlt).symm
  have notD : ∀ z ∈ fD.1, x ≠ z := fun z hz hxz => by
    apply hjD
    refine idx_eq_of_mem_mg hnd hj hDlt hx ?_
    rw [hfDidx, hxz]
    exact hz
  have hF : r.graph.F (e d).val = (e (facePerm st.S d)).val := DartCode.F_enum e hL hR d
  rw [ubKeep_iff]
  refine ⟨notD _ hifD, by rw [hF]; exact notD _ hφD, fun h => ?_, fun h => ?_⟩
  · have : y = st.S.right d := e.injective (Fin.ext (by rw [hey, h, hR]; rfl))
    rw [this, hRd] at hyw; exact absurd hyw (by decide)
  · have : y = st.S.right (facePerm st.S d) := e.injective (Fin.ext (by rw [hey, h, hF, hR]; rfl))
    rw [this, hRφ] at hyw; exact absurd hyw (by decide)

include hu in
/-- Two records of the state sharing a dart have the same root. -/
theorem rec_root_eq_of_mem {u v : VRec Dt} (hu₁ : u ∈ st.verts) (hv₁ : v ∈ st.verts) {z : Dt}
    (hzu : z ∈ u.root :: u.ds) (hzv : z ∈ v.root :: v.ds) : u.root = v.root := by
  have hnd : ((st.verts.map fun v => (v.root, v.ds)).map fun v => v.1 :: v.2).flatten.Nodup := by
    have h := hu.records.vertNodup
    have e2 : ∀ l : List (Dt × List Dt), l.flatMap (fun v => v.1 :: v.2) = (l.map fun v => v.1 :: v.2).flatten := by
      intro l; induction l <;> simp_all [List.flatMap_cons]
    rwa [e2] at h
  have h₁ : u.root :: u.ds ∈ (st.verts.map fun v => (v.root, v.ds)).map fun v => v.1 :: v.2 := by
    simp only [List.map_map]; exact List.mem_map.mpr ⟨u, hu₁, rfl⟩
  have h₂ : v.root :: v.ds ∈ (st.verts.map fun v => (v.root, v.ds)).map fun v => v.1 :: v.2 := by
    simp only [List.map_map]; exact List.mem_map.mpr ⟨v, hv₁, rfl⟩
  have := eq_of_mem_of_flatten_nodup hnd h₁ h₂ hzu hzv
  exact (List.cons.inj this).1

include hD hu in
/-- **The surviving darts of `P` and `Q` survive in the code, and every other vertex root survives and is neither of
them.** -/
theorem mg_roots_kept (d : Dt) {vx vy : VRec Dt} (hvx : vx ∈ st.verts) (hvy : vy ∈ st.verts) (hxr : vx.root = d)
    {dsX dsY : List Dt} (hxd : vx.ds = st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: dsX)
    (hyr : vy.root = facePerm st.S d) (hyd : vy.ds = st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsY)
    (hφr : st.S.right (facePerm st.S d) = st.S.left⁻¹ d) (hne : facePerm st.S d ≠ d) :
    ubKeep r.graph (e d).val (r.graph.mgKz (e d).val) = true ∧ ubKeep r.graph (e d).val (r.graph.mgKb (e d).val) = true ∧
      r.graph.mgKz (e d).val < r.graph.count ∧ r.graph.mgKb (e d).val < r.graph.count ∧
      ∀ w ∈ r.vertexTrees, w.1 ≠ (e d).val → w.1 ≠ r.graph.F (e d).val →
        ubKeep r.graph (e d).val w.1 = true ∧ w.1 < r.graph.count ∧ w.1 ≠ r.graph.mgKz (e d).val ∧
          w.1 ≠ r.graph.mgKb (e d).val := by
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0 := hD.2.1.2.1
  set kz := st.S.left⁻¹ (st.S.left⁻¹ d) with hkzdef
  set kb := st.S.left⁻¹ (st.S.right d) with hkbdef
  have hkz : r.graph.mgKz (e d).val = (e kz).val := by
    show r.graph.Linv (r.graph.Linv (e d).val) = _
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]
  have hkb : r.graph.mgKb (e d).val = (e kb).val := by
    show r.graph.Linv (r.graph.R (e d).val) = _
    rw [show r.graph.R (e d).val = (e (st.S.right d)).val from (hR d).symm, DartCode.Linv_enum e hL]
  have hF : r.graph.F (e d).val = (e (facePerm st.S d)).val := DartCode.F_enum e hL hR d
  have hRd : r.graph.R (e d).val = (e (st.S.right d)).val := (hR d).symm
  have hRF : r.graph.R (r.graph.F (e d).val) = (e (st.S.right (facePerm st.S d))).val := by
    rw [hF]; exact (hR _).symm
  have inj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have keep : ∀ z : Dt, z ≠ d → z ≠ facePerm st.S d → z ≠ st.S.right d → z ≠ st.S.left⁻¹ d →
      ubKeep r.graph (e d).val (e z).val = true := by
    intro z h₁ h₂ h₃ h₄
    rw [ubKeep_iff, hRF, hF, hRd, hφr]
    exact ⟨fun h => h₁ (inj _ _ h), fun h => h₂ (inj _ _ h), fun h => h₃ (inj _ _ h), fun h => h₄ (inj _ _ h)⟩
  have hxy : vx.root ≠ vy.root := by rw [hxr, hyr]; exact fun h => hne h.symm
  have ndx : (vx.root :: vx.ds).Nodup := by
    have h := (List.nodup_flatMap.mp hu.records.vertNodup).1 (vx.root, vx.ds) (List.mem_map_of_mem hvx)
    exact h
  have ndy : (vy.root :: vy.ds).Nodup :=
    (List.nodup_flatMap.mp hu.records.vertNodup).1 (vy.root, vy.ds) (List.mem_map_of_mem hvy)
  rw [hxr, hxd] at ndx
  rw [hyr, hyd] at ndy
  simp only [List.nodup_cons, List.mem_cons, not_or] at ndx ndy
  -- darts of `x` are not darts of `y`
  have apart : ∀ z, z ∈ vx.root :: vx.ds → z ∈ vy.root :: vy.ds → False := fun z h₁ h₂ =>
    hxy (rec_root_eq_of_mem hu hvx hvy h₁ h₂)
  have hkzx : kz ∈ vx.root :: vx.ds := by rw [hxd]; simp
  have hkby : kb ∈ vy.root :: vy.ds := by rw [hyd]; simp
  refine ⟨?_, ?_, by rw [hkz]; exact (e kz).isLt, by rw [hkb]; exact (e kb).isLt, fun w hw h₁ h₂ => ?_⟩
  · rw [hkz]
    refine keep kz (fun h => ndx.1.2.1 h.symm) (fun h => apart kz hkzx (by rw [hyr]; exact h ▸ List.mem_cons_self))
      (fun h => apart kz hkzx (by rw [hyd]; simp [h])) (fun h => ndx.2.1.1 h.symm)
  · rw [hkb]
    refine keep kb (fun h => apart kb (by rw [hxr]; exact h ▸ List.mem_cons_self) hkby) (fun h => ndy.1.2.1 h.symm)
      (fun h => ndy.2.1.1 h.symm) (fun h => apart kb (by rw [hxd]; simp [h]) hkby)
  · obtain ⟨vs, hp, hf⟩ := hD.2.1.2.2.2.2.2.1
    obtain ⟨v, hv₀, hve, -⟩ := forall₂_left_of_mem_mg' hf hw
    have hv := hp.subset hv₀
    rw [← hve] at h₁ h₂ ⊢
    have hvx' : v.root ≠ d := fun h => h₁ (by rw [h])
    have hvy' : v.root ≠ facePerm st.S d := fun h => h₂ (by rw [hF, h])
    have notx : ∀ z ∈ vx.root :: vx.ds, v.root ≠ z := fun z hz h =>
      hvx' (by rw [← hxr]; exact rec_root_eq_of_mem hu hv hvx (by rw [h]; exact List.mem_cons_self) hz)
    have noty : ∀ z ∈ vy.root :: vy.ds, v.root ≠ z := fun z hz h =>
      hvy' (by rw [← hyr]; exact rec_root_eq_of_mem hu hv hvy (by rw [h]; exact List.mem_cons_self) hz)
    refine ⟨keep _ hvx' hvy' (noty _ (by rw [hyd]; simp)) (notx _ (by rw [hxd]; simp)), (e v.root).isLt,
      fun h => notx kz hkzx (inj _ _ (h.trans hkz)), fun h => noty kb hkby (inj _ _ (h.trans hkb))⟩

end Trees

end SymPlGH.Paper.Section14Record

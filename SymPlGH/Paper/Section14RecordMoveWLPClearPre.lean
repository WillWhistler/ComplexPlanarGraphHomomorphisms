module

public import SymPlGH.Paper.Section14RecordMoveWLPClearAt
public import SymPlGH.Paper.Section14RecordMoveWLPClearShapeSplit
public import SymPlGH.Paper.Section14RecordMoveClearVertexSpotOfState

/-!
# The record at an unshaded doubled leaf, read from the state (proof of Lemma 14.11)

For a record of the run describing a clean unmarked state whose lift has an unshaded doubled leaf at `d`, the record
is as the clearing at the doubled leaf reads it (`leafPre_of_state`): the dart code comes from a map, the leaf is a
loop of two darts at a vertex of degree at least four, the vertex trees are keyed by their roots, the faces are cycles
of the face walk on unshaded darts, the entry of `d` reads the stretch at `R d` and then the tree of the leaf, and the
bigon and the face beyond the corner `P_i` are listed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem splitCorners_noCorner : ∀ s : List CTok, (∀ t ∈ s, t.NoCorner) → splitCorners s = [s]
  | [], _ => rfl
  | t :: s, h => by
    have ih := splitCorners_noCorner s fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases t with
    | corner c => exact absurd rfl (h (.corner c) List.mem_cons_self c)
    | item it => simp only [splitCorners, ih]
    | gap p => simp only [splitCorners, ih]

theorem forall₂_map_eq_wl {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} (hR : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → l.map f = m.map g
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, List.map_cons, hR _ _ h, forall₂_map_eq_wl hR t]

theorem forall₂_mem_right_wl {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {b : β}, b ∈ m → ∃ a ∈ l, R a b
  | _, _, .nil, _, hb => absurd hb List.not_mem_nil
  | _, _, .cons h t, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hab⟩ := forall₂_mem_right_wl t hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem rotate_back_idx {m n : ℕ} (hm : 0 < m) (j : ℕ) : ((j + (m - n % m)) % m + n) % m = j % m := by
  have hn := Nat.div_add_mod n m
  have hr := Nat.mod_lt n hm
  rw [Nat.mod_add_mod]
  have e : j + (m - n % m) + n = j + m * (n / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    generalize m * (n / m) = A at hn ⊢
    omega
  rw [e, Nat.add_mul_mod_self_left]

theorem isCycleList_of_rotate_wl {D : Type} {p : Equiv.Perm D} {l : List D} {n : ℕ}
    (h : IsCycleList p (l.rotate n)) : IsCycleList p l := by
  have hne : l ≠ [] := fun e => h.1 (by rw [e]; rfl)
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  refine ⟨hne, List.nodup_rotate.mp h.2.1, fun i hi => ?_⟩
  have hrl : (l.rotate n).length = l.length := List.length_rotate _ _
  have hi'm : (i + (l.length - n % l.length)) % l.length < l.length := Nat.mod_lt _ hlen
  have h₁ := h.2.2 ((i + (l.length - n % l.length)) % l.length) (by rw [hrl]; exact hi'm)
  simp only [List.getElem_rotate, hrl] at h₁
  have e₁ : ((i + (l.length - n % l.length)) % l.length + n) % l.length = i := by
    rw [rotate_back_idx hlen, Nat.mod_eq_of_lt hi]
  have e₂ : (((i + (l.length - n % l.length)) % l.length + 1) % l.length + n) % l.length = (i + 1) % l.length := by
    rw [Nat.mod_add_mod, show (i + (l.length - n % l.length)) % l.length + 1 + n =
      ((i + (l.length - n % l.length)) % l.length + n) + 1 by omega, ← Nat.mod_add_mod, rotate_back_idx hlen,
      Nat.mod_eq_of_lt hi]
  simp only [e₁, e₂] at h₁
  exact h₁


theorem walk_of_map_wl {D : Type} {p : Equiv.Perm D} {L' : List D} {g : D → ℕ} {F : ℕ → ℕ}
    (hc : IsCycleList p L') (hg : ∀ y, F (g y) = g (p y)) {l : List ℕ} (hl : L'.map g = l) (k : ℕ)
    (hk : k < l.length) : l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) = F (l[k]) := by
  subst hl
  have hk' : k < L'.length := by simpa using hk
  simp only [List.getElem_map, List.length_map, hg, hc.2.2 k hk']

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem roots_nodup_wl {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState Dt} (hu : UInv Kt letters decs PM st) : (st.verts.map VRec.root).Nodup := by
  have h := hu.records.vertNodup
  rw [List.flatMap_map, List.nodup_flatMap] at h
  rw [List.Nodup, List.pairwise_map]
  exact h.2.imp fun {a b} hab e => hab (List.mem_cons_self (a := a.root) (l := a.ds))
    (by rw [e]; exact List.mem_cons_self)

theorem leaf_orbit_wl {D : Type} (p : Equiv.Perm D) (a b : D) (h₁ : p a = b) (h₂ : p b = a) :
    ∀ k : ℕ, (p ^ k) a = a ∨ (p ^ k) a = b
  | 0 => .inl rfl
  | k + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases leaf_orbit_wl p a b h₁ h₂ k with h | h <;> rw [h]
    · exact .inr h₁
    · exact .inl h₂

section Pre

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState Dt}
  {c d : Dt} {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}

/-- **The record at an unshaded doubled leaf of the lift, read from the state.** -/
theorem leafPre_of_state (hu : UInv Kt letters decs PM st) (hD : DenotesE Kt K r nm e st) (hR : RunInv K r)
    (hI : StageInv K letters r) (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WLPAt (st.liftAt c) d) :
    LeafPre r (e d).val := by
  have eL : ∀ y, r.graph.L (e y).val = (e (st.S.left y)).val := fun y => (hD.2.1.1 y).symm
  have eR : ∀ y, r.graph.R (e y).val = (e (st.S.right y)).val := fun y => (hD.2.1.2.1 y).symm
  have eSo : ∀ y, r.graph.shore.getD (e y).val false = st.C.shore y := fun y => (hD.2.1.2.2.1 y).symm
  have eSh : ∀ y, r.graph.shadedAt (e y).val = st.C.faceColour y := fun y => (hD.2.1.2.2.2.1 y).symm
  have hx : ∀ i (hi : i < r.graph.count), (e (e.symm ⟨i, hi⟩)).val = i := fun i hi => by simp
  have hfm : r.graph.FromMap := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj h' => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← hx i hi, eL]; exact (e _).isLt
    · rw [← hx i hi, eR]; exact (e _).isLt
    · rw [← hx i hi, ← hx j hj, eL, eL] at h'
      have := st.S.left.injective (e.injective (Fin.ext h'))
      rw [← hx i hi, ← hx j hj, this]
    · rw [← hx i hi, eR, eR, st.C.pairInvolutive]
    · rw [← hx i hi, eL, eSo, eSo, st.C.shoreAtVertex]
    · rw [← hx i hi, eR, eSo, eSo, st.C.shoreAcrossEdge]
  have eF : ∀ y, r.graph.F (e y).val = (e (SymPlGH.Decision.Even.Open.facePerm st.S y)).val := fun y => by
    show r.graph.L (r.graph.R (e y).val) = _
    rw [eR, eL]; rfl
  have eLinv : ∀ y, r.graph.Linv (e y).val = (e (st.S.left⁻¹ y)).val := fun y => by
    have := hfm.Linv_L (e (st.S.left⁻¹ y)).isLt
    rw [eL] at this
    simpa using this
  have hcol : ∀ y, st.C.faceColour (st.S.left y) = !st.C.faceColour y := fun y => by
    have h₁ := st.C.colourAtFace (st.S.right y)
    have h₂ := st.C.colourAcrossEdge y
    rw [Equiv.Perm.mul_apply, st.C.pairInvolutive] at h₁
    rw [h₁, h₂]
  -- the leaf
  have hLd : st.S.left d ≠ d := h.left_ne
  have hLL : st.S.left (st.S.left d) = d := h.left_left
  have hhub : st.S.left (st.S.right d) = st.S.right (st.S.left d) := h.hub
  have hwd : st.C.faceColour d = false := h.white
  have hbd : st.black d = true := h.black_d
  have hwL : st.black (st.S.left d) = false := h.white_left
  have hbx : st.black (st.S.right (st.S.left d)) = true := h.black_r₂
  have hbk : st.black (st.S.left⁻¹ (st.S.right d)) = true := h.black_ki
  -- the vertex records
  obtain ⟨vs, hvp, hvF⟩ := hD.2.1.2.2.2.2.2.1
  have hkeys : (r.vertexTrees.map Prod.fst).Nodup := by
    rw [← forall₂_map_eq_wl (f := fun v : VRec Dt => (e v.root).val) (g := Prod.fst) (fun _ _ h' => h'.1) hvF]
    have h₁ : (vs.map VRec.root).Nodup := (hvp.map VRec.root).nodup_iff.mpr (roots_nodup_wl hu)
    rw [show (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map (fun y => (e y).val) by
      rw [List.map_map]; rfl]
    exact h₁.map fun a b h' => e.injective (Fin.ext h')
  -- the record of the leaf
  obtain ⟨vl, hvl, hdl, hltl, hkeyl, hMl⟩ := hub_lookup hD hu d
  have cycl := hu.records.vertCycle (vl.root, vl.ds) (List.mem_map_of_mem hvl)
  have hpd : st.S.left⁻¹ d = st.S.left d := by
    rw [Equiv.Perm.inv_eq_iff_eq, hLL]
  have hpL : st.S.left⁻¹ (st.S.left d) = d := by simp
  have horb : ∀ z ∈ vl.root :: vl.ds, z = d ∨ z = st.S.left d := by
    intro z hz
    obtain ⟨k, hk⟩ := ((cycl.mem_iff hdl z).mp hz).exists_nat_pow_eq
    rw [← hk]
    exact leaf_orbit_wl _ d (st.S.left d) hpd hpL k
  have hroot : vl.root = d := by
    rcases horb vl.root List.mem_cons_self with h' | h'
    · exact h'
    · exfalso
      have hb := hu.records.rootBlack (vl.root, vl.ds) (List.mem_map_of_mem hvl)
      simp only at hb
      rw [h', hLL, hwd] at hb
      cases hb
  have hds : vl.ds = [st.S.left d] := by
    have c₂ : IsCycleList st.S.left⁻¹ (d :: vl.ds) := by rw [← hroot]; exact cycl
    have := c₂.eq_pair (by rw [hpd, hpL]) (by rw [hpd]; exact hLd)
    rw [this, hpd]
  have hmemL : ((e d).val, (r.vertexTrees[r.hubIndex (e d).val]'hltl).2) ∈ r.vertexTrees := by
    have e₁ : ((e d).val, (r.vertexTrees[r.hubIndex (e d).val]'hltl).2) = r.vertexTrees[r.hubIndex (e d).val]'hltl :=
      Prod.ext (by rw [hkeyl, hroot]) rfl
    rw [e₁]
    exact List.getElem_mem hltl
  have hVT : r.vertexTreeAt (e d).val = (r.vertexTrees[r.hubIndex (e d).val]'hltl).2 := by
    unfold Record.vertexTreeAt
    rw [lookup_of_mem_nodup hkeys hmemL]
    rfl
  have hleafNames : (r.vertexTrees[r.hubIndex (e d).val]'hltl).2.cornerNames = [] := by
    have h₁ := hMl.2.leaves_eq
    rw [RTree.leaves_toCTree, CTree.leaves_clean] at h₁
    rw [h₁, CTree.leaves_eq_items, hu.items vl hvl, hds]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hci : st.cornerItems (st.S.left d) = st.seg (st.S.left d) := by simp [OState.cornerItems, hwL]
    rw [hci, List.filterMap_eq_nil_iff]
    intro a ha
    obtain ⟨n, rfl⟩ := hu.seg_legs _ hwL a ha
    rfl
  -- the record of the hub
  obtain ⟨vh, hvh, hxh, hlth, hkeyh, hMh⟩ := hub_lookup hD hu (st.S.right (st.S.left d))
  have hst₁ := hoi.wlpRooted h
  have hHw := wlp_hub_mem hoi.inv h
  have nodw : (st.S.right (st.S.left d) :: st.S.right d :: st.S.left⁻¹ (st.S.right d) ::
      ((st.liftAt c).wlpRecH d).1).Nodup := hst₁.inv.vert_nodup hHw
  have cycw : IsCycleList st.S.left⁻¹ (st.S.right (st.S.left d) :: st.S.right d :: st.S.left⁻¹ (st.S.right d) ::
      ((st.liftAt c).wlpRecH d).1) := hst₁.inv.records.vertCycle (_, _) (List.mem_map_of_mem hHw)
  have altw : AltDarts (st.liftAt c).black (st.S.right d :: st.S.left⁻¹ (st.S.right d) ::
      ((st.liftAt c).wlpRecH d).1) := hst₁.inv.alt_darts hHw
  obtain ⟨y₄, rest₄, hrest⟩ : ∃ y₄ rest₄, ((st.liftAt c).wlpRecH d).1 = y₄ :: rest₄ := by
    cases hr : ((st.liftAt c).wlpRecH d).1 with
    | nil => rw [hr] at altw; exact absurd altw.2.2 id
    | cons y rest => exact ⟨y, rest, rfl⟩
  rw [hrest] at nodw cycw
  have hxk : st.S.right (st.S.left d) ≠ st.S.left⁻¹ (st.S.right d) := fun h' =>
    (List.nodup_cons.mp nodw).1 (by rw [h']; simp)
  -- the leaves of the hub
  have cych := hu.records.vertCycle (vh.root, vh.ds) (List.mem_map_of_mem hvh)
  have hxh' : st.S.right (st.S.left d) ∈ vh.root :: vh.ds := hxh
  have hkh : st.S.left⁻¹ (st.S.right d) ∈ vh.root :: vh.ds := by
    have h₁ := cych.apply_mem hxh'
    rw [← hhub, show st.S.left⁻¹ (st.S.left (st.S.right d)) = st.S.right d by simp] at h₁
    exact cych.apply_mem h₁
  have hhubLeaf : ∃ k, k ∈ vh.tree.leaves := by
    by_cases hxr : st.S.right (st.S.left d) = vh.root
    · have h₂ : st.S.left⁻¹ (st.S.right d) ∈ vh.ds := by
        rcases List.mem_cons.mp hkh with h' | h'
        · exact absurd (hxr.trans h'.symm) hxk
        · exact h'
      exact ⟨_, uinv_black_leaf hu hvh h₂ hbk⟩
    · have h₂ : st.S.right (st.S.left d) ∈ vh.ds := by
        rcases List.mem_cons.mp hxh' with h' | h'
        · exact absurd h' hxr
        · exact h'
      exact ⟨_, uinv_black_leaf hu hvh h₂ hbx⟩
  -- the faces
  have hfaces : ∀ f ∈ r.faces, IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) (dartsOf e f.1) ∧
      (∀ y ∈ dartsOf e f.1, st.C.faceColour y = false) ∧ (dartsOf e f.1).map (fun y => (e y).val) = f.1 := by
    intro f hf
    obtain ⟨dsf, R', rd, hfmt, hcyc, hwh⟩ := face_matched_spot hD hu hf
    obtain ⟨-, j, t, hj, -⟩ := hfmt
    rw [hj] at hcyc hwh
    exact ⟨isCycleList_of_rotate_wl hcyc, fun y hy => hwh y (List.mem_rotate.mpr hy),
      dartsOf_map_val e f.1 (hR.facesNodup.2.1 f hf)⟩
  have hwalk : ∀ f ∈ r.faces, ∀ k (hk : k < f.1.length),
      f.1[(k + 1) % f.1.length]'(Nat.mod_lt _ (by omega)) = r.graph.F (f.1[k]) := fun f hf k hk =>
    walk_of_map_wl (hfaces f hf).1 (fun y => eF y) (hfaces f hf).2.2 k hk
  -- the place of the clearing at the leaf
  have hs := clearSpot_of_denotesE hu hD hI hvl hdl hbd
    (fun hi => hR.normal.1 _ (List.getElem_mem hi))
  have hrootR : r.hubRoot (e d).val = (e d).val := by
    unfold Record.hubRoot
    rw [Record.hubRec_eq hltl, hkeyl, hroot]
  have htreeR : r.hubTree (e d).val = r.vertexTreeAt (e d).val := by
    unfold Record.hubTree
    rw [Record.hubRec_eq hltl, hVT]
  have hsecs : r.hubSecs (e d).val = [(r.vertexTreeAt (e d).val).toks] := by
    unfold Record.hubSecs
    rw [htreeR]
    refine splitCorners_noCorner _ (RTree.toks_noCorner _ ?_)
    rw [hVT]; exact hleafNames
  refine
    { fromMap := hfm
      dart := (e d).isLt
      leafL := fun h' => hLd (e.injective (Fin.ext (by rw [eL] at h'; exact h')))
      leafLL := by rw [eL, eL, hLL]
      hub := by rw [eR, eL, eL, eR, hhub]
      hubDeg := ?_
      white := by rw [eSh]; exact hwd
      shadedR := fun i hi => by rw [← hx i hi, eR, eSh, eSh, st.C.colourAcrossEdge]
      vertexKeys := hkeys
      vertexOne := ?_
      vertexLt := fun v hv => by
        obtain ⟨a, -, ha⟩ := forall₂_mem_right_wl hvF hv
        rw [← ha.1]; exact (e _).isLt
      leafTree := by rw [hVT]; exact hmemL
      hubEntry := by
        show r.hubIndex (r.graph.R (r.graph.L (e d).val)) < _
        rw [eL, eR]; exact hlth
      hubCorners := ?_
      facesWhite := fun f hf i hi => by
        rw [← (hfaces f hf).2.2] at hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
        rw [eSh]; exact (hfaces f hf).2.1 y hy
      shadedF := fun i hi => by
        rw [← hx i hi, eF, eSh, eSh]
        exact st.C.colourAtFace _
      stretchesShaded := hR.stretchesShaded
      facesOrbit := ?_
      facesF := fun f hf i hi => by
        have hm := (hfaces f hf).2.2
        rw [← hm] at hi ⊢
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
        rw [eF]
        exact List.mem_map_of_mem ((hfaces f hf).1.apply_mem hy)
      facesWalk := hwalk
      facesNodup := hR.facesNodup.1
      facesLt := hR.facesNodup.2.1
      faceLen := hR.facesNodup.2.2
      entriesStart := hR.entriesStart
      stretchKeys := hR.stretchesKeyed.1
      leafEntry := ?_
      bigon := face_of_dart_spot hD hu hwd
      beyond := ?_ }
  · -- the degree of the hub
    set Q := [st.S.right (st.S.left d), st.S.right d, st.S.left⁻¹ (st.S.right d), y₄] with hQ
    have hQnd : Q.Nodup := by
      have : Q = (st.S.right (st.S.left d) :: st.S.right d :: st.S.left⁻¹ (st.S.right d) :: y₄ :: rest₄).take 4 := rfl
      rw [this]
      exact nodw.sublist (List.take_sublist _ _)
    have hQc : ∀ z ∈ Q, z ∈ st.S.right (st.S.left d) :: st.S.right d :: st.S.left⁻¹ (st.S.right d) :: y₄ :: rest₄ := by
      intro z hz
      simp only [hQ, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    have hsub : Q.map (fun z => (e z).val) ⊆ (List.range r.graph.count).filter fun i =>
        decide (r.graph.SameCycle r.graph.L (r.graph.R (e d).val) i) := by
      intro i hi
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hi
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (e z).isLt, decide_eq_true ?_⟩
      have hsc : st.S.left⁻¹.SameCycle (st.S.right d) z :=
        cycw.sameCycle_of_mem (by simp) (hQc z hz)
      rw [eR]
      exact (sameVertex_iff hD.2.1.1 _ _).mpr (Equiv.Perm.sameCycle_inv.mp hsc)
    have hnd' : (Q.map fun z => (e z).val).Nodup := hQnd.map fun a b h' => e.injective (Fin.ext h')
    have := hnd'.length_le_of_subset hsub
    simpa [hQ] using this
  · -- one key for each vertex
    intro v hv w hw hsv
    obtain ⟨a, ha, ha'⟩ := forall₂_mem_right_wl hvF hv
    obtain ⟨b, hb, hb'⟩ := forall₂_mem_right_wl hvF hw
    rw [← ha'.1, ← hb'.1] at hsv ⊢
    have hsc := (sameVertex_iff hD.2.1.1 _ _).mp hsv
    have ha₁ : a ∈ st.verts := hvp.subset ha
    have hb₁ : b ∈ st.verts := hvp.subset hb
    have cyca := hu.records.vertCycle (a.root, a.ds) (List.mem_map_of_mem ha₁)
    have hbm : b.root ∈ a.root :: a.ds :=
      cyca.mem_of_sameCycle List.mem_cons_self (Equiv.Perm.sameCycle_inv.mpr hsc)
    rw [vert_unique hu ha₁ hb₁ hbm List.mem_cons_self]
  · -- the hub has a corner leaf
    show 0 < (r.vertexTrees[r.hubIndex (r.graph.R (r.graph.L (e d).val))]'_).2.corners
    simp only [eL, eR]
    rw [RTree.corners_eq_names]
    have h₁ := hMh.2.leaves_eq
    rw [RTree.leaves_toCTree, CTree.leaves_clean] at h₁
    rw [h₁]
    obtain ⟨k, hk⟩ := hhubLeaf
    exact List.length_pos_of_mem hk
  · -- the faces are orbits of the face walk
    intro f hf i hi j hj
    have hm := (hfaces f hf).2.2
    rw [← hm] at hi hj
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hj
    obtain ⟨k, hk⟩ := ((hfaces f hf).1.sameCycle_of_mem hy hz).exists_nat_pow_eq
    refine ⟨k, ?_⟩
    rw [← enum_pow e (SymPlGH.Decision.Even.Open.facePerm st.S) r.graph.F (fun y => (eF y).symm) k y, hk]
  · -- the entry of `d`
    intro f hf a ha had
    have hn : f.2.1.length = f.1.length := hR.facesNodup.2.2 f hf
    obtain ⟨k, hk, hak⟩ := List.mem_iff_getElem.mp ha
    have hk₁ : k < f.1.length := by simp at hk; omega
    have hk₂ : k < f.2.1.length := by simp at hk; omega
    rw [List.getElem_zip] at hak
    subst hak
    have hpos : 0 < f.1.length := by omega
    set m := f.1.length with hm
    have hprev : (k + (m - 1)) % m < m := Nat.mod_lt _ hpos
    have hwk := hwalk f hf ((k + (m - 1)) % m) hprev
    have e₁ : ((k + (m - 1)) % m + 1) % m = k := by
      rw [Nat.mod_add_mod, show k + (m - 1) + 1 = k + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk₁]
    have hidx : ∀ (i j : ℕ) (hi : i < f.1.length) (hj : j < f.1.length), i = j → f.1[i] = f.1[j] := by
      intro i j hi hj hij; subst hij; rfl
    have had' : f.1[k] = (e d).val := had
    have hwk' : (e d).val = r.graph.F (f.1[(k + (m - 1)) % m]) := by
      rw [← had', ← hwk]; exact hidx _ _ _ _ e₁.symm
    -- the slot of `d`
    have hrot : (f.1.rotate (m - 1)).length = m := List.length_rotate _ _
    have hslot : ((f.1[k], (f.1.rotate (m - 1))[k]'(by rw [hrot]; exact hk₁)), f.2.1[k]) ∈ faceSlots f := by
      unfold faceSlots
      have hk₃ : k < ((f.1.zip (f.1.rotate (f.1.length - 1))).zip f.2.1).length := by simp; omega
      have := List.getElem_mem hk₃
      simpa [List.getElem_zip] using this
    have hpr : (f.1.rotate (m - 1))[k]'(by rw [hrot]; exact hk₁) = f.1[(k + (m - 1)) % m] := by
      rw [List.getElem_rotate]
    have hRp : r.graph.R (f.1[(k + (m - 1)) % m]) = r.graph.Linv (e d).val := by
      have hlt : f.1[(k + (m - 1)) % m] < r.graph.count := hR.facesNodup.2.1 f hf _ (List.getElem_mem _)
      have := hfm.Linv_L (hfm.R_lt _ hlt)
      rw [show r.graph.L (r.graph.R (f.1[(k + (m - 1)) % m])) = (e d).val from hwk'.symm] at this
      exact this.symm
    have hsec : r.graph.sectorOf (r.hubRoot (e d).val) (r.hubSecs (e d).val).length
        (r.graph.R ((f.1.rotate (m - 1))[k]'(by rw [hrot]; exact hk₁))) = some 0 := by
      rw [hsecs, hpr, hRp, hrootR]
      unfold DartCode.sectorOf
      simp
    have hent := hs.entries f hf _ hslot 0 hsec
    simp only at hent
    rw [hsecs] at hent
    simp only [List.getD_cons_zero, RTree.secItems_toks] at hent
    have hpre : r.stretchItems (r.graph.right.getD (f.1[k]) 0) <+: f.2.1[k] :=
      hR.entriesStart f hf (f.1[k], f.2.1[k]) ha
    have hR' : r.graph.right.getD (f.1[k]) 0 = r.graph.R (e d).val := by rw [had']; rfl
    rw [hR'] at hpre
    rw [show r.graph.R (f.1[k]) = r.graph.R (e d).val by rw [had']] at hent
    obtain ⟨t, ht⟩ := hpre
    show f.2.1[k] = _
    rw [← ht] at hent ⊢
    rw [List.drop_left] at hent
    rw [hent]
  · -- the face beyond the corner `P_i`
    show ∃ f ∈ r.faces, r.graph.Linv (r.graph.R (e d).val) ∈ f.1
    rw [eR, eLinv]
    refine face_of_dart_spot hD hu ?_
    have := hcol (st.S.left⁻¹ (st.S.right d))
    have hb : st.C.faceColour (st.S.left (st.S.left⁻¹ (st.S.right d))) = true := hbk
    rw [hb] at this
    cases hc : st.C.faceColour (st.S.left⁻¹ (st.S.right d))
    · rfl
    · rw [hc] at this; exact absurd this (by decide)

end Pre

end SymPlGH.Paper.Section14Record

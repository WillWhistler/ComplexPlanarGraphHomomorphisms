module

public import SymPlGH.Paper.Section14RecordMoveWLPResidualShape
public import SymPlGH.Paper.Section14RecordMoveWLPRouteSpot
public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideInv
public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideSelector
public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideValue

/-!
# The unshaded doubled leaf in the residual configuration, on the subdivided state (Lemma 14.11, Lemma 14.23)

When the record of a clean unmarked state `Y` is in the residual configuration at the leaf (`Record.wlpResidual`), the
outer face of `Y` is the bigon `{P_z, a}` with `a = φ P_z` (`wlpResidual_state`), and the edge of `a` lies away from the
leaf and the corners of the hub (`residual_darts`). Subdividing it gives the state `Y.subdivide a`, described by the
subdivided record, with the white corner `p₁` of the first new vertex in the outer face, on the shore `L` and away from
the hub: the move for the term of the aligned bigon applies there (`wlp_route_residual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The residual configuration on the state -/

section State

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A cycle list of length two: each of its darts is moved to the other one. -/
theorem IsCycleList.two {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) (hl : l.length = 2) {x : D}
    (hx : x ∈ l) : p (p x) = x ∧ p x ≠ x ∧ p x ∈ l := by
  obtain ⟨-, hnd, hst⟩ := h
  match l, hl, hnd, hst, hx with
  | [u, v], _, hnd, hst, hx =>
    have h₀ : p u = v := by simpa using hst 0 (by simp)
    have h₁ : p v = u := by simpa using hst 1 (by simp)
    have huv : u ≠ v := by simpa using hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by rw [h₀, h₁], by rw [h₀]; exact huv.symm, by rw [h₀]; simp⟩
    · exact ⟨by rw [h₁, h₀], by rw [h₁]; exact huv, by rw [h₁]; simp⟩

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}

/-- **The residual configuration of a record read on the state** it describes: the corner `P_z` of the hub lies in
the outer face, on the left shore, and the outer face has two darts. -/
theorem wlpResidual_state {r : Record} {nm : Naming} {Y : OState D} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e Y) (hI : StageInv K letters r) {ds : List D} (hp : Y.pieces = [.face ds]) {d : D}
    (hres : r.wlpResidual (e d).val = true) :
    Y.S.left⁻¹ (Y.S.right d) ∈ ds ∧ Y.C.shore (Y.S.left⁻¹ (Y.S.right d)) = false ∧ ds.length = 2 := by
  obtain ⟨-, ⟨hL, hR, hSh, -, -, -, -, ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, -⟩⟩, -⟩ := hD
  rw [hp] at hp₀
  injection hp₀ with hp₀
  injection hp₀ with hds₀
  subst hds₀
  obtain ⟨-, j, t, hds, -⟩ := hfo
  have kie : r.graph.leafKi (e d).val = (e (Y.S.left⁻¹ (Y.S.right d))).val :=
    leafKi_enum (c := r.graph) e hL hR d
  have hout : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hlt : ∀ i ∈ outer.1, i < r.graph.count := hI.facesNodup.2.1 outer hout
  unfold Record.wlpResidual at hres
  rw [hfaces] at hres
  simp only [decide_eq_true_eq] at hres
  obtain ⟨hmem, hlen, hsh⟩ := hres
  rw [kie] at hmem hsh
  refine ⟨?_, ?_, ?_⟩
  · rw [hds]; exact List.mem_rotate.mpr ((mem_dartsOf e).mpr hmem)
  · rw [hSh]; exact hsh
  · rw [hds, List.length_rotate, dartsOf_length e outer.1 hlt, hlen]

variable {S : SymPlGH.Source.PermutationSystem D} (C : S.CheckerboardColouring)

/-- **The darts of the residual configuration**: with the outer face `ds` a white bigon through the corner
`k = P_z` of the hub of the doubled leaf at `d` (not in `ds`), the other dart `a = φ k` of the outer face and its
paired dart lie away from the leaf and from `k`. -/
theorem residual_darts {ds : List D} (hcyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm S) ds) (hlen : ds.length = 2)
    (hw : ∀ x ∈ ds, C.faceColour x = false) {d : D} (hd : d ∉ ds) (hcd : C.faceColour d = false)
    (hLR : S.left (S.right d) = S.right (S.left d)) (hhub : S.left (S.left (S.right d)) ≠ S.right d)
    (hk : S.left⁻¹ (S.right d) ∈ ds) :
    SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d)) ∈ ds ∧
      SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d)) ≠ S.left⁻¹ (S.right d) ∧
      SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d)) ≠ d ∧ SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d)) ≠ S.left d ∧
      S.right (SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d))) ≠ d ∧
      S.right (SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d))) ≠ S.left d ∧
      S.right (SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d))) ≠ S.left⁻¹ (S.right d) ∧
      C.faceColour (SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d))) = false ∧
      C.shore (SymPlGH.Decision.Even.Open.facePerm S (S.left⁻¹ (S.right d))) = !C.shore (S.left⁻¹ (S.right d)) := by
  set k := S.left⁻¹ (S.right d) with hkdef
  set a := SymPlGH.Decision.Even.Open.facePerm S k with hadef
  have hLk : S.left k = S.right d := by rw [hkdef]; exact perm_apply_inv _ _
  have ha_eq : a = S.left (S.right k) := by rw [hadef, Equiv.Perm.mul_apply]
  obtain ⟨hφφ, hφne, ha⟩ := IsCycleList.two hcyc hlen hk
  have hwa : C.faceColour a = false := hw a ha
  have hφa : S.left (S.right a) = k := by rw [← Equiv.Perm.mul_apply]; exact hφφ
  refine ⟨ha, hφne, fun e => hd (e ▸ ha), fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, hwa, ?_⟩
  · have := C.colour_at_next_vertex d
    rw [← e, hwa, hcd] at this; cases this
  · have := C.colourAcrossEdge a
    rw [e, hwa, hcd] at this; cases this
  · have h₁ : a = S.right (S.left d) := by rw [← e, C.pairInvolutive]
    rw [← hLR, ha_eq] at h₁
    have h₂ : k = d := S.right.injective (S.left.injective h₁)
    exact hd (h₂ ▸ hk)
  · rw [e] at hφa
    have h₁ : S.right d = k := by rw [← hLk, hφa]
    apply hhub
    rw [h₁, hφa, hφa]
  · rw [hadef]; exact C.shore_at_next_face k

end State

theorem getD_le_foldr_max : ∀ (l : List ℕ) (k : ℕ), l.getD k 0 ≤ l.foldr max 0
  | [], _ => by simp
  | x :: l, 0 => by simp
  | x :: l, k + 1 => by
    have := getD_le_foldr_max l k
    simp only [List.getD_cons_succ, List.foldr_cons]
    omega

/-! ## The move on the subdivided state -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The unshaded doubled leaf on records in the residual configuration** (Lemma 14.11, Lemma 14.23). Let `Y` be a
clean state with the unmarked invariant, one outer face `ds` and no marks in its white corners, with an unmarked
doubled leaf at `d` in a white face whose hub has more than two darts, the stack of `P_i` first in its root COPY
vertex and whose vertex `u` has its record, and let a record `r₁` with the cleared shape at the leaf describe it, in
the residual configuration. Then the edge of `φ P_z` lies away from the leaf, the record with that edge subdivided
keeps the invariants between the stages and the cleared shape, the move on records applies to it, and the record
after it, with the stretches of a leaf with no tree left dropped, describes a clean state with the unmarked invariant
and the value of `Y`; it keeps the invariants between the stages and the sound forms. -/
theorem wlp_route_residual (W : RouteWireSystem X) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (Y : OState Dt)
    (r₁ : Record) (nm : Naming) (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (d : Dt) (lam : ℕ)
    (huY : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) Y)
    (hcY : Y.Clean) (hpY : Y.pieces = [.face ds]) (hsegY : ∀ y, ∀ x ∈ Y.seg y, notMark x = true)
    (hmove : LeafAt Y.S Y.OuterP (fun _ => False) d) (hwhite : Y.C.faceColour d = false)
    (hhub : Y.S.left (Y.S.left (Y.S.right d)) ≠ Y.S.right d)
    {dsH : List Dt} {ps : StripStack} {rest : CForest}
    (hH : (⟨Y.S.right (Y.S.left d), Y.S.right d :: Y.S.left⁻¹ (Y.S.right d) :: dsH,
      .copy (.cons (Decision.Even.Open.stackOn ps (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right d))))) rest)⟩ : VRec Dt) ∈
        Y.verts)
    {Tu : CTree} (hU : (⟨d, [Y.S.left d], Tu⟩ : VRec Dt) ∈ Y.verts)
    (hD : DenotesE (kit (routeBlocks X)) (recordKit X rk) r₁ nm e Y)
    (hI : StageInv (recordKit X rk) (routeBlocks X).letters r₁)
    (hFS : r₁.FormsSound (recordKit X rk) (kit (routeBlocks X))) (hS : LeafShape r₁ (e d).val)
    (hsp : ∃ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th))
    (htail : ∀ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil))
    (hX : r₁.treeCrossings ≤ 4 * lam) (hro : r₁.treeReadouts ≤ lam) (hres : r₁.wlpResidual (e d).val = true) :
    r₁.SubAway (e d).val (r₁.wlpSubDart (e d).val) ∧
      StageInv (recordKit X rk) (routeBlocks X).letters (r₁.wlpSub (e d).val) ∧
      LeafShape (r₁.wlpSub (e d).val) (e d).val ∧
      ∃ r', (wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
          (r₁.wlpSub (e d).val) (e d).val).map (wlpDead (r₁.wlpSub (e d).val) (e d).val) = some r' ∧
        ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Z : OState E) (nm' : Naming)
          (e' : E ≃ Fin r'.graph.count),
          DenotesE (kit (routeBlocks X)) (recordKit X rk) r' nm' e' Z ∧
          UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) Z ∧
          Z.Clean ∧ uvalue (kit (routeBlocks X)) Y = uvalue (kit (routeBlocks X)) Z ∧
          StageInv (recordKit X rk) (routeBlocks X).letters r' ∧
          r'.FormsSound (recordKit X rk) (kit (routeBlocks X)) := by
  have laws := kitLaws W (routeBlocks X)
  obtain ⟨hki, hsh, hlen⟩ := wlpResidual_state hD hI hpY hres
  have hcyc := uinv_outer_cycle huY hpY
  have hw : ∀ x ∈ ds, Y.C.faceColour x = false := fun x hx => uinv_outer_white huY hpY hx
  have hd : d ∉ ds := fun h => hmove.2.2.2 ⟨ds, by rw [hpY]; exact List.mem_singleton_self ds, h⟩
  obtain ⟨ha, hak, had, haL, hRad, hRaL, hRak, hwa, hsa⟩ :=
    residual_darts Y.C hcyc hlen hw hd hwhite hmove.2.2.1 hhub hki
  set k := Y.S.left⁻¹ (Y.S.right d) with hkdef
  set a := SymPlGH.Decision.Even.Open.facePerm Y.S k with hadef
  have eL : ∀ x, r₁.graph.L (e x).val = (e (Y.S.left x)).val := fun x => (hD.2.1.1 x).symm
  have eR : ∀ x, r₁.graph.R (e x).val = (e (Y.S.right x)).val := fun x => (hD.2.1.2.1 x).symm
  have inj : ∀ x y : Dt, (e x).val = (e y).val → x = y := fun x y h => e.injective (Fin.ext h)
  have kie : r₁.graph.leafKi (e d).val = (e k).val := leafKi_enum (c := r₁.graph) e hD.2.1.1 hD.2.1.2.1 d
  have hj : r₁.wlpSubDart (e d).val = (e a).val := by
    unfold Record.wlpSubDart
    rw [kie, eR, eL, hadef, Equiv.Perm.mul_apply]
  have hRj : r₁.graph.R (e a).val = (e (Y.S.right a)).val := eR a
  have hSA : r₁.SubAway (e d).val (e a).val := by
    refine ⟨fromMap_of_denotesE hD, (e d).isLt, (e a).isLt, vertsMatch_roots hD.2.1.2.2.2.2.2.1,
      fun h => had (inj _ _ h).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRj]; exact fun h => hRad (inj _ _ h).symm
    · rw [eL]; exact fun h => haL (inj _ _ h).symm
    · rw [eL, hRj]; exact fun h => hRaL (inj _ _ h).symm
    · rw [kie]; exact fun h => hak (inj _ _ h).symm
    · rw [kie, hRj]; exact fun h => hRak (inj _ _ h).symm
    · rw [eR, hRj]; exact fun h => had (Y.S.right.injective (inj _ _ h)).symm
    · rw [eL, eR, hRj]; exact fun h => haL (Y.S.right.injective (inj _ _ h)).symm
  set cn := r₁.subFresh with hcn
  have hsub : r₁.wlpSub (e d).val = r₁.subdivide (e a).val cn := by
    unfold Record.wlpSub; rw [hj]
  rw [hj, hsub]
  -- the subdivided state
  have hwhites : ∀ w ∈ Y.whites, ∀ x ∈ w.ds, Y.C.faceColour x = false := fun w hw x hx =>
    (huY.records.whiteCycle w.ds (List.mem_map_of_mem hw)).2 x hx
  have houter : ∀ L ∈ facePieces Y.pieces, ∀ x ∈ L, Y.C.faceColour x = false := fun L hL x hx =>
    (huY.records.outerCycle L hL).2 x hx
  have hD' := (denotesE_subdivide_iff (cn := cn) hwa hwhites houter).1 hD
  have hcf : ∀ x, Y.black x = true → Y.cname x < cn := by
    intro x hb
    rw [hD.2.1.2.2.2.2.1 x hb, hcn]
    unfold Record.subFresh
    have := getD_le_foldr_max r₁.graph.cornerNames (e x).val
    omega
  have hcm : markOne < cn ∧ markTwo < cn := by rw [hcn]; unfold Record.subFresh; omega
  have huY' := OState.subdivide_uinv huY hpY ha cn hcf hcm (OState.subdivide_sel_at huY hpY ha cn)
  have hcY' := OState.subdivide_clean huY hpY ha cn hcY
  have hpY' := OState.subdivide_pieces huY hpY ha cn
  set Y' := Y.subdivide a cn with hY'
  have hsegY' : ∀ y, ∀ x ∈ Y'.seg y, notMark x = true := by
    intro y x hx
    cases y with
    | inl y => exact hsegY y x hx
    | inr _ => exact absurd hx List.not_mem_nil
  have hrd : Y'.S.right (.inl d) = .inl (Y.S.right d) := Subdivide.right_inl Y.C a (Ne.symm had) (Ne.symm hRad)
  have hrLd : Y'.S.right (.inl (Y.S.left d)) = .inl (Y.S.right (Y.S.left d)) :=
    Subdivide.right_inl Y.C a (Ne.symm haL) (Ne.symm hRaL)
  obtain ⟨⟨m₁, -, m₃⟩, -, hLR, -⟩ := hmove
  have hmove' : LeafAt Y'.S Y'.OuterP (fun _ => False) (.inl d) := by
    refine ⟨⟨fun h => m₁ (Sum.inl_injective h), rfl, congrArg Sum.inl m₃⟩, not_false, ?_, ?_⟩
    · rw [hrd]
      show Sum.inl (Y.S.left (Y.S.right d)) = Y'.S.right (.inl (Y.S.left d))
      rw [hrLd, hLR]
    · rintro ⟨L', hL', hdL⟩
      rw [hpY'] at hL'
      simp only [facePieces, List.mem_singleton] at hL'
      subst hL'
      rcases Subdivide.mem_insAfter.mp hdL with h | ⟨-, h⟩
      · obtain ⟨x, hx, hxd⟩ := List.mem_map.mp h
        exact hd (Sum.inl_injective hxd ▸ hx)
      · simp at h
  have hH' : (⟨Y'.S.right (Y'.S.left (.inl d)), Y'.S.right (.inl d) :: Y'.S.left⁻¹ (Y'.S.right (.inl d)) ::
      dsH.map .inl, .copy (.cons (Decision.Even.Open.stackOn ps (.leaf (Y'.cname (Y'.S.left⁻¹ (Y'.S.right
        (.inl d)))))) rest)⟩ : VRec (Dt ⊕ Fin 4)) ∈ Y'.verts := by
    have e₁ : (⟨Y'.S.right (Y'.S.left (.inl d)), Y'.S.right (.inl d) :: Y'.S.left⁻¹ (Y'.S.right (.inl d)) ::
        dsH.map .inl, .copy (.cons (Decision.Even.Open.stackOn ps (.leaf (Y'.cname (Y'.S.left⁻¹ (Y'.S.right
          (.inl d)))))) rest)⟩ : VRec (Dt ⊕ Fin 4)) =
        ⟨.inl (Y.S.right (Y.S.left d)), (Y.S.right d :: k :: dsH).map .inl,
          .copy (.cons (Decision.Even.Open.stackOn ps (.leaf (Y.cname k))) rest)⟩ := by
      rw [show Y'.S.left (.inl d) = .inl (Y.S.left d) from rfl, hrLd, hrd]
      rfl
    rw [e₁]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun v : VRec Dt =>
      (⟨.inl v.root, v.ds.map .inl, v.tree⟩ : VRec (Dt ⊕ Fin 4))) hH)
  have hU' : (⟨.inl d, [Y'.S.left (.inl d)], Tu⟩ : VRec (Dt ⊕ Fin 4)) ∈ Y'.verts :=
    List.mem_append_left _ (List.mem_map_of_mem (f := fun v : VRec Dt =>
      (⟨.inl v.root, v.ds.map .inl, v.tree⟩ : VRec (Dt ⊕ Fin 4))) hU)
  have hI' := hI.subdivide (c := cn) (subB_lt_of_denotesE hD a) (shaded_of_denotesE hD hwa)
  have hFS' := hFS.subdivide (j := (e a).val) (c := cn)
  have hS' := hSA.leafShape cn hS hI (fromMap_of_denotesE hD')
  have ei : ((e.subdivide) (.inl d)).val = (e d).val := Equiv.subdivide_inl e d
  have hS'' : LeafShape (r₁.subdivide (e a).val cn) ((e.subdivide) (.inl d)).val := by rw [ei]; exact hS'
  have hsp'' : ∃ U cz th, hubSplit ((r₁.subdivide (e a).val cn).vertexTreeAt
      ((r₁.subdivide (e a).val cn).graph.leafR₂ ((e.subdivide) (.inl d)).val)) = some (U, cz, th) := by
    rw [ei, hSA.leafR₂_eq cn, hSA.vertexTreeAt_eq cn hSA.leafR₂_lt]; exact hsp
  have htail'' : ∀ U cz th, hubSplit ((r₁.subdivide (e a).val cn).vertexTreeAt
      ((r₁.subdivide (e a).val cn).graph.leafR₂ ((e.subdivide) (.inl d)).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil) := by
    rw [ei, hSA.leafR₂_eq cn, hSA.vertexTreeAt_eq cn hSA.leafR₂_lt]; exact htail
  have hX' : (r₁.subdivide (e a).val cn).treeCrossings ≤ 4 * lam := by rw [subdivide_treeCrossings]; exact hX
  have hro' : (r₁.subdivide (e a).val cn).treeReadouts ≤ lam := by rw [subdivide_treeReadouts]; exact hro
  have spot' : LiftSpot Y' (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (ds.map .inl)) (.inr 0) := by
    refine ⟨by rw [hY', OState.subdivide_black_inr Y a cn hwa 0]; decide, ?_, ?_⟩
    · rw [show Y'.S.left (.inr 0) = .inr 1 from rfl]
      exact Subdivide.mem_insAfter.mpr (.inr ⟨List.mem_map_of_mem ha, List.mem_cons_self⟩)
    · show Subdivide.shore Y.C a (.inr 0) = false
      simp [Subdivide.shore, hsa, hsh]
  have hcd' : ¬ Y'.S.left.SameCycle (.inr 0) (.inl d) := fun h =>
    Subdivide.not_sameCycle_inl_inr Y.C a d 0 h.symm
  have hki' : Y'.S.left (.inr 0) ≠ Y'.S.left⁻¹ (Y'.S.right (.inl d)) := by
    rw [hrd, show Y'.S.left (.inr 0) = .inr 1 from rfl]; exact Sum.inr_ne_inl
  have hr' : Y'.S.left (.inr 0) ≠ Y'.S.right (Y'.S.left (.inl d)) := by
    rw [show Y'.S.left (.inl d) = .inl (Y.S.left d) from rfl, hrLd, show Y'.S.left (.inr 0) = .inr 1 from rfl]
    exact Sum.inr_ne_inl
  obtain ⟨r', h₁, E, i₁, i₂, Z, nm', e', h₂, h₃, h₄, h₅, h₆, h₇, -, -⟩ :=
    wlp_route_cleared X rk W Y' (r₁.subdivide (e a).val cn) nm e.subdivide _ (.inl d) lam huY' hcY' hpY' hsegY'
      hmove' hwhite hH' hU' hD' hI' hFS' hS'' hsp'' htail'' hX' hro' spot' hcd' hki' hr'
  replace h₁ : (wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
      (r₁.subdivide (e a).val cn) (e d).val).map (wlpDead (r₁.subdivide (e a).val cn) (e d).val) = some r' := by
    convert h₁ using 3 <;> exact ei.symm
  refine ⟨hSA, hI', hS', r', h₁, E, i₁, i₂, Z, nm', e', h₂, h₃, h₄, ?_, h₆, h₇⟩
  rw [← h₅]
  unfold uvalue
  rw [OState.value_subdivide (hu := huY) (hcf := hcf) (hp := hpY) (ha := ha) laws 0 0]

end Route

end SymPlGH.Paper.Section14Record

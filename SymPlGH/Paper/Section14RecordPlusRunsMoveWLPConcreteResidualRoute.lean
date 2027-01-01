module

public import SymPlGH.Paper.Section14RecordMoveWLPResidualRoute
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteAligned

/-!
# The residual configuration on the subdivided state, with the aligned bigon (Lemma 14.11, Lemma 14.23)

In the residual configuration the record with the edge of `φ P_z` subdivided keeps the invariants between the
stages, the sound forms and the cleared shape; its bigon reads, from the near side of `U`, that side and the hanging
trees of the leaf, with the legs of its content; the move on records applies to it and the record after it describes
a clean state with the unmarked invariant (`wlp_route_residual_ctx`, the statement of `wlp_route_residual` with the
sound forms and the bigon of the subdivided record).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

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

/-- **The unshaded doubled leaf on records in the residual configuration, with the aligned bigon** (Lemma 14.11,
Lemma 14.23): the conclusions of `wlp_route_residual`, with the sound forms of the subdivided record, the reading of
its bigon from the near side of `U` and the legs of its content. -/
theorem wlp_route_residual_ctx (W : RouteWireSystem X) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (Y : OState Dt)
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
      (r₁.wlpSub (e d).val).FormsSound (recordKit X rk) (kit (routeBlocks X)) ∧
      LeafShape (r₁.wlpSub (e d).val) (e d).val ∧
      (∃ A, Record.faceReading ((r₁.wlpSub (e d).val).faceWith (e d).val) =
          (r₁.wlpSub (e d).val).bigonPre (e d).val ++ A ∧
        A ++ (r₁.wlpSub (e d).val).bigonPre (e d).val = leafNear ((r₁.wlpSub (e d).val).leafU (e d).val) ++
          ((r₁.wlpSub (e d).val).leafInterval (e d).val).flatMap (fun t => t.2.ritems)) ∧
      BigonRead (recordKit X rk) (r₁.wlpSub (e d).val) (e d).val ∧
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
  have hal := wlp_aligned_of_cleared (recordKit X rk) (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs
    (plane (routeBlocks X)) Y' (r₁.subdivide (e a).val cn) nm e.subdivide _ (.inl d) huY' hpY' hsegY' hmove' hwhite
    hH' hU' hD' hI' hS'' hsp'' spot' hcd' hki' hr'
  have ei' : (((e.subdivide) (.inl d) : Fin (r₁.subdivide (e a).val cn).graph.count)).val = (e d).val := ei
  refine ⟨hSA, hI', hFS', hS', ?_, ?_, r', h₁, E, i₁, i₂, Z, nm', e', h₂, h₃, h₄, ?_, h₆, h₇⟩
  · rw [← ei']; exact hal.1
  · rw [← ei']; exact hal.2
  rw [← h₅]
  unfold uvalue
  rw [OState.value_subdivide (hu := huY) (hcf := hcf) (hp := hpY) (ha := ha) laws 0 0]

end Route

end SymPlGH.Paper.Section14Record

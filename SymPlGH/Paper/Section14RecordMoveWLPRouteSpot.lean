module

public import SymPlGH.Paper.Section14RecordMoveWLPRouteTerm
public import SymPlGH.Paper.Section14RecordMoveWLPRelift
public import SymPlGH.Paper.Section14OpenUnmarkedLeafSpotHub
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf
public import SymPlGH.Paper.Section14RecordMoveWLPNextClean

/-!
# The unshaded doubled leaf on records, at a place of the marks away from the hub (Lemma 14.11, Lemma 14.23)

The lift of a clean unmarked state at a place `c` of its outer face, cleared at an unshaded doubled leaf at `d`, with
its marks made trivial and cleaned, is a state `Y` that a cleared record `r₁` describes. Lifted again at a place `c'`
of its outer face away from the corners `P_x`, `P_z` of the hub and listed as the move reads it, it has the data of
the move for the bare plan (`wlp_relift_norm`); the move on records for the term of the aligned bigon applies, and the
state after the move for that term, with its marks made trivial, has the unmarked invariant and the value of the
state, and the record after the move describes it (`wlp_route_spot`).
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

/-- **The cleaned cleared lift has the doubled leaf**, unmarked, in a white face, on the map of the lift. -/
theorem wlp_cleaned_leaf {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (laws : KitLaws Kt letters decs) {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {st : OState Dt} (hu : UInv Kt letters decs PM st) {ds : List Dt} (hp : st.pieces = [.face ds])
    {c : Dt} (spot : LiftSpot st ds c) {d : Dt} (hwl : WLPAt (st.liftAt c) d) :
    LeafAt ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).OuterP
        (fun _ => False) d ∧ ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).C.faceColour d = false ∧
      ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S = (st.liftAt c).S := by
  obtain ⟨-, hpY, -, hbaseY, -⟩ := wlp_cleaned laws hu hp spot hwl
  have hSY := OState.S_of_base hbaseY
  have hfY := OState.faceColour_of_base hbaseY
  obtain ⟨m₁, -, m₃, m₄⟩ := hwl.move
  refine ⟨⟨?_, not_false, ?_, fun h => m₄ ?_⟩, by rw [hfY]; exact hwl.white, hSY⟩
  · rw [hSY]; exact m₁
  · rw [hSY]; exact m₃
  · show OuterListed (facePieces st.pieces) d
    rw [hp, ← hpY]; exact h

/-- **The unshaded doubled leaf on records for a cleared unmarked state** (Lemma 14.11, Lemma 14.23). Let `Y` be a
clean state with the unmarked invariant and one outer face `ds`, with no marks in its white corners, with an unmarked
doubled leaf at `d` in a white face whose hub has the stack of `P_i` first in its root COPY vertex and whose vertex `u`
has its record, and let a record `r₁` with the cleared shape at the leaf describe it. For a place `c'` of the outer face
away from the tip and the corners `P_x`, `P_z` of the hub, the move on records applies, and the record after it, with
the stretches of a leaf with no tree left dropped, describes a clean state with the unmarked invariant and the value of
`Y`; it keeps the invariants between the stages and the sound forms, and stays within the printed increments. -/
theorem wlp_route_cleared (W : RouteWireSystem X) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (Y : OState Dt)
    (r₁ : Record) (nm : Naming) (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (d : Dt) (lam : ℕ)
    (huY : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) Y)
    (hcY : Y.Clean) (hpY : Y.pieces = [.face ds]) (hsegY : ∀ y, ∀ x ∈ Y.seg y, notMark x = true)
    (hmove : LeafAt Y.S Y.OuterP (fun _ => False) d) (hwhite : Y.C.faceColour d = false)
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
    (hX : r₁.treeCrossings ≤ 4 * lam) (hro : r₁.treeReadouts ≤ lam) {c' : Dt} (spot' : LiftSpot Y ds c')
    (hcd : ¬ Y.S.left.SameCycle c' d) (hki : Y.S.left c' ≠ Y.S.left⁻¹ (Y.S.right d))
    (hr : Y.S.left c' ≠ Y.S.right (Y.S.left d)) :
    ∃ r', (wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) r₁
        (e d).val).map (wlpDead r₁ (e d).val) = some r' ∧
      ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Z : OState E) (nm' : Naming)
        (e' : E ≃ Fin r'.graph.count),
        DenotesE (kit (routeBlocks X)) (recordKit X rk) r' nm' e' Z ∧
        UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) Z ∧
        Z.Clean ∧ uvalue (kit (routeBlocks X)) Y = uvalue (kit (routeBlocks X)) Z ∧
        StageInv (recordKit X rk) (routeBlocks X).letters r' ∧
        r'.FormsSound (recordKit X rk) (kit (routeBlocks X)) ∧
        r'.programNodes + 3 * r'.treeCrossings ≤
          r₁.programNodes + 3 * r₁.treeCrossings + termProgramBound lam + 5 * r₁.graph.count ∧
        r'.exprNodes ≤ r₁.exprNodes + termExprBound lam + 6 * r₁.graph.count := by
  have laws := kitLaws W (routeBlocks X)
  obtain ⟨c₀, pl₀, hc₀, dat₀, hD₀, val₀, -, hd, -, -, hn, hT, -, hpc₀, movec, vs, bs, ws, hc₀e, hvp⟩ :=
    wlp_relift_norm hD huY hpY spot' hsegY hmove hwhite hcd hH hU hki hr
  have hpc : c₀.pieces = [.face ds] := hpc₀.trans hpY
  subst hd
  obtain ⟨r'', hstep, n, hON, hval, ⟨nm', e', hDen⟩, hSt, hFS', hb₁, hb₂⟩ :=
    wlp_route_term X rk hc₀ dat₀ movec W hpc e hD₀ hI hFS hS hsp htail hX hro
  have hdec : (routeLeafData X rk r₁ (e pl₀.d).val n).2.2.2.2.2.1 = [] ∨
      ∃ k n', (routeLeafData X rk r₁ (e pl₀.d).val n).2.2.2.2.2.1 = [.decoder k n'] := by
    cases hw : routeLeafWire X rk r₁ (e pl₀.d).val with
    | none => exact .inl (by simp [routeLeafData, hw])
    | some m => exact .inr ⟨routeDecoder (r₁.hubSide (e pl₀.d).val) m, n, by simp [routeLeafData, hw]⟩
  subst hc₀e
  obtain ⟨hus, huZ, hcZ, hvZ⟩ := wlp_next_uinv huY hpY spot' movec _ _ laws hON fun m₁ m₂ _ _ => by
    rw [← val₀ m₁ m₂, hval m₁ m₂]
  have hDZ := wlp_next_denotesE_clean₃ huY (hcY) hpY spot' hvp dat₀ movec _ _
    hc₀ hcd hdec hD₀ hI hS hstep hDen hus
  have hstep' : (wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) r₁
      (e pl₀.d).val).map (wlpDead r₁ (e pl₀.d).val) = some (wlpDead r₁ (e pl₀.d).val r'') := by
    rw [hstep]; rfl
  have k₄ := (wlpDead_counts hstep hS).2.2.2
  obtain ⟨-, -, f₃, f₄, -⟩ := wlpDead_fields (r := r₁) (d := (e pl₀.d).val) (r' := r'')
  have hb : (wlpDead r₁ (e pl₀.d).val r'').programNodes + 3 * (wlpDead r₁ (e pl₀.d).val r'').treeCrossings ≤
        r₁.programNodes + 3 * r₁.treeCrossings + termProgramBound lam + 5 * r₁.graph.count ∧
      (wlpDead r₁ (e pl₀.d).val r'').exprNodes ≤ r₁.exprNodes + termExprBound lam + 6 * r₁.graph.count := by
    have p₁ : (wlpDead r₁ (e pl₀.d).val r'').programNodes = r''.programNodes := by
      unfold Record.programNodes; rw [f₃]
    have p₂ : (wlpDead r₁ (e pl₀.d).val r'').exprNodes = r''.exprNodes := by
      unfold Record.exprNodes; rw [f₄]
    rw [p₁, p₂, k₄]
    exact ⟨hb₁, hb₂⟩
  refine ⟨_, hstep', _, inferInstance, inferInstance, _, nm', e', hDZ, huZ, hcZ, ?_, wlpDead_stageInv hstep hS hSt,
    wlpDead_formsSound hFS', hb.1, hb.2⟩
  unfold uvalue
  rw [hvZ 0 0]


/-- **The unshaded doubled leaf on records at a place of the marks away from the hub.** For a clean unmarked state
`st` lifted at `c` with an unshaded doubled leaf at `d`, a cleared record `r₁` describing the cleaned cleared lift `Y`
with the cleared shape at the leaf, and a place `c'` of the outer face of `Y` away from the tip and the corners `P_x`,
`P_z` of the hub: the move on records applies, and the record after it, with the stretches of a leaf with no tree
left dropped, describes a clean state with the unmarked invariant and the value of `st`; it keeps the invariants
between the stages and the sound forms, and stays within the printed increments of the term. -/
theorem wlp_route_spot (W : RouteWireSystem X) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt)
    (r₁ : Record) (nm : Naming) (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (c d : Dt) (lam : ℕ)
    (hu : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hwl : WLPAt (st.liftAt c) d)
    (hD : DenotesE (kit (routeBlocks X)) (recordKit X rk) r₁ nm e
      ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))))
    (hI : StageInv (recordKit X rk) (routeBlocks X).letters r₁)
    (hFS : r₁.FormsSound (recordKit X rk) (kit (routeBlocks X))) (hS : LeafShape r₁ (e d).val)
    (hsp : ∃ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th))
    (htail : ∀ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil))
    (hX : r₁.treeCrossings ≤ 4 * lam) (hro : r₁.treeReadouts ≤ lam) {c' : Dt}
    (spot' : LiftSpot ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))) ds c')
    (hcd : ¬ ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))).S.left.SameCycle c' d)
    (hki : ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))).S.left c' ≠
      ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))).S.left⁻¹
        (((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))).S.right d))
    (hr : ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))).S.left c' ≠
      ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))).S.right
        (((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))).S.left d)) :
    ∃ r', (wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) r₁
        (e d).val).map (wlpDead r₁ (e d).val) = some r' ∧
      ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Z : OState E) (nm' : Naming)
        (e' : E ≃ Fin r'.graph.count),
        DenotesE (kit (routeBlocks X)) (recordKit X rk) r' nm' e' Z ∧
        UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) Z ∧
        Z.Clean ∧ uvalue (kit (routeBlocks X)) st = uvalue (kit (routeBlocks X)) Z ∧
        StageInv (recordKit X rk) (routeBlocks X).letters r' ∧
        r'.FormsSound (recordKit X rk) (kit (routeBlocks X)) ∧
        r'.programNodes + 3 * r'.treeCrossings ≤
          r₁.programNodes + 3 * r₁.treeCrossings + termProgramBound lam + 5 * r₁.graph.count ∧
        r'.exprNodes ≤ r₁.exprNodes + termExprBound lam + 6 * r₁.graph.count := by
  have laws := kitLaws W (routeBlocks X)
  set Lf := st.liftAt c with hLf
  set Y := ((Lf.wlpClear d).strip).clean₃ (kit (routeBlocks X)) with hYdef
  obtain ⟨huY, hpY, hvY, -, hcnY, -, hsegY, ⟨rest, hH⟩, ⟨Tu, hUv⟩⟩ := wlp_cleaned laws hu hp spot hwl
  obtain ⟨hmove, hwhite, hSY⟩ := wlp_cleaned_leaf laws hu hp spot hwl
  have hH' : (⟨Y.S.right (Y.S.left d), Y.S.right d :: Y.S.left⁻¹ (Y.S.right d) :: (Lf.wlpRecH d).1,
      .copy (.cons (Decision.Even.Open.stackOn (Lf.wlpPs d) (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right d))))) rest)⟩ :
        VRec Dt) ∈ Y.verts := by
    rw [hSY, hcnY]; exact hH
  have hU' : (⟨d, [Y.S.left d], Tu⟩ : VRec Dt) ∈ Y.verts := by rw [hSY]; exact hUv
  obtain ⟨r', h₁, E, i₁, i₂, Z, nm', e', h₂, h₃, h₄, h₅, h₆⟩ := wlp_route_cleared X rk W Y r₁ nm e ds d lam huY
    (clean_clean₃ (Kt := kit (routeBlocks X)) _) hpY hsegY hmove hwhite hH' hU' hD hI hFS hS hsp htail hX hro spot'
    hcd hki hr
  refine ⟨r', h₁, E, i₁, i₂, Z, nm', e', h₂, h₃, h₄, ?_, h₆⟩
  rw [← h₅]
  unfold uvalue
  exact hvY 0 0

end Route

end SymPlGH.Paper.Section14Record

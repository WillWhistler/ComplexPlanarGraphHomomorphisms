module

public import SymPlGH.Paper.Section14CompositeBodiesWLPMove
public import SymPlGH.Paper.Section14CompositeBodiesClear
public import SymPlGH.Paper.Section14CompositeBodiesMoveM2
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveWLPResidualSpec
public import SymPlGH.Paper.Section14RecordMoveScalarsClear

/-!
# The constructions (C1) at the unshaded doubled leaf at the matrix of the datum (Lemma 14.11; Section 14.10,
Lemma 14.43)

The clearing of the hub grows the record (`bGrow_clearVertex`). The record that the move for the term reads, the
cleared record or in the residual configuration the subdivided one, has sound forms and is cleared at the leaf
(`LeafShape`), so the forms of the bigon and of the face beyond are stored forms (`leafForms_mem`). With the emission of
the kit the unshaded doubled leaf checks the constructions (`concrete_wlp_moveSpecBodies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Open (OpenKit)

/-- **The form of the content of a face of a record with sound forms is a stored form.** -/
theorem find_form_mem_b {K : RecordKit} {Kt : OpenKit} {r : Record} (hF : r.FormsSound K Kt)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (dflt : BVForm) :
    (r.forms.find? fun h => decide (h.node = f.2.2)).getD dflt ∈ r.forms := by
  obtain ⟨g, hg, hgn⟩ := hF.2 f hf
  cases hfd : r.forms.find? (fun h => decide (h.node = f.2.2)) with
  | none =>
      rw [List.find?_eq_none] at hfd
      exact absurd (by simpa using hgn) (hfd g hg)
  | some g' => exact List.mem_of_find?_eq_some hfd

/-- **The forms of the bigon and of the face beyond** of a cleared record with sound forms are stored forms. -/
theorem leafForms_mem {K : RecordKit} {Kt : OpenKit} {s₁ s : Record} (hF : s₁.FormsSound K Kt)
    (hsf : s.forms = s₁.forms) (hfaces : ∀ f ∈ s.faces, ∃ f' ∈ s₁.faces, f'.2.2 = f.2.2) {d : ℕ}
    (hS : LeafShape s d) : s.bigonForm d ∈ s.forms ∧ s.wlpFρ d ∈ s.forms := by
  have hF' : ∀ f ∈ s.faces, (s.forms.find? fun g => decide (g.node = f.2.2)).getD ⟨f.2.2, none, none, 0⟩ ∈ s.forms :=
    by
    intro f hf
    obtain ⟨f', hf', hc⟩ := hfaces f hf
    have := find_form_mem_b hF hf' ⟨f.2.2, none, none, 0⟩
    rw [hsf, ← hc]; rw [← hc] at this; exact this
  exact ⟨hF' _ hS.faces.bigon.1, hF' _ hS.faces.beyond.1⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ) (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
  {Dc Bc Lc cw : ℕ}

open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Decision.Even.Open in
/-- **The unshaded doubled leaf checks the constructions (C1)** (Lemma 14.11 with Lemma 14.23), at the matrix of the
datum with the emission of the kit, when every wire of the kit spells at most `cw` letters. -/
theorem concrete_wlp_moveSpecBodies (W : RouteWireSystem X) (hD : 2 + 2 * cw ≤ Dc) (hB : 2 + 2 * cw ≤ Bc)
    (hL : 2 * cw ≤ Lc) (hw : ∀ w, ((concreteCat X).wl ((recordKit X rk).wire w)).length ≤ cw) :
    MoveSpecBodies D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (concreteCat X) leg Dc Bc Lc cw .unshadedLeaf
      (wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec) := by
  refine moveSpecBodies_of_bGrow D _ _ fun x r r' d hH hA hop => ?_
  have hK := recordKit_detachedLocal X rk
  have hbase : ∀ b, ((recordKit X rk).base b).tgt = [(recordKit X rk).wire b] := fun _ => rfl
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  have hH' := hH
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH'
  have hu' : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) st := hu
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
  subst hy
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
  have hoi := OState.openInv_liftAt hu hp spot
  have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
  obtain ⟨nm₁, e₁, hd₁, he₁, hs₁, hfs₁, hg₁, hq₁, hc₁, hr₁, hv₁, hl₁, hsh₁, hsp₁, hp₁, hx₁, hX₁⟩ :=
    concrete_wlpClearSpec X rk st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
  have he₁y : (e₁ y).val = (e y).val := he₁ y
  have hC : Record.BGrow (concreteCat X) leg (recordKit X rk) Dc Bc Lc cw r (wlpClear r (e y).val) :=
    bGrow_clearVertex hrun.backward hrun.treesBelow hrun.fit (r.graph.R (r.graph.L (e y).val))
  unfold wlpOp at hop
  split_ifs at hop with hR
  · -- the residual configuration
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
    set Lf := st.liftAt c
    set Y := ((Lf.wlpClear y).strip).clean₃ (kit (routeBlocks X))
    obtain ⟨huY, hpY, hvY, -, hcnY, -, hsegY, ⟨rest, hH₀⟩, ⟨Tu, hUv⟩⟩ := wlp_cleaned laws hu' hp spot hwl
    obtain ⟨hmoveY, hwhiteY, hSY⟩ := wlp_cleaned_leaf laws hu' hp spot hwl
    have hHY : (⟨Y.S.right (Y.S.left y), Y.S.right y :: Y.S.left⁻¹ (Y.S.right y) :: (Lf.wlpRecH y).1,
        .copy (.cons (Decision.Even.Open.stackOn (Lf.wlpPs y) (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right y))))) rest)⟩ :
          VRec Dt) ∈ Y.verts := by
      rw [hSY, hcnY]; exact hH₀
    have hUY : (⟨y, [Y.S.left y], Tu⟩ : VRec Dt) ∈ Y.verts := by rw [hSY]; exact hUv
    have hd₁' : DenotesE (kit (routeBlocks X)) (recordKit X rk) (wlpClear r (e y).val) nm₁ e₁ Y := hd₁
    have hhubY : Y.S.left (Y.S.left (Y.S.right y)) ≠ Y.S.right y := by
      intro h
      have eL : ∀ z, (e₁ (Y.S.left z)).val = (wlpClear r (e y).val).graph.L (e₁ z) := hd₁'.2.1.1
      have eR : ∀ z, (e₁ (Y.S.right z)).val = (wlpClear r (e y).val).graph.R (e₁ z) := hd₁'.2.1.2.1
      have h' : (wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.R (e₁ y).val)) = (wlpClear r (e y).val).graph.R (e₁ y).val := by
        rw [← eR, ← eL, ← eL, h]
      rw [he₁y, hg₁] at h'
      have := cycle_two_le r.graph (r.graph.R (e y).val) h'
      have := hA.2.2.2.2.2.2
      omega
    have hsh₁' : LeafShape (wlpClear r (e y).val) (e₁ y).val := by rw [he₁y]; exact hsh₁
    have hsp₁' : ∃ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) := by
      rw [he₁y]; exact hsp₁
    have htail₁ : ∀ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) →
        th.NoEquality ∧ (0 < th.leaves ∨ th = .nil) := by
      rw [he₁y]
      intro U cz th hs
      exact ⟨wlpClear_hubSplit_noEquality hrun.normal _ _ hs, wlpClear_hubRest hrun.normal.1 U cz th hs⟩
    have hXr := Record.treeCrossings_le hrun.normal
    have hLr := Record.treeLeaves_eq r
    have hro₁ : (wlpClear r (e y).val).treeReadouts ≤ r.treeLeaves := by rw [hr₁]; omega
    have hX₁' : (wlpClear r (e y).val).treeCrossings ≤ 4 * r.treeLeaves := by omega
    have hres₁ : (wlpClear r (e y).val).wlpResidual (e₁ y).val = true := by rw [he₁y]; exact hR
    obtain ⟨-, hIs, hSs, -⟩ :=
      wlp_route_residual X rk W Y (wlpClear r (e y).val) nm₁ e₁ ds y r.treeLeaves huY (clean_clean₃ (Kt := kit (routeBlocks X)) _) hpY
        hsegY hmoveY hwhiteY hhubY hHY hUY hd₁' hs₁ hfs₁ hsh₁' hsp₁' htail₁ hX₁' hro₁ hres₁
    rw [he₁y] at hIs hSs
    obtain ⟨r₂, hstep, -, hrun₂, -⟩ := wlp_residual_contractible X rk W x r (e y).val hH hA hR
    obtain ⟨r₀, h₀, hr₂⟩ := Option.map_eq_some_iff.mp hstep
    unfold wlpResidualOp at h₃
    rw [h₀] at h₃
    change m2Op (concreteFormOps X rk) (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀))
      ((wlpClear r (e y).val).wlpSubZ (e y).val) = some r₃ at h₃
    rw [hr₂] at h₃
    set sb := (wlpClear r (e y).val).wlpSub (e y).val
    have hsb : Record.BGrow (concreteCat X) leg (recordKit X rk) Dc Bc Lc cw (wlpClear r (e y).val) sb :=
      bGrow_of_same ⟨[], by simp [sb, Record.wlpSub]⟩ rfl rfl
    have hmem := leafForms_mem hfs₁ (s := sb) rfl
      (fun f hf => by
        have hf' : f ∈ (wlpClear r (e y).val).faces.map
            (Record.subFace (wlpClear r (e y).val).graph.count ((wlpClear r (e y).val).wlpSubDart (e y).val)) := hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
        exact ⟨g, hg, rfl⟩) hSs
    have hW : Record.BGrow (concreteCat X) leg (recordKit X rk) Dc Bc Lc cw sb r₀ :=
      bGrow_wlpStep (concreteFormOps X rk) hD hB hL hw vacScalar routeDecoder hmem.1 hmem.2 h₀
    have hDd : Record.BGrow (concreteCat X) leg (recordKit X rk) Dc Bc Lc cw r₀ (wlpDead sb (e y).val r₀) :=
      bGrow_of_same ⟨[], by simp [wlpDead]⟩ rfl rfl
    have hN : Record.BGrow (concreteCat X) leg (recordKit X rk) Dc Bc Lc cw (wlpDead sb (e y).val r₀) r₂ := by
      rw [← hr₂]; exact bGrow_normRec _
    have hM := bGrow_m2Op (Cat := concreteCat X) (leg := leg) (Dc := Dc) (Bc := Bc) (Lc := Lc) (c := cw)
      (concreteFormOps X rk) hrun₂ h₃
    exact (((((hC.trans hsb).trans hW).trans hDd).trans hN).trans hM).trans (bGrow_normRec r₃)
  · -- the move for the term
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
    obtain ⟨r₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h₃
    have hmem := leafForms_mem hfs₁ (s := wlpClear r (e y).val) rfl (fun f hf => ⟨f, hf, rfl⟩) hsh₁
    have hW : Record.BGrow (concreteCat X) leg (recordKit X rk) Dc Bc Lc cw (wlpClear r (e y).val) r₀ :=
      bGrow_wlpStep (concreteFormOps X rk) hD hB hL hw vacScalar routeDecoder hmem.1 hmem.2 h₀
    have hDd : Record.BGrow (concreteCat X) leg (recordKit X rk) Dc Bc Lc cw r₀
        (wlpDead (wlpClear r (e y).val) (e y).val r₀) := bGrow_of_same ⟨[], by simp [wlpDead]⟩ rfl rfl
    exact ((hC.trans hW).trans hDd).trans (bGrow_normRec _)

end Route

end SymPlGH.Paper.Section14Composite

module

public import SymPlGH.Paper.Section14RecordMoveWBClearPasses
public import SymPlGH.Paper.Section14RecordMoveWBClearChain
public import SymPlGH.Paper.Section14RecordMoveClearVertexSpotSecond
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvStage

/-!
# The two clearings of the vertices of a white bigon (proof of Theorem 14.10, `Clearing`)

The record clears the vertex of `i = e d`, then the vertex of `F i`. On the state this is the lift re-rooted at `d`,
the root tree of `d` made bare and its grafts moved (`wbClearX`), then the same at `φ d`; by
`WBAt.wbStage₅_eq_clears` this is the state before the two passes. When the record after each clearing describes the
canonical cleaned state after the corresponding clearing of the state, the record after both describes the canonical
cleaned state before the passes, keeps the invariants between the stages and the sound forms, and its hanging trees
without corner leaves have pieces: the vertices of a white bigon have at least three darts, so their trees are in
normal form (`wbClears_next`).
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

/-- **The state after the clearing of the vertex of `d`**: re-rooted at `d`, the root tree of `d` made bare, its grafts
moved into the host. -/
def wbClearX (X : OState Dt) (d : Dt) : OState Dt :=
  ((X.reroot (rootAtD d)).bigonRootNext d (X.wbDsX d) (X.wbRecX d).2
    (freshBlock (X.wbRooted d).ltr (X.wbRooted d).rootBareAvoid)).graftOutNext d (X.wbDsX d)
    (X.wbPartsX d).1 ((X.wbPartsX d).2.1 :: (X.wbPartsX d).2.2)

/-- **The state after the clearings of both vertices**: then re-rooted at `φ d`, the root tree of `φ d` made bare, its
grafts moved into the host. -/
def wbClearXY (X : OState Dt) (d : Dt) : OState Dt :=
  (((wbClearX X d).reroot (rootAtD (SymPlGH.Decision.Even.Open.facePerm X.S d))).bigonRootNext
    (SymPlGH.Decision.Even.Open.facePerm X.S d) (X.wbDsY d) (X.wbRecY d).2
    (freshBlock (X.wbStage₂ d).ltr (X.wbStage₂ d).rootBareAvoid)).graftOutNext
    (SymPlGH.Decision.Even.Open.facePerm X.S d) (X.wbDsY d) (X.wbPartsY d).1
    ((X.wbPartsY d).2.1 :: (X.wbPartsY d).2.2)

/-- **The state after the clearing of the vertex of `d` has the invariant.** -/
theorem WBAt.openInv_wbClearX (laws : KitLaws Kt letters decs) {X : OState Dt} {d : Dt}
    (hst : OpenInv Kt letters decs PM X) (h : WBAt X d) : OpenInv Kt letters decs PM (wbClearX X d) := by
  have inv := hst.inv
  have hst₁ := hst.wbRooted h
  have h₁ : WBAt (X.wbRooted d) d := ⟨h.move, h.white, h.shoreL⟩
  have hx₁ : (⟨d, X.wbDsX d, (X.wbRecX d).2⟩ : VRec Dt) ∈ (X.wbRooted d).verts := by
    obtain ⟨dsx, Tx, hm⟩ := h.rooted_x inv
    exact Classical.epsilon_spec (p := fun p : List Dt × CTree =>
      (⟨d, X.S.left⁻¹ d :: X.S.left⁻¹ (X.S.left⁻¹ d) :: p.1, p.2⟩ : VRec Dt) ∈ (X.wbRooted d).verts)
      ⟨(dsx, Tx), hm⟩
  obtain ⟨w₀, hw₀, hdw₀⟩ := h.disk_mem inv
  have hlegs₁ := h₁.disk_legs hst₁.inv (w := w₀) hw₀ hdw₀
  set y := SymPlGH.Decision.Even.Open.facePerm X.S d with hy
  have hdy : ∀ v ∈ X.verts, d ∈ v.root :: v.ds → y ∉ v.root :: v.ds := fun v hv hd hy' =>
    h.not_sameVertex (inv.record_sameCycle hv (by simpa [recordHas] using hd) (by simpa [recordHas, hy] using hy'))
  have hnd : ∀ v ∈ X.verts, (v.root :: v.ds).Nodup := fun v hv => inv.vert_nodup hv
  have hW : (X.reroot (rootAtD d)).reroot (rootAtD y) = X.wbRooted d := reroot_reroot_wbRooted X d hdy hnd
  set A := X.reroot (rootAtD d) with hA
  have invA : StateInv Kt letters decs PM A := inv.reroot fun v hv hm => by
    unfold rootAtD at hm ⊢
    by_cases hdv : d ∈ v.ds
    · rw [if_pos hdv]; exact h.black_d
    · rw [if_neg hdv]; exact inv.root_black hv
  have hstA : OpenInv Kt letters decs PM A := ⟨invA, hst.marks.reroot _, hst.roots.reroot _, hst.supply⟩
  have hndA : ∀ v ∈ A.verts, (v.root :: v.ds).Nodup := fun v hv => invA.vert_nodup hv
  have hyX : y ∉ d :: X.wbDsX d := fun hy' =>
    h.not_sameVertex (hst₁.inv.record_sameCycle hx₁ (by simp [recordHas]) (by simpa [recordHas, hy] using hy'))
  have hxA : (⟨d, X.wbDsX d, (X.wbRecX d).2⟩ : VRec Dt) ∈ A.verts :=
    mem_of_mem_reroot_miss hndA (by rw [hW]; exact hx₁) hyX
  obtain ⟨B, gs, ch, rest, eB, hpB, hstB, -, -, -, -, -, hxB, hgB, -, -⟩ :=
    hstA.bigonRootNext_spec laws hxA hlegs₁.1 (freshBlock_spec hstA.supply _)
  have epx : (gs, ch, rest) = X.wbPartsX d := hpB
  obtain rfl : gs = (X.wbPartsX d).1 := by rw [← epx]
  obtain rfl : ch = (X.wbPartsX d).2.1 := by rw [← epx]
  obtain rfl : rest = (X.wbPartsX d).2.2 := by rw [← epx]
  obtain ⟨C, eC, hstC, -⟩ := hstB.graftOutNext_spec laws hxB hgB
  have e : C = wbClearX X d := by rw [eC, eB]; rfl
  rw [← e]
  exact hstC

section Clears

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The two clearings of the vertices of a white bigon on records.** -/
theorem wbClears_next (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (laws : KitLaws Kt letters decs) {X : OState Dt} {d : Dt} (hX : OpenInv Kt letters decs PM X) (h : WBAt X d)
    {ds₀ : List Dt} (hp : X.pieces = [.face ds₀])
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (X.canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hN : r.TreesNormal)
    (C₁ : ∃ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e) ((wbClearX X d).canon Kt))
    (C₂ : ∀ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e) ((wbClearX X d).canon Kt) →
      ∃ nm₂, DenotesE Kt K ((r.clearVertex (e d).val).clearVertex
          (clearEnum r (e d).val e (SymPlGH.Decision.Even.Open.facePerm X.S d)).val) nm₂
        (clearEnum _ _ (clearEnum r (e d).val e)) ((wbClearXY X d).canon Kt)) :
    ∃ (nm₂ : Naming) (e₂ : Dt ≃ Fin ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.count),
      (∀ x, (e₂ x).val = (e x).val) ∧
      DenotesE Kt K ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) nm₂ e₂ ((X.wbStage₅ d).canon Kt) ∧
      StageInv K letters ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) ∧
      ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).FormsSound K Kt ∧
      ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).StretchPieces := by
  have hdim : K.A.dim = Kt.dim := hD.1
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hFd : r.graph.F (e d).val = (e φd).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    rw [← hR, ← hL, hφ]; rfl
  rw [hFd]
  obtain ⟨nm₁, hD₁⟩ := C₁
  obtain ⟨nm₂, hD₂⟩ := C₂ nm₁ hD₁
  have hX₂ : wbClearXY X d = X.wbStage₅ d := WBAt.wbStage₅_eq_clears laws hX h
  rw [hX₂] at hD₂
  -- the first clearing
  have hu := uinv_canon_of_stateInv hX.inv hX.supply hp
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu hD hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, hF₁⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  have hP₁ := clearVertex_stretchPieces hN.stretchPieces (hs₁.hub_normal_at (linv_linv_ne hL h.left_left_ne))
  -- the second clearing
  have hX₁ := WBAt.openInv_wbClearX laws hX h
  have hu₁ := uinv_canon_of_stateInv hX₁.inv hX₁.supply (ds := ds₀) hp
  obtain ⟨v₁, hv₁, hyv₁⟩ := uinv_vert_of_dart hu₁ φd
  have hs₂ : ClearSpot (r.clearVertex (e d).val) (e φd).val :=
    clearSpot_clearVertex hD hN h.not_sameVertex (fun _ => rfl) hu₁ hD₁ hS₁ hv₁ hyv₁ h.black_phi
  have hs₂' : ClearSpot (r.clearVertex (e d).val) (clearEnum r (e d).val e φd).val := hs₂
  obtain ⟨hS₂, hF₂⟩ := Record.clearVertex_stageInv hK hdim PL M hS₁ hF₁ hs₂
  have hL₁ : ∀ x, (clearEnum r (e d).val e (X.S.left x)).val =
      (r.clearVertex (e d).val).graph.L (clearEnum r (e d).val e x).val := fun x => hD₁.2.1.1 x
  have hP₂ := clearVertex_stretchPieces hP₁ (hs₂'.hub_normal_at (linv_linv_ne hL₁ h.left_left_phi_ne))
  exact ⟨nm₂, clearEnum _ _ (clearEnum r (e d).val e), fun _ => rfl, hD₂, hS₂, hF₂, hP₂⟩

end Clears

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeBeyondValue
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvFaces

/-!
# The unshaded bigon on records: the faces of the merge (Theorem 14.10)

The record after the merge (`Record.mergeOp`) describes the faces of the cleaned state after the merge
(`mergeOp_faces_match`): its faces are the old ones with the disk removed and the face beyond changed
(`mergeOp_faces_form`); the faces it keeps read as before, and the face beyond matches by `merge_beyond_inner` or
`merge_beyond_outer_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- The entry beyond is merged alike in records with the same code, trees and stretches. -/
theorem Record.mgFaceB_congr {r r' : Record} (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) (hg : r'.graph = r.graph)
    (hvt : r'.vertexTrees = r.vertexTrees) (hst : r'.stretches = r.stretches) :
    r'.mgFaceB i ρ = r.mgFaceB i ρ := by
  funext f
  simp only [Record.mgFaceB, Record.mgTreeX, Record.mgKzN, Record.stretchItems, hg, hvt, hst]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The faces after the merge, as a map and a filter.** -/
theorem mergeOp_faces_form (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) {r : Record} {i : ℕ} {vis : Bool} {cD c : ℕ}
    (hnd : (r.faces.flatMap Prod.fst).Nodup)
    (hfa : (r.mgContent i vis ops).faces = (r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
      (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c)))
    (hg : (r.mgContent i vis ops).graph = r.graph) (hvt : (r.mgContent i vis ops).vertexTrees = r.vertexTrees)
    (hst : (r.mgContent i vis ops).stretches = r.stretches) :
    (r.mergeOp i vis ops).faces = ((r.faces.map fun F => if r.graph.mgKz i ∈ F.1 then
        r.mgFaceB i (r.mgRoot i vis) (F.1, F.2.1, c) else F).filter fun F => !decide (i ∈ F.1)).map
      (renumberFace (ubKeep r.graph i)) := by
  rw [Record.mergeOp_faces_eq ops hfa hg, Record.mgFaceB_congr i _ hg hvt hst]
  unfold Record.faceIdx
  rw [faces_modify_erase r.faces hnd (r.graph.mgKz i) i (fun f => (f.1, f.2.1, cD)) (fun f => (f.1, f.2.1, c))
    (r.mgFaceB i (r.mgRoot i vis)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

variable {D : Type} [Fintype D] [DecidableEq D]
variable {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Match

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The faces after the merge on records** match the cleaned state after the merge. -/
theorem mergeOp_faces_match (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (vis : Bool)
    (hsh : MergeContentShape r (e pl.d).val vis)
    (hdiskP : ∀ κ p, r.mgS (e pl.d).val vis = [⟨κ, some true, p⟩] →
      Record.faceReading (r.mgFD (e pl.d).val) = rootItems (r.mgRoot (e pl.d).val vis) ++ [⟨κ, some false, p⟩] ∧
        r.mgDiskPre (e pl.d).val vis = rootItems (r.mgRoot (e pl.d).val vis))
    (hdiskB : r.mgS (e pl.d).val vis = [] →
      Record.faceReading (r.mgFD (e pl.d).val) = rootItems (r.mgRoot (e pl.d).val vis))
    (hshape : MergeShape r nm (e pl.d).val (r.mgRoot (e pl.d).val vis) pl.W pl.a pl.b)
    {m' : ℕ} (e' : (move.cut st.C).Dart ≃ Fin m')
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d).val) (e ((move.cut st.C).flag y))) :
    ∃ outer inner, (r.mergeOp (e pl.d).val vis ops).faces = outer :: inner ∧
      (∃ ds₀, ((st.mgNext Kt move).strip.canonU Kt).pieces = [.face ds₀] ∧
        FaceMatch K (r.mergeOp (e pl.d).val vis ops) nm e' ((st.mgNext Kt move).strip.canonU Kt).frame.dc.entry
          ((st.mgNext Kt move).strip.canonU Kt).ltr outer ds₀ ((st.mgNext Kt move).strip.canonU Kt).outerMap
          ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading) ∧
      ∃ ws : List (WRec (move.cut st.C).Dart), ws.Perm ((st.mgNext Kt move).strip.canonU Kt).whites ∧
        List.Forall₂ (fun f (w : WRec (move.cut st.C).Dart) =>
          FaceMatch K (r.mergeOp (e pl.d).val vis ops) nm e' ((st.mgNext Kt move).strip.canonU Kt).frame.dc.entry
            ((st.mgNext Kt move).strip.canonU Kt).ltr f w.ds w.R
            (((st.mgNext Kt move).strip.canonU Kt).frame.dc.reading w.ds)) inner ws := by
  set i := (e pl.d).val with hi
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0 := hD.2.1.2.1
  have hu₀ : UInv Kt letters decs PM st.strip := OState.uinv_strip inv hsup hp
  have huc : UInv Kt letters decs PM (st.strip.canonU Kt) := uinv_canonU hu₀ hp
  have hnd := hS.facesNodup.1
  have hkz : r.graph.mgKz i = (e (st.mgKz pl)).val := by
    show r.graph.Linv (r.graph.Linv (e pl.d).val) = _
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]; rfl
  obtain ⟨fm, more, es, hprog, -, -, -, -, hfmn, -, -, -, hval0, -, -, -, hg, hvt, hst, -, -, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  have hprog' : (r.mergeOp i vis ops).program = r.program ++ more := hprog
  have hfaces := mergeOp_faces_form ops hnd hfa hg hvt hst
  -- the chain and the sides
  have hX : ∃ w ∈ r.vertexTrees, w.1 = i := by
    have hm : cleanV (st.mgX pl) ∈ (st.strip.canonU Kt).verts := by
      rw [canonU_strip_verts, dat.verts]; exact List.mem_cons_self
    obtain ⟨w, hw, hw1⟩ := List.mem_map.mp (mg_root_mem hD hm)
    exact ⟨w, hw, hw1⟩
  have hch := merge_chain_state inv dat hD hshape.root
  obtain ⟨hSl, hρl, hρn⟩ := merge_side_legs hD huc hS pl.d vis hsh hshape hshape.root hX
    (fun w hw hw1 body Ar rest hw2 hbody hAr => by
      rcases hch w hw hw1 body Ar rest hw2 hbody hAr with ⟨κ, p, inv', hA, -, h⟩ | ⟨hA, -, h⟩
      · exact Or.inl ⟨κ, p, inv', hA, h⟩
      · exact Or.inr ⟨hA, h⟩)
  have hkb : st.black (st.mgKz pl) = true := dat.black_kz inv
  obtain ⟨hRo, hRn, hoffR, honR⟩ := merge_beyond_facts hD huc hS pl.d vis hkb hsh hSl hρl hρn hprog' fm.node
  have hhval := merge_hval inv dat hsup hp hD hS hF hK hdim PL ops M hbl vis hsh hdiskP hdiskB hshape
  rw [← hfmn] at hhval
  -- the face beyond is the face of the dart of `P`
  have hfB : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB; rw [List.getD_eq_getElem _ _ hsh.fB_lt]; exact List.getElem_mem _
  have hbeyond : ∀ F ∈ r.faces, (e (st.mgKz pl)).val ∈ F.1 → F = r.mgFB i := fun F hF hk => by
    have h := (faces_findIdx_getD (([], [], 0) : List ℕ × List (List RItem) × ℕ) r.faces hnd F hF _ hk).2
    unfold Record.mgFB Record.faceIdx
    rw [hkz, h]
  refine merge_faces inv dat move e hL hR hD.2.1.2.2.2.2.2.2.2 e' he' (fun F => r.mgFaceB i (r.mgRoot i vis) (F.1, F.2.1, fm.node))
    (fun _ => rfl) (by rw [hfaces, hkz]) ?_ ?_ ?_ hnd hS.facesNodup.2.1
  · -- the faces kept
    intro F hF _ _
    exact merge_kept_faces hS hprog' (fun j hj => by
      rw [show nodeValue K (r.mergeOp i vis ops) j = nodeValue K (r.mgContent i vis ops) j by unfold nodeValue; rfl]
      exact hval0 j hj) F hF
  · -- the inner face beyond
    intro F hF hk w hw hkw hf
    obtain rfl := hbeyond F hF hk
    have hlt : ∀ j ∈ (r.mgFB i).1, j < r.graph.count := hS.facesNodup.2.1 _ hfB
    rw [hkz] at hRn honR
    show FaceMatch _ _ _ _ _ _ ((r.mgFB i).1.map (rankBelow (ubKeep r.graph i)),
      (r.mgFB i).2.1.modify ((r.mgFB i).1.idxOf (r.graph.mgKz i))
        (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis)), fm.node) _ _ _
    rw [hkz]
    exact merge_beyond_inner inv dat move hsup hp e hL hR hdim e' he' w hw hkw (r.mgFB i).1 (r.mgFB i).2.1
      (r.mgFB i).2.2 fm.node hf hlt _ _ _ hRo hRn (fun k hk _ => hoffR k hk) honR hhval
  · -- the outer face beyond
    intro ds₀' hp' hkw F hF hk hf
    obtain rfl := hbeyond F hF hk
    have hlt : ∀ j ∈ (r.mgFB i).1, j < r.graph.count := hS.facesNodup.2.1 _ hfB
    rw [hkz] at hRn honR
    show FaceMatch _ _ _ _ _ _ ((r.mgFB i).1.map (rankBelow (ubKeep r.graph i)),
      (r.mgFB i).2.1.modify ((r.mgFB i).1.idxOf (r.graph.mgKz i))
        (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis)), fm.node) _ _ _
    rw [hkz]
    exact merge_beyond_outer_of inv dat move hsup hp' e hL hR hdim e' he' hkw (r.mgFB i).1 (r.mgFB i).2.1
      (r.mgFB i).2.2 fm.node hf hlt _ _ _ hRo hRn (fun k hk _ => hoffR k hk) honR hhval

end Match

end SymPlGH.Paper.Section14Record

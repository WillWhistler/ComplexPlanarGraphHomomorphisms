module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeTreeShape

/-!
# The unshaded bigon on records: the record after the merge describes the cleaned state after the merge
(Theorem 14.10)

`mergeOp_denotesE`: the record after the merge (`Record.mergeOp`) describes the cleaned state after the merge
(`OState.mgNext`, marks stripped and every ghost removed at once), with the darts numbered by rank, when the record
before the merge describes the cleaned state before it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Main

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The record after the merge describes the cleaned state after the merge.** -/
theorem mergeOp_denotesE (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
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
    (hshape : MergeShape r nm (e pl.d).val (r.mgRoot (e pl.d).val vis) pl.W pl.a pl.b) :
    ∃ e' : (move.cut st.C).Dart ≃ Fin (r.mergeOp (e pl.d).val vis ops).graph.count,
      (∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d).val) (e ((move.cut st.C).flag y))) ∧
      DenotesE Kt K (r.mergeOp (e pl.d).val vis ops) nm e' ((st.mgNext Kt move).strip.canonU Kt) := by
  set i := (e pl.d).val with hi
  set r' := r.mergeOp i vis ops with hr'
  have hu₀ : UInv Kt letters decs PM st.strip := OState.uinv_strip inv hsup hp
  have huc : UInv Kt letters decs PM (st.strip.canonU Kt) := uinv_canonU hu₀ hp
  have hpX : (st.mgNext Kt move).pieces = [.face (pullList (move.cut st.C).flag ds₀)] := merge_pieces move hp
  have huX : UInv Kt letters decs PM ((st.mgNext Kt move).strip.canonU Kt) :=
    uinv_canonU (OState.uinv_strip (StateInv.mgNext inv dat move) hsup hpX) hpX
  obtain ⟨fm, more, es, hprog, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨hV', hSt', hG'⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  have hprog' : r'.program = r.program ++ more := hprog
  have htree : MergeTreeShape r i vis := mergeTreeShape_of_state inv dat hsup hp hD hS vis hshape
  obtain ⟨-, -, -, -, hkeyed, -⟩ := Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh htree
  -- the trees of the record after the merge read nodes of the program before it
  have hbv : ∀ w ∈ r'.vertexTrees, w.2.NodesBelow r.program.length := by
    intro w hw
    rw [hV'] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact Record.mgVertex_prop r i (r.mgRoot i vis) (fun t => t.NodesBelow r.program.length)
      (fun root k t h => RTree.dropAt_nodesBelow root k t h) v
      (hS.treesBelow v.2 (List.mem_append_left _ (List.mem_map_of_mem hv)))
  have hbs : ∀ s ∈ r'.stretches, ∀ g ∈ s.2, g.2.NodesBelow r.program.length := by
    intro s hs g hg'
    rw [hSt'] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    exact hS.treesBelow g.2 (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨s₀, List.mem_of_mem_filter hs₀, List.mem_map_of_mem hg'⟩))
  obtain ⟨e', he', hdarts, hvts, hfrs⟩ := merge_denotes_base inv dat move hD hshape hG' hV' hSt' hprog'
    hS.backward hbv hbs
  have hfaces := mergeOp_faces_match inv dat move hsup hp hD hS hF hK hdim PL ops M hbl vis hsh hdiskP hdiskB
    hshape e' he'
  refine ⟨e', he', hD.1, ⟨hdarts.1, hdarts.2.1, hdarts.2.2.1, hdarts.2.2.2.1, hdarts.2.2.2.2, hvts, hfrs, hfaces⟩,
    ?_, ?_, ?_, ?_⟩
  · exact letters_of_darts huX e' hvts hfrs hkeyed hdarts.2.2.1
  · -- the readout words
    intro t ht o ho
    have hsub : ∀ v : ℕ × RTree, ∀ o ∈ (r.mgVertex i (r.mgRoot i vis) v).2.readoutLeaves, o ∈ v.2.readoutLeaves := by
      intro v o ho
      simp only [Record.mgVertex] at ho
      split at ho
      · exact RTree.readoutLeaves_dropAt_sub _ _ _ o ho
      · split at ho
        · exact RTree.readoutLeaves_dropAt_sub false (r.mgKbN i) v.2 o ho
        · exact ho
    obtain ⟨t₀, ht₀, ho₀⟩ : ∃ t₀ ∈ r.rtrees, o ∈ t₀.readoutLeaves := by
      simp only [Record.rtrees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
      rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, g, hg', rfl⟩
      · rw [hV'] at hw
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hv), hsub v o ho⟩
      · rw [hSt'] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
        exact ⟨g.2, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, List.mem_of_mem_filter hs₀,
          List.mem_map_of_mem hg'⟩), ho⟩
    have hn : o.2.2.1 < r.program.length := RTree.readout_below_mg t₀ (hS.treesBelow t₀ ht₀) o ho₀
    rw [hprog', WordProgram.word_append _ _ hn]
    exact hD.2.2.2.1 t₀ ht₀ o ho₀
  · -- the legs
    have hWpre := white_fringeLegs huc e hD.2.1.2.2.2.2.2.1 hD.2.1.2.2.2.2.2.2.1 hS.stretchesKeyed hD.2.2.2.2.1
    refine legs_of_darts huX e' hvts hfrs hkeyed fun y hy => ?_
    have hf : ((st.mgNext Kt move).strip.canonU Kt).fringes y = (st.strip.canonU Kt).fringes ((move.cut st.C).flag y) := by
      have h := congrArg Deco.fringes (merge_canon_deco inv dat move (Kt := Kt))
      exact congrFun h y
    have hc : (st.strip.canonU Kt).C.faceColour ((move.cut st.C).flag y) = false := by
      have := (move.cut st.C).faceColour y
      show st.C.faceColour ((move.cut st.C).flag y) = false
      rw [← this]; exact hy
    have := hWpre _ hc
    show (((st.mgNext Kt move).strip.canonU Kt).fringes y).flatMap (fun f => f.2.legs) = []
    rw [hf]
    exact this
  · exact corners_of_darts huX e' hvts hfrs hkeyed

end Main

end SymPlGH.Paper.Section14Record

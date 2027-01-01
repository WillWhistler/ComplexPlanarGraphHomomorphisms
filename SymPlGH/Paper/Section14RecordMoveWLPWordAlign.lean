module

public import SymPlGH.Paper.Section14RecordMoveWLPBigonAlign
public import SymPlGH.Paper.Section14RecordMoveM2InvContentWord
public import SymPlGH.Paper.Section14RecordNormRecItems

/-!
# The strings of the bigon read on the state (Lemma 14.11)

When the record describes the stripped state, the near side of `U` and the interval read, through the pairs of the
move, the dual of the string of the stack of `P_i` and the word of the interval (`wlp_word_align`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Bigon

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)

include inv dat in
theorem wlp_bigon_state_legs {K : RecordKit} {lr : List ℕ} {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE Kt K r nm e c.strip) (hI : StageInv K lr r) (hT : LeafTrees r (e pl.d).val)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts)  :
    r.leafU (e pl.d).val = U ∧ readingLegs r.program nm (leafNear U) = stackFirst pl.ps ∧
      readingLegs r.program nm ((r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems)) =
        intervalLegs (c.lpInterval pl) := by
  obtain ⟨-, ⟨hL, hR, hSh, -, -, hvs, hfr, hfold⟩, -, -, -, -⟩ := hD
  have hU : r.leafU (e pl.d).val = U := by unfold Record.leafU; rw [hs]
  have r₂e : r.graph.leafR₂ (e pl.d).val = (e (c.lpR₂ pl)).val := by
    unfold DartCode.leafR₂ OState.lpR₂
    rw [show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hL _).symm,
      show r.graph.R (e (c.S.left pl.d)) = _ from (hR _).symm]
    rfl
  have hs' : hubSplit (r.vertexTreeAt (e (c.lpR₂ pl)).val) = some (U, cz, th) := r₂e ▸ hs
  have hcross : StackIsCrossing r.program nm pl.ps U :=
    (hub_stack_cross (inv.cname_mark _ (dat.black_ki inv)) hs' (wlp_hub_old dat e hvs hT.vertexKeys).2).2
  -- the interval
  have hfr₀ : ∀ x, List.Forall₂ (FringeRel Kt r.program nm) (c.fringes x) (r.stretchAt (e x).val) := hfr
  have hIntRel : List.Forall₂ (FringeRel Kt r.program nm) (c.lpInterval pl) (r.leafInterval (e pl.d).val) := by
    obtain ⟨wU, hwU, hrootU, hmU⟩ := wlp_vertex_of_state hvs dat.memU
    have e₁ : r.vertexTreeAt (e pl.d).val = wU.2 := by
      rw [show (e pl.d).val = wU.1 from hrootU]; exact vertexTreeAt_of_mem hT.vertexKeys hwU
    have e₂ : CTree.stripMarks pl.Tu = pl.Tu := by
      have hl := (dat.u_legs inv).2
      exact CTree.stripMarks_of_not (by rw [hl]; simp) (by rw [hl]; simp)
    have hTu : CTree.Matches Kt (c.C.shore pl.d) pl.Tu ((r.vertexTreeAt (e pl.d)).toCTree r.program nm) := by
      rw [e₁]
      have := hmU
      simp only [stripV, OState.lpU, e₂] at this
      exact this
    unfold OState.lpInterval Record.leafInterval
    rw [show r.graph.R (e pl.d) = (e (c.S.right pl.d)).val from (hR _).symm,
      show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hL _).symm]
    exact List.rel_append (hfr₀ _) (List.Forall₂.cons ⟨hSh pl.d, hSh pl.d ▸ hTu⟩ (hfr₀ _))
  have hIntTrees : ∀ t ∈ r.leafInterval (e pl.d).val, t.2 ∈ r.trees := fun t ht => by
    unfold Record.leafInterval at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact mem_trees_of_stretchAt ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact mem_trees_of_vertex hT.leafTree
    · exact mem_trees_of_stretchAt ht
  set I := (r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems) with hIdef
  have hIntLegs : readingLegs r.program nm I = intervalLegs (c.lpInterval pl) :=
    stretch_readingLegs hIntRel fun t ht => hI.fit _ (hIntTrees t ht)
  have hnear := near_readingLegs hcross
  exact ⟨hU, hnear, hIntLegs⟩

include inv dat in
/-- **The near side of `U` and the interval read the dual of the string of the stack and the word of the interval.** -/
theorem wlp_word_align {K : RecordKit} {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE Kt K r nm e c.strip) (hI : StageInv K letters r) (hT : LeafTrees r (e pl.d).val)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts) (hsup : Supply c.ltr)
    {ds : List Dt} (hp : c.pieces = [.face ds]) :
    itemsString r.program ((leafNear (r.leafU (e pl.d).val)).map r.wlpItemPair) ++
      itemsString r.program (((r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems)).map r.wlpItemPair) =
        WordNode.dualWord (Decision.Even.Open.stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl) := by
  obtain ⟨hU, hnear, hIntLegs⟩ := wlp_bigon_state_legs inv dat e hD hI hT hs hFU hdout
  obtain ⟨A, hFR, hAP⟩ := wlp_bigon_reading inv dat e hD hI hT hs hFU hdout
  have hu : UInv Kt letters decs PM c.strip := OState.uinv_strip inv hsup hp
  obtain ⟨-, ⟨-, -, hSh, -, -, hvs, hfr, -⟩, hlet, hro, -, -⟩ := hD
  have hTl := trees_letters_of hu e hSh hvs hfr hI.stretchesKeyed hlet hro
  have hil := items_letters (ltr := c.strip.ltr) hI.keysNodup hTl
  set I := (r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems)
  have hmem : ∀ it ∈ leafNear (r.leafU (e pl.d).val) ++ I, it ∈ r.rtrees.flatMap RTree.ritems := by
    intro it hit
    refine hI.itemsOfTrees it (List.mem_flatMap.mpr ⟨_, hFU.bigon.1, ?_⟩)
    have h₁ : it ∈ Record.faceReading (r.faceWith (e pl.d).val) := by
      rw [hFR]
      rw [← hAP] at hit
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
    obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp h₁
    exact List.mem_flatten.mpr ⟨its, List.mem_reverse.mp hits, hit'⟩
  rw [itemsString_wlpItemPair, itemsString_wlpItemPair, ← List.flatMap_append]
  have e₁ : (leafNear (r.leafU (e pl.d).val) ++ I).flatMap r.itemWord =
      (readingLegs r.program nm (leafNear (r.leafU (e pl.d).val) ++ I)).map c.ltr := by
    unfold readingLegs
    rw [List.map_flatMap]
    exact (List.flatMap_congr fun it hit => (hil it (hmem it hit)).symm).symm |>.symm
  rw [e₁, readingLegs_app_fuse, hU, hnear, hIntLegs, List.map_append]
  obtain ⟨-, hrd⟩ := inv.stack_first dat.mem_h
  rw [(stack_sides_read hrd).1, dat.intervalWord_eq inv]
  rfl

end Bigon

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubNodes
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubBoxScratch

/-!
# The final digon: the two faces before the last retirement are tracked (Lemma
14.39(d))

On the scratch record the box of the hub is a face spelling the duals of the entries of the contour of the closed tree
`th₀` of the hub backwards, one entry each, and the content left by the leaf a face spelling the entries
(`SlAt.hubBox_scratch`). The record before the last retirement (`Record.slHubDone`) has the program and the
expressions of the record after the move, which extend those of the box; so its two contents have the target items of
the scratch record. A fresh crossing of the hub, with the inverse passage, has as node the node of the regrouping at
its entry, whose string is the dual of the string of the entry (`slRegroupNodes_spec`): its far side reads the string
of the entry and its near side its dual. So `W` is tracked by the far sides of the fresh crossings and the box face by
their near sides backwards (`slHubFacts_tracks`), and with the nodes of the fresh crossings
(`slHubFacts_nodes`) and the cover of the faces the facts of the record before the last retirement hold
(`slHubFactsFinal_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The target items of a content spelling a list of words.** -/
theorem Record.FaceW.legs_sl {K : RecordKit} {s : Record} {fi : ℕ} {W : List Word} (h : s.FaceW K fi W) :
    ∃ G : List (List Item), s.exprLegs K (s.contentOf fi) = some ([], G.flatten) ∧
      W = G.map (itemsWord s.program) ∧ ∀ l ∈ G, ∀ x ∈ l, x.InProgram s.program := by
  obtain ⟨fm, hfm, S, G, h1, -, h3, h4⟩ := h
  rw [← Record.find?_node_eq hfm]
  exact ⟨G, h1, h3, fun l hl x hx => (h4 l hl x hx).1⟩

/-- The far side of a crossing with the inverse passage reads the dual of the string of its node. -/
theorem Record.itemWord_far_inv {s : Record} {κ Q : ℕ} (hinv : (Record.crossingInvs s).lookup κ = some true) :
    s.itemWord ⟨κ, some true, Q⟩ = WordNode.dualWord (s.program.word Q) := by
  have h := Record.passOf_eq_lookup s κ
  unfold Record.passOf at h
  unfold Record.itemWord
  rw [h, hinv]; rfl

/-- The near side of a crossing with the inverse passage reads the string of its node. -/
theorem Record.itemWord_near_inv {s : Record} {κ Q : ℕ} (hinv : (Record.crossingInvs s).lookup κ = some true) :
    s.itemWord ⟨κ, some false, Q⟩ = s.program.word Q := by
  have h := Record.passOf_eq_lookup s κ
  unfold Record.passOf at h
  unfold Record.itemWord
  rw [h, hinv]
  exact dualWord_dualWord _

theorem slScratch_contentOf_one (F : List (List ℕ × List (List RItem) × ℕ)) (forms₀ forms₁ : List BVForm)
    (rf rf' : Record × BVForm) (hF : 0 < F.length) :
    (Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 forms₁ rf').contentOf 1 = rf.2.node := by
  have h := slScratch_contentOf (F := F) (iW := 0) (forms₀ := forms₀) (rf := rf) hF
  unfold Record.contentOf at h ⊢
  rw [← h]
  rfl

section Tracks

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
/-- **The two faces of the record before the last retirement of the final digon are tracked** (see the head of the
file). -/
theorem slHubFacts_tracks (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) (hBF : DetachedBoxForm K Kt letters decs test scale)
    {x : Input D} {r r' : Record} {d N N' : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    (∃ tB, Record.FaceTrack K (r.slHubDone ops scale r' d N N') 0 (slFarIts (r.slPsH ops scale r' d N N')) tB) ∧
      ∃ tD, Record.FaceTrack K (r.slHubDone ops scale r' d N N') 1
        (slNearIts (r.slPsH ops scale r' d N N')).reverse tD := by
  set s := r.slHubDone ops scale r' d N N' with hs
  set ps := r.slPsH ops scale r' d N N' with hps
  -- the shape of the final digon
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  have h4 : r.graph.count = 4 := by
    obtain ⟨-, hg, -, -, hcase'⟩ := shadedLeafOp_some ops test scale hop
    have hvt : r'.vertexTrees = [] := by
      rcases hcase' with ⟨-, -, hv, -, -⟩ | ⟨hf', -⟩
      · exact hv
      · rw [hfin] at hf'; cases hf'
    obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden', hu', -, -, -, -⟩ := hH'
    have h0 := count_zero_of_denotes hden' hu' hvt
    have := slCode_count hde ha
    rw [← hg, h0] at this; omega
  obtain ⟨h2, hst⟩ := sl_final_layout hde hu hI ha hfin h4
  -- the passages of the fresh crossings
  have hT := slHubDone_trees ops scale r r' d N N' hst
  have hV := slHubV_nil r d h2 hS.ix_lt hS.iy_lt hS.ix_ne
  have hinvS : Record.crossingInvs s = ps.map fun x => (x.1, true) := by
    unfold Record.crossingInvs
    rw [hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, crossingsKI_fresh]; rfl
  have hall : ∀ y ∈ ps.map (fun x => (x.1, true)), y.2 = true := fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; rfl
  have hlk : ∀ y ∈ ps, (Record.crossingInvs s).lookup y.1 = some true := fun y hy => by
    rw [hinvS]; exact lookup_all_true_sl hall (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) hy)
  -- the scratch record of the box of the hub
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨g, fD, fB, ⟨mb, hmb⟩, hc₃⟩ := hAt.hubBox_scratch laws hK PL ops hrot M hbl hBF hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩, ⟨more, hmore⟩⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  set SH := Record.slScratch (([], [], 0) ::
    (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).faces) 0
    (r.slForms₀ d ++ [(r.slRf₃ ops scale d N).2]) (r.slBoxH ops scale d N N') with hSH
  have hSE : SH.Extends s := ⟨⟨m₁, by show r'.program = _; rw [hp']; exact hm₁⟩,
    ⟨n₁, by show r'.exprs = _; rw [he']; exact hn₁⟩⟩
  have hleg : ∀ i, i < SH.exprs.length → s.exprLegs K i = SH.exprLegs K i := fun i hi =>
    exprLegs_extend hK hSE g.old.backward g.old.below (itemsOn_of_wellTyped g.old.typed) i hi
  -- the words of the nodes of the fresh crossings
  have hSp : SH.program = (r.slBoxH ops scale d N N').1.program := rfl
  have hcB : ∀ y ∈ (r.slTh₀ d).contour, y.1 < (r.slBoxH ops scale d N N').1.program.length := fun y hy => by
    rw [hmb, List.length_append]; have := hc₃ y hy; omega
  obtain ⟨-, -, -, -, hlt, hnw, -, -⟩ := slRegroupNodes_spec (letters := letters) hK (r.slTh₀ d).contour
    (r := (r.slBoxH ops scale d N N').1) g.old.backward g.old.below g.on g.ne hcB
  have hsp : s.program = (r.slNVH ops scale d N N').2 ++ more := by
    show r'.program = _; rw [hp']; exact hmore
  have hword : ∀ q ∈ (r.slNVH ops scale d N N').1, s.program.word q = (r.slNVH ops scale d N N').2.word q :=
    fun q hq => by rw [hsp]; exact WordProgram.word_append _ _ (hlt q hq)
  have hcw : ∀ y ∈ (r.slTh₀ d).contour, crossWord (r.slBoxH ops scale d N N').1.program y.1 y.2 =
      crossWord (r.slRf₃ ops scale d N).1.program y.1 y.2 := fun y hy => by
    rw [hmb]; exact crossWord_append_sl _ (hc₃ y hy) _
  have hNVw : (r.slNVH ops scale d N N').1.map s.program.word =
      (r.slTh₀ d).contour.map fun y => WordNode.dualWord (crossWord (r.slRf₃ ops scale d N).1.program y.1 y.2) := by
    rw [List.map_congr_left hword]
    show (slRegroupNodes (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour).1.map
      (slRegroupNodes (r.slBoxH ops scale d N N').1.program (r.slTh₀ d).contour).2.word = _
    rw [hnw]
    exact List.map_congr_left fun y hy => by rw [hcw y hy]
  have hpsS : ps.map Prod.snd = (r.slNVH ops scale d N N').1 := Record.slPsH_snd ops scale r r' d N N'
  have hkeys := Record.slPsH_keys ops scale r r' d N N'
  have hnd := vacPair_far_near_nodup hkeys
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨?_, ?_⟩
  · -- `W`: the content left by the leaf, spelling the entries
    obtain ⟨G, hG, hW, hin⟩ := Record.FaceW.legs_sl fB
    rw [slScratch_contentOf_one _ _ _ _ _ (by simp [Record.slScratchF])] at hG
    refine ⟨G.flatten, ⟨show 0 < 2 by decide, faceReading_single _ _ _, ?_, ?_, hnd.1⟩⟩
    · show s.exprLegs K (r.slRf₃ ops scale d N).2.node = _
      rw [hleg _ (Record.exprLegs_lt hG)]; exact hG
    · have hin' : ∀ it ∈ G.flatten, it.InProgram SH.program := fun it hit => by
        obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hit; exact hin l hl it hx
      have e1 : itemsWord s.program G.flatten = itemsWord SH.program G.flatten := by
        rw [show s.program = SH.program ++ m₁ from by show r'.program = _; rw [hp']; exact hm₁]
        exact itemsWord_append_prog _ _ _ hin'
      rw [e1, itemsWord_flatten_map, ← hW]
      have e2 : (slFarIts ps).flatMap s.itemWord =
          (((r.slNVH ops scale d N N').1.map s.program.word).map WordNode.dualWord).flatten := by
        rw [← hpsS]
        unfold slFarIts
        rw [List.flatMap_map, List.map_map, List.map_map, List.flatMap_def]
        congr 1
        exact List.map_congr_left fun y hy => Record.itemWord_far_inv (hlk y hy)
      rw [e2, hNVw, List.map_map]
      congr 1
      exact (List.map_congr_left fun y _ => dualWord_dualWord _).symm
  · -- the box face: the box of the hub, spelling the duals of the entries backwards
    obtain ⟨G, hG, hW, hin⟩ := Record.FaceW.legs_sl fD
    rw [slScratch_contentOf (by simp)] at hG
    refine ⟨G.flatten, ⟨show 1 < 2 by decide, faceReading_single _ _ _, ?_, ?_, hnd.2.1⟩⟩
    · show s.exprLegs K (r.slBoxH ops scale d N N').2.node = _
      rw [hleg _ (Record.exprLegs_lt hG)]; exact hG
    · have hin' : ∀ it ∈ G.flatten, it.InProgram SH.program := fun it hit => by
        obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hit; exact hin l hl it hx
      have e1 : itemsWord s.program G.flatten = itemsWord SH.program G.flatten := by
        rw [show s.program = SH.program ++ m₁ from by show r'.program = _; rw [hp']; exact hm₁]
        exact itemsWord_append_prog _ _ _ hin'
      rw [e1, itemsWord_flatten_map, ← hW]
      have e2 : (slNearIts ps).reverse.flatMap s.itemWord =
          ((r.slNVH ops scale d N N').1.map s.program.word).reverse.flatten := by
        rw [List.flatMap_def, List.map_reverse]
        congr 2
        rw [← hpsS]
        unfold slNearIts
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun y hy => Record.itemWord_near_inv (hlk y hy)
      rw [e2, hNVw]

end Tracks

section Stage

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The cover of the faces of the record before the last retirement**, at the records of the run in the final
digon. -/
def SLHubCoverFinal : Prop :=
  Cat.FlatRename → Cat.FlatNew → K.DetachedLocal → Cat.TransColour → Cat.FlatCat → (∀ ws, Cat.WordsListed ws) →
  (∀ ws, Cat.OldWords ws) → KitLaws Kt letters decs → PassLaws Kt letters → ops.rotInv = true →
  MapClosure K.A.dim letters (kgen K) → (∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) →
  DetachedBoxForm K Kt letters decs test scale →
  ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → FaceCover Cat K (r.slGrow d) → shadedLeafOpAt ops test scale r d = some r' →
    Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' → r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
      FaceCover Cat K (r.slHubDone ops scale r' d N N')

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The facts of the record before the last retirement** (see the head of the file), from the cover of its faces. -/
theorem slHubFactsFinal_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hCover : SLHubCoverFinal D Cat K Kt letters decs PM ops test scale) :
    SLHubFactsFinal D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin hside hN hN'
  obtain ⟨hn₂, hnD, hnVp, hcrl, hroots⟩ := slHubFacts_nodes laws hK PL M hbl hBF hH ha hop hfin hside hN hN'
  obtain ⟨htB, htD⟩ := slHubFacts_tracks laws hK PL hrot M hbl hBF hH ha hop hH' hfin hside hN hN'
  exact ⟨hn₂, hnD, hnVp, hcrl, htB, htD, hCover hCat hNew hK htr hF hWL hOW laws PL hrot M hbl hBF x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin
    hside hN hN', hroots⟩

end Stage

end SymPlGH.Paper.Section14Record

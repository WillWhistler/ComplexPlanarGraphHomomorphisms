module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRetireLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubLateNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubPipe
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentOwn
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxNames
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedGood
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFields

/-!
# The final digon: no letter after the strings of the trees occurs along the box of the hub (Lemma 14.23, Lemma 14.40)

At the record with the closed tree of the hub as one tree (`Record.slHubRec`), take a letter `q` of the program
written after the strings of the trees. The normal forms and the rotations of the content of `W` write no letter, so
`q` is written by the retirement of the leaf, by the box of the hub, or later.

* A letter of the retirement of the leaf is the letter of its box or a letter of its juxtaposition
  (`slRetire_letter_cases`). The content avoids the letter of the box, which the box reads at its fixed tensor only
  (`slFree_retire_own`), and a letter of the juxtaposition, written after the box of the leaf and the content of `W`
  that it juxtaposes (`slFree_retire_juxt`). The box of the hub avoids both (`Record.slBoxH_free`).
* A letter of the box of the hub is its own letter (`slRetBox_letter_eq`), which the box avoids
  (`coarseBox_free_own`), and the content, a node of a prefix, does too.
* A letter written after the box of the hub lies past prefixes holding the content and the box.

The items lie on the program of the strings. So no such letter occurs in the face, in the box or at the nodes of the
items (`Record.slHubRec_newLetters`, at a record of the run `slHubRec_newLetters_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.TwoSorted SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **A node past a prefix avoids the nodes of the prefix**, in their expansions and in their items. -/
theorem Record.vacFree_of_prefix (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {S₀ T : Record} (hg : WlpGood S₀) (hext : S₀.Extends T) (hback : T.ExprsBackward)
    (hcov : Record.Covered Cat K T) (hB : Backward T.program) {c : ℕ} (hc : c < S₀.exprs.length) {q : ℕ}
    (hqS : S₀.program.length ≤ q) (hq : q < T.program.length) :
    T.VacNodeFree Cat K q c ∧ T.VacLegsFree K q c := by
  refine ⟨fun x hx => ?_, fun x hx i b hi => ?_⟩
  · have hA := (Record.absent_of_prefix hCat hNew hK hg hext hback hcov hc hqS hq).1
    rw [← nodeTagged_eq_of_plusAt hx]
    intro e he bp hbp
    by_contra hne
    obtain ⟨kd, hkd⟩ := List.exists_mem_of_ne_nil _ hne
    exact hA ⟨e.1, bp.1, kd.1, kd.2⟩ ⟨e, he, rfl, bp, hbp, rfl, hkd⟩
  · rw [exprLegs_extend hK hext hg.1 hg.2 (Record.exprLegs_on_wlpGood hK hg) c hc] at hx
    have hin := Record.exprLegs_on_wlpGood hK hg c x hx _ hi
    simp only [Item.InProgram] at hin
    have hlen := hext.programLength_le
    refine ⟨by omega, fun hr => ?_⟩
    have := progReach_le hB hr (by omega)
    omega

namespace Record

/-- **The tree of the hub in normal form lies on the program of the normal forms.** -/
theorem slHubTree_below_prog {r : Record} (hI : RunInv K r) (d : ℕ) :
    (r.slHubTree d).NodesBelow (r.slProgram d).length := by
  have hx := Record.sl_pre_x hI d
  have hy := Record.sl_pre_y hI d
  have nx := (RTree.norm_spec shadedKit₀ false (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (Record.sb_sLL_spec hI d).2.1 hx.1 hx.2.1
    hx.2.2).2.1
  have ny := (RTree.norm_spec shadedKit₀ false (r.slTy d) (r.slParts d).nx.2.1
    (Record.sl_norm_x hI d shadedKit₀ false).backward hy.1 hy.2.1 hy.2.2).2.1
  unfold Record.slHubTree
  split
  · obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    have h1 : (r.slParts d).nx.1.NodesBelow (r.slParts d).nx.2.1.1.length := by
      rw [Record.slParts_nx]; exact nx
    refine RTree.nodesBelow_le ?_ _ h1
    show _ ≤ (r.slParts d).ny.2.1.1.length
    rw [eb]; simp
  · show (r.slParts d).ny.1.NodesBelow (r.slParts d).ny.2.1.1.length
    rw [Record.slParts_ny]; exact ny

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

set_option maxHeartbeats 1000000 in
/-- **No letter written after the strings of the trees occurs in the face, in the box of the hub or at the nodes of
the items**, at the record with the closed tree of the hub as one tree (see the head of the file). -/
theorem slHubRec_newLetters (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat) {r R : Record} {d N N' : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hX₃ : (r.slRf₃ ops scale d N).1.Extends R) (hXB : (r.slBoxH ops scale d N N').1.Extends R)
    (hRB : Backward R.program) (hRE : R.ExprsBackward) (hcovR : R.Covered Cat K)
    (hg₃ : WlpGood (r.slRf₃ ops scale d N).1)
    (hn₃ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length)
    (hgB : WlpGood (r.slBoxH ops scale d N N').1)
    (hT : (r.slHubRec ops scale R d N).WellTyped K)
    (hsome : ∀ j, j < (r.slHubRec ops scale R d N).exprs.length → ∃ x, Record.plusAt Cat
      (Cat.legTag (r.slHubRec ops scale R d N).program) K (r.slHubRec ops scale R d N) j = some x)
    {q : ℕ} (hlo : (r.sbParts d).sLL.2.length ≤ q)
    (hl : ∃ c o, (r.slHubRec ops scale R d N).program.getD q .empty = .letter c o) :
    (∀ f, f < (r.slHubRec ops scale R d N).faces.length → ∀ p x,
        ¬ OccLetter (Cat.plusProgram (r.slHubRec ops scale R d N).program)
          (Record.nodeTagged Cat K (r.slHubRec ops scale R d N) (Record.faceContent (r.slHubRec ops scale R d N) f))
          (Cat.flatAddr (r.slHubRec ops scale R d N).program q) p x) ∧
      (∀ B, ¬ OccAtO Cat (r.slHubRec ops scale R d N).program
        (Record.nodeTagged Cat K (r.slHubRec ops scale R d N) (r.slBoxH ops scale d N N').2.node) 0
        (Cat.flatAddr (r.slHubRec ops scale R d N).program q) B) ∧
      (∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems (r.slHubRec ops scale R d N)) ∨
          (∃ κ d', (κ, p', d') ∈ Record.readoutItems (r.slHubRec ops scale R d N)) ∨
          ∃ j, j < (r.slTh₀ d).ritems.length ∧ p' = (tItem (r.slTh₀ d) j).node) →
        ∀ b, portOccs (Cat.plusProgram (r.slHubRec ops scale R d N).program)
          (Cat.flatAddr (r.slHubRec ops scale R d N).program q)
          (Cat.flatAddr (r.slHubRec ops scale R d N).program p', b) = []) := by
  set S := r.slHubRec ops scale R d N with hS
  have hSp : S.program = R.program := rfl
  have hSe : S.exprs = R.exprs := rfl
  have hfl : S.faces.length = 1 := rfl
  have hc0 : Record.faceContent S 0 = (r.slRf₃ ops scale d N).2.node := rfl
  have hX₃S : (r.slRf₃ ops scale d N).1.Extends S := ⟨hX₃.program, hX₃.exprs⟩
  have hXBS : (r.slBoxH ops scale d N N').1.Extends S := ⟨hXB.program, hXB.exprs⟩
  have hcovS : Record.Covered Cat K S := by unfold Record.Covered; rw [hSe, hSp]; exact hcovR
  have hBS : Backward S.program := hRB
  have hq : q < S.program.length := letter_lt_length hl
  -- the programs along the pipeline
  have hX₂ : (r.slRf₂ ops d).1.Extends (r.slRf₃ ops scale d N).1 :=
    slRetire_ext ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d)
  have hX₂S : (r.slRf₂ ops d).1.Extends S := slExt_trans hX₂ hX₃S
  have h₂₃ : (r.slRf₂ ops d).1.program.length ≤ (r.slRf₃ ops scale d N).1.program.length := hX₂.programLength_le
  have hX₃B : (r.slRf₃ ops scale d N).1.Extends (r.slBoxH ops scale d N N').1 :=
    slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _)
      (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext _ none _)))
  have h₃B : (r.slRf₃ ops scale d N).1.program.length ≤ (r.slBoxH ops scale d N N').1.program.length := hX₃B.programLength_le
  have hSL : (r.sbParts d).sLL.2.length ≤ (r.slProgram d).length := Record.sl_sLL_le hI d
  have hP2 : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
    rw [hm₂]; simp
  have hnxP : (r.slParts d).nx.2.1.1.length ≤ (r.slProgram d).length := by
    obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
    show _ ≤ (r.slParts d).ny.2.1.1.length
    rw [Record.slParts_ny, hb, List.length_append]; omega
  -- no letter before the retirement of the leaf
  have hq₂ : (r.slRf₂ ops d).1.program.length ≤ q := by
    by_contra hlt
    have h₁ := letter_of_prefix hX₂S.program (by omega) hl
    obtain ⟨mR, hR, nR⟩ := Record.slRf₂_noLetters ops r d
    obtain ⟨mN, hN, nN⟩ := Record.slProgram_noLetters r d
    rw [hR] at h₁
    obtain ⟨-, h₁⟩ := letter_lt_of_noLetters nR h₁
    rw [hN] at h₁
    obtain ⟨h₂, -⟩ := letter_lt_of_noLetters nN h₁
    omega
  -- the items
  have hth : (r.slTh₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    rw [Record.slTh₀_eq r d hfin, if_pos hside]; exact (Record.sl_pre_x hI d).1
  have hitems : ∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems S) ∨ (∃ κ d', (κ, p', d') ∈ Record.readoutItems S) ∨
      ∃ j, j < (r.slTh₀ d).ritems.length ∧ p' = (tItem (r.slTh₀ d) j).node) →
      ∀ b, portOccs (Cat.plusProgram S.program) (Cat.flatAddr S.program q) (Cat.flatAddr S.program p', b) = [] := by
    have hbel := Record.slHubRec_belowLL ops scale hI hfin hside R N
    intro p' hp' b
    have hlt : p' < (r.sbParts d).sLL.2.length := by
      rcases hp' with ⟨κ, h⟩ | ⟨κ, d', h⟩ | ⟨j, hj, rfl⟩
      · unfold Record.crossingItems at h
        obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
        exact RTree.crossKN_below u (hbel u hu) _ hm
      · unfold Record.readoutItems at h
        obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
        exact RTree.readKND_below u (hbel u hu) _ hm
      · exact RTree.ritems_node_lt _ hth _ (tItem_mem hj)
    exact portOccs_node_later (Cat := Cat) hF hBS hq (by omega) b
  -- the face from the content, the box from its node
  have hface : (∀ B, ¬ OccAt (Cat.plusProgram S.program) (Record.nodeTagged Cat K S (r.slRf₃ ops scale d N).2.node)
      (Cat.flatAddr S.program q) B) →
      ∀ f, f < S.faces.length → ∀ p x, ¬ OccLetter (Cat.plusProgram S.program)
        (Record.nodeTagged Cat K S (Record.faceContent S f)) (Cat.flatAddr S.program q) p x := by
    intro h f hf p x
    have : f = 0 := by rw [hfl] at hf; omega
    subst this; rw [hc0]; exact not_occLetter_of h
  have hboxO : (∀ B, ¬ OccAt (Cat.plusProgram S.program)
      (Record.nodeTagged Cat K S (r.slBoxH ops scale d N N').2.node) (Cat.flatAddr S.program q) B) →
      ∀ B, ¬ OccAtO Cat S.program (Record.nodeTagged Cat K S (r.slBoxH ops scale d N N').2.node) 0
        (Cat.flatAddr S.program q) B := fun h B hB => h B hB
  -- the content past the content left by the leaf
  have hlate₃ : (r.slRf₃ ops scale d N).1.program.length ≤ q → ∀ B, ¬ OccAt (Cat.plusProgram S.program)
      (Record.nodeTagged Cat K S (r.slRf₃ ops scale d N).2.node) (Cat.flatAddr S.program q) B := fun h B =>
    (Record.absent_of_prefix hCat hNew hK hg₃ hX₃S hRE hcovS hn₃ h hq).1 B
  by_cases hc₃ : q < (r.slRf₃ ops scale d N).1.program.length
  · -- a letter of the retirement of the leaf
    have hl₃ := letter_of_prefix hX₃S.program hc₃ hl
    have hcase := slRetire_letter_cases ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
      (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d) hq₂ hl₃
    have pre : ∀ p, p < (r.slProgram d).length → VacGood S.program q p := fun p hp =>
      slGood_lt hBS hq (by omega)
    have hn₂ := slRf₂_node_lt ops hI hWE
    have hcont : S.VacNodeFree Cat K q (r.slRf₃ ops scale d N).2.node := by
      rcases hcase with ⟨rfl, he⟩ | ⟨hjlo, hjhi⟩
      · refine (slFree_retire_own hBS hFR ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d) hX₃S he hT hsome
          ⟨hn₂, Record.vacFree_of_prefix hCat hNew hK (slRf₂_good ops hI d) hX₂S hRE hcovS hBS hn₂ le_rfl hq⟩
          (RTree.nodesOK_of_below pre _ (slLeafTree_below hI d))
          (fun x hx => pre _ (Record.sl_tu₀_clear_contour_lt hI d x hx))
          (fun c hc => ?_)
          (fun x hx => pre _ (Record.sl_tu₀_contour_lt hI d x (List.mem_of_mem_take hx)))
          (fun C hC x hx => by cases hC; exact pre _ ((sl_cfineString hI d).1 x hx))).2.2.1
        unfold slStubCups at hc
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
        exact pre _ (Record.sl_stubs_lt hI d y (List.mem_filter.mp (List.mem_mergeSort.mp hy)).1)
      · have hbR : (r.slBoxR ops scale d N).1.program.length ≤ q := by
          obtain ⟨m, hm⟩ := slRegroupNodes_grow (r.slBoxR ops scale d N).1.program (r.slV d)
          have e : (slRetNV ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d)
              (some (r.slCfine d)) (r.slRf₂ ops d)).2 = (r.slBoxR ops scale d N).1.program ++ m := hm
          rw [e, List.length_append] at hjlo; omega
        have hXR : (r.slBoxR ops scale d N).1.Extends S :=
          slExt_trans (slRetBox_ext_retire ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d)).1 hX₃S
        have hnR := slRetBox_node_lt ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
          (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
        exact (slFree_retire_juxt hBS hFR hq ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
          (r.slStubs d) (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d) hX₃S hjlo hjhi
          ⟨hn₂, Record.vacFree_of_prefix hCat hNew hK (slRf₂_good ops hI d) hX₂S hRE hcovS hBS hn₂ (by omega) hq⟩
          ⟨hnR, Record.vacFree_of_prefix hCat hNew hK (slBoxR_good ops scale hI d N) hXR hRE hcovS hBS hnR hbR hq⟩
          (fun x hx => by
            have := Record.sl_tu₀_contour_lt hI d x (List.mem_of_mem_take hx); omega)).2.2.1
    have hbox := Record.slBoxH_free ops scale (d := d) (N := N) (N' := N') hI hfin hside hFR hXBS hBS
      (q := q) (by omega) hc₃
    exact ⟨hface (not_occAt_of_vacFree hcont hq), hboxO (not_occAt_of_vacFree hbox.2.2.1 hq), hitems⟩
  by_cases hcB : q < (r.slBoxH ops scale d N N').1.program.length
  · -- the letter of the box of the hub
    have hlB := letter_of_prefix hXBS.program hcB hl
    obtain ⟨rfl, he⟩ := slRetBox_letter_eq ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
      (r.slStubs d) (r.slTh₀ d).contour none (r.slRf₃ ops scale d N) (by omega) hlB
    have pre : ∀ p, p < (r.slProgram d).length → VacGood S.program (r.slRf₃ ops scale d N).1.program.length p := fun p hp =>
      slGood_lt hBS hq (by omega)
    have hext : (coarseBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
        (r.slRf₃ ops scale d N).1).1.Extends S := by
      rw [← slBoxH_eq ops scale r d N N' he]; exact hXBS
    have hfree := coarseBox_free_own hBS hFR ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
      (r.slStubs d) (r.slRf₃ ops scale d N).1 hext hT hsome
      (RTree.nodesOK_of_below pre _ (slHubTree_below_prog hI d))
      (fun x hx => pre _ (by
        have := RTree.contour_below _ (RTree.nodesBelow_clearStubs _ hth) x hx; omega))
      (fun c hc => by
        unfold slStubCups at hc
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
        exact pre _ (Record.sl_stubs_lt hI d y (List.mem_filter.mp (List.mem_mergeSort.mp hy)).1))
    have hnode : (r.slBoxH ops scale d N N').2.node = (coarseBox ops scale (!r.graph.slSide d) (r.slHubTree d)
        (r.slTh₀ d) N' (r.slStubs d) (r.slRf₃ ops scale d N).1).2.node := by
      rw [slBoxH_eq ops scale r d N N' he]
    refine ⟨hface (hlate₃ le_rfl), hboxO ?_, hitems⟩
    rw [hnode]; exact not_occAt_of_vacFree hfree.2.2.1 hq
  · -- a letter written after the box of the hub
    have hnB := slRetBox_node_lt ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
      (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)
    exact ⟨hface (hlate₃ (by omega)), hboxO fun B =>
      (Record.absent_of_prefix hCat hNew hK hgB hXBS hRE hcovS hnB (by omega) hq).1 B, hitems⟩

end Record

section Run

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
/-- **No letter written after the strings of the trees occurs in the face, in the box of the hub or at the nodes of
the items**, at a record of the run in the final digon (the last fact of `SLHubBoxAt`). -/
theorem slHubRec_newLetters_of (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {x : Input D} {r r' : Record} {d N N' : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    ∀ q, (r.sbParts d).sLL.2.length ≤ q →
      (∃ c o, (r.slHubRec ops scale r' d N).program.getD q .empty = .letter c o) →
      (∀ f, f < (r.slHubRec ops scale r' d N).faces.length → ∀ p x,
        ¬ OccLetter (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
          (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (Record.faceContent (r.slHubRec ops scale r' d N) f))
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) p x) ∧
      (∀ B, ¬ OccAtO Cat (r.slHubRec ops scale r' d N).program
        (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) 0
        (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) B) ∧
      (∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems (r.slHubRec ops scale r' d N)) ∨
          (∃ κ d', (κ, p', d') ∈ Record.readoutItems (r.slHubRec ops scale r' d N)) ∨
          ∃ j, j < (r.slTh₀ d).ritems.length ∧ p' = (tItem (r.slTh₀ d) j).node) →
        ∀ b, portOccs (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program p', b) = []) := by
  intro q hlo hl
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI ha
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hok, hokB, hbe, -⟩ := hAt.hub_pipe laws hK PL ops M hbl hBF hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩, -⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hXB : (r.slBoxH ops scale d N N').1.Extends r' :=
    ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  have hT : (r.slHubRec ops scale r' d N).WellTyped K := wellTyped_congr_pe (r := r') rfl rfl hI'.typed
  have hExp : Record.ExpOK Cat K (r.slHubRec ops scale r' d N) := ⟨hWL _, hOW _, hT, hcov'⟩
  exact Record.slHubRec_newLetters ops scale hCat hNew hK hFR hF hI hWE hfin hside (slExt_trans hbe hXB) hXB
    hI'.backward hI'.exprBackward hcov' ⟨hok.backward, hok.below⟩ hok.sound.1 (slRetBox_wlpGood hokB) hT
    (fun j hj => by obtain ⟨src, tgt, hlg, -⟩ := hT j hj; exact ⟨_, hExp.plusAt hlg⟩) hlo hl

end Run

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubTreeBoxed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubNewNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubBoxPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubNewLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubLateNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsNormPorts
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesReach

/-!
# The final digon: the facts of the box of the hub at the nodes from the cutoff on (Lemma
14.39(d))

At a record of the run in the final digon with the leaf at `y`, the closed tree `th₀` of the hub is the tree at `x`
before its normal form, and the tree of the hub in normal form is its normal form from the program of the strings
(`Record.slHub_norm`). The record after the move extends the program of the regrouping of the box of the hub along the
contour of `th₀` (`slHubBox_regroup_prog`), so the nodes of the regrouping carry the occurrences of a node before the
cutoff to the duals of the items of the tree of the hub in normal form and back (`slHubBox_portMaps`, from
`portMap_norm_regroup` and `portMap_norm_regroup_rev`). The markers of the box carry distinct codes, which lie on the
two nodes written by the box, past the content of the one face (`slHubBox_markers`). With the ports of the box
(`slHubBox_ports`), the chains of the nodes from the cutoff on (`slHubBox_newNodes`) and the letters from the cutoff on
(`slHubRec_newLetters_of`), these are the facts of the box of the hub (`slHubBoxAt_holds`, the statement `SLHubBoxAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Hub

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The closed tree of the hub and its normal form**, in the final digon with the leaf at `y`. -/
theorem Record.slHub_norm {r : Record} {d : ℕ} (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true) :
    r.slTh₀ d = r.slTx d ∧
      ((r.slTh₀ d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)).1 =
        r.slHubTree d := by
  have hth : r.slTh₀ d = r.slTx d := by rw [Record.slTh₀_eq r d hfin, if_pos hside]
  refine ⟨hth, ?_⟩
  rw [hth]
  unfold Record.slHubTree
  rw [if_pos hside, Record.slParts_nx]

/-- **The record after the move extends the program of the regrouping of the box of the hub along the contour of
`th₀`**, for a tree of the hub in normal form with legs. -/
theorem slHubBox_regroup_prog (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N N' : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hfin : r.graph.slFinal d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (hu : (r.slHubTree d).isEmptyEquality = false) :
    ∃ more, r'.program = (slRegroupNodes (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N'
      (r.slRf₃ ops scale d N).1).1.program (r.slTh₀ d).clearStubs.contour.reverse).2 ++ more := by
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩, -⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hXB : (r.slBoxH ops scale d N N').1.Extends r' :=
    ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  rw [slBoxH_eq ops scale r d N N' hu] at hXB
  obtain ⟨⟨m, hm⟩, -⟩ := slExt_trans (slCupChain_ext (r.slRf₃ ops scale d N).1.program
    (slStubCups (r.slRf₃ ops scale d N).1.program (r.slTh₀ d) (r.slStubs d))
    (slRegroup (r.slTh₀ d).clearStubs.contour.reverse
      (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N' (r.slRf₃ ops scale d N).1))) hXB
  exact ⟨m, by rw [hm, slRegroup_program]⟩

/-- **The nodes of the regrouping of the box of the hub carry the occurrences of a node before the cutoff to the duals
of the items of the tree of the hub in normal form, and back** (see the head of the file). -/
theorem slHubBox_portMaps {Pd : PlusData} {Cat : PlusCatalogue Pd} (hF : Cat.FlatCat)
    (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N N' : ℕ} (hI : RunInv K r)
    (hB' : Backward r'.program) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (hu : (r.slHubTree d).isEmptyEquality = false) :
    (∀ q, q < (r.sbParts d).sLL.2.length → ∀ l, (r.slHubTree d).items = some l →
      PortMap Cat r'.program (Cat.flatAddr r'.program q) (Cat.ports r'.program (dualItems l))
        ((slRegroupNodes (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N'
            (r.slRf₃ ops scale d N).1).1.program (r.slTh₀ d).clearStubs.contour.reverse).1.map
          fun q' => (Cat.flatAddr r'.program q', false))) ∧
    (∀ q, q < (r.sbParts d).sLL.2.length → ∀ l, (r.slHubTree d).items = some l →
      PortMap Cat r'.program (Cat.flatAddr r'.program q)
        ((slRegroupNodes (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N'
            (r.slRf₃ ops scale d N).1).1.program (r.slTh₀ d).clearStubs.contour.reverse).1.map
          fun q' => (Cat.flatAddr r'.program q', false))
        (Cat.ports r'.program (dualItems l))) := by
  set s₀ : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hs₀
  obtain ⟨hth, hHT⟩ := Record.slHub_norm (r := r) (d := d) hfin hside
  have hBs : Backward s₀.1 := (Record.sb_sLL_spec hI d).2.1
  have hx : (r.slTh₀ d).Fine s₀.1 s₀.2 := by rw [hth]; exact Record.sl_pre_x hI d
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  obtain ⟨mb, hmb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
  have hny : r.slProgram d = (r.slParts d).nx.2.1.1 ++ mb := by
    show (r.slParts d).ny.2.1.1 = _
    rw [Record.slParts_ny, hmb]
  have hws : ∃ more', r'.program = ((r.slTh₀ d).norm s₀).2.1.1 ++ more' := by
    refine ⟨mb ++ more, ?_⟩
    rw [hmore, hny, hth, List.append_assoc]; rfl
  have hws₀ := slHubBox_regroup_prog ops scale test hop hfin hN hN' hu
  have hs₀' : s₀.1.length ≤ (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d) N'
      (r.slRf₃ ops scale d N).1).1.program.length := by
    obtain ⟨m3, hm3⟩ := Record.slRf₃_prog ops scale r d N
    have h1 := Record.sl_sLL_le hI d
    have h2 : (r.slRf₃ ops scale d N).1.program.length ≤ (slBoxStep ops scale (!r.graph.slSide d) (r.slHubTree d)
        N' (r.slRf₃ ops scale d N).1).1.program.length := by
      simp [slBoxStep, Record.pushExprs_program']
    have h3 : (r.slRf₃ ops scale d N).1.program.length = (r.slProgram d).length + m3.length := by
      rw [hm3, List.length_append]
    show (r.sbParts d).sLL.2.length ≤ _
    omega
  refine ⟨fun q hq l hl => ?_, fun q hq l hl => ?_⟩
  · rw [← hHT] at hl
    exact portMap_norm_regroup hF hB' shadedKit₀ false (r.slTh₀ d) s₀ hBs hx.1 hx.2.1 hx.2.2 hws hl hws₀ hs₀' hq
      le_rfl
  · rw [← hHT] at hl
    exact portMap_norm_regroup_rev hF hB' shadedKit₀ false (r.slTh₀ d) s₀ hBs hx.1 hx.2.1 hx.2.2 hws hl hws₀ hs₀'
      hq le_rfl

end Hub

section Row

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
/-- **The markers of the box of the hub carry distinct codes, none of them a code of a marker of the content of the
face** (see the head of the file). -/
theorem slHubBox_markers (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N N' : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hH' : Holds D K Kt letters decs PM x r') (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    (∀ e e', e ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) →
        e' ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node) →
        e.2.1 = e'.2.1 → e = e') ∧
      (∀ f, f < (r.slHubRec ops scale r' d N).faces.length →
        ∀ e ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N)
          (Record.faceContent (r.slHubRec ops scale r' d N) f)),
        ∀ e' ∈ markers (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (r.slBoxH ops scale d N N').2.node),
          e.2.1 ≠ e'.2.1) := by
  have hI' := hH'.1
  set T := r.slHubRec ops scale r' d N with hTd
  set m := (r.slRf₃ ops scale d N).1.exprs.length with hm
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hok, -, hbe, -⟩ := hAt.hub_pipe laws hK PL ops M hbl hBF hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩, -⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hXB : (r.slBoxH ops scale d N N').1.Extends r' :=
    ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  have hext : (r.slBoxH ops scale d N N').1.Extends T := ⟨hXB.program, hXB.exprs⟩
  have hcovT : Record.Covered Cat K T := hcov'
  have hback : T.ExprsBackward := fun i h c hc => hI'.exprBackward i h c hc
  have hn₂ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length := hok.sound.1
  have hwlt : (r.slRf₃ ops scale d N).2.node < T.exprs.length :=
    lt_of_lt_of_le hn₂ (slExt_trans hbe hext).length_le
  -- the codes of the box
  have hcodes : (codesAt (Record.nodeTagged Cat K T (r.slBoxH ops scale d N N').2.node) 0).Nodup ∧
      ∀ y ∈ codesAt (Record.nodeTagged Cat K T (r.slBoxH ops scale d N N').2.node) 0,
        (legOfCode y).1 = m ∨ (legOfCode y).1 = m + 1 := by
    cases hl : (r.slHubTree d).isEmptyEquality
    · obtain ⟨hne, hnd0, -, hk, hmine, -, hT, hsome, hcol, hok', hw, -, -, -, -⟩ :=
        slHubBox_coarse_inputs D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW x r r' d N N' hH ha hR
          hop hH' hcov' hfin hside hN hN' hl
      have hext' := hext
      rw [slBoxH_eq ops scale r d N N' hl] at hext' ⊢
      exact coarseBox_codes ops scale _ _ _ N' _ _ hne hnd0 hk hmine hext' hT hsome hcol hok' hw
    · obtain ⟨-, hnd0, hk, hmine, -, hT, hsome, -⟩ :=
        slHubBox_unit_inputs D Cat K Kt letters decs PM ops test scale laws hBF hWL hOW x r r' d N N' hH ha hR
          hop hH' hcov' hfin hside hN hN' hl
      have hext' := hext
      rw [slBoxH_eq_unit ops scale r d N N' hl] at hext' ⊢
      rw [unitCoarse_codes ops _ _ _ hnd0 hk hmine hext' hT hsome]
      exact ⟨List.nodup_nil, fun y hy => by simp at hy⟩
  refine ⟨fun e e' he he' hc => ?_, fun f hf e he e' he' hc => ?_⟩
  · have hnd := hcodes.1
    rw [← markers_codes] at hnd
    exact List.inj_on_of_nodup_map hnd he he' hc
  · have hf0 : f = 0 := by
      have : T.faces.length = 1 := rfl
      omega
    subst hf0
    have h₁ := markers_code_reach_len htr hcovT _ e he
    have hc0 : Record.faceContent T 0 = (r.slRf₃ ops scale d N).2.node := rfl
    rw [hc0] at h₁
    have hle := Record.below_le_pos hback _ _ hwlt _ h₁
    have hmem : e'.2.1 ∈ codesAt (Record.nodeTagged Cat K T (r.slBoxH ops scale d N N').2.node) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he'
    have h₂ := hcodes.2 _ hmem
    rw [← hc] at h₂
    rcases h₂ with h | h <;> omega

variable (D Cat K Kt letters decs PM ops test scale) in
/-- **The facts of the box of the hub at the nodes from the cutoff on** (the statement `SLHubBoxAt`; see the head of
the file). -/
theorem slHubBoxAt_holds (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat) (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters) :
    SLHubBoxAt D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  obtain ⟨wp, hP, hW⟩ := slHubBox_ports D Cat K Kt letters decs PM ops test scale laws hK hBF hWL hOW hF x r r' d N N'
    hH ha hR hop hH' hcov' hfin hside hN hN'
  obtain ⟨hc₁, hc₂⟩ := slHubBox_markers laws hK PL M hbl hBF htr hWL hOW x r r' d N N' hH ha hR hop hH' hcov' hfin
    hside hN hN'
  exact ⟨wp, hP, hW,
    fun hu => slHubBox_portMaps ops scale hF test (r' := r') hH.1 hH'.1.backward hop hfin hside hN hN' hu,
    slHubBox_newNodes laws hK PL M hbl hBF hCat hNew hFR hF hWL hOW hSp x r r' d N N' hH ha hPG hR hNS hop hH' hcov'
      hfin hside hN hN',
    hc₁, hc₂,
    slHubRec_newLetters_of laws hK PL M hbl hBF hCat hNew hFR hF hWL hOW hH ha hop hH' hcov' hfin hside hN hN'⟩

end Row

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoEvalPrinter

/-!
# The templates of the nodes of a record folded at the root (Section 14.10)

For any program of templates of the nodes of a record (`tP`), computing at the context of every node its template as a
function of the items of the nodes it refers to, reading only the earlier nodes it refers to, the templates of the
nodes below the content of the plane (`rTmpls`) folded by the assembly give at the root the assembly of the templates
of all nodes (`templatesFold_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run WInfo winfo WIB wIsB windowsOf windowsOf_getD
  windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run wordLens
  wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {K : RecordKit} (KP : K.PlusPrograms) (tP : Program TX (Option (List Seg)) TXB TmB)

/-- **The templates of the nodes below the content of the plane**, by a program of templates; none at the other
nodes. -/
def rTmpls : Program Record (List (Option (List Seg))) recordData (listBitEncoding TmB) :=
  mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    (ifProgram (memP mAddr (inProgram rMarks)) (tP.comp (siteCtxP (K.arity + 1) KP)) (constant _ TmB none))

variable (tm : (ℕ → Option (List Item × List Item)) → ℕ → ENode → Option (List Seg))
  (htm : ∀ legs i e, (segRefs (tm legs i e)).Subperm e.refs)
  (hcongr : ∀ (legs legs' : ℕ → Option (List Item × List Item)) (i : ℕ) (e : ENode),
    (∀ j ∈ e.refs, legs j = legs' j) → tm legs i e = tm legs' i e)

include htm hcongr in
/-- **The folded templates at the root are the assembly of the templates of all nodes**, at every record of the run
whose nodes below the content of its plane are distinct. -/
theorem templatesFold_run (r : Record) (hinv : RunInv K r)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (htP : ∀ (legsL : List (Option (List Item × List Item))) (i : ℕ) (hi : i < r.exprs.length),
      tP.run (txOf (K.arity + 1) r legsL i r.exprs[i]) = tm (fun j => legsL.getD j none) i r.exprs[i]) :
    (getDP rRoot ((assembleFoldP 8 2).comp (rTmpls KP tP)) none).run r =
      (plusFromT (tm (r.exprLegs K)) 0 [] r.exprs).getD r.rootNode none := by
  set b := K.arity + 1
  set n := r.exprs.length with hn
  set mk := marks r.nodeRefs n r.rootNode with hmk
  have hrefs : ∀ k (hk : k < n), r.nodeRefs k = r.exprs[k].refs := fun k hk => by
    simp only [Record.nodeRefs]; rw [List.getD_eq_getElem _ _ hk]
  have hb : ∀ k, ∀ a ∈ r.nodeRefs k, a < k := by
    intro k a ha
    by_cases hk : k < n
    · rw [hrefs k hk] at ha; exact hinv.exprBackward k hk a ha
    · simp only [Record.nodeRefs] at ha
      rw [List.getD_eq_default _ _ (by omega)] at ha
      simp [ENode.refs] at ha
  have hmarks : rMarks.run r = mk := rMarks_run r
  have hclosed : ∀ k < n, k ∈ mk → ∀ a ∈ r.nodeRefs k, a ∈ mk := fun k hk hm a ha =>
    marks_closed r.nodeRefs hb n [r.rootNode] k hk hm ha
  have hcount := count_marked_refs_le r hb r.rootNode hbelow
  set M : ℕ → Prop := fun k => k < n ∧ k ∈ mk with hM
  have hD : ∀ k, M k → ∀ j ∈ r.nodeRefs k, j < k ∧ M j := fun k hk j hj =>
    ⟨hb k j hj, by have := hb k j hj; omega, hclosed k hk.1 hk.2 j hj⟩
  have hlinM : ∀ j, ((List.range n).flatMap fun k => if k ∈ mk then r.nodeRefs k else []).count j ≤ 1 := by
    intro j; rw [flatMap_ite_filter]; exact hcount j
  -- the items of the marked nodes
  have hws : rWs.run r = r.program := by simp [rWs]
  set ens := legsEntries K r.program r.exprs
  set ens' : List (ENode × Option (List Item × List Item)) :=
    r.exprs.mapIdx fun k e => if k ∈ mk then (e, e.legs K r.program fun _ => none) else (.cup 0, none) with hens'
  have hent' : ((r.exprs.mapIdx fun k a => (k, a)).map fun x =>
      (ifProgram (memP mAddr (inProgram rMarks)) (mNode.fanout (locLegsP KP (inProgram rWs) mNode mTree))
        (constant _ LEntB (.cup 0, none))).run (x, r)) = ens' := by
    apply List.ext_getElem
    · simp [ens']
    · intro i h1 h2
      have hi : i < n := by simpa [ens', ← hn] using h2
      simp only [List.getElem_map, List.getElem_mapIdx, ens', ifProgram_run, memP_run, inProgram_run, hmarks, Program.comp_run,
        entProgram_run, projectFirst_run, decide_eq_true_eq]
      split_ifs with hm
      · simp only [Program.fanout_run]
        rw [locLegsP_run KP (inProgram rWs) mNode mTree _]
        · simp [rWs]
        · intro t w he; simp at he; simp [mTree, nTree, he, ENode.fields]
      · simp [hm, constant_run]
  set legs' := (ens'.foldl legsStep (wordLens r.program, [])).2 with hlegs'def
  have hlegs' : (rLegs KP).run r = legs' := by
    unfold rLegs
    simp only [Program.comp_run, Program.fanout_run, mapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run]
    rw [hent', hws, wordLensProgram_run, legsFoldP_run]
    apply legsFold_bound
    · intro j
      have hmap : (ens'.map Prod.fst).flatMap ENode.refs =
          (List.range n).flatMap fun k => if k ∈ mk then r.nodeRefs k else [] := by
        have : ens'.map Prod.fst = (List.range n).map fun k => if k ∈ mk then r.exprs.getD k (.cup 0) else .cup 0 := by
          apply List.ext_getElem
          · simp [ens', ← hn]
          · intro i h1 h2
            have hi : i < r.exprs.length := by simpa using h2
            simp only [List.getElem_map, List.getElem_mapIdx, ens', List.getElem_range]
            split_ifs <;> simp [List.getElem?_eq_getElem hi]
        rw [this, List.flatMap_map]
        apply List.flatMap_congr
        intro k _
        split_ifs <;> simp [Record.nodeRefs, ENode.refs]
      rw [hmap]; exact hlinM j
    · intro k hk a ha
      have hk' : k < n := by simpa [ens', ← hn] using hk
      simp only [ens', List.getElem_mapIdx] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk' a ha
      · simp [ENode.refs] at ha
  have hfull : legsFrom K r.program [] r.exprs = (ens.foldl legsStep (wordLens r.program, [])).2 := by
    rw [legsFrom_eq_foldl]
    intro j _ hj
    obtain ⟨src, tgt, h, -⟩ := hinv.typed j (by simpa using hj)
    unfold Record.exprLegs at h
    rw [h]; rfl
  have hagL : ∀ j, M j → legs'.getD j none = r.exprLegs K j := by
    intro j hj
    show _ = (legsFrom K r.program [] r.exprs).getD j none
    rw [hfull, hlegs'def, foldl_legsStep_snoc, foldl_legsStep_snoc]
    apply snocFold_agree _ _ M r.nodeRefs none hD ens' ens [] [] (by simp [ens', ens, legsEntries]) rfl
      (by simp)
    · intro k hk hk' hmk a a' _ _ hag
      simp only [List.length_nil, Nat.zero_add] at hmk hag
      have he : ens'[k] = ens[k] := by simp [ens', ens, legsEntries, hmk.2]
      rw [he]
      apply legsDyn_congr
      intro i hi
      apply hag
      have hk'' : k < n := by simpa [ens, legsEntries] using hk'
      rw [hrefs k hk'']
      simpa [ens, legsEntries] using hi
    · simp only [List.length_nil, Nat.zero_add, ens', List.length_mapIdx]; exact hj.1
    · exact hj
  set tmOf := tm (r.exprLegs K)
  set tms' : List (Option (List Seg)) := r.exprs.mapIdx fun k e => if k ∈ mk then tmOf k e else none with htms'def
  have htms' : (rTmpls KP tP).run r = tms' := by
    unfold rTmpls
    simp only [mapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run]
    apply List.ext_getElem
    · simp [tms']
    · intro i h1 h2
      have hi : i < n := by simpa [tms', ← hn] using h2
      simp only [List.getElem_map, List.getElem_mapIdx, tms', ifProgram_run, memP_run, inProgram_run, hmarks, entProgram_run,
        Program.comp_run, projectFirst_run, decide_eq_true_eq]
      split_ifs with hm
      · rw [siteCtxP_run, hlegs', htP legs' i hi]
        apply hcongr
        intro j hj
        rw [← hrefs i hi] at hj
        exact hagL j (hD i ⟨hi, hm⟩ j hj).2
      · simp [hm, constant_run]
  have hlen' : tms'.length = n := by simp [tms', ← hn]
  have hget' : ∀ k (hk : k < n), tms'.getD k none = if k ∈ mk then tmOf k r.exprs[k] else none := by
    intro k hk
    have hk' : k < r.exprs.length := hk
    simp [tms', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  have hacc' : (assembleFoldP 8 2).run tms' = tms'.foldl assembleStep [] := by
    apply assembleFoldP_run
    apply assembleFold_bound
    · intro j
      refine le_trans ?_ (hlinM j)
      rw [hlen']
      apply flatMap_count_le
      intro k hk
      rw [List.mem_range] at hk
      rw [hget' k hk]
      split_ifs with hm
      · rw [hrefs k hk]
        exact (htm (r.exprLegs K) k r.exprs[k]).count_le j
      · simp [segRefs]
    · intro k hk a ha
      rw [hlen'] at hk
      rw [hget' k hk] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk a
          ((htm (r.exprLegs K) k r.exprs[k]).subset ha)
      · simp [segRefs] at ha
  have hagA : ∀ j, M j → (tms'.foldl assembleStep []).getD j none =
      ((templatesFrom tmOf 0 r.exprs).foldl assembleStep []).getD j none := by
    intro j hj
    rw [foldl_assembleStep_snoc, foldl_assembleStep_snoc]
    apply snocFold_agree _ _ M r.nodeRefs none hD tms' (templatesFrom tmOf 0 r.exprs) [] []
      (by simp [tms', templatesFrom]) rfl (by simp)
    · intro k hk hk' hmk a a' _ _ hag
      simp only [List.length_nil, Nat.zero_add] at hmk hag
      have hkn : k < n := hmk.1
      have e1 : tms'[k] = tmOf k r.exprs[k] := by simp [tms', hmk.2]
      have e2 : (templatesFrom tmOf 0 r.exprs)[k] = tmOf k r.exprs[k] := by simp [templatesFrom]
      rw [e1, e2]
      apply segRefs_subset_assemble
      intro g hg a0 hga
      apply hag
      rw [hrefs k hkn]
      exact (htm (r.exprLegs K) k r.exprs[k]).subset (mem_segRefs hg hga)
    · simp only [List.length_nil, Nat.zero_add, hlen']; exact hj.1
    · exact hj
  have hR : (tms'.foldl assembleStep []).getD r.rootNode none =
      ((templatesFrom tmOf 0 r.exprs).foldl assembleStep []).getD r.rootNode none := by
    by_cases hr : r.rootNode < n
    · exact hagA _ ⟨hr, root_mem_marks _ _ _⟩
    · rw [List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [hlen']; omega),
        List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [templatesFrom]; omega)]
  rw [plusFromT_eq_foldl, ← hR, ← hacc', ← htms']
  simp only [getDP_run, Program.comp_run, rRoot_run]

end SymPlGH.Paper.Section14Record

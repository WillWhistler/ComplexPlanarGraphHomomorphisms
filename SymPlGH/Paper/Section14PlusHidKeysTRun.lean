module

public import SymPlGH.Paper.Section14PlusHidKeysTP

/-!
# The keys of the expansion of a record, printed by a program (Lemma 14.36)

The tokens of the keys of the expansion of a record (`Record.textKeys`, `keyTok`) are written one node after the other
from the templates of the keys of the nodes below the content of the plane (`hidKeyTemplatesP`), by the capped fold of the
templates (`assembleFoldP`), as the tokens of the expansion are (`plusP`). So the program `keysTP` prints them at every
record of the run whose nodes below the content of its plane are distinct (`keysTP_run`).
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
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC andP andP_run
  WInfo winfo WIB wIsB windowsOf windowsOf_getD windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run takeP takeP_run
  wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run leP leP_run)


variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (CP : Cat.Programs) (KP : K.PlusPrograms) (b : ℕ)

/-- **The template of the keys of a node reads the items only at its references.** -/
theorem keyTemplate_congr (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    {legs legs' : ℕ → Option (List Item × List Item)} (i : ℕ) (e : ENode) (h : ∀ j ∈ e.refs, legs j = legs' j) :
    keyTemplate Cat ws leg K legs i e = keyTemplate Cat ws leg K legs' i e := by
  cases e <;> simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_singleton] at h <;> simp [keyTemplate, nodeTextKeys, h]

/-- **The templates of the keys of the nodes below the content of the plane**; none at the other nodes. -/
def hidKeyTemplatesP : Program Record (List (Option (List Seg))) recordData (listBitEncoding TmB) :=
  mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    (ifProgram (memP mAddr (inProgram rMarks))
      ((keyTemplateP Cat K CP KP b).comp ((entProgram (prodBitEncoding NB enodeBits)).fanout
        ((inProgram (Program.identity recordData)).fanout ((inProgram (rLegs KP)).fanout ((inProgram rLens).fanout
          (inProgram (rWins b)))))))
      (constant _ TmB none))

/-- **The tokens of the keys of the expansion of a record**, as a program. -/
def keysTP : Program Record (List CToken) recordData TB :=
  (optionGetD TB []).comp (getDP rRoot ((assembleFoldP 8 2).comp (hidKeyTemplatesP Cat K CP KP b)) none)

set_option maxHeartbeats 4000000 in
/-- **The program prints the tokens of the keys of the expansion of every record of the run** whose nodes below the
content of its plane are distinct. -/
theorem keysTP_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) :
    (keysTP Cat K CP KP (K.arity + 1)).run r =
      (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r).map keyTok := by
  set b := K.arity + 1
  set n := r.exprs.length with hn
  have hbAll : ∀ e ∈ r.exprs, match e with
      | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity + 1
      | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity + 1
      | _ => True := by
    intro e he
    have := hinv.fixedArity _ he
    cases e <;> simp only at this ⊢ <;> first | trivial | omega
  set mk := marks r.nodeRefs n r.rootNode with hmk
  have hws : rWs.run r = r.program := by simp [rWs]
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
  -- the templates of the marked nodes
  set tmOf := keyTemplate Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K (r.exprLegs K)
  set tms' : List (Option (List Seg)) := r.exprs.mapIdx fun k e => if k ∈ mk then tmOf k e else none with htms'def
  have htms' : (hidKeyTemplatesP Cat K CP KP b).run r = tms' := by
    unfold hidKeyTemplatesP
    simp only [mapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run]
    apply List.ext_getElem
    · simp [tms']
    · intro i h1 h2
      have hi : i < n := by simpa [tms', ← hn] using h2
      simp only [List.getElem_map, List.getElem_mapIdx, tms', ifProgram_run, memP_run, inProgram_run, hmarks, entProgram_run,
        Program.comp_run, projectFirst_run, decide_eq_true_eq]
      split_ifs with hm
      · simp only [Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run, Program.identity_run, hlegs', hws,
          wordLensProgram_run, windowsProgram_run]
        have hmem : r.exprs[i] ∈ r.exprs := List.getElem_mem _
        have hfix : FixedFits r.program b r.exprs[i] := by
          have := hinv.fixedArity _ hmem
          show FixedFits r.program (K.arity + 1) _
          generalize r.exprs[i] = e at this ⊢
          cases e <;> simp only [FixedFits] at this ⊢ <;> first | trivial | omega
        rw [keyTemplateP_run Cat K CP KP b i r.exprs[i] r legs' hbAll (by
          generalize r.exprs[i] = e at hfix ⊢; cases e <;> simp only [FixedFits] at hfix ⊢ <;> trivial)]
        apply keyTemplate_congr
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
        exact (segRefs_keyTemplate Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K (r.exprLegs K) k r.exprs[k]).count_le j
      · simp [segRefs]
    · intro k hk a ha
      rw [hlen'] at hk
      rw [hget' k hk] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk a
          ((segRefs_keyTemplate Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K (r.exprLegs K) k r.exprs[k]).subset ha)
      · simp [segRefs] at ha
  -- the tokens of the marked nodes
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
      exact (segRefs_keyTemplate Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K (r.exprLegs K) k r.exprs[k]).subset (mem_segRefs hg hga)
    · simp only [List.length_nil, Nat.zero_add, hlen']; exact hj.1
    · exact hj
  have hR : (tms'.foldl assembleStep []).getD r.rootNode none =
      ((templatesFrom tmOf 0 r.exprs).foldl assembleStep []).getD r.rootNode none := by
    by_cases hr : r.rootNode < n
    · exact hagA _ ⟨hr, root_mem_marks _ _ _⟩
    · rw [List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [hlen']; omega),
        List.getD_eq_default _ _ (by rw [length_foldl_assembleStep]; simp [templatesFrom]; omega)]
  have hT := textKeysFrom_tok Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    K (r.exprLegs K) 0 [] r.exprs rfl (fun k hk a ha => by
      have := hinv.exprBackward k hk a ha
      omega)
  simp only [List.map_nil] at hT
  unfold keysTP Record.textKeys
  simp only [Program.comp_run, getDP_run, optionGetD_run, rRoot_run, htms', hacc']
  rw [hR, ← hT]
  by_cases hr : r.rootNode < (textKeysFrom Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r)
      (Record.runStarts Cat K r)) K (rotTextKeys Cat r.program (r.exprLegs K)) 0 [] r.exprs).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getD_eq_getElem _ _ hr, List.getElem_map]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using hr), List.getD_eq_default _ _ (by omega)]
    rfl

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusWrapLeafTable
public import SymPlGH.Paper.Section14PlusDiscTextGeometryNodes
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain

/-!
# The table of the leaves and of the leaves of the children of the nodes of `D⁺` (Lemma 14.36)

The program of `D⁺` writes the tokens of the expansion of every node below the content of the plane
(`rNodeToks`, `rNodeToks_run`). On these tokens, for every node, the number of the leaves of its expansion
(`wrapLeafTableP`) and the first leaf of the subexpression at a path, the leaf of the child there when the expansion
stands at the leaf zero (`wrapOffTableP`), are programs: they are the number of the leaves of `Record.xAt` and
`Record.childOff` at every node below the content of the plane that has an expansion (`wrapLeafTableP_xAt`,
`wrapOffTableP_xAt`). The children of such a node are below the content of the plane (`Record.marked_ref`,
`WrapChild.mem_refs`).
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
open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC andP andP_run
  WInfo winfo WIB wIsB windowsOf windowsOf_getD windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run takeP takeP_run
  wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run leP leP_run)

/-! ## The leaves of a node from its tokens -/

section Node

variable {n : ℕ} {S : CouponSignature n}

/-- **The number of the leaves of the expansion of a node**, from its tokens; one, as the empty identity, where there
are none. -/
def nodeLeaf (o : Option (List CToken)) : ℕ := leafToks (o.getD [idTok (0, false)])

/-- **The first leaf of the subexpression at the path `p`** of the expansion of a node standing at the leaf zero, from
its tokens; zero, as in the empty identity, where there are none. -/
def nodeOff (p : List Step) (o : Option (List CToken)) : ℕ := (rBase p ((o.getD [idTok (0, false)]).reverse, 0)).2

theorem nodeLeaf_tokens (x : CExpr S) : nodeLeaf (some x.tokens) = leafCount x := by
  simp [nodeLeaf, leafCount_eq_leafToks]

theorem nodeOff_tokens (p : List Step) (x : CExpr S) : nodeOff p (some x.tokens) = compressedBase x p 0 := by
  simp [nodeOff, rBase_tokens]

theorem nodeLeaf_none (w : ℕ × Bool) : nodeLeaf none = leafCount (CExpr.identity w : CExpr S) := by
  have := nodeLeaf_tokens (CExpr.identity (0, false) : CExpr S)
  simp only [CExpr.tokens] at this
  simpa [nodeLeaf, leafCount] using this

theorem nodeOff_none (p : List Step) (w : ℕ × Bool) :
    nodeOff p none = compressedBase (CExpr.identity w : CExpr S) p 0 := by
  cases p with
  | nil => rfl
  | cons s p =>
      have h : rStep s ([idTok (0, false)], 0) = ([], 0) := by cases s <;> simp [rStep, stepTag]
      have h2 : nodeOff (s :: p) none = 0 := by
        simp only [nodeOff, Option.getD_none, List.reverse_singleton, rBase, h, rBase_nil_toks]
      rw [h2]
      cases s <;> rfl

/-- **The leaves of a node are at most its tokens.** -/
theorem nodeLeaf_le (ts : List CToken) : nodeLeaf (some ts) ≤ ts.length := leafToks_le_length ts

/-- **The first leaf of a subexpression is at most the leaves of the node.** -/
theorem nodeOff_le (p : List Step) (ts : List CToken) : nodeOff p (some ts) ≤ nodeLeaf (some ts) := by
  have := (rBase_le p (ts.reverse, 0)).1
  simp only [leafToks_reverse, Nat.zero_add] at this
  exact this

variable {I : Type} {eI : BitEncoding I}

/-- The leaves of a node from its tokens, as a program. -/
def nodeLeafP : Program (Option (List CToken) × I) ℕ (prodBitEncoding OTB eI) NB :=
  leafToksP ((optionGetD TB [idTok (0, false)]).comp (projectFirst OTB eI))

theorem nodeLeafP_run (o : Option (List CToken)) (x : I) : (nodeLeafP (eI := eI)).run (o, x) = nodeLeaf o := by
  simp only [nodeLeafP, leafToksP_run, Program.comp_run, projectFirst_run, optionGetD_run, nodeLeaf]

/-- The first leaf of the subexpression at a path from the tokens of a node, as a program. -/
def nodeOffP (p : List Step) : Program (Option (List CToken) × I) ℕ (prodBitEncoding OTB eI) NB :=
  (projectSecond TB NB).comp ((rBaseP p).comp
    ((revProgram ((optionGetD TB [idTok (0, false)]).comp (projectFirst OTB eI))).fanout
      (constant _ NB 0)))

theorem nodeOffP_run (p : List Step) (o : Option (List CToken)) (x : I) :
    (nodeOffP (eI := eI) p).run (o, x) = nodeOff p o := by
  simp only [nodeOffP, Program.comp_run, Program.fanout_run, revProgram_run, projectFirst_run, optionGetD_run,
    constant_run, rBaseP_run, projectSecond_run, nodeOff]

theorem getD_map_of_getD {α : Type} {l : List (Option α)} {j : ℕ} {t : α} (h : l.getD j none = some t)
    (f : Option α → ℕ) (d : ℕ) : (l.map f).getD j d = f (some t) := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  rw [List.getElem?_map]
  cases hl : l[j]? with
  | none => simp [hl] at h
  | some v => simp only [hl, Option.getD_some] at h ⊢; rw [h]; rfl

end Node

/-! ## The tokens of every node below the content of the plane -/

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)

/-- **The tokens of the expansions of the nodes below the content of the plane**; none at the other nodes. -/
def rNodeToks (b : ℕ) : Program Record (List (Option (List CToken))) recordData AccB :=
  (assembleFoldP 8 2).comp (rTemplates CP KP legR b)

/-- **The leaves of the expansion of every node** below the content of the plane. -/
def wrapLeafTableP (b : ℕ) : Program Record (List ℕ) recordData (listBitEncoding NB) :=
  mapWithProgram (rNodeToks CP KP legR b) nodeLeafP

/-- **The first leaf of the subexpression at the path `p`** of the expansion of every node below the content of the
plane, standing at the leaf zero. -/
def wrapOffTableP (b : ℕ) (p : List Step) : Program Record (List ℕ) recordData (listBitEncoding NB) :=
  mapWithProgram (rNodeToks CP KP legR b) (nodeOffP p)

theorem wrapLeafTableP_run (b : ℕ) (r : Record) :
    (wrapLeafTableP CP KP legR b).run r = ((rNodeToks CP KP legR b).run r).map nodeLeaf := by
  simp only [wrapLeafTableP, mapWithProgram_run, nodeLeafP_run]

theorem wrapOffTableP_run (b : ℕ) (p : List Step) (r : Record) :
    (wrapOffTableP CP KP legR b p).run r = ((rNodeToks CP KP legR b).run r).map (nodeOff p) := by
  simp only [wrapOffTableP, mapWithProgram_run, nodeOffP_run]

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The program writes the tokens of the expansion of every node below the content of the plane** that has an
expansion, when `legR` prints the pieces at the legs. -/
theorem rNodeToks_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    {j : ℕ} (hj : j ∈ marks r.nodeRefs r.exprs.length r.rootNode) {y : CExpr P.R.signature}
    (hy : (Cat.plusFrom r.program (leg r) K (r.exprLegs K) 0 [] r.exprs).getD j none = some y) :
    ((rNodeToks CP KP legR (K.arity + 1)).run r).getD j none = some y.tokens := by
  set b := K.arity + 1
  set n := r.exprs.length with hn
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
  set tmOf := Cat.nodeTemplate r.program (leg r) K (r.exprLegs K)
  set tms' : List (Option (List Seg)) := r.exprs.mapIdx fun k e => if k ∈ mk then tmOf k e else none with htms'def
  have htms' : (rTemplates CP KP legR b).run r = tms' := by
    unfold rTemplates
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
        have := templateP_run CP KP legR leg b (by omega) r legs' i r.exprs[i] hinv.backward hfix hleg
        unfold txOf at this
        rw [this]
        apply nodeTemplate_congr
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
        exact (segRefs_nodeTemplate Cat r.program (leg r) K (r.exprLegs K) k r.exprs[k]).count_le j
      · simp [segRefs]
    · intro k hk a ha
      rw [hlen'] at hk
      rw [hget' k hk] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk a
          ((segRefs_nodeTemplate Cat r.program (leg r) K (r.exprLegs K) k r.exprs[k]).subset ha)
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
      exact (segRefs_nodeTemplate Cat r.program (leg r) K (r.exprLegs K) k r.exprs[k]).subset (mem_segRefs hg hga)
    · simp only [List.length_nil, Nat.zero_add, hlen']; exact hj.1
    · exact hj
  have hjn : j < n := by
    by_contra hjn
    rw [List.getD_eq_default _ _ (by rw [plusFrom_length, List.length_nil, Nat.zero_add, ← hn]; omega)] at hy
    simp at hy
  have hT := tokens_plusFrom Cat r.program (leg r) K (r.exprLegs K) 0 [] [] r.exprs rfl (by simp) j y hy
  rw [plusFromT_eq_foldl] at hT
  unfold rNodeToks
  rw [Program.comp_run, htms', hacc', hagA j ⟨hjn, hj⟩]
  exact hT

/-! ## The table at the nodes of the record -/

/-- **The children of a node below the content of the plane are below it.** -/
theorem Record.marked_ref (r : Record) (hinv : RunInv K r) {i a : ℕ}
    (hi : i ∈ marks r.nodeRefs r.exprs.length r.rootNode) (hin : i < r.exprs.length) (ha : a ∈ r.exprs[i].refs) :
    a ∈ marks r.nodeRefs r.exprs.length r.rootNode := by
  have hb : ∀ k, ∀ a ∈ r.nodeRefs k, a < k := by
    intro k a ha
    by_cases hk : k < r.exprs.length
    · simp only [Record.nodeRefs] at ha
      rw [List.getD_eq_getElem _ _ hk] at ha
      exact hinv.exprBackward k hk a ha
    · simp only [Record.nodeRefs] at ha
      rw [List.getD_eq_default _ _ (by omega)] at ha
      simp [ENode.refs] at ha
  have hr : a ∈ r.nodeRefs i := by
    simp only [Record.nodeRefs]; rw [List.getD_eq_getElem _ _ hin]; exact ha
  exact marks_closed r.nodeRefs hb r.exprs.length [r.rootNode] i hin hi hr

/-- The content of the plane is below itself. -/
theorem Record.root_marked (r : Record) : r.rootNode ∈ marks r.nodeRefs r.exprs.length r.rootNode :=
  root_mem_marks _ _ _

/-- **A child in the table of the wraps is a child of the node.** -/
theorem _root_.SymPlGH.Paper.Section14Composite.WrapChild.mem_refs {E : ENode} {a : ℕ} {p : List Step} (h : WrapChild E a p) : a ∈ E.refs := by
  cases h <;> simp [ENode.refs]

/-- **The table of the leaves** gives the number of the leaves of the expansion of every node below the content of
the plane that has an expansion. -/
theorem wrapLeafTableP_xAt (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) =
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a).tokens)
    {j : ℕ} (hj : j ∈ marks r.nodeRefs r.exprs.length r.rootNode)
    (hs : (r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K j).isSome) :
    ((wrapLeafTableP CP KP legR (K.arity + 1)).run r).getD j 0 = leafCount (Record.xAt Cat K r j) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  have h := rNodeToks_run CP KP legR (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    r hinv hbelow hleg hj hy
  rw [wrapLeafTableP_run, getD_map_of_getD h, nodeLeaf_tokens]
  simp [Record.xAt, hy]

/-- **The table of the first leaves at the path `p`** gives the leaf of the child at `p` of every node below the
content of the plane that has an expansion, standing at the leaf zero. -/
theorem wrapOffTableP_xAt (p : List Step) (r : Record) (hinv : RunInv K r)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) =
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a).tokens)
    {j : ℕ} (hj : j ∈ marks r.nodeRefs r.exprs.length r.rootNode)
    (hs : (r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K j).isSome) :
    ((wrapOffTableP CP KP legR (K.arity + 1) p).run r).getD j 0 = Record.childOff Cat K r j p 0 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  have h := rNodeToks_run CP KP legR (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    r hinv hbelow hleg hj hy
  rw [wrapOffTableP_run, getD_map_of_getD h, nodeOff_tokens]
  simp [Record.childOff, Record.xAt, hy]

end SymPlGH.Paper.Section14Record

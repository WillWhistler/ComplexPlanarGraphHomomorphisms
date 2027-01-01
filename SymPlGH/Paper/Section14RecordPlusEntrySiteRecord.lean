module

public import SymPlGH.Paper.Section14RecordPlusEntrySitePrograms

/-!
# The site stream of a record as a program (Section 14.10; Lemma 14.37)

On the encoding of a record, the program reads the template of the site stream of every node below the content of
the plane (`rSiteTemplates`), the streams of all nodes by the templates (`assembleFoldP`), the stream at the node of
the content of the plane (`rSiteToks`), and the sites off that stream (`rSrcP`, `rForcedP`). Where the joint
recursion has sites at the root, the program reads them (`rSites_run`).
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
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run WInfo winfo WIB wIsB windowsOf windowsProgram
  windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run wordLens
  wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {d : ℕ}

/-! ## The references of the templates -/

/-- The site stream of a rotation of a map reads at most its two sides and its map. -/
theorem segRefs_siteRot {P : PlusData} (s1 s2 : Seg) (tR tL j : ℕ)
    (h1 : s1 = .inr tL ∨ ∃ tk, s1 = .inl tk) (h2 : s2 = .inr tR ∨ ∃ tk, s2 = .inl tk) :
    (segRefs (some [siteSeg (P := P) (d := d) s1, siteSeg (P := P) (d := d) s2, .inr j])).Subperm [tR, tL, j] := by
  rcases h1 with rfl | ⟨t1, rfl⟩ <;> rcases h2 with rfl | ⟨t2, rfl⟩ <;> simp [segRefs, siteSeg]
  all_goals first
    | exact (List.Perm.swap _ _ _).subperm
    | exact (List.Sublist.cons tR (List.Sublist.refl [tL, j])).subperm
    | exact (List.Sublist.cons₂ tR (List.Sublist.cons tL (List.Sublist.refl [j]))).subperm
    | exact (List.Sublist.cons tR (List.Sublist.cons tL (List.Sublist.refl [j]))).subperm

theorem segRefs_siteTemplate {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (ws : WordProgram) (legs : ℕ → Option (List Item × List Item)) (detT : ℕ → RTree → ℕ → Option (List Seg))
    (hdr : ∀ i t w, segRefs (detT i t w) = []) (i : ℕ) (e : ENode) :
    (segRefs (siteTemplate (d := d) Cat leg ws legs detT i e)).Subperm e.refs := by
  cases e
  case detached t w => rw [siteTemplate, hdr]; exact List.nil_subperm
  case fixed t s g =>
    simp only [siteTemplate]; exact segRefs_map_le _ _ _ (fun _ => by simp [segRefs])
  case fixedMap t s g =>
    simp only [siteTemplate]; exact segRefs_map_le _ _ _ (fun _ => by simp [segRefs])
  case rotMap tR tL j k =>
    simp only [siteTemplate, ENode.refs]
    repeat (first
      | (apply segRefs_bind_le; intro _)
      | (apply segRefs_map_le; intro _))
    apply segRefs_siteRot <;> exact sideSeg_inr_or _ _ _ _ _ _ _
  all_goals (simp [siteTemplate, ENode.refs, segRefs]; try exact List.Subperm.refl _)

/-- The template of a node reads the items only at the nodes it refers to. -/
theorem siteTemplate_congr {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (ws : WordProgram) {legs legs' : ℕ → Option (List Item × List Item)} (detT : ℕ → RTree → ℕ → Option (List Seg))
    (i : ℕ) (e : ENode) (h : ∀ j ∈ e.refs, legs j = legs' j) :
    siteTemplate (d := d) Cat leg ws legs detT i e = siteTemplate (d := d) Cat leg ws legs' detT i e := by
  cases e <;> simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_singleton] at h <;> simp [siteTemplate, h]

/-! ## The program -/

section Prog

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)
  (detTP : Program TX (Option (List Seg)) TXB TmB) (b : ℕ) {K : RecordKit} (KP : K.PlusPrograms)

/-- The context of the node of an entry of the enumerated nodes, with the items of the nodes below the content of
the plane. -/
def siteCtxP : Program ((ℕ × ENode) × Record) TX (prodBitEncoding (prodBitEncoding NB enodeBits) recordData) TXB :=
  (entProgram (prodBitEncoding NB enodeBits)).fanout ((inProgram (Program.identity recordData)).fanout
    ((inProgram (rLegs KP)).fanout ((inProgram rLens).fanout (inProgram (rWins b)))))

theorem siteCtxP_run (r : Record) (k : ℕ) (e : ENode) :
    (siteCtxP b KP).run ((k, e), r) = txOf b r ((rLegs KP).run r) k e := by
  simp [siteCtxP, txOf, wordLensProgram_run, windowsProgram_run]

/-- **The templates of the site streams of the nodes below the content of the plane**; none at the other nodes. -/
def rSiteTemplates : Program Record (List (Option (List Seg))) recordData (listBitEncoding TmB) :=
  mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    (ifProgram (memP mAddr (inProgram rMarks)) ((siteTemplateP (d := d) CP legR detTP b).comp (siteCtxP b KP))
      (constant _ TmB none))

/-- **The site stream of a record**: the stream at the node of the content of the plane. -/
def rSiteToks : Program Record (List CToken) recordData TB :=
  (optionGetD TB []).comp (getDP rRoot ((assembleFoldP 8 2).comp (rSiteTemplates (d := d) CP legR detTP b KP)) none)

/-- **The private sources of the sites of a record**, as a program. -/
def rSrcP : Program Record (List (Option ℕ)) recordData (listBitEncoding (optionBitEncoding NB)) :=
  decodeSrcP (rSiteToks (d := d) CP legR detTP b KP)

/-- **The forced labels of the sites of a record**, as a program. -/
def rForcedP : Program Record (List (Option (Fin d))) recordData
    (listBitEncoding (optionBitEncoding (finBitEncoding d))) :=
  decodeForcedP (rSiteToks (d := d) CP legR detTP b KP)

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (detT : Record → ℕ → RTree → ℕ → Option (List Seg))

/-- **The program reads the site stream of the templates at the root** of every record of the run whose nodes below
the content of its plane are distinct, when `legR` prints its pieces at the legs and `detTP` the templates of the
detached trees. -/
theorem rSiteToks_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hdetP : ∀ legsL i t w, r.exprs.getD i (.cup 0) = .detached t w →
      detTP.run (txOf (K.arity + 1) r legsL i (.detached t w)) = detT r i t w)
    (hdr : ∀ i t w, segRefs (detT r i t w) = []) :
    (getDP rRoot ((assembleFoldP 8 2).comp (rSiteTemplates (d := d) CP legR detTP (K.arity + 1) KP)) none).run r =
      (plusFromT (siteTemplate (d := d) Cat (leg r) r.program (r.exprLegs K) (detT r)) 0 [] r.exprs).getD
        r.rootNode none := by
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
  set tmOf := siteTemplate (d := d) Cat (leg r) r.program (r.exprLegs K) (detT r)
  set tms' : List (Option (List Seg)) := r.exprs.mapIdx fun k e => if k ∈ mk then tmOf k e else none with htms'def
  have htms' : (rSiteTemplates (d := d) CP legR detTP b KP).run r = tms' := by
    unfold rSiteTemplates
    simp only [mapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run]
    apply List.ext_getElem
    · simp [tms']
    · intro i h1 h2
      have hi : i < n := by simpa [tms', ← hn] using h2
      simp only [List.getElem_map, List.getElem_mapIdx, tms', ifProgram_run, memP_run, inProgram_run, hmarks, entProgram_run,
        Program.comp_run, projectFirst_run, decide_eq_true_eq]
      split_ifs with hm
      · rw [siteCtxP_run, hlegs']
        have hmem : r.exprs[i] ∈ r.exprs := List.getElem_mem _
        have hfix : FixedFits r.program b r.exprs[i] := by
          have := hinv.fixedArity _ hmem
          show FixedFits r.program (K.arity + 1) _
          generalize r.exprs[i] = e at this ⊢
          cases e <;> simp only [FixedFits] at this ⊢ <;> first | trivial | omega
        rw [siteTemplateP_run (d := d) CP legR detTP b leg (detT r) r legs' i r.exprs[i] hfix hleg
          (fun t w he => by
          rw [he]
          exact hdetP legs' i t w (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he))]
        apply siteTemplate_congr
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
        exact (segRefs_siteTemplate Cat (leg r) r.program (r.exprLegs K) (detT r) hdr k r.exprs[k]).count_le j
      · simp [segRefs]
    · intro k hk a ha
      rw [hlen'] at hk
      rw [hget' k hk] at ha
      split_ifs at ha
      · exact hinv.exprBackward k hk a
          ((segRefs_siteTemplate Cat (leg r) r.program (r.exprLegs K) (detT r) hdr k r.exprs[k]).subset ha)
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
      exact (segRefs_siteTemplate Cat (leg r) r.program (r.exprLegs K) (detT r) hdr k r.exprs[k]).subset (mem_segRefs hg hga)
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

/-- **The program reads the sites of the joint recursion at the root**, where it has them: the sources and the
forced labels of the comparison of `D⁺` with its evaluation. -/
theorem rSites_run (Ev : EvalData (P := P))
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hdetP : ∀ legsL i t w, r.exprs.getD i (.cup 0) = .detached t w →
      detTP.run (txOf (K.arity + 1) r legsL i (.detached t w)) = detT r i t w)
    (hdr : ∀ i t w, segRefs (detT r i t w) = [])
    (hdet : ∀ i t w (envT : ℕ → Option (List CToken)),
      OptStream (pairNodeSites Cat (leg r) r.program isl (r.exprLegs K) (fun _ => none)
        (Cat.nodePlus r.program (leg r) K (r.exprLegs K) (fun _ => none) i (.detached t w))
        (evalIsland Cat Ev K (leg r) r i t w) i (.detached t w)) (assemble (detT r i t w) envT))
    {p : List (Option ℕ) × List (Option (Fin d))}
    (hp : (jointFrom Cat Ev K (leg r) isl r (r.exprLegs K) 0 ([], [], []) r.exprs).2.2.getD r.rootNode none =
      some p) :
    (rSrcP (d := d) CP legR detTP (K.arity + 1) KP).run r = p.1 ∧
      (rForcedP (d := d) CP legR detTP (K.arity + 1) KP).run r = p.2 := by
  have H := siteFromT_spec (d := d) Cat (leg r) (r.exprLegs K) (detT r) Ev K isl r hdet r.exprs 0 ([], [], []) []
    rfl (fun j p hp => by simp at hp) r.rootNode p hp
  obtain ⟨u, hu, hs⟩ := H
  have ht : (rSiteToks (d := d) CP legR detTP (K.arity + 1) KP).run r = u := by
    unfold rSiteToks
    rw [Program.comp_run, rSiteToks_run CP legR detTP KP leg detT r hinv hbelow hleg hdetP hdr, hu, optionGetD_run]
    rfl
  have hdec := decodeToks_of_streamOf hs
  unfold decodeToks decodeSites at hdec
  refine ⟨?_, ?_⟩
  · rw [rSrcP, decodeSrcP_run, ht]; exact congrArg Prod.fst hdec
  · rw [rForcedP, decodeForcedP_run, ht]; exact congrArg Prod.snd hdec

end Prog

end SymPlGH.Paper.Section14Record

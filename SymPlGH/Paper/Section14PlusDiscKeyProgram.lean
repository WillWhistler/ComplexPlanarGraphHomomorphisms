module

public import SymPlGH.Paper.Section14PlusDiscKeyTmsProg
public import SymPlGH.Paper.Section14PlusDiscFamilySeamSym

/-!
# The keys of the disc with the seams of the root, as a program (Lemma 14.36)

The program of the keys of the disc of the root of the family with the seams (`keysDP`): for every node below the
root its three templates (`nodeTmsP`: the fixed tokens of a fixed tensor, of a detached tree, of the map of a rotated
form, the choice of a composite read off the tokens of the symbolic parts of the family, given by a program `tp` of
their table), none elsewhere; the capped fold of the templates (`assembleFoldP 8 2`); its entry `3 · root`.

`keysDP_run`: at every sound context of a record of the run whose nodes below the root are distinct, whose fixed
tensors fit the windows, where the legs have at most one variable (present at a test printed by `hasR`, and at the
maps of rotated forms exactly at the sources of the inclusions) and `tp` prints the tokens of the symbolic parts of the
family with the seams at the nodes below the root, the program prints the tokens of the keys of the disc of the root
(`discKeysFrom` with the keys `rotDiscKeysS` of the maps of rotated forms, the seams at the counters `3, 0` and
`2, 1`, and the parts of the family with the seams). Every state of the fold is at most `8 · (s + 1) ^ 2`, `s` the size
of the templates (`assembleFold_parts_bound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run
  getDP getDP_run)

/-! ## Blocks of three -/

theorem length_flatMap_blocks {β : Type} (B : ℕ → List β) (hB : ∀ k, (B k).length = 3) :
    ∀ n, ((List.range n).flatMap B).length = 3 * n
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_blocks B hB n]
      simp [hB]; ring

theorem flatMap_blocks_getD {β : Type} (B : ℕ → List β) (hB : ∀ k, (B k).length = 3) (d : β) :
    ∀ (n k c : ℕ), k < n → c < 3 → ((List.range n).flatMap B).getD (3 * k + c) d = (B k).getD c d
  | 0, _, _, hk, _ => by omega
  | n + 1, k, c, hk, hc => by
      rw [List.range_succ, List.flatMap_append]
      by_cases hkn : k < n
      · rw [List.getD_append _ _ _ _ (by rw [length_flatMap_blocks B hB n]; omega)]
        exact flatMap_blocks_getD B hB d n k c hkn hc
      · have hk' : k = n := by omega
        subst hk'
        rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_blocks B hB]; omega),
          length_flatMap_blocks B hB]
        simp

theorem mapIdx_pair_range_getD {α : Type} (d : α) (l : List α) :
    (l.mapIdx fun k a => (k, a)) = (List.range l.length).map fun k => (k, l.getD k d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-! ## The program -/

section Prog

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (expansion : Program Record WordProgram recordData programBits) (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (hasR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB) (b : ℕ)
  (tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P))

/-- **The fixed tokens of the keys of a node**: of a fixed tensor or map, of a detached node, of the map of a rotated
form. -/
def nodeLitP : Program (SIn P) (List CToken) (sinBits P) TB :=
  let tag := enodeTagP (sxE (P := P))
  ifProgram (isNatProgram tag 0) (fixedLitP CP hasR b) <|
  ifProgram (isNatProgram tag 8) (fixedLitP CP hasR b) <|
  ifProgram (isNatProgram tag 10) (detLitP CP KP hasR) <|
  ifProgram (isNatProgram tag 15) (rotLitP CP isWire legP legOf hleg) (constant _ TB [])

/-- The choice of a composite of two nodes, read off the table of the symbolic parts. -/
def nodeCondP : Program (SIn P) Bool (sinBits P) BB := (mcompCondP CP expansion).comp mcInP

/-- **The three templates of the keys of a node.** -/
def nodeTmsP : Program (SIn P) (List (Option (List Seg))) (sinBits P) (listBitEncoding TmB) :=
  keyTmsP (nodeLitP CP KP isWire legP legOf hleg hasR b) (rokP CP isWire legP legOf hleg) (nodeCondP CP expansion)

/-- The input of the program of a node: the node with its address, the table of the symbolic parts, the context. -/
def keyInP : Program ((ℕ × ENode) × SDiscCtx) (SIn P) (prodBitEncoding (prodBitEncoding NB enodeBits) sctxBits)
    (sinBits P) :=
  ((entProgram (eI := sctxBits) (prodBitEncoding NB enodeBits)).fanout (inProgram tp)).fanout
    (projectSecond _ sctxBits)

/-- **The templates of the keys of all nodes**: three for every node below the root, none elsewhere. -/
def dKeyTemplatesP : Program SDiscCtx (List (Option (List Seg))) sctxBits (listBitEncoding TmB) :=
  flatMapWithProgram (enumProgram (exprsP (projectFirst recordData _)))
    (ifProgram (SymPlGH.Paper.Section14Record.memP ((projectFirst NB enodeBits).comp (entProgram _))
        (inProgram (rMarks.comp (projectFirst recordData _))))
      ((nodeTmsP CP KP expansion isWire legP legOf hleg hasR b).comp (keyInP tp))
      (constant _ (listBitEncoding TmB) [none, none, none]))

/-- **The tokens of the keys of the disc of the root of the family with the seams**, as a program on the contexts. -/
def keysDP : Program SDiscCtx (List CToken) sctxBits TB :=
  (optionGetD TB []).comp (getDP (refNumP (rRoot.comp (projectFirst recordData _)) 0)
    ((assembleFoldP 8 2).comp (dKeyTemplatesP CP KP expansion isWire legP legOf hleg hasR b tp)) none)

variable (cands : Bool → List Letter)

open Classical in
/-- **The program prints the tokens of the keys of the disc of the root of the family with the seams**, at every sound
context of a record of the run whose nodes below the root are distinct and whose fixed tensors fit the windows, where
the legs have at most one variable (present at the test of `hasR`, and at a map of a rotated form exactly at the
sources of the inclusions) and `tp` prints the tokens of the symbolic parts of the family with the seams at the nodes
below the root. -/
theorem keysDP_run (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    (hasOf : Record → ℕ → ℕ → ℕ → Letter → Bool)
    (hh : ∀ r i j o a, hasR.run ((i, (j, (o, a))), r) = hasOf r i j o a)
    (hv : ∀ r, VarLegs (legOf r) (hasOf r))
    (c : SDiscCtx) (hrot : ∀ i tR tL j k, c.1.exprs.getD i (.cup 0) = .rotMap tR tL j k → RotLegsAt (legOf c.1) i)
    (hinv : RunInv K c.1) (hn : (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup)
    (hc : c.Sound Cat) (hfix : ∀ e ∈ c.1.exprs, FixedFits c.1.program b e)
    (htab : ∀ j ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode,
      (tp.run c).getD j tokNone = ((sPartsFrom (sNodePartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1)
        0 [] c.1.exprs).getD j sNone).toks Cat c.1.program) :
    (keysDP CP KP expansion isWire legP legOf hleg hasR b tp).run c =
      ((discKeysFrom Cat c.1.program (legOf c.1) K c.legs
          (rotDiscKeysS Cat c.1.program (legOf c.1) K c.legs seamA seamI)
          (fun j => (partsFromWith Cat c.1.program (legOf c.1) K c.legs c.2.2.1
            (rotMapDisc' Cat c.1.program (legOf c.1) cands K c.legs) 0 [] c.1.exprs).getD j ⟨none, none, none⟩)
          0 [] c.1.exprs).getD c.1.rootNode ⟨[], [], []⟩).disc.map keyTok := by
  set mk := marks c.1.nodeRefs c.1.exprs.length c.1.rootNode with hmk
  set penv : ℕ → NodeParts P := fun j => (partsFromWith Cat c.1.program (legOf c.1) K c.legs c.2.2.1
    (rotMapDisc' Cat c.1.program (legOf c.1) cands K c.legs) 0 [] c.1.exprs).getD j ⟨none, none, none⟩ with hpenv
  set rotD := rotDiscKeysS Cat c.1.program (legOf c.1) K c.legs seamA seamI with hrotD
  set DK := discKeysFrom Cat c.1.program (legOf c.1) K c.legs rotD penv 0 [] c.1.exprs with hDK
  set tbl := tp.run c with htbl
  have hrel : ∀ j, NPRel Cat c.1.program ((sPartsFrom (sNodePartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1) 0 [] c.1.exprs).getD j sNone)
      (penv j) := fun j =>
    npRel_getD (sPartsFrom_relWith (sNodePartsS_spells Cat c.1.program (legOf c.1) cands K c.legs c.2.2.1) 0 [] [] c.1.exprs
      List.Forall₂.nil) j
  have hb : ∀ k, ∀ a ∈ c.1.nodeRefs k, a < k := by
    intro k a ha
    by_cases hk : k < c.1.exprs.length
    · simp only [Record.nodeRefs] at ha
      rw [List.getD_eq_getElem _ _ hk] at ha
      exact hinv.exprBackward k hk a ha
    · simp only [Record.nodeRefs] at ha
      rw [List.getD_eq_default _ _ (by omega)] at ha
      simp [ENode.refs] at ha
  have hclosed : ∀ k < c.1.exprs.length, k ∈ mk → ∀ a ∈ c.1.nodeRefs k, a ∈ mk := fun k hk hm a ha =>
    marks_closed c.1.nodeRefs hb c.1.exprs.length [c.1.rootNode] k hk hm ha
  -- the data of a node
  have hspec : ∀ k < c.1.exprs.length, k ∈ mk → ∀ e, c.1.exprs.getD k (.cup 0) = e →
      KeyLitSpec Cat c.1.program (legOf c.1) K c.legs rotD penv (fun j => DK.getD j ⟨[], [], []⟩) k
        ((nodeLitP CP KP isWire legP legOf hleg hasR b).run (((k, e), tbl), c))
        ((rokP CP isWire legP legOf hleg).run (((k, e), tbl), c))
        ((nodeCondP CP expansion).run (((k, e), tbl), c)) e := by
    intro k hk hm e he
    have hmem : e ∈ c.1.exprs := by rw [← he, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    cases e with
    | fixed t s g =>
        have hf := hfix _ hmem
        simp only [FixedFits] at hf
        simp only [KeyLitSpec, nodeLitP, ifProgram_run, isNatProgram_run, enodeTagP, Program.comp_run,
          enodeFieldsP_run, projectFirst_run, projectSecond_run, ENode.fields, sxE, decide_true, ite_true]
        rw [fixedLitP_run CP hasR b hasOf hh]
        have hs1 : (legWord c.1.program s).length ≤ b := by omega
        have hg1 : (legWord c.1.program g).length ≤ b := by omega
        dsimp only
        simp only [ENode.fields]
        rw [legWordW_eq b c.1.program s hs1, legWordW_eq b c.1.program g hg1, occKeys_toks (hv c.1)]
    | fixedMap t s g =>
        have hf := hfix _ hmem
        simp only [FixedFits] at hf
        simp only [KeyLitSpec, nodeLitP, ifProgram_run, isNatProgram_run, enodeTagP, Program.comp_run,
          enodeFieldsP_run, projectFirst_run, projectSecond_run, ENode.fields, sxE]
        simp only [show ((8 : ℕ) = 0) = False by decide, decide_false, Bool.false_eq_true, ite_false, decide_true,
          ite_true]
        rw [fixedLitP_run CP hasR b hasOf hh]
        have hs1 : (legWord c.1.program s).length ≤ b := by omega
        have hg1 : (legWord c.1.program g).length ≤ b := by omega
        dsimp only
        simp only [ENode.fields]
        rw [legWordW_eq b c.1.program s hs1, legWordW_eq b c.1.program g hg1, occKeys_toks (hv c.1)]
    | detached t w =>
        simp only [KeyLitSpec, nodeLitP, ifProgram_run, isNatProgram_run, enodeTagP, Program.comp_run,
          enodeFieldsP_run, projectFirst_run, projectSecond_run, ENode.fields, sxE]
        simp only [show ((10 : ℕ) = 0) = False by decide, show ((10 : ℕ) = 8) = False by decide, decide_false,
          Bool.false_eq_true, ite_false, decide_true, ite_true]
        exact detLitP_run CP KP hasR hasOf hh legOf hv c.legs rotD penv _ k t w tbl c
    | rotMap tR tL j kk =>
        simp only [KeyLitSpec]
        intro dk
        have hl : (nodeLitP CP KP isWire legP legOf hleg hasR b).run (((k, .rotMap tR tL j kk), tbl), c) =
            (rotLitP CP isWire legP legOf hleg).run (((k, .rotMap tR tL j kk), tbl), c) := by
          simp [nodeLitP, ifProgram_run, isNatProgram_run, enodeTagP, ENode.fields, sxE]
        rw [hl, rotLitP_run CP isWire legP legOf hleg hwire, rokP_run CP isWire legP legOf hleg hwire, hrotD,
          rotDiscKeysS_toks K c.legs seamA seamI (hrot k tR tL j kk he) tR tL j kk dk]
        rcases rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j kk k with _ | d <;> simp
    | mcomp a b' =>
        simp only [KeyLitSpec]
        apply nodeDiscKeys_mcomp
        have hrefs : c.1.nodeRefs k = [a, b'] := by show (c.1.exprs.getD k (.cup 0)).refs = [a, b']; rw [he]; rfl
        have ha : a ∈ mk := hclosed k hk hm a (by simp [hrefs])
        have hb' : b' ∈ mk := hclosed k hk hm b' (by simp [hrefs])
        rw [nodeCondP, Program.comp_run, mcInP_run, htbl, htab a ha, htab b' hb', show c.2.2.2 =
          wordLens (Cat.plusProgram c.1.program) from hc, mcompCondP_run CP expansion hW, decide_eq_true_eq]
        exact SMCond_iff (hrel a) (hrel b') _
    | _ => trivial
  -- the templates
  set B : ℕ → List (Option (List Seg)) := fun k =>
    if k ∈ mk then keyTms ((nodeLitP CP KP isWire legP legOf hleg hasR b).run (((k, c.1.exprs.getD k (.cup 0)), tbl), c))
      ((rokP CP isWire legP legOf hleg).run (((k, c.1.exprs.getD k (.cup 0)), tbl), c))
      ((nodeCondP CP expansion).run (((k, c.1.exprs.getD k (.cup 0)), tbl), c)) (c.1.exprs.getD k (.cup 0))
    else [none, none, none] with hBdef
  have hBlen : ∀ k, (B k).length = 3 := by
    intro k
    simp only [hBdef]
    split_ifs
    · exact length_keyTms _ _ _ _
    · rfl
  have hT : (dKeyTemplatesP CP KP expansion isWire legP legOf hleg hasR b tp).run c = (List.range c.1.exprs.length).flatMap B := by
    unfold dKeyTemplatesP
    simp only [flatMapWithProgram_run, enumProgram_run, exprsP_run, projectFirst_run]
    rw [mapIdx_pair_range_getD (.cup 0), List.flatMap_map]
    apply List.flatMap_congr
    intro k _
    by_cases hm : k ∈ mk
    · simp only [ifProgram_run, SymPlGH.Paper.Section14Record.memP_run, Program.comp_run, inProgram_run,
        rMarks_run, projectFirst_run, entProgram_run]
      rw [if_pos (by simpa [hmk] using hm)]
      simp only [hBdef, if_pos hm, nodeTmsP, keyTmsP_run, keyInP, Program.fanout_run, entProgram_run, inProgram_run,
        projectSecond_run]
      rfl
    · simp only [ifProgram_run, SymPlGH.Paper.Section14Record.memP_run, Program.comp_run, inProgram_run,
        rMarks_run, projectFirst_run, entProgram_run]
      rw [if_neg (by simpa [hmk] using hm)]
      simp only [hBdef, if_neg hm, constant_run]
  set T := (List.range c.1.exprs.length).flatMap B with hTdef
  have hTlen : T.length = 3 * c.1.exprs.length := length_flatMap_blocks B hBlen c.1.exprs.length
  have hTget : ∀ k < c.1.exprs.length, ∀ c' < 3, T.getD (3 * k + c') none = (B k).getD c' none :=
    fun k hk c' hc' => flatMap_blocks_getD B hBlen none c.1.exprs.length k c' hk hc'
  -- the fold stays polynomial
  set R' : ℕ → List ℕ := fun k => if k ∈ mk then c.1.nodeRefs k else [] with hR'
  have hfold : (assembleFoldP 8 2).run T = T.foldl assembleStep [] := by
    apply assembleFoldP_run
    apply assembleFold_parts_bound T c.1.exprs.length R' hTlen
    · intro k hk c' hc' q hq
      rw [hTget k hk c' hc'] at hq
      simp only [hBdef] at hq
      split_ifs at hq
      · exact segRefs_keyTms_lt _ _ _ _ k (hb k) c' hc' q hq
      · rcases (by omega : c' = 0 ∨ c' = 1 ∨ c' = 2) with rfl | rfl | rfl <;> simp [segRefs] at hq
    · intro k hk c' hc' μ
      rw [hTget k hk c' hc']
      simp only [hBdef, hR']
      split_ifs
      · exact segRefs_keyTms_sum _ _ _ _ c' hc' μ
      · rcases (by omega : c' = 0 ∨ c' = 1 ∨ c' = 2) with rfl | rfl | rfl <;> simp [segRefs]
    · intro j
      have e : readBy R' c.1.exprs.length = (List.range c.1.exprs.length).flatMap fun k => if k ∈ mk then c.1.nodeRefs k else [] := rfl
      rw [e, flatMap_ite_filter]
      exact count_marked_refs_le c.1 hb c.1.rootNode hn j
    · intro k hk a ha
      simp only [hR'] at ha
      split_ifs at ha
      · exact hb k a ha
      · simp at ha
  -- the fold gives the keys of the marked nodes
  have hG : ∀ a c', c' < 3 → some (((DK.getD ((3 * a + c') / 3) ⟨[], [], []⟩).part ((3 * a + c') % 3)).map keyTok) =
      some (((DK.getD a ⟨[], [], []⟩).part c').map keyTok) := by
    intro a c' hc'
    have h1 : (3 * a + c') / 3 = a := by omega
    have h2 : (3 * a + c') % 3 = c' := by omega
    rw [h1, h2]
  have hparts := foldl_assembleStep_parts T c.1.exprs.length c.1.nodeRefs (fun k => k ∈ mk)
    (fun q => some (((DK.getD (q / 3) ⟨[], [], []⟩).part (q % 3)).map keyTok)) hTlen
    (fun k hk hm a ha => ⟨hb k a ha, hclosed k hk hm a ha⟩)
    (by
      intro k hk hm c' hc' acc henv
      rw [hTget k hk c' hc']
      simp only [hBdef, if_pos hm]
      rw [hG k c' hc']
      have hek : c.1.exprs.getD k (.cup 0) = c.1.exprs[k] := List.getD_eq_getElem _ _ hk
      have hDKk : DK.getD k ⟨[], [], []⟩ = nodeDiscKeys Cat c.1.program (legOf c.1) K c.legs rotD penv
          (fun j => DK.getD j ⟨[], [], []⟩) k (c.1.exprs.getD k (.cup 0)) := by
        rw [hek]
        exact discKeyParts_getD Cat c.1.program (legOf c.1) K c.legs rotD penv c.1.exprs k hk
          (fun a ha => hb k a (by simp only [Record.nodeRefs]; rw [hek]; exact ha))
      rw [hDKk]
      refine assemble_keyTms Cat c.1.program (legOf c.1) K c.legs rotD penv (fun j => DK.getD j ⟨[], [], []⟩) k _ _ _ _ acc
        ?_ ?_ c' hc'
      · intro a ha c'' hc''
        rw [henv a ha c'' hc'']
        exact hG a c'' hc''
      · exact hspec k hk hm _ rfl)
  -- the entry of the root
  have hroot : (keysDP CP KP expansion isWire legP legOf hleg hasR b tp).run c =
      ((T.foldl assembleStep []).getD (3 * c.1.rootNode + 0) none).getD [] := by
    simp only [keysDP, Program.comp_run, optionGetD_run, getDP_run, refNumP_run, rRoot_run, projectFirst_run, hT,
      hfold]
  rw [hroot]
  by_cases hrt : c.1.rootNode < c.1.exprs.length
  · rw [hparts c.1.rootNode hrt (root_mem_marks _ _ _) 0 (by omega), hG c.1.rootNode 0 (by omega)]
    rfl
  · have hlen : (T.foldl assembleStep []).length = 3 * c.1.exprs.length := by rw [length_foldl_assembleStep, hTlen]; simp
    rw [List.getD_eq_default _ _ (by omega)]
    have hlenD : DK.length = c.1.exprs.length := by rw [hDK, length_discKeysFrom]; simp
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

end Prog

end SymPlGH.Paper.Section14Record

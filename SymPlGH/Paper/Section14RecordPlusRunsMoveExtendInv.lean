module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc
public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# Appending nodes to the program keeps the runs of the diagram

When a record only writes new nodes of the program (`Record.ProgGrow`: the expressions, the readings and the trees
stay), the diagram is the same: the expansions of the contents are the old ones with their ports renamed
(`nodeTagged_extend_grow`), so its letters, joins, ends and starts are the old ones; the old nodes occur where they did, and
the new ones nowhere, their addresses lying outside the renamed program (`PlusCatalogue.FlatNew`). So the runs of the
diagram and the invariant of the expansion are kept (`plusInv_extend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The new nodes of an extended program lie after the old flattened program.** -/
def FlatNew : Prop :=
  ∀ ws more : WordProgram, Backward ws → ∀ q, ws.length ≤ q → q < ws.length + more.length →
    (Cat.flat ws).length ≤ Cat.flatAddr (ws ++ more) q

end PlusCatalogue

/-- The flattening by blocks puts the new nodes after the old flattened program. -/
theorem flatD_new (wl : ℕ → Word) (ws more : WordProgram) (q : ℕ) (h₁ : ws.length ≤ q)
    (h₂ : q < ws.length + more.length) : (flatD wl ws).length ≤ flatAddrD wl (ws ++ more) q := by
  have hq : q < (ws ++ more).length := by simp; omega
  have h := (blockStart_le_addr wl (ws ++ more) hq).1
  have hl := length_flatD wl ws
  unfold flatBlockStart at h
  have e : (ws ++ more).take q = ws ++ more.take (q - ws.length) := by
    rw [List.take_append, List.take_of_length_le h₁]
  rw [e, blocksLen_append] at h
  omega

section Kit

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
open SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The catalogue of the expansion at the kit puts the new nodes after the old ones.** -/
theorem plusCatalogue_flatNew (B : KitBlocks X) (V : KitBanks B) : (plusCatalogue X B V).FlatNew :=
  fun ws more _ q h₁ h₂ => flatD_new B.wl ws more q h₁ h₂

end Kit

/-- **A record that only grows its program**: the expressions, the readings and the trees stay. -/
structure Record.ProgGrow (r r' : Record) : Prop where
  more : ∃ more, r'.program = r.program ++ more
  exprs : r'.exprs = r.exprs
  faces : r'.faces = r.faces
  vertexTrees : r'.vertexTrees = r.vertexTrees
  stretches : r'.stretches = r.stretches
  forms : r'.forms = r.forms

/-- **What the growth of the program needs of the record**: a backward program, typed expressions below it, trees
below it carrying the items of the readings, and the items of the contents. -/
structure Record.GrowInv (K : RecordKit) (r : Record) : Prop where
  backward : Backward r.program
  typed : r.WellTyped K
  exprsBelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  exprBackward : r.ExprsBackward
  treesBelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length
  itemsOfTrees : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems
  contentItems : r.ContentItems K

theorem RunInv.growInv {K : RecordKit} {r : Record} (h : RunInv K r) : Record.GrowInv K r :=
  ⟨h.backward, h.typed, h.exprsBelow, h.exprBackward, h.treesBelow, h.itemsOfTrees, h.contentItems⟩

theorem StageInv.growInv {K : RecordKit} {letters : List ℕ} {r : Record} (h : StageInv K letters r) :
    Record.GrowInv K r :=
  ⟨h.backward, h.typed, h.exprsBelow, h.exprBackward, h.treesBelow, h.itemsOfTrees, h.contentItems⟩

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-! ## The program read through its old nodes -/

section Prefix

variable {ws more : WordProgram}

theorem getD_prefix {i : ℕ} (hi : i < ws.length) : (ws ++ more).getD i .empty = ws.getD i .empty :=
  List.getD_append _ _ _ _ hi

theorem flatLen_prefix {i : ℕ} (hi : i < ws.length) : Cat.flatLen (ws ++ more) i = Cat.flatLen ws i := by
  unfold PlusCatalogue.flatLen; rw [word_prefix _ _ _ hi]

theorem traceLeaf_prefix (hB : Backward ws) : ∀ (fuel n k : ℕ), n < ws.length →
    Cat.traceLeaf (ws ++ more) fuel n k = Cat.traceLeaf ws fuel n k
  | 0, _, _, _ => rfl
  | fuel + 1, n, k, hn => by
    simp only [PlusCatalogue.traceLeaf, getD_prefix hn]
    cases hc : ws.getD n .empty with
    | cat a b =>
      have hab : a < n ∧ b < n := by
        have := hB n hn; rw [List.getD_eq_getElem _ _ hn] at hc; rw [hc] at this; exact this
      simp only [hab.1, hab.2, if_true]
      rw [flatLen_prefix Cat (show a < ws.length by omega), traceLeaf_prefix hB fuel a _ (by omega),
        traceLeaf_prefix hB fuel b _ (by omega)]
    | dual a =>
      simp only []
      by_cases ha : a < n
      · rw [flatLen_prefix Cat (show a < ws.length by omega), traceLeaf_prefix hB fuel a _ (by omega)]
      · simp [ha]
    | empty => rfl
    | letter c o => rfl

theorem traceList_prefix (hB : Backward ws) : ∀ (s : List ℕ) (k : ℕ), (∀ p ∈ s, p < ws.length) →
    Cat.traceList (ws ++ more) s k = Cat.traceList ws s k
  | [], _, _ => rfl
  | n :: rest, k, hs => by
    have hn := hs n List.mem_cons_self
    simp only [PlusCatalogue.traceList, flatLen_prefix Cat hn, traceLeaf_prefix Cat hB _ _ _ hn,
      traceList_prefix hB rest _ fun p hp => hs p (List.mem_cons_of_mem _ hp)]

theorem readoutSplit_prefix {p : ℕ} (hB : Backward ws) (hp : p < ws.length) :
    readoutSplit (ws ++ more) p = readoutSplit ws p := by
  unfold readoutSplit
  rw [getD_prefix hp]
  cases hc : ws.getD p .empty with
  | cat l x =>
    have hl : l < p := by
      have := hB p hp; rw [List.getD_eq_getElem _ _ hp] at hc; rw [hc] at this; exact this.1
    simp only []
    rw [getD_prefix (show l < ws.length by omega)]
  | _ => rfl

theorem peelNode_prefix (hB : Backward ws) : ∀ (d p : ℕ), p < ws.length → peelNode (ws ++ more) p d = peelNode ws p d
  | 0, _, _ => rfl
  | d + 1, p, hp => by
    simp only [peelNode, readoutSplit_prefix hB hp]
    cases h : readoutSplit ws p with
    | none => rfl
    | some xz => exact peelNode_prefix hB d xz.2 (readoutSplit_lt hB h).2.2

theorem peelNode_lt (hB : Backward ws) : ∀ (d p : ℕ), p < ws.length → peelNode ws p d < ws.length
  | 0, _, hp => hp
  | d + 1, p, hp => by
    simp only [peelNode]
    cases h : readoutSplit ws p with
    | none => exact hp
    | some xz => exact peelNode_lt hB d xz.2 (readoutSplit_lt hB h).2.2

mutual
theorem RTree.readoutLegs_lt (hB : Backward ws) : ∀ (t : RTree) (j : ℕ), t.NodesBelow ws.length →
    ∀ jp ∈ (RTree.readoutLegs ws t j).1, jp.2 < ws.length
  | .equality cs, j, h, jp, hj => RForest.readoutLegs_lt hB cs j h jp hj
  | .crossing _ _ _ c, j, h, jp, hj => RTree.readoutLegs_lt hB c j h.2 jp hj
  | .readout _ _ p d, j, h, jp, hj => by
    simp only [RTree.readoutLegs, List.mem_singleton] at hj
    subst hj; exact peelNode_lt hB d p h
  | .corner _, _, _, jp, hj => by simp [RTree.readoutLegs] at hj

theorem RForest.readoutLegs_lt (hB : Backward ws) : ∀ (cs : RForest) (j : ℕ), cs.NodesBelow ws.length →
    ∀ jp ∈ (RForest.readoutLegs ws cs j).1, jp.2 < ws.length
  | .nil, _, _, jp, hj => by simp [RForest.readoutLegs] at hj
  | .cons t .nil, j, h, jp, hj => RTree.readoutLegs_lt hB t j h.1 jp hj
  | .cons t (.cons t' rest), j, h, jp, hj => by
    simp only [RForest.readoutLegs, List.mem_append] at hj
    rcases hj with hj | hj
    · exact RTree.readoutLegs_lt hB t _ h.1 jp hj
    · exact RForest.readoutLegs_lt hB (.cons t' rest) _ h.2 jp hj
end

mutual
theorem RTree.readoutLegs_prefix (hB : Backward ws) : ∀ (t : RTree) (j : ℕ), t.NodesBelow ws.length →
    RTree.readoutLegs (ws ++ more) t j = RTree.readoutLegs ws t j
  | .equality cs, j, h => RForest.readoutLegs_prefix hB cs j h
  | .crossing _ _ _ c, j, h => RTree.readoutLegs_prefix hB c j h.2
  | .readout _ _ p d, j, h => by simp only [RTree.readoutLegs, peelNode_prefix hB d p h]
  | .corner _, _, _ => rfl

theorem RForest.readoutLegs_prefix (hB : Backward ws) : ∀ (cs : RForest) (j : ℕ), cs.NodesBelow ws.length →
    RForest.readoutLegs (ws ++ more) cs j = RForest.readoutLegs ws cs j
  | .nil, _, _ => rfl
  | .cons t .nil, j, h => RTree.readoutLegs_prefix hB t j h.1
  | .cons t (.cons t' rest), j, h => by
    simp only [RForest.readoutLegs, RTree.readoutLegs_prefix hB t _ h.1,
      RForest.readoutLegs_prefix hB (.cons t' rest) _ h.2]
end

end Prefix

/-! ## The legs of the local tensors -/

section Legs

variable {Cat K} {r r' : Record} (hK : K.DetachedLocal) (hI : Record.GrowInv K r) (h : Record.ProgGrow r r')
include hK hI h

omit hK hI in
theorem Record.ProgGrow.trees : r'.trees = r.trees := by
  unfold Record.trees; rw [h.vertexTrees, h.stretches]

theorem Record.ProgGrow.legWords : Record.legWords Cat K r' = Record.legWords Cat K r := by
  obtain ⟨more, hm⟩ := h.more
  funext i j
  unfold Record.legWords
  rw [h.exprs]
  have hb : ∀ e ∈ r.exprs, e.NodesBelow r.program.length := hI.exprsBelow
  by_cases hi : i < r.exprs.length
  · have he : r.exprs.getD i (.cup 0) ∈ r.exprs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hbe := hb _ he
    generalize r.exprs.getD i (.cup 0) = e at hbe
    cases e with
    | fixed t s g => simp only [hm, legWord_append _ _ _ hbe.1, legWord_append _ _ _ hbe.2]
    | fixedMap t s g => simp only [hm, legWord_append _ _ _ hbe.1, legWord_append _ _ _ hbe.2]
    | detached t w => simp only [hm, hK t r.program more w hI.backward hbe]
    | _ => rfl
  · rw [List.getD_eq_default _ _ (by omega)]

theorem Record.ProgGrow.legLeaf : Record.legLeaf Cat r' = Record.legLeaf Cat r := by
  obtain ⟨more, hm⟩ := h.more
  funext i j o
  unfold Record.legLeaf
  rw [h.exprs]
  have hb : ∀ e ∈ r.exprs, e.NodesBelow r.program.length := hI.exprsBelow
  by_cases hi : i < r.exprs.length
  · have he : r.exprs.getD i (.cup 0) ∈ r.exprs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hbe := hb _ he
    generalize r.exprs.getD i (.cup 0) = e at hbe
    cases e with
    | fixed t s g =>
      simp only [hm, legWord_append _ _ _ hbe.1, traceList_prefix Cat hI.backward _ _ hbe.1,
        traceList_prefix Cat hI.backward _ _ hbe.2]
    | fixedMap t s g =>
      simp only [hm, legWord_append _ _ _ hbe.1, traceList_prefix Cat hI.backward _ _ hbe.1,
        traceList_prefix Cat hI.backward _ _ hbe.2]
    | detached t w =>
      simp only [hm, RTree.readoutLegs_prefix hI.backward t 2 hbe]
      cases hf : (RTree.readoutLegs r.program t 2).1.find? (fun jp => jp.1 = j) with
      | none => rfl
      | some jp =>
        have hjp := RTree.readoutLegs_lt hI.backward t 2 hbe jp (List.mem_of_find?_eq_some hf)
        simp only []
        rw [flatLen_prefix Cat hjp, traceLeaf_prefix Cat hI.backward _ _ _ hjp]
    | _ => rfl
  · rw [List.getD_eq_default _ _ (by omega)]

end Legs

/-! ## The chains of a renamed expression -/

section ChainRen

variable {n : ℕ} {S : CouponSignature n} {A A' : WordProgram} {σ : ℕ → ℕ}

theorem compPairs_renameP : ∀ (c : CExpr S), WordsKept A A' σ c → ∀ o,
    compPairs A' (renameP σ c) o = compPairs A c o
  | .comp f g, h, o => by
    simp only [renameP, compPairs, runTgt_renameP f h.left, runSrc_renameP g h.right, leafCount_renameP,
      compPairs_renameP f h.left, compPairs_renameP g h.right]
  | .tensor f g, h, o => by
    simp only [renameP, compPairs, leafCount_renameP, compPairs_renameP f h.tleft, compPairs_renameP g h.tright]
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl

variable (hR : ProgRename A A' σ)
include hR

theorem blockLetter_progRename (Q : ℕ) (B : OccBlock) (p : ℕ) :
    blockLetter A' (σ Q) B p = blockLetter A Q B p := by
  unfold blockLetter; rw [word_progRename hR]

theorem occAt_progRename (c : CExpr S) (Q : ℕ) (B : OccBlock) :
    OccAt A' (renameP σ c) (σ Q) B ↔ OccAt A c Q B := by
  have hW := wordsKept_of_progRename hR c
  unfold OccAt
  rw [leavesFrom_renameP]
  constructor
  · rintro ⟨e, he, h1, bp, hbp, h2, hkd⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hk := wordsKept_of_leaf hW he₀
    rw [leafPorts_renameP hk] at hbp
    obtain ⟨bp₀, hbp₀, rfl⟩ := List.mem_map.mp hbp
    rw [portOccs_progRename hR] at hkd
    exact ⟨e₀, he₀, h1, bp₀, hbp₀, h2, hkd⟩
  · rintro ⟨e, he, h1, bp, hbp, h2, hkd⟩
    have hk := wordsKept_of_leaf hW he
    refine ⟨(e.1, renameP σ e.2), List.mem_map.mpr ⟨e, he, rfl⟩, h1, (bp.1, renamePort σ bp.2), ?_, h2, ?_⟩
    · rw [leafPorts_renameP hk]; exact List.mem_map.mpr ⟨bp, hbp, rfl⟩
    · show (B.off, B.rev) ∈ portOccs A' (σ Q) (renamePort σ bp.2)
      rw [portOccs_progRename hR]; exact hkd

theorem chainStep_progRename (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    ChainStep A' (renameP σ c) (σ Q) B B' ↔ ChainStep A c Q B B' := by
  have hW := wordsKept_of_progRename hR c
  unfold ChainStep
  rw [leavesFrom_renameP, compPairs_renameP c hW, word_progRename hR]
  simp only [blockLetter_progRename hR]
  apply or_congr
  · constructor
    · rintro ⟨l, s, t, hm, h1, h2, h3, hj⟩
      obtain ⟨e₀, he₀, he⟩ := List.mem_map.mp hm
      obtain ⟨o, c₀⟩ := e₀
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hc⟩ := he
      cases c₀ with
      | table l₀ s₀ t₀ =>
        simp only [renameP, CExpr.table.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨l₀, s₀, t₀, he₀, h1, h2, ?_, fun p hp => ?_⟩
        · rw [h3, portWordAt_rename A A' σ (word_progRename hR s₀.1)]
        · have := hj p hp
          rw [show CExpr.table (S := S) l₀ (renamePort σ s₀) (renamePort σ t₀) = renameP σ (.table l₀ s₀ t₀) from rfl,
            runJoins_progRename hR] at this
          exact this
      | _ => simp [renameP] at hc
    · rintro ⟨l, s, t, hm, h1, h2, h3, hj⟩
      refine ⟨l, renamePort σ s, renamePort σ t, List.mem_map.mpr ⟨_, hm, rfl⟩, h1, h2, ?_, fun p hp => ?_⟩
      · rw [h3, portWordAt_rename A A' σ (word_progRename hR s.1)]
      · rw [show CExpr.table (S := S) l (renamePort σ s) (renamePort σ t) = renameP σ (.table l s t) from rfl,
          runJoins_progRename hR]
        exact hj p hp
  · exact Iff.rfl

end ChainRen

/-! ## Renamed addresses -/

theorem plusRen_ne_new {ws ws' : WordProgram} (h : Cat.FlatExt ws ws') {a A : ℕ} (h₁ : Cat.n0 ws ≤ A)
    (h₂ : A < Cat.n0 ws') : Cat.plusRen ws ws' a ≠ A := by
  have hn0 := Cat.n0_le h
  have hn1 := Cat.n1_le h
  have hL := Cat.letters_pos
  have e1 : Cat.n1 ws' = Cat.n0 ws' + 1 + Cat.letters.length := rfl
  intro e
  unfold PlusCatalogue.plusRen at e
  split_ifs at e with c1 c2 c3 c4
  · unfold PlusCatalogue.lowRen at e
    split_ifs at e with c5 <;> omega
  · omega
  · omega
  · have : 18 * Cat.n1 ws' ≤ A := by rw [← e]; omega
    omega
  · omega

/-! ## The nodes of the trees lie on the program -/

mutual
theorem RTree.crossKN_below {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ c ∈ t.crossingsKN, c.2 < b
  | .equality cs, h, c, hc => RForest.crossKN_below cs h c hc
  | .crossing key p _ u, h, c, hc => by
    simp only [RTree.crossingsKN, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h.1
    · exact RTree.crossKN_below u h.2 c hc
  | .readout _ _ _ _, _, c, hc => by simp [RTree.crossingsKN] at hc
  | .corner _, _, c, hc => by simp [RTree.crossingsKN] at hc

theorem RForest.crossKN_below {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ c ∈ cs.crossingsKN, c.2 < b
  | .nil, _, c, hc => by simp [RForest.crossingsKN] at hc
  | .cons t rest, h, c, hc => by
    simp only [RForest.crossingsKN, List.mem_append] at hc
    rcases hc with hc | hc
    · exact RTree.crossKN_below t h.1 c hc
    · exact RForest.crossKN_below rest h.2 c hc
end

mutual
theorem RTree.readKND_below {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ c ∈ t.readoutsKND, c.2.1 < b
  | .equality cs, h, c, hc => RForest.readKND_below cs h c hc
  | .crossing _ _ _ u, h, c, hc => RTree.readKND_below u h.2 c hc
  | .readout _ _ p _, h, c, hc => by
    simp only [RTree.readoutsKND, List.mem_singleton] at hc
    subst hc; exact h
  | .corner _, _, c, hc => by simp [RTree.readoutsKND] at hc

theorem RForest.readKND_below {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ c ∈ cs.readoutsKND, c.2.1 < b
  | .nil, _, c, hc => by simp [RForest.readoutsKND] at hc
  | .cons t rest, h, c, hc => by
    simp only [RForest.readoutsKND, List.mem_append] at hc
    rcases hc with hc | hc
    · exact RTree.readKND_below t h.1 c hc
    · exact RForest.readKND_below rest h.2 c hc
end

/-! ## The diagram of a record whose program grew -/

/-! ## The expansions of the old contents -/

section Tagged

variable {Cat K} {r r' : Record}

/-- **The expansion with markers of an old node of an extended record is the old one, renamed.** -/
theorem nodeTagged_extend_grow (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : Record.GrowInv K r)
    (hcov : Record.Covered Cat K r) (h : r.Extends r') {c : ℕ} (hc : c < r.exprs.length) :
    Record.nodeTagged Cat K r' c = renameP (extRen Cat r r') (Record.nodeTagged Cat K r c) := by
  have hE := progExt_of_extends Cat hCat hI.backward h
  have hon := itemsOn_of_wellTyped hI.typed
  obtain ⟨new, hn⟩ := h.exprs
  have key := PlusCatalogue.plusFrom_ren hE (PlusCatalogue.legTag_legRen Cat hE.flat) K hK (r.exprLegs K)
    (r'.exprLegs K) r.exprs new
    (fun j hj => exprLegs_extend hK h hI.backward hI.exprsBelow hon j hj)
    (fun j _ x hx => hon j x hx) (fun i hi => hI.exprBackward i hi) hI.exprsBelow (fun e he => hcov e he) c hc
  unfold Record.nodeTagged
  rw [hn, key]
  cases (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none with
  | none =>
      simp only [Option.map_none, Option.getD_none, renameP, renamePort, extRen]
      rw [PlusCatalogue.plusRen_emptyAddr _ hE.flat]
  | some x => rfl

end Tagged

section Diagram

variable {Cat K} {r r' : Record}

theorem Record.ProgGrow.extends (h : Record.ProgGrow r r') : r.Extends r' := ⟨h.more, ⟨[], by rw [h.exprs, List.append_nil]⟩⟩

theorem Record.ProgGrow.prog_ext (hCat : Cat.FlatRename) (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') : Cat.ProgExt r.program r'.program := progExt_of_extends Cat hCat hI.backward (Record.ProgGrow.extends h)

theorem Record.ProgGrow.ren (hCat : Cat.FlatRename) (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram r'.program) (extRen Cat r r') :=
  PlusCatalogue.plusProgram_progRename _ (progExt_of_extends Cat hCat hI.backward (Record.ProgGrow.extends h)).flat

theorem Record.ProgGrow.itemLen (h : Record.ProgGrow r r') {q : ℕ} (hq : q < r.program.length) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  obtain ⟨more, hm⟩ := h.more
  unfold Record.itemLen; rw [hm, word_prefix _ _ _ hq]

theorem Record.ProgGrow.crossings (h : Record.ProgGrow r r') : Record.crossingItems r' = Record.crossingItems r := by
  unfold Record.crossingItems; rw [h.trees]

theorem Record.ProgGrow.readouts (h : Record.ProgGrow r r') : Record.readoutItems r' = Record.readoutItems r := by
  unfold Record.readoutItems; rw [h.trees]

theorem Record.ProgGrow.invs (h : Record.ProgGrow r r') : Record.crossingInvs r' = Record.crossingInvs r := by
  unfold Record.crossingInvs; rw [h.trees]

theorem Record.ProgGrow.sideDual (h : Record.ProgGrow r r') (κ c : ℕ) : Record.sideDual r' κ c = Record.sideDual r κ c := by
  unfold Record.sideDual; rw [Record.ProgGrow.invs h]

theorem Record.ProgGrow.crossNode (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') {κ p : ℕ} (hc : (κ, p) ∈ Record.crossingItems r) : p < r.program.length := by
  unfold Record.crossingItems at hc
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  exact RTree.crossKN_below t (hI.treesBelow t ht) _ hc

theorem Record.ProgGrow.readNode (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') {κ p d : ℕ} (hc : (κ, p, d) ∈ Record.readoutItems r) : p < r.program.length := by
  unfold Record.readoutItems at hc
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  exact RTree.readKND_below t (hI.treesBelow t ht) _ hc

theorem Record.ProgGrow.itemNode (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') {it : RItem} (hit : it ∈ r.allItems) : it.node < r.program.length := by
  have := hI.itemsOfTrees it hit
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp this
  rw [RTree.ritems_eq] at hit
  obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hit
  cases y with
  | inr c => simp at hy'
  | inl it' =>
    simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
    subst hy'
    have ht' : t ∈ r.trees := ht
    exact (RTree.citems_facts t (hI.treesBelow t ht') _ hy).2

theorem Record.ProgGrow.readoutPairs (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') : ∀ (d p : ℕ), p < r.program.length → ∀ off,
    Record.readoutPairs Cat r' p d off = Record.readoutPairs Cat r p d off
  | 0, _, _, _ => rfl
  | d + 1, p, hp, off => by
    obtain ⟨more, hm⟩ := h.more
    have hB := hI.backward
    simp only [Record.readoutPairs]
    have hn : nodeAt r'.program p = nodeAt r.program p := by unfold nodeAt; rw [hm, getD_prefix hp]
    rw [hn]
    cases hc : nodeAt r.program p with
    | cat l x =>
      have hlx : l < p ∧ x < p := by
        have := hB p hp; unfold nodeAt at hc; rw [List.getD_eq_getElem _ _ hp] at hc; rw [hc] at this; exact this
      simp only []
      have hn' : nodeAt r'.program l = nodeAt r.program l := by unfold nodeAt; rw [hm, getD_prefix (by omega)]
      rw [hn']
      cases hc' : nodeAt r.program l with
      | cat dx z =>
        have hdz : dx < l ∧ z < l := by
          have := hB l (by omega); unfold nodeAt at hc'; rw [List.getD_eq_getElem _ _ (by omega)] at hc'
          rw [hc'] at this; exact this
        simp only []
        rw [Record.ProgGrow.itemLen h (by omega), Record.ProgGrow.itemLen h (by omega), Record.ProgGrow.itemLen h (by omega),
          Record.ProgGrow.readoutPairs hI h d z (by omega)]
      | _ => rfl
    | _ => rfl

theorem Record.ProgGrow.readingSlots (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') (f : ℕ) : Record.readingSlots Cat r' f = Record.readingSlots Cat r f := by
  unfold Record.readingSlots
  rw [h.faces]
  apply List.flatMap_congr
  intro it hit
  have hmem : it ∈ r.allItems := by
    rw [List.getD_eq_getElem?_getD] at hit
    cases hf : r.faces[f]? with
    | none => rw [hf] at hit; simp [Record.faceReading] at hit
    | some F =>
      rw [hf] at hit
      simp only [Option.getD_some, Record.faceReading, List.mem_flatten, List.mem_reverse] at hit
      obtain ⟨its, hits, hin⟩ := hit
      exact List.mem_flatMap.mpr ⟨F, List.mem_of_getElem? hf, List.mem_flatten.mpr ⟨its, hits, hin⟩⟩
  rw [Record.ProgGrow.itemLen h (Record.ProgGrow.itemNode hI h hmem)]

theorem Record.ProgGrow.content_lt (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') {f : ℕ} (hf : f < r.faces.length) : Record.faceContent r f < r.exprs.length := by
  obtain ⟨its, hits, -⟩ := hI.contentItems (r.faces.getD f ([], [], 0))
    (by rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem hf)
  exact lt_of_exprLegs_some hits

theorem Record.ProgGrow.tagged (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : Record.GrowInv K r) (hcov : Record.Covered Cat K r) (h : Record.ProgGrow r r') {f : ℕ} (hf : f < r.faces.length) :
    Record.nodeTagged Cat K r' (Record.faceContent r' f) =
      renameP (extRen Cat r r') (Record.nodeTagged Cat K r (Record.faceContent r f)) := by
  have hc : Record.faceContent r' f = Record.faceContent r f := by unfold Record.faceContent; rw [h.faces]
  rw [hc]
  exact nodeTagged_extend_grow hCat hK hI hcov (Record.ProgGrow.extends h) (Record.ProgGrow.content_lt hI h hf)

end Diagram

/-! ## The runs of the grown record are the old ones -/

/-- **The conditions under which a grown program keeps the diagram.** -/
structure Record.ExtOK (r r' : Record) : Prop where
  cat : Cat.FlatRename
  new : Cat.FlatNew
  kit : K.DetachedLocal
  inv : Record.GrowInv K r
  cov : Record.Covered Cat K r
  grow : Record.ProgGrow r r'

section Equiv

variable {Cat K} {r r' : Record} (E : Record.ExtOK Cat K r r')
include E

theorem Record.ExtOK.flat : Cat.FlatExt r.program r'.program :=
  (Record.ProgGrow.prog_ext E.cat E.inv E.grow).flat

theorem Record.ExtOK.ren : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram r'.program) (extRen Cat r r') :=
  Record.ProgGrow.ren E.cat E.inv E.grow

theorem Record.ExtOK.addr {q : ℕ} (hq : q < r.program.length) :
    Cat.flatAddr r'.program q = extRen Cat r r' (Cat.flatAddr r.program q) :=
  (PlusCatalogue.plusRen_flatAddr _ E.flat q hq).symm

theorem Record.ExtOK.faces : r'.faces.length = r.faces.length := by rw [E.grow.faces]

theorem Record.ExtOK.tagged {f : ℕ} (hf : f < r.faces.length) :
    Record.nodeTagged Cat K r' (Record.faceContent r' f) =
      renameP (extRen Cat r r') (Record.nodeTagged Cat K r (Record.faceContent r f)) :=
  Record.ProgGrow.tagged E.cat E.kit E.inv E.cov E.grow hf

theorem Record.ExtOK.markers {f : ℕ} (hf : f < r.faces.length) :
    markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) =
      (markers (Record.nodeTagged Cat K r (Record.faceContent r f))).map
        fun m => (m.1, m.2.1, renamePort (extRen Cat r r') m.2.2) := by
  rw [E.tagged hf]; exact markers_progRename E.ren _

theorem Record.ExtOK.runStarts : Record.runStarts Cat K r' = Record.runStarts Cat K r := by
  funext i j o
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
  rw [Record.ProgGrow.legWords E.kit E.inv E.grow]

theorem Record.ExtOK.markerAux : Record.markerAux Cat K r' = Record.markerAux Cat K r := by
  funext e
  unfold Record.markerAux Record.legAux Record.legLetter
  rw [Record.ProgGrow.legWords E.kit E.inv E.grow]

theorem Record.ExtOK.markerLeaf : Record.markerLeaf Cat r' = Record.markerLeaf Cat r := by
  funext e
  unfold Record.markerLeaf
  rw [Record.ProgGrow.legLeaf E.kit E.inv E.grow]

theorem Record.ExtOK.letter (x : WPos) : Record.WLetter Cat K r' x ↔ Record.WLetter Cat K r x := by
  cases x with
  | content f y =>
    simp only [Record.WLetter, E.faces]
    constructor
    · rintro ⟨hf, hy⟩; rw [E.tagged hf, runLetter_progRename E.ren] at hy; exact ⟨hf, hy⟩
    · rintro ⟨hf, hy⟩; rw [E.tagged hf, runLetter_progRename E.ren]; exact ⟨hf, hy⟩
  | side κ c k =>
    simp only [Record.WLetter, Record.ProgGrow.crossings E.grow, Record.ProgGrow.readouts E.grow]
    constructor
    · rintro (⟨p, hp, hc, hk⟩ | ⟨p, d, hp, hc, hk⟩)
      · exact .inl ⟨p, hp, hc, by rwa [← Record.ProgGrow.itemLen E.grow (Record.ProgGrow.crossNode E.inv E.grow hp)]⟩
      · exact .inr ⟨p, d, hp, hc, by rwa [← Record.ProgGrow.itemLen E.grow (Record.ProgGrow.readNode E.inv E.grow hp)]⟩
    · rintro (⟨p, hp, hc, hk⟩ | ⟨p, d, hp, hc, hk⟩)
      · exact .inl ⟨p, hp, hc, by rwa [Record.ProgGrow.itemLen E.grow (Record.ProgGrow.crossNode E.inv E.grow hp)]⟩
      · exact .inr ⟨p, d, hp, hc, by rwa [Record.ProgGrow.itemLen E.grow (Record.ProgGrow.readNode E.inv E.grow hp)]⟩

theorem Record.ExtOK.join (a b : WPos) : Record.WJoin Cat K r' a b ↔ Record.WJoin Cat K r a b := by
  cases a with
  | content f y =>
    cases b with
    | content f' y' =>
      simp only [Record.WJoin, E.faces]
      constructor
      · rintro ⟨rfl, hf, φ, hj⟩; rw [E.tagged hf, runJoins_progRename E.ren] at hj; exact ⟨rfl, hf, φ, hj⟩
      · rintro ⟨rfl, hf, φ, hj⟩; rw [E.tagged hf]; exact ⟨rfl, hf, φ, (runJoins_progRename E.ren _ _ _ _ _).mpr hj⟩
    | side κ c k =>
      simp only [Record.WJoin, E.faces, Record.ProgGrow.readingSlots E.inv E.grow]
      constructor
      · rintro ⟨hf, j, b, hj, hs⟩; rw [E.tagged hf, runTgt_progRename E.ren] at hj; exact ⟨hf, j, b, hj, hs⟩
      · rintro ⟨hf, j, b, hj, hs⟩; rw [E.tagged hf]; exact ⟨hf, j, b, by rw [runTgt_progRename E.ren]; exact hj, hs⟩
  | side κ c k =>
    cases b with
    | content f' y' => simp [Record.WJoin]
    | side κ' c' k' =>
      simp only [Record.WJoin, Record.ProgGrow.crossings E.grow, Record.ProgGrow.readouts E.grow]
      constructor
      · rintro ⟨rfl, ⟨p, hp, h1, h2, h3, h4⟩ | ⟨p, d, hp, h1, h2, h3⟩⟩
        · have e := Record.ProgGrow.itemLen (Cat := Cat) E.grow (Record.ProgGrow.crossNode E.inv E.grow hp)
          exact ⟨rfl, .inl ⟨p, hp, h1, h2, by rwa [← e], by rwa [← e]⟩⟩
        · rw [Record.ProgGrow.readoutPairs E.inv E.grow d p (Record.ProgGrow.readNode E.inv E.grow hp)] at h3
          exact ⟨rfl, .inr ⟨p, d, hp, h1, h2, h3⟩⟩
      · rintro ⟨rfl, ⟨p, hp, h1, h2, h3, h4⟩ | ⟨p, d, hp, h1, h2, h3⟩⟩
        · have e := Record.ProgGrow.itemLen (Cat := Cat) E.grow (Record.ProgGrow.crossNode E.inv E.grow hp)
          exact ⟨rfl, .inl ⟨p, hp, h1, h2, by rwa [e], by rwa [e]⟩⟩
        · rw [← Record.ProgGrow.readoutPairs E.inv E.grow d p (Record.ProgGrow.readNode E.inv E.grow hp)] at h3
          exact ⟨rfl, .inr ⟨p, d, hp, h1, h2, h3⟩⟩

theorem Record.ExtOK.linked (x y : WPos) : Record.WLinked Cat K r' x y ↔ Record.WLinked Cat K r x y := by
  unfold Record.WLinked
  have e : Record.WJoin Cat K r' = Record.WJoin Cat K r := by funext a b; exact propext (E.join a b)
  rw [e]

theorem Record.ExtOK.wend (x : WPos) : Record.WEnd Cat K r' x ↔ Record.WEnd Cat K r x := by
  cases x with
  | content f y =>
    simp only [Record.WEnd, E.faces]
    constructor
    · rintro ⟨hf, e, he, rfl⟩
      rw [E.markers hf] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact ⟨hf, e₀, he₀, rfl⟩
    · rintro ⟨hf, e, he, rfl⟩
      exact ⟨hf, (e.1, e.2.1, renamePort (extRen Cat r r') e.2.2), by rw [E.markers hf]; exact List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
  | side κ c k =>
    simp only [Record.WEnd, Record.ProgGrow.readouts E.grow]
    constructor
    · rintro ⟨p, d, hp, hc, hk, hn⟩
      have hpl := Record.ProgGrow.readNode E.inv E.grow hp
      rw [Record.ProgGrow.itemLen E.grow hpl] at hk
      rw [Record.ProgGrow.readoutPairs E.inv E.grow d p hpl] at hn
      exact ⟨p, d, hp, hc, hk, hn⟩
    · rintro ⟨p, d, hp, hc, hk, hn⟩
      have hpl := Record.ProgGrow.readNode E.inv E.grow hp
      exact ⟨p, d, hp, hc, by rwa [Record.ProgGrow.itemLen E.grow hpl],
        by rwa [Record.ProgGrow.readoutPairs E.inv E.grow d p hpl]⟩

theorem Record.ExtOK.auxEnd {f : ℕ} (hf : f < r.faces.length) (y : ℕ × ℕ) :
    Record.WAuxEnd Cat K r' f y ↔ Record.WAuxEnd Cat K r f y := by
  unfold Record.WAuxEnd
  rw [E.markers hf, E.markerAux]
  constructor
  · rintro ⟨e, he, rfl, ha⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ⟨e₀, he₀, rfl, ha⟩
  · rintro ⟨e, he, rfl, ha⟩
    exact ⟨(e.1, e.2.1, renamePort (extRen Cat r r') e.2.2), List.mem_map.mpr ⟨e, he, rfl⟩, rfl, ha⟩

theorem Record.ExtOK.start {f : ℕ} (hf : f < r.faces.length) (y : ℕ × ℕ) :
    Record.WStart Cat K r' f y ↔ Record.WStart Cat K r f y := by
  unfold Record.WStart
  rw [E.markers hf, E.runStarts]
  constructor
  · rintro ⟨e, he, rfl, ha⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ⟨e₀, he₀, rfl, ha⟩
  · rintro ⟨e, he, rfl, ha⟩
    exact ⟨(e.1, e.2.1, renamePort (extRen Cat r r') e.2.2), List.mem_map.mpr ⟨e, he, rfl⟩, rfl, ha⟩

theorem Record.ExtOK.flatW {p : ℕ} (hp : p < r.program.length) :
    Cat.flatW (r'.program.word p) = Cat.flatW (r.program.word p) := by
  obtain ⟨more, hm⟩ := E.grow.more
  rw [hm, word_prefix _ _ _ hp]

theorem Record.ExtOK.sideAux (κ k : ℕ) : Record.WSideAux Cat r' κ k ↔ Record.WSideAux Cat r κ k := by
  simp only [Record.WSideAux, Record.ProgGrow.readouts E.grow]
  constructor
  · rintro ⟨p, d, hp, hk, hn, a, ha, hc⟩
    have hpl := Record.ProgGrow.readNode E.inv E.grow hp
    rw [Record.ProgGrow.itemLen E.grow hpl] at hk
    rw [Record.ProgGrow.readoutPairs E.inv E.grow d p hpl] at hn
    rw [E.flatW hpl] at ha
    exact ⟨p, d, hp, hk, hn, a, ha, hc⟩
  · rintro ⟨p, d, hp, hk, hn, a, ha, hc⟩
    have hpl := Record.ProgGrow.readNode E.inv E.grow hp
    exact ⟨p, d, hp, by rwa [Record.ProgGrow.itemLen E.grow hpl], by rwa [Record.ProgGrow.readoutPairs E.inv E.grow d p hpl],
      a, by rwa [E.flatW hpl], hc⟩

theorem Record.ExtOK.sideStart (κ k : ℕ) : Record.WSideStart Cat r' κ k ↔ Record.WSideStart Cat r κ k := by
  simp only [Record.WSideStart, Record.ProgGrow.readouts E.grow]
  constructor
  · rintro ⟨p, d, hp, hk, hn, a, ha, hc, hd⟩
    have hpl := Record.ProgGrow.readNode E.inv E.grow hp
    rw [Record.ProgGrow.itemLen E.grow hpl] at hk
    rw [Record.ProgGrow.readoutPairs E.inv E.grow d p hpl] at hn
    rw [E.flatW hpl] at ha
    exact ⟨p, d, hp, hk, hn, a, ha, hc, hd⟩
  · rintro ⟨p, d, hp, hk, hn, a, ha, hc, hd⟩
    have hpl := Record.ProgGrow.readNode E.inv E.grow hp
    exact ⟨p, d, hp, by rwa [Record.ProgGrow.itemLen E.grow hpl], by rwa [Record.ProgGrow.readoutPairs E.inv E.grow d p hpl],
      a, by rwa [E.flatW hpl], hc, hd⟩

theorem Record.ExtOK.sideOcc {q : ℕ} (hq : q < r.program.length) (κ c : ℕ) (kd : ℕ × Bool) :
    Record.SideOcc Cat r' q κ c kd ↔ Record.SideOcc Cat r q κ c kd := by
  unfold Record.SideOcc
  rw [Record.ProgGrow.crossings E.grow, Record.ProgGrow.readouts E.grow, E.addr hq]
  have key : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) →
      (kd ∈ portOccs (Cat.plusProgram r'.program) (extRen Cat r r' (Cat.flatAddr r.program q))
        (Cat.flatAddr r'.program p', Record.sideDual r' κ c) ↔
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p', Record.sideDual r κ c)) := by
    intro p' hp'
    have hpl : p' < r.program.length := by
      rcases hp' with hp' | ⟨d, hp'⟩
      · exact Record.ProgGrow.crossNode E.inv E.grow hp'
      · exact Record.ProgGrow.readNode E.inv E.grow hp'
    rw [E.addr hpl, Record.ProgGrow.sideDual E.grow,
      show (extRen Cat r r' (Cat.flatAddr r.program p'), Record.sideDual r κ c) =
        renamePort (extRen Cat r r') (Cat.flatAddr r.program p', Record.sideDual r κ c) from rfl,
      portOccs_progRename E.ren]
  constructor
  · rintro ⟨h1, p', hp', hm⟩; exact ⟨h1, p', hp', (key p' hp').mp hm⟩
  · rintro ⟨h1, p', hp', hm⟩; exact ⟨h1, p', hp', (key p' hp').mpr hm⟩

theorem Record.ExtOK.occ {q : ℕ} (hq : q < r.program.length) (p : ℕ) (x : WPos) :
    Record.WOcc Cat K r' q p x ↔ Record.WOcc Cat K r q p x := by
  cases x with
  | content f y =>
    simp only [Record.WOcc, E.faces]
    constructor
    · rintro ⟨hf, hy⟩; rw [E.tagged hf, E.addr hq, occLetter_progRename E.ren] at hy; exact ⟨hf, hy⟩
    · rintro ⟨hf, hy⟩; rw [E.tagged hf, E.addr hq, occLetter_progRename E.ren]; exact ⟨hf, hy⟩
  | side κ c k =>
    rw [wOcc_side_iff, wOcc_side_iff, Record.ProgGrow.itemLen E.grow hq]
    simp only [E.sideOcc hq]

theorem Record.ExtOK.block {q : ℕ} (hq : q < r.program.length) (B : WBlock) :
    Record.WBlockAt Cat K r' q B ↔ Record.WBlockAt Cat K r q B := by
  cases B with
  | content f X =>
    simp only [Record.WBlockAt, E.faces]
    constructor
    · rintro ⟨hf, hy⟩; rw [E.tagged hf, E.addr hq, occAt_progRename E.ren] at hy; exact ⟨hf, hy⟩
    · rintro ⟨hf, hy⟩; rw [E.tagged hf, E.addr hq, occAt_progRename E.ren]; exact ⟨hf, hy⟩
  | side κ c off rev =>
    rw [wBlockAt_side_iff, wBlockAt_side_iff, E.sideOcc hq]

theorem Record.ExtOK.wLetter {q : ℕ} (hq : q < r.program.length) (B : WBlock) (p : ℕ) :
    Record.wLetter Cat r' q B p = Record.wLetter Cat r q B p := by
  cases B with
  | content f X => simp only [Record.wLetter, E.addr hq, blockLetter_progRename E.ren]
  | side κ c off rev => simp only [Record.wLetter, Record.ProgGrow.itemLen E.grow hq]

theorem Record.ExtOK.step {q : ℕ} (hq : q < r.program.length) (B B' : WBlock) (hB : Record.WBlockAt Cat K r q B) :
    Record.WStep Cat K r' q B B' ↔ Record.WStep Cat K r q B B' := by
  cases B with
  | content f X =>
    have hf : f < r.faces.length := hB.1
    cases B' with
    | content f' X' =>
      simp only [Record.WStep]
      rw [E.tagged hf, E.addr hq, chainStep_progRename E.ren]
    | side κ c off rev =>
      simp only [Record.WStep, Record.ProgGrow.itemLen E.grow hq, E.wLetter hq, E.join]
  | side κ c off rev =>
    cases B' with
    | content f' X' => simp [Record.WStep]
    | side κ' c' off' rev' =>
      simp only [Record.WStep, Record.ProgGrow.itemLen E.grow hq, E.wLetter hq, E.join]

theorem Record.ExtOK.chainLinked {q : ℕ} (hq : q < r.program.length) (B B' : WBlock) :
    Record.WChainLinked Cat K r' q B B' ↔ Record.WChainLinked Cat K r q B B' := by
  unfold Record.WChainLinked
  have e : (fun B B' => Record.WBlockAt Cat K r' q B ∧ Record.WBlockAt Cat K r' q B' ∧ Record.WStep Cat K r' q B B') =
      (fun B B' => Record.WBlockAt Cat K r q B ∧ Record.WBlockAt Cat K r q B' ∧ Record.WStep Cat K r q B B') := by
    funext X Y
    apply propext
    rw [E.block hq, E.block hq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (E.step hq X Y h1).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (E.step hq X Y h1).mpr h3⟩
  rw [e]

/-- **A new node occurs nowhere in the grown record.** -/
theorem Record.ExtOK.absent {q : ℕ} (hq : r.program.length ≤ q) (hq' : q < r'.program.length) :
    (∀ p x, ¬ Record.WOcc Cat K r' q p x) ∧ ∀ B, ¬ Record.WBlockAt Cat K r' q B := by
  obtain ⟨more, hm⟩ := E.grow.more
  have hlen : r'.program.length = r.program.length + more.length := by rw [hm, List.length_append]
  have hlow : (Cat.flat r.program).length ≤ Cat.flatAddr r'.program q := by
    rw [hm]; exact E.new r.program more E.inv.backward q hq (by omega)
  have hhigh := Cat.flatAddr_lt r'.program q hq'
  refine Record.absent_of_outside Cat K E.ren
    (fun a => plusRen_ne_new Cat E.flat hlow hhigh) ?_ ?_ ?_
  · intro f hf e he bp hbp
    rw [E.faces] at hf
    rw [E.tagged hf, leavesFrom_renameP] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hk := wordsKept_of_leaf (wordsKept_of_progRename E.ren _) he₀
    rw [leafPorts_renameP hk] at hbp
    obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp
    exact ⟨bp₀.2.1, rfl⟩
  · intro y hy
    rw [Record.ProgGrow.crossings E.grow] at hy
    have hpl := Record.ProgGrow.crossNode E.inv E.grow hy
    rw [E.flat.addr _ hpl]
    have := Cat.flatAddr_lt r.program _ hpl
    omega
  · rintro ⟨κ, p, d⟩ hy
    rw [Record.ProgGrow.readouts E.grow] at hy
    have hpl := Record.ProgGrow.readNode E.inv E.grow hy
    rw [E.flat.addr _ hpl]
    have := Cat.flatAddr_lt r.program _ hpl
    omega

theorem Record.ExtOK.shared {q : ℕ} (hq : q < r.program.length) :
    Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  obtain ⟨more, hm⟩ := E.grow.more
  have hn : Record.itemNodes r' = Record.itemNodes r := by
    unfold Record.itemNodes Record.allItems
    rw [E.grow.faces, Record.ProgGrow.crossings E.grow, Record.ProgGrow.readouts E.grow]
  have hlt : ∀ p ∈ Record.itemNodes r, p < r.program.length := by
    intro p hp
    rcases mem_itemNodes.mp hp with h' | ⟨κ, h'⟩ | ⟨κ, d, h'⟩
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h'
      exact Record.ProgGrow.itemNode E.inv E.grow hit
    · exact Record.ProgGrow.crossNode E.inv E.grow h'
    · exact Record.ProgGrow.readNode E.inv E.grow h'
  have hpf : Record.PortFree r' q ↔ Record.PortFree r q := by
    unfold Record.PortFree
    rw [E.grow.exprs, hm]
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    rw [progReach_append E.inv.backward more (portRoots_lt (E.inv.exprsBelow e he) p hpe)]
  unfold Record.SharedLeaf
  rw [hpf, hm, getD_prefix hq, hn]
  refine and_congr Iff.rfl (forall_congr' fun p => imp_congr_right fun hp => ?_)
  rw [progReach_append E.inv.backward more (hlt p hp)]

end Equiv

/-! ## The invariant -/

/-- **Appending nodes to the program keeps the runs of the diagram.** -/
theorem plusRunInvW_extend {r r' : Record} (E : Record.ExtOK Cat K r r') (hr : PlusRunInvW Cat K r) :
    PlusRunInvW Cat K r' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' e e' he he' hf hf' hc
    rw [E.faces] at hf hf'
    rw [E.markers hf] at he
    rw [E.markers hf'] at he'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨e₀', he₀', rfl⟩ := List.mem_map.mp he'
    obtain ⟨rfl, rfl⟩ := hr.codes f f' e₀ e₀' he₀ he₀' hf hf' hc
    exact ⟨rfl, rfl⟩
  · intro x hx
    obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := hr.arcs x ((E.letter x).mp hx)
    refine ⟨a, b, hab, (E.wend a).mpr ha, (E.wend b).mpr hb, (E.linked x a).mpr hla, (E.linked x b).mpr hlb,
      fun c hc hlc => honly c ((E.wend c).mp hc) ((E.linked x c).mp hlc)⟩
  · intro x hx hex
    have hex' : (∃ f y, f < r.faces.length ∧ Record.WAuxEnd Cat K r f y ∧ Record.WLinked Cat K r x (.content f y)) ∨
        (∃ κ k, Record.WSideAux Cat r κ k ∧ Record.WLinked Cat K r x (.side κ 2 k)) := by
      rcases hex with ⟨f, y, hf, hy, hl⟩ | ⟨κ, k, ha, hl⟩
      · rw [E.faces] at hf
        exact .inl ⟨f, y, hf, (E.auxEnd hf y).mp hy, (E.linked _ _).mp hl⟩
      · exact .inr ⟨κ, k, (E.sideAux κ k).mp ha, (E.linked _ _).mp hl⟩
    obtain ⟨a, ⟨ha, hla⟩, huniq⟩ := hr.starts x ((E.letter x).mp hx) hex'
    have hst : ∀ a' : WPos, ((∃ f y, a' = .content f y ∧ f < r'.faces.length ∧ Record.WStart Cat K r' f y) ∨
        (∃ κ k, a' = .side κ 2 k ∧ Record.WSideStart Cat r' κ k)) ↔
        ((∃ f y, a' = .content f y ∧ f < r.faces.length ∧ Record.WStart Cat K r f y) ∨
        (∃ κ k, a' = .side κ 2 k ∧ Record.WSideStart Cat r κ k)) := by
      intro a'
      constructor
      · rintro (⟨f, y, rfl, hf, hs⟩ | ⟨κ, k, rfl, hs⟩)
        · rw [E.faces] at hf; exact .inl ⟨f, y, rfl, hf, (E.start hf y).mp hs⟩
        · exact .inr ⟨κ, k, rfl, (E.sideStart κ k).mp hs⟩
      · rintro (⟨f, y, rfl, hf, hs⟩ | ⟨κ, k, rfl, hs⟩)
        · exact .inl ⟨f, y, rfl, by rw [E.faces]; exact hf, (E.start hf y).mpr hs⟩
        · exact .inr ⟨κ, k, rfl, (E.sideStart κ k).mpr hs⟩
    refine ⟨a, ⟨(hst a).mpr ha, (E.linked x a).mpr hla⟩, fun a' ⟨ha', hla'⟩ => huniq a' ⟨(hst a').mp ha',
      (E.linked x a').mp hla'⟩⟩
  · intro q hq hsh p x hx
    by_cases hqo : q < r.program.length
    · rw [E.shared hqo] at hsh
      exact hr.sharedNoOcc q hqo hsh p x ((E.occ hqo p x).mp hx)
    · exact (E.absent (by omega) hq).1 p x hx
  · intro q hq hsh hex B B' hB hB'
    by_cases hqo : q < r.program.length
    · rw [E.shared hqo] at hsh
      rw [E.chainLinked hqo]
      obtain ⟨p, x, hx⟩ := hex
      exact hr.chains q hqo hsh ⟨p, x, (E.occ hqo p x).mp hx⟩ B B' ((E.block hqo B).mp hB) ((E.block hqo B').mp hB')
    · exact absurd hB ((E.absent (by omega) hq).2 B)
  · intro q hq hsh p x y hx hy
    by_cases hqo : q < r.program.length
    · rw [E.shared hqo] at hsh
      rw [E.linked]
      exact hr.ribbons q hqo hsh p x y ((E.occ hqo p x).mp hx) ((E.occ hqo p y).mp hy)
    · exact absurd hx ((E.absent (by omega) hq).1 p x)
  · intro q hq q' hq' hl hl' hsh hsh' p p' x y hx hy hxy
    by_cases hqo : q < r.program.length
    · by_cases hqo' : q' < r.program.length
      · obtain ⟨more, hm⟩ := E.grow.more
        rw [hm, getD_prefix hqo] at hl
        rw [hm, getD_prefix hqo'] at hl'
        rw [E.shared hqo] at hsh
        rw [E.shared hqo'] at hsh'
        rw [E.linked] at hxy
        exact hr.leafWires q hqo q' hqo' hl hl' hsh hsh' p p' x y ((E.occ hqo p x).mp hx) ((E.occ hqo' p' y).mp hy) hxy
      · exact absurd hy ((E.absent (by omega) hq').1 p' y)
    · exact absurd hx ((E.absent (by omega) hq).1 p x)

/-! ## The runs of the stored forms over the grown program -/

section FormsGrow

theorem chainLinked_progRename_iff {n : ℕ} {S : CouponSignature n} {A A' : WordProgram} {σ : ℕ → ℕ} (hR : ProgRename A A' σ) (c : CExpr S) (Q : ℕ)
    (B B' : OccBlock) : ChainLinked A' (renameP σ c) (σ Q) B B' ↔ ChainLinked A c Q B B' := by
  unfold ChainLinked
  have e : (fun X Y => OccAt A' (renameP σ c) (σ Q) X ∧ OccAt A' (renameP σ c) (σ Q) Y ∧
      ChainStep A' (renameP σ c) (σ Q) X Y) = fun X Y => OccAt A c Q X ∧ OccAt A c Q Y ∧ ChainStep A c Q X Y := by
    funext X Y
    rw [occAt_progRename hR, occAt_progRename hR, chainStep_progRename hR]
  rw [e]

theorem markerLeaf_ports (r : Record) (m : ℕ × ℕ × (ℕ × Bool)) (z : ℕ × Bool) :
    Record.markerLeaf Cat r (m.1, m.2.1, z) = Record.markerLeaf Cat r m := rfl

theorem markerAux_ports (r : Record) (m : ℕ × ℕ × (ℕ × Bool)) (z : ℕ × Bool) :
    Record.markerAux Cat K r (m.1, m.2.1, z) = Record.markerAux Cat K r m := rfl

theorem plusFrom_length_grow (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature)
    (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr Pd.R.signature))) (es : List ENode),
      (Cat.plusFrom ws leg K legs i acc es).length = acc.length + es.length
  | _, acc, [] => by simp [PlusCatalogue.plusFrom]
  | i, acc, e :: rest => by
      simp only [PlusCatalogue.plusFrom]
      rw [plusFrom_length_grow ws leg legs (i + 1) _ rest]
      simp; omega

variable {Cat K} {r r' : Record} (E : Record.ExtOK Cat K r r')
include E

/-- **Every node of the grown record expands to its old expansion, renamed.** -/
theorem Record.ExtOK.taggedAll (i : ℕ) :
    Record.nodeTagged Cat K r' i = renameP (extRen Cat r r') (Record.nodeTagged Cat K r i) := by
  by_cases hi : i < r.exprs.length
  · exact nodeTagged_extend_grow E.cat E.kit E.inv E.cov (Record.ProgGrow.extends E.grow) hi
  · unfold Record.nodeTagged
    rw [List.getD_eq_default _ _ (by rw [plusFrom_length_grow]; simp only [List.length_nil, E.grow.exprs]; omega),
      List.getD_eq_default _ _ (by rw [plusFrom_length_grow]; simp only [List.length_nil]; omega)]
    simp only [Option.getD_none, renameP, renamePort, extRen]
    rw [PlusCatalogue.plusRen_emptyAddr _ E.flat]

theorem Record.ExtOK.newAddr {q : ℕ} (hq : r.program.length ≤ q) (hq' : q < r'.program.length) (a : ℕ) :
    extRen Cat r r' a ≠ Cat.flatAddr r'.program q := by
  obtain ⟨more, hm⟩ := E.grow.more
  have hlen : r'.program.length = r.program.length + more.length := by rw [hm, List.length_append]
  have hlow : (Cat.flat r.program).length ≤ Cat.flatAddr r'.program q := by
    rw [hm]; exact E.new r.program more E.inv.backward q hq (by omega)
  exact plusRen_ne_new Cat E.flat hlow (Cat.flatAddr_lt r'.program q hq')

/-- **A new node occurs nowhere in a renamed expression.** -/
theorem Record.ExtOK.newAbsent {q : ℕ} (hq : r.program.length ≤ q) (hq' : q < r'.program.length)
    (c : CExpr Pd.R.signature) :
    (∀ p x, ¬ OccLetter (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) (Cat.flatAddr r'.program q) p x) ∧
      ∀ B, ¬ OccAt (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) (Cat.flatAddr r'.program q) B := by
  have hW := wordsKept_of_progRename E.ren c
  have hnil : ∀ e ∈ leavesFrom (renameP (extRen Cat r r') c) 0, ∀ bp ∈ leafPorts (Cat.plusProgram r'.program) e.2,
      portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) bp.2 = [] := by
    intro e he bp hbp
    rw [leavesFrom_renameP] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [leafPorts_renameP (wordsKept_of_leaf hW he₀)] at hbp
    obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp
    exact portOccs_outside E.ren (E.newAddr hq hq') _ _
  refine ⟨fun p x ⟨_, e, he, bp, hbp, kd, hkd, _⟩ => ?_, fun B ⟨e, he, _, bp, hbp, _, hkd⟩ => ?_⟩
  · rw [hnil e he bp hbp] at hkd; exact absurd hkd List.not_mem_nil
  · rw [hnil e he bp hbp] at hkd; exact absurd hkd List.not_mem_nil

/-- **Appending nodes to the program keeps the runs of the stored forms.** -/
theorem Record.ExtOK.formsRun (hr : Record.FormsRun Cat K r) : Record.FormsRun Cat K r' := by
  have hc : Record.faceContent r' = Record.faceContent r := by
    funext f; unfold Record.faceContent; rw [E.grow.faces]
  have eT : Record.nodeTagged Cat K r' = fun i => renameP (extRen Cat r r') (Record.nodeTagged Cat K r i) :=
    funext E.taggedAll
  have eL : ∀ c : CExpr Pd.R.signature, ExprLinked (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) =
      ExprLinked (Cat.plusProgram r.program) c := fun c => runLinked_progRename E.ren c
  have eS : ∀ (c : CExpr Pd.R.signature) x, ExprSrc (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) x ↔
      ExprSrc (Cat.plusProgram r.program) c x := by
    intro c x; unfold ExprSrc; rw [runSrc_progRename E.ren]
  have eE : ∀ (c : CExpr Pd.R.signature) x, ExprEnd (renameP (extRen Cat r r') c) x ↔ ExprEnd c x := by
    intro c x; unfold ExprEnd; rw [markers_progRename E.ren]
    simp only [List.mem_map, exists_exists_and_eq_and]
  have eV : ∀ (c : CExpr Pd.R.signature) (p : RunEndPt), RunEndPt.Valid (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) p ↔
      RunEndPt.Valid (Cat.plusProgram r.program) c p := by
    intro c p
    rcases p with o | k
    · simp only [RunEndPt.Valid, markers_progRename E.ren, List.mem_map]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, rfl⟩
      · rintro ⟨e, he, rfl⟩; exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · simp only [RunEndPt.Valid, runSrc_progRename E.ren]
  have eLt : ∀ (c : CExpr Pd.R.signature) (p : RunEndPt), RunEndPt.letter (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) p =
      RunEndPt.letter (Cat.plusProgram r.program) c p := by
    intro c p
    rcases p with o | k
    · rfl
    · simp only [RunEndPt.letter, runSrc_progRename E.ren]
  intro fm hfm f hf hcf
  rw [E.grow.forms] at hfm
  rw [E.faces] at hf
  rw [hc] at hcf
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := hr fm hfm f hf hcf
  refine ⟨back, fwd, bBack, bFwd, NewM, NewC, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23⟩ := H
  have hlen : r.program.length ≤ r'.program.length := by
    obtain ⟨more, hm⟩ := E.grow.more; rw [hm, List.length_append]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [eT, eL, eS, eE, eV, eLt, runTgt_progRename E.ren, runSrc_progRename E.ren,
    runLetter_progRename E.ren, runJoins_progRename E.ren, markers_progRename E.ren, E.markerLeaf, E.runStarts,
    E.markerAux, List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, markerLeaf_ports, markerAux_ports, hc, E.faces]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · simpa only [SrcStart, runLinked_progRename E.ren, runSrc_progRename E.ren, List.mem_map,
      exists_exists_and_eq_and, markers_progRename E.ren, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] using h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · simpa only [List.map_map] using h12
  · exact h13
  · simpa only [List.mem_map, exists_exists_and_eq_and] using h14
  · simpa only [List.mem_map, exists_exists_and_eq_and] using h15
  · intro q p x hl hsh hx
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occLetter_progRename E.ren] at hx
      have hl₀ : IsProgLeaf r.program q := by
        obtain ⟨-, c, o, e⟩ := hl
        obtain ⟨more, hm⟩ := E.grow.more
        rw [hm, getD_prefix hq] at e
        exact ⟨hq, c, o, e⟩
      obtain ⟨hn, y, hy, hly⟩ := h16 q p x hl₀ (by rwa [E.shared hq] at hsh) hx
      exact ⟨hn, y, by rw [E.addr hq, occLetter_progRename E.ren]; exact hy, hly⟩
    · exact absurd hx ((E.newAbsent (not_lt.mp hq) hl.1 _).1 p x)
  · intro q p x hsh hx
    have hq' : q < r'.program.length := by
      by_contra hn
      obtain ⟨⟨c, o, e, -⟩, -⟩ := hsh
      rw [List.getD_eq_default _ _ (by omega)] at e; cases e
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occLetter_progRename E.ren] at hx
      exact h17 q p x (by rwa [E.shared hq] at hsh) hx
    · exact (E.newAbsent (not_lt.mp hq) hq' _).1 p x hx
  · intro q hq' hsh B hB
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB ⊢
      exact h18 q hq (by rwa [E.shared hq] at hsh) B hB
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)
  · intro q hq' hsh B B' hB hB' hs
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB hB'
      rw [E.addr hq, chainStep_progRename E.ren] at hs
      rw [E.addr hq, chainLinked_progRename_iff E.ren]
      exact h19 q hq (by rwa [E.shared hq] at hsh) B B' hB hB' hs
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)
  · intro q hq' hsh B hB
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB
      rw [E.addr hq, chainLinked_progRename_iff E.ren]
      exact h20 q hq (by rwa [E.shared hq] at hsh) B hB
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)
  · intro a ha b hb hab
    rw [h21 a ha b hb hab]
  · simpa using h22
  · intro q hq' hsh B ks hB hj
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB
      rw [E.addr hq, word_progRename E.ren] at hj
      simp only [blockLetter_progRename E.ren] at hj
      obtain ⟨D, hD, hDj, hDl⟩ := h23 q hq (by rwa [E.shared hq] at hsh) B ks hB hj
      refine ⟨D, ?_, ?_, ?_⟩
      · rw [E.addr hq, occAt_progRename E.ren]; exact hD
      · rw [E.addr hq, word_progRename E.ren]
        simpa only [blockLetter_progRename E.ren] using hDj
      · rw [E.addr hq, chainLinked_progRename_iff E.ren]; exact hDl
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)

end FormsGrow

/-- **Appending nodes to the program keeps the invariant of the expansion.** -/
theorem plusInv_extend {r r' : Record} (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') (hr : PlusInv Cat K r) : PlusInv Cat K r' := by
  have E : Record.ExtOK Cat K r r' := ⟨hCat, hNew, hK, hI, hr.covered, h⟩
  refine ⟨plusRunInvW_extend Cat K E hr.runs, fun e he => ?_, E.formsRun hr.forms⟩
  rw [h.exprs] at he
  exact PlusCatalogue.nodeCovered_ext Cat (Record.ProgGrow.prog_ext hCat hI h) K hK e (hI.exprsBelow e he)
    (hr.covered e he)

end SymPlGH.Paper.Section14Record

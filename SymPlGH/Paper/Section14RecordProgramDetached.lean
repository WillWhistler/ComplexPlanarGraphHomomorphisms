module

public import SymPlGH.Paper.Section14RecordDetachedStep
public import SymPlGH.Paper.Section14RecordKitFinite
public import SymPlGH.Paper.Section14RecordProgramTreeTest

/-!
# The test of Lemma 14.22 in polynomial time

At the kit of the matrix of the datum, the tables of the test of Lemma 14.22 (`DetachedTables`) are fixed finite
tables for each side: the tables of the letters (the strings of the wire types vanish beyond the listed ones,
`routeWl_eq_nil`), the table of an equality tensor and the answer at a line (indices beyond the table read as off it),
and the lines of the listed readouts. These make a `TreeEval.Side` (`routeSide`), and the machine of the test computes
the test of the tables on every tree whose readouts are listed (`routeSide_answer`). The test with the lines of the
readouts read only at the listed readouts (`listedTest`) is therefore computed in polynomial time (`listedTest_polytime`)
and gives Lemma 14.22 on records (`detachedSpec_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run)
open DetachedTables TreeEval

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

attribute [local instance] Classical.propDecidable

variable {s : Bool} {Act : Set (GramMsg (routeTable X (routeTyping X)).q (routeLetters X).K.K)}
  (F : (routeTable X (routeTyping X)).RayFamily s Act)

/-! ## Fixed finite tables -/

theorem symOf_le (ρ : Option (GramMsg (routeTable X (routeTyping X)).q (routeLetters X).K.K)) : F.symOf ρ ≤ n F :=
  List.idxOf_le_length

theorem val_min (i : ℕ) : val F i = val F (min i (n F)) := by
  unfold val
  by_cases h : i < n F
  · rw [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by unfold n at h; omega), List.getElem?_eq_none (by unfold n; omega)]

/-- The least of a number and `n`, by a machine. -/
def minP {J : Type} {eJ : BitEncoding J} (i : Program J ℕ eJ NB) (m : ℕ) : Program J ℕ eJ NB :=
  ifProgram (ltP i (natProgram m)) i (natProgram m)

@[simp] theorem minP_run {J : Type} {eJ : BitEncoding J} (i : Program J ℕ eJ NB) (m : ℕ) (j : J) :
    (minP i m).run j = min (i.run j) m := by
  simp only [minP, ifProgram_run, ltP_run, natProgram_run, decide_eq_true_eq]
  split_ifs with h <;> omega

/-- **The table of an equality tensor**, by a fixed table. -/
def copyTableP : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  getDP (minP (projectSecond NB NB) (n F)) (getDP (minP (projectFirst NB NB) (n F))
    (constant _ (listBitEncoding LNB) ((List.range (n F + 1)).map fun i => (List.range (n F + 1)).map fun j =>
      copySym F i j)) []) 0

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {m i : ℕ} (h : i < m) :
    ((List.range m).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem copyTableP_run (i j : ℕ) : (copyTableP F).run (i, j) = copySym F i j := by
  simp only [copyTableP, getDP_run, minP_run, projectFirst_run, projectSecond_run, constant_run]
  rw [getD_map_range _ _ (by omega : min i (n F) < n F + 1), getD_map_range _ _ (by omega : min j (n F) < n F + 1)]
  simp only [copySym]
  rw [← val_min, ← val_min]

/-- **The answer at a line**, by a fixed table. -/
def outTableP : Program ℕ (Option ℕ) NB (optionBitEncoding NB) :=
  getDP (minP (Program.identity NB) (n F))
    (constant _ (listBitEncoding (optionBitEncoding NB)) ((List.range (n F + 1)).map (outSym F))) none

theorem outSym_min (i : ℕ) : outSym F i = outSym F (min i (n F)) := by
  unfold outSym
  rw [← val_min]

theorem outTableP_run (i : ℕ) : (outTableP F).run i = outSym F i := by
  simp only [outTableP, getDP_run, minP_run, Program.identity_run, id, constant_run]
  rw [getD_map_range _ _ (by omega : min i (n F) < n F + 1), ← outSym_min]

/-- **The lines of the listed readouts**, by a fixed table (`0` off the list). -/
def decTableP : Program ℕ ℕ NB NB :=
  lookupDP (Program.identity NB)
    (constant _ (listBitEncoding (prodBitEncoding NB NB)) (((routeBlocks X).decs s).map fun k =>
      (k, decSym F (routeBlocks X) k))) (natProgram 0)

/-- The line of a readout, read only at the listed readouts. -/
def listedDec (k : ℕ) : ℕ := if k ∈ (routeBlocks X).decs s then decSym F (routeBlocks X) k else 0

theorem decTableP_run (k : ℕ) : (decTableP F).run k = listedDec F k := by
  simp only [decTableP, lookupDP_run, Program.identity_run, id, constant_run, natProgram_run, listedDec]
  induction ((routeBlocks X).decs s) with
  | nil => simp
  | cons a l ih =>
      by_cases h : k = a
      · subst h; simp [List.lookup]
      · simp only [List.map_cons, List.lookup_cons, show (k == a) = false from beq_false_of_ne h, ih,
          List.mem_cons, h, false_or]

/-- **The tables of the letters.** -/
def routeLetters' : Letters where
  letterT := (List.range (routeBlocks X).nb).map fun a =>
    (wrapTab F ((routeBlocks X).wl a), wrapTab F (WordNode.dualWord ((routeBlocks X).wl a)))
  letterD := (wrapTab F [], wrapTab F [])
  idP := idPair F

theorem wrapTab_small (Y : Word) : (wrapTab F Y).length ≤ n F ∧ ∀ e ∈ wrapTab F Y, e ≤ n F + 2 := by
  refine ⟨by simp [wrapTab], fun e he => ?_⟩
  simp only [wrapTab, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  exact (symOf_le F _).trans (by omega)

theorem routeLetters'_small : (routeLetters' F).Small (n F) (n F + 2) := by
  refine ⟨fun pr hpr => ?_, ?_, ?_⟩
  · simp only [routeLetters', List.mem_map, List.mem_range] at hpr
    obtain ⟨a, -, rfl⟩ := hpr
    obtain ⟨h1, h2⟩ := wrapTab_small F ((routeBlocks X).wl a)
    obtain ⟨h3, h4⟩ := wrapTab_small F (WordNode.dualWord ((routeBlocks X).wl a))
    exact ⟨h1, h3, h2, h4⟩
  · obtain ⟨h1, h2⟩ := wrapTab_small F []
    exact ⟨h1, h1, h2, h2⟩
  · refine ⟨by simp [routeLetters', idPair, idTab], by simp [routeLetters', idPair, idTab], ?_, ?_⟩ <;>
      · intro e he
        simp only [routeLetters', idPair, idTab, List.mem_range] at he
        omega

/-- **The fixed data of a side** at the kit of the matrix of the datum. -/
def routeSide : Side where
  Lt := routeLetters' F
  unitS := unitSym F
  copyP := copyTableP F
  decP := decTableP F
  outP := outTableP F
  l := n F
  K := n F + 2
  small := routeLetters'_small F
  two := by omega
  unit_le := by have := symOf_le F (GTree.unit.ray (routeTable X (routeTyping X)) s); unfold unitSym; omega
  copy_le a b := by rw [copyTableP_run]; have := symOf_le F (copyRay (val F a) (val F b)); unfold copySym; omega
  dec_le k := by
    rw [decTableP_run]; unfold listedDec
    split
    · have := symOf_le F ((routeTable X (routeTyping X)).decoderRay s ((routeBlocks X).label s k)
        ((routeBlocks X).wl ((routeBlocks X).block s k))); unfold decSym; omega
    · omega

/-! ## The machine computes the test of the tables -/

theorem gNodeStep_route (acc : List (List ℕ × List ℕ)) (nd : WordNode ℕ ℕ) :
    gNodeStep (routeLetters' F) acc nd = nodeStep F (routeBlocks X).wl acc nd := by
  rcases nd with _ | ⟨a, o⟩ | ⟨l, r⟩ | x
  · rfl
  · have hl : (routeLetters' F).letterT.getD a (routeLetters' F).letterD =
        (wrapTab F ((routeBlocks X).wl a), wrapTab F (WordNode.dualWord ((routeBlocks X).wl a))) := by
      simp only [routeLetters']
      by_cases ha : a < (routeBlocks X).nb
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), routeWl_eq_nil X (by omega)]
        rfl
    cases o <;> simp only [gNodeStep, hl, nodeStep, wholeWord] <;> rfl
  · rfl
  · rfl

theorem gTabsFrom_route : ∀ (acc : List (List ℕ × List ℕ)) (ws : WordProgram),
    gTabsFrom (routeLetters' F) acc ws = tabsFrom F (routeBlocks X).wl acc ws
  | acc, [] => rfl
  | acc, nd :: ws => by rw [gTabsFrom, tabsFrom, gNodeStep_route, gTabsFrom_route]

theorem gPeel_eq : ∀ (ws : WordProgram) (p d : ℕ), gPeel ws p d = peelNodes ws p d
  | _, _, 0 => rfl
  | ws, p, d + 1 => by
      have ih : ∀ z, gPeel ws z d = peelNodes ws z d := fun z => gPeel_eq ws z d
      simp only [gPeel, peelNodes, ih]
      rfl

theorem routeLetters'_idP : (routeLetters' F).idP = idPair F := rfl

mutual
/-- The readouts of a tree are listed. -/
def RTree.DecsR (ds : List ℕ) : RTree → Prop
  | .equality cs => RForest.DecsR ds cs
  | .crossing _ _ _ ch => RTree.DecsR ds ch
  | .readout _ k _ _ => k ∈ ds
  | .corner _ => True

/-- The readouts of a forest are listed. -/
def RForest.DecsR (ds : List ℕ) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.DecsR ds t ∧ RForest.DecsR ds rest
end

theorem readoutC_decsIn (ds : List ℕ) (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), (readoutC nm key k Xs start len).DecsIn ds → k ∈ ds
  | [], _, _, h => h
  | _ :: Xs, start, len, h => readoutC_decsIn ds nm key k Xs _ _ h

mutual
theorem RTree.decsR_of_decsIn (ds : List ℕ) (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, (t.toCTree ws nm).DecsIn ds → t.DecsR ds
  | .equality cs, h => RForest.decsR_of_decsIn ds ws nm cs h
  | .crossing _ _ _ ch, h => RTree.decsR_of_decsIn ds ws nm ch h
  | .readout _ _ _ _, h => readoutC_decsIn ds nm _ _ _ _ _ h
  | .corner _, _ => trivial

theorem RForest.decsR_of_decsIn (ds : List ℕ) (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, (cs.toCForest ws nm).DecsIn ds → cs.DecsR ds
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.decsR_of_decsIn ds ws nm t h.1, RForest.decsR_of_decsIn ds ws nm rest h.2⟩
end

variable (ws : WordProgram)

mutual
theorem gEvalT_route : ∀ t : RTree, t.DecsR ((routeBlocks X).decs s) →
    gEvalT ((routeSide F).ctx ws) t = evalT F (routeBlocks X) ws t
  | .equality cs, h => gEvalF_route cs h (unitSym F)
  | .crossing _ p inv ch, h => by
      simp only [gEvalT, evalT, gEvalT_route ch h]
      congr 1
      simp only [TreeEval.tabOf, tabOfNode, Side.ctx, Side.fixed, Fixed.ctx, routeSide, routeLetters'_idP,
        gTabsFrom_route, nodeTabs]
  | .readout _ k p d, h => by
      simp only [gEvalT, evalT, gPeel_eq]
      have hd : ((routeSide F).ctx ws).decS k = decSym F (routeBlocks X) k := by
        have h' : k ∈ (routeBlocks X).decs s := h
        simp [Side.ctx, Side.fixed, Fixed.ctx, routeSide, decTableP_run, listedDec, h']
      rw [hd]
      congr 1
      funext x acc
      simp only [TreeEval.tabOf, tabOfNode, Side.ctx, Side.fixed, Fixed.ctx, routeSide, routeLetters'_idP,
        gTabsFrom_route, nodeTabs]
      rfl
  | .corner _, _ => rfl

theorem gEvalF_route : ∀ cs : RForest, cs.DecsR ((routeBlocks X).decs s) → ∀ acc,
    gEvalF ((routeSide F).ctx ws) cs acc = evalF F (routeBlocks X) ws cs acc
  | .nil, _, _ => rfl
  | .cons t rest, h, acc => by
      simp only [gEvalF, evalF, gEvalT_route t h.1]
      rw [show ((routeSide F).ctx ws).copyS (evalT F (routeBlocks X) ws t) acc =
        copySym F (evalT F (routeBlocks X) ws t) acc from copyTableP_run F _ _]
      exact gEvalF_route rest h.2 _
end

/-- **The answer of the machine is the test of the tables**, at a tree with listed readouts. -/
theorem routeSide_answer (t : RTree) (h : t.DecsR ((routeBlocks X).decs s)) :
    (routeSide F).answer t ws = outSym F (evalT F (routeBlocks X) ws t) := by
  rw [Side.answer, gEvalT_route F ws t h]
  exact outTableP_run F _

end Route

section RouteTest

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

attribute [local instance] Classical.propDecidable

/-- **The test of Lemma 14.22 with the lines of the readouts read at the listed readouts.** -/
def listedTest (W : RouteWireSystem X) (x : Bool × RTree × WordProgram) : Option ℕ :=
  (routeSide (W.rayFamily x.1)).answer x.2.1 x.2.2

theorem listedTest_eq (W : RouteWireSystem X) (s : Bool) (t : RTree) (ws : WordProgram)
    (h : t.DecsR ((routeBlocks X).decs s)) : listedTest W (s, t, ws) = DetachedTables.tableTest W (s, t, ws) :=
  routeSide_answer (W.rayFamily s) ws t h

/-- The bits of a side, a tree and a program: the side, the tokens of the tree, the program, and one marker for each
step of the depths of the readouts. -/
def treeData (x : Bool × RTree × WordProgram) : Bool × TIn := (x.1, x.2.1.code, x.2.2, List.replicate (depthSum x.2.1) ())

theorem treeData_injective : Function.Injective treeData := by
  rintro ⟨s, t, ws⟩ ⟨s', t', ws'⟩ h
  simp only [treeData, Prod.mk.injEq] at h
  obtain ⟨rfl, h1, rfl, -⟩ := h
  rw [RTree.code_injective h1]

/-- **The encoding of the input of the test.** -/
def treeBits : BitEncoding (Bool × RTree × WordProgram) :=
  injBits (prodBitEncoding BB tinBits) treeData treeData_injective

/-- **The test in polynomial time.** -/
theorem listedTest_polytime (W : RouteWireSystem X) :
    PolytimeComputable treeBits (optionBitEncoding natBitEncoding) (listedTest W) := by
  let d := injOutP (prodBitEncoding BB tinBits) treeData treeData_injective
  let tin := (projectSecond BB tinBits).comp d
  let prog := ifProgram ((projectFirst BB tinBits).comp d) ((treeTestP (routeSide (W.rayFamily true))).comp tin)
    ((treeTestP (routeSide (W.rayFamily false))).comp tin)
  refine (prog.transport (listedTest W) fun x => ?_).polytime
  rcases x with ⟨s, t, ws⟩
  simp only [prog, ifProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, tin, d,
    injOutP_run, treeData]
  cases s <;> simp [treeTestP_run, listedTest]

/-- **Lemma 14.22 on records** at the kit of the matrix of the datum, with the test `listedTest` in polynomial time. -/
theorem detachedSpec_route (W : RouteWireSystem X) (K : RecordKit) (letters : List ℕ) (scale : ℕ → ℕ)
    (hdim : K.A.dim = (kit (routeBlocks X)).dim) (hdet : ∀ t ws N, K.detached t ws N = detachedMapR X t ws N)
    (hc : ∀ N, K.const (scale N) = detachedScale X N) :
    DetachedSpec K (kit (routeBlocks X)) letters (routeBlocks X).decs (detachedBase X) scale := by
  refine ⟨listedTest W, fun s t r nm _ _ hl hw hd hn => ?_, treeBits, listedTest_polytime W⟩
  rw [listedTest_eq W s t r.program (RTree.decsR_of_decsIn _ _ nm t hd)]
  exact detached_step_core W K letters scale hdim hdet hc s t r.program nm hl hw hd hn

end RouteTest

end SymPlGH.Paper.Section14Record

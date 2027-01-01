module

public import SymPlGH.Paper.Section14PlusC1Q1DescProg

/-!
# The leaf of a letter of a cup or a cap of the expansion, as a program (Lemma 14.47, Lemma 14.36)

As at a cup (`leafDesc_cup`, `leafKeyP_run`, `leafKeyP_spec`), at a cup or a cap of `D⁺` at the leaf `oT` on a
flattened node `w` read as `b`, the descent from `w` at the position of the letter `j` reaches a labelled leaf whose
letter is `(oT, j)` (`leafDesc_bend`); the program `leafKeyP` computes its key at a cap too (`leafKeyP_run_cap`,
`leafKeyP_spec_bend`), and the entry program `c1Q1DescP` prints the labelled leaf, its occurrence and the variable at the
start of its run (`c1Q1DescP_spec_bend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CoreProg (wordLens)

section Bend

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The leaf of a letter of a bend** (Lemma 14.47): at a closed record, at a cup or a cap of `D⁺` at the leaf `oT` on the
flattened node `w` read as `b`, whose letter `j` is no colour letter, as at a cup (`leafDesc_cup`), the descent from `w` at the position of `j`
reaches a labelled leaf; the own occurrence of the cup with the slots of the descent is on its path, and its letter
is `(oT, j)`. -/
theorem leafDesc_bend (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) {oT w j : ℕ} {b : Bool} {a : Letter}
    {e₀ : CExpr P.R.signature} (hcup : (oT, e₀) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (hb₀ : e₀ = .cup (w, b) ∨ e₀ = .cap (w, b)) (hwn : w < Cat.n0 r.program)
    (ha : (portWordAt (Record.tws Cat K r) (w, b))[j]? = some a) (hcol : Cat.isColour a = false) :
    let e := leafDescOf (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) w
      (cupPos (Record.flen Cat K r w) j b)
    let x : Occ := (e.2.2, encB ⟨oT, 0, 0, b⟩)
    let D := Record.ribbonDiagram Cat K r
    e.1 < D.nNodes ∧ D.progNode e.1 = .leaf ∧ Record.LabelLeaf (Cat := Cat) (K := K) (r := r) e.1 ∧
      x ∈ D.path e.1 ∧ Record.labD Cat K r e.1 0 ∧
      blockLetter (Record.tws Cat K r) e.1 (Record.occOf Cat K r x) 0 = (oT, j) := by
  intro e x D
  have hj : j < Record.flen Cat K r w := by
    have := (List.getElem?_eq_some_iff.mp ha).1
    rwa [length_portWordAt] at this
  obtain ⟨-, hm, hd⟩ := bend_own_mem_path_closed htr hcov hc hinv hflat hb₀ hcup hwn (lt_of_le_of_lt (Nat.zero_le j) hj)
  have hw := closed_pathsWF htr hcov hc hinv hflat
  have hp : cupPos (Record.flen Cat K r w) j b < Record.flen Cat K r w := by
    unfold cupPos; split_ifs <;> omega
  have hcol' : ∀ a', ((Record.tws Cat K r).word w)[cupPos (Record.flen Cat K r w) j b]? = some a' →
      Cat.isColour a' = false := by
    intro a' ha'
    cases b with
    | false =>
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte] at ha
      simp only [cupPos, Bool.false_eq_true, ↓reduceIte] at ha'
      rw [ha] at ha'
      cases ha'
      exact hcol
    | true =>
      simp only [portWordAt, ↓reduceIte, WordNode.dualWord, List.getElem?_map] at ha
      rw [List.getElem?_reverse (by simpa [Record.flen] using hj)] at ha
      simp only [cupPos, ↓reduceIte, Record.flen] at ha'
      rw [ha'] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      rw [← hcol, ← ha]
      exact isColour_fst (Cat := Cat) rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leafDesc_spec hw hwn hp hm hcol'
  refine ⟨h1, h2, h3, by simpa using h4, h5, ?_⟩
  change blockLetter (Record.tws Cat K r) e.1 (Record.occOf Cat K r (e.2.2, encB ⟨oT, 0, 0, b⟩)) 0 = _
  rw [show ((e.2.2, encB ⟨oT, 0, 0, b⟩) : Occ) = (e.2.2 ++ ([] : List (ℕ × ℕ)), encB ⟨oT, 0, 0, b⟩) by simp]
  rw [h6, hd]
  unfold blockLetter cupPos
  simp only [Record.flen] at hj ⊢
  cases b
  · simp
  · simp; omega

end Bend

end SymPlGH.Paper.Decorations

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.MovingNames
  SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Section14Composite
  SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CoreProg (wordLens entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The encoding of the input with a letter. -/
local notation "𝐈𝐋" => prodBitEncoding (InputBits D) (prodBitEncoding NB NB)

set_option maxHeartbeats 2000000 in
/-- **The run of the key program at a cap**: at an outcome, at a cap of the text at the leaf `oT` on the node `w` read as
`b`, the descent from `w` at the position of `j` with the code of the own occurrence of the cap. -/
theorem leafKeyP_run_cap {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {oT w j : ℕ} {b : Bool} (hcup : (oT, CExpr.cap (w, b)) ∈ leavesFrom (runText X Cp r) 0) :
    (leafKeyP X S).run (x, (oT, j)) =
      let e := leafDescOf (runWs X Cp r) (wordLens (runWs X Cp r)) w
        (cupPos ((runWs X Cp r).word w).length j b)
      (e.1, e.2.2, encB ⟨oT, 0, 0, b⟩) := by
  obtain ⟨-, hwith⟩ := plus_outcome_programs X S h
  have htok : (lkTokP X S).run (x, (oT, j)) = capTok (w, b) := by
    have hct : ∀ c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature,
        (cTokensP (S := (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)).run c = c.tokens := fun c => by
      simp [cTokensP]
    simp only [lkTokP, getDP_run, filterWithProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
      isLeafTokP_run, entProgram_run, hct, plusRecP_run X S h, hwith]
    exact filter_leafTok_getD hcup _
  have hcc : (lkCtxP X S).run (x, (oT, j)) = Record.cctx 𝐂 𝐊 r := by
    simp only [lkCtxP, Program.comp_run, projectFirst_run, plusCctxP_run X S h]
  have hn : (lkNodeP X S).run (x, (oT, j)) = w := by
    simp only [lkNodeP, Program.comp_run, projectFirst_run, projectSecond_run, htok]
  have hb : (lkRevP X S).run (x, (oT, j)) = b := by
    simp only [lkRevP, Program.comp_run, projectFirst_run, projectSecond_run, htok]
  have hp : (lkPosP X S).run (x, (oT, j)) = cupPos ((runWs X Cp r).word w).length j b := by
    simp only [lkPosP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hcc, hn, hb,
      getDP_run, selectByBool_run, subtract_run, constant_run, Record.cctx, cctxOf]
    rw [wordLens_getD_len]
    rfl
  have hd : (lkDescP X S).run (x, (oT, j)) =
      leafDescOf (runWs X Cp r) (wordLens (runWs X Cp r)) w (cupPos ((runWs X Cp r).word w).length j b) := by
    simp only [lkDescP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hcc, hn, hp,
      leafDescP_run, Record.cctx, cctxOf]
    rfl
  simp only [leafKeyP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hd, hn, hb,
    bendOwnP_run]

/-- **The key program computes the labelled leaf of a letter of a cup or a cap** (Lemma 14.47, Lemma 14.36): at an outcome of
the run, at a cup or a cap of the text at the leaf `oT` on a flattened node `w` read as `b`, whose letter `j` is no colour
letter, the key `(Y, x′)` printed by the program is a labelled leaf `Y` of the diagram with the occurrence `x′` on
its path, off the colour wires at its place `0`, whose letter is `(oT, j)`. -/
theorem leafKeyP_spec_bend {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {oT w j : ℕ} {b : Bool} {a : Letter} {e₀ : _} (hcup : (oT, e₀) ∈ leavesFrom (runText X Cp r) 0)
    (hb₀ : e₀ = .cup (w, b) ∨ e₀ = .cap (w, b))
    (hwn : w < 𝐂.n0 r.program) (ha : (portWordAt (runWs X Cp r) (w, b))[j]? = some a)
    (hcol : 𝐂.isColour a = false) :
    let e := (leafKeyP X S).run (x, (oT, j))
    let Dg := Record.ribbonDiagram 𝐂 𝐊 r
    e.1 < Dg.nNodes ∧ Dg.progNode e.1 = .leaf ∧ Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) e.1 ∧
      e.2 ∈ Dg.path e.1 ∧ Record.labD 𝐂 𝐊 r e.1 0 ∧
      blockLetter (runWs X Cp r) e.1 (Record.occOf 𝐂 𝐊 r e.2) 0 = (oT, j) := by
  intro e Dg
  obtain ⟨hcl, -, -, -, -, hplus, -⟩ := S.pieces.outcome_spec h
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha' : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha' r.program
  have he : e = ((leafDescOf (runWs X Cp r) (wordLens (runWs X Cp r)) w
        (cupPos ((runWs X Cp r).word w).length j b)).1,
      (leafDescOf (runWs X Cp r) (wordLens (runWs X Cp r)) w (cupPos ((runWs X Cp r).word w).length j b)).2.2,
      encB ⟨oT, 0, 0, b⟩) := by
    rcases hb₀ with rfl | rfl
    · exact leafKeyP_run X S h (j := j) hcup
    · exact leafKeyP_run_cap X S h (j := j) hcup
  rw [he]
  exact leafDesc_bend htr hplus.covered hcl hplus.runs hflat hcup hb₀ hwn ha hcol

set_option maxHeartbeats 4000000 in
/-- **The entry of the letter of a bend is a labelled leaf carrying the letter** (Lemma 14.47): at an outcome of the
run, for a letter `ℓ` of a cup or a cap `(w, b)` of the text at the leaf `ℓ.1` on a flattened node, whose letter of the
port is no colour letter, the entry `(Y, xo, v)` printed by `c1Q1DescP` is a labelled leaf `Y` with the occurrence `xo`
on its path, the variable `v` at the start of its run, and the letter `0` of `Y` at `xo` is `ℓ`. -/
theorem c1Q1DescP_spec_bend {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {ℓ : ℕ × ℕ} {w : ℕ} {b : Bool} {a : Letter} {e₀ : _} (hcup : (ℓ.1, e₀) ∈ leavesFrom (runText X Cp r) 0)
    (hb₀ : e₀ = .cup (w, b) ∨ e₀ = .cap (w, b)) (hwn : w < 𝐂.n0 r.program)
    (ha : (portWordAt (runWs X Cp r) (w, b))[ℓ.2]? = some a) (hcol : 𝐂.isColour a = false) :
    let d := (c1Q1DescP X S).run (x, ℓ)
    let Dg := Record.ribbonDiagram 𝐂 𝐊 r
    d.1.1 < Dg.nNodes ∧ Dg.progNode d.1.1 = .leaf ∧ Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) d.1.1 ∧
      d.1.2 ∈ Dg.path d.1.1 ∧ Record.startVar 𝐂 𝐊 r d.1.1 = d.2 ∧
      blockLetter (runWs X Cp r) d.1.1 (Record.occOf 𝐂 𝐊 r d.1.2) 0 = ℓ := by
  intro d Dg
  obtain ⟨oT, j⟩ := ℓ
  dsimp only at hcup ha
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := leafKeyP_spec_bend X S h hcup hb₀ hwn ha hcol
  have hd : d = ((leafKeyP X S).run (x, (oT, j)),
      Record.startVar 𝐂 𝐊 r ((leafKeyP X S).run (x, (oT, j))).1) := by
    simp only [d, c1Q1DescP, Program.fanout_run, Program.comp_run, projectFirst_run, plusStartVarP_run X S h]
  clear_value d
  subst hd
  exact ⟨h1, h2, h3, h4, rfl, h6⟩

end SymPlGH.Paper.Section14Record

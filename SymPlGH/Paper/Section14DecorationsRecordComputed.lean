module

public import SymPlGH.Paper.Section14DecorationsComputed
public import SymPlGH.Paper.Section14DecorationsRecordPaths
public import SymPlGH.Paper.Section14RecordPlusDecoRunChainTableProg
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold

/-!
# The sequence of Lemma 14.47 at `D⁺` is computed in polynomial time from `D⁺` (Section 14.10)

The data of Lemma 14.47 at a record (`Record.ribbonDiagram`) are read off the expansion `D⁺` (its program, the lengths
of its words, the number of flattened nodes and its tokens, `Record.cctx`) by a program (`ribbonCodeP`): the nodes, and
the pieces of the ribbons from the table of the chains of the descending pass (`chainTableP`, "The computation", parts
1 to 4 of the proof of Lemma 14.47). Followed by `slpProgram`, it computes the sequence of the multiplications of
Lemma 14.47 at `D⁺` in polynomial time from `D⁺` (`slpRecordP_run`, `slpRecord_polytime`); the labels are not read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run CodeB wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run natPairP natPairP_run idxsProgram idxsProgram_run takeP takeP_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run singleProgram singleProgram_run isNatProgram isNatProgram_run
  leP leP_run optCaseE optCaseE_run)

/-! ## Pure parts -/

/-- The node of the model from the code of a word node. -/
def nodeOfW (w : ℕ × ℕ × ℕ) : NodeC :=
  if w.1 = 0 then (0, 0, 0) else if w.1 ≤ 2 then (1, 0, 0) else if w.1 = 3 then (2, w.2.1, w.2.2)
  else if w.1 = 4 then (3, w.2.1, 0) else (0, 0, 0)

theorem nodeOfW_code (w : WordNode ℕ ℕ) : nodeOfW (wordNodeCode w) = (convNode w).code := by
  rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> rfl

/-- The code of an occurrence tuple. -/
def encOB (B : OB) : ℕ := Nat.pair B.1 (Nat.pair B.2.1 (Nat.pair B.2.2.1 (if B.2.2.2 then 1 else 0)))

theorem encOB_code (B : OccBlock) : encOB B.code = encB B := rfl

/-- The piece of the model from the tuple of a piece. -/
def segOfPC (p : PC) : SegC := if p.1.1 then (1, p.1.2.2.1, p.1.2.2.2, p.2) else (0, encOB p.1.2.1, 0, false)

theorem segOfPC_code (p : Piece) : segOfPC p.code = (pieceSeg p).code := by
  obtain ⟨s, f⟩ := p
  cases s <;> rfl

/-! ## The program -/

section Prog

variable {n : ℕ} (S : CouponSignature n)

abbrev rcx : Program CCtx CCtx CCtxB CCtxB := Program.identity CCtxB
abbrev rcTws : Program CCtx WordProgram CCtxB programBits := (projectFirst _ _).comp rcx
abbrev rcLens : Program CCtx (List ℕ) CCtxB (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp rcx)
abbrev rcN0 : Program CCtx ℕ CCtxB NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp rcx))

/-- The indices of the flattened nodes. -/
def rcIdx : Program CCtx (List ℕ) CCtxB (listBitEncoding NB) := (idxsProgram NB).comp (takeP rcN0 rcLens)

/-- The node of the model from a code, as a program. -/
def nodeOfWP {Z : Type} {eZ : BitEncoding Z} (w : Program Z (ℕ × ℕ × ℕ) eZ CodeB) : Program Z NodeC eZ NodeB :=
  let t : Program Z ℕ eZ NB := (projectFirst _ _).comp w
  let a : Program Z ℕ eZ NB := (projectFirst _ _).comp ((projectSecond _ _).comp w)
  let b : Program Z ℕ eZ NB := (projectSecond _ _).comp ((projectSecond _ _).comp w)
  ifProgram (isNatProgram t 0) (constant _ NodeB (0, 0, 0)) (ifProgram (leP t (natProgram 2)) (constant _ NodeB (1, 0, 0))
    (ifProgram (isNatProgram t 3) ((natProgram 2).fanout (a.fanout b))
      (ifProgram (isNatProgram t 4) ((natProgram 3).fanout (a.fanout (natProgram 0))) (constant _ NodeB (0, 0, 0)))))

theorem nodeOfWP_run {Z : Type} {eZ : BitEncoding Z} (w : Program Z (ℕ × ℕ × ℕ) eZ CodeB) (z : Z) :
    (nodeOfWP w).run z = nodeOfW (w.run z) := by
  unfold nodeOfWP nodeOfW
  simp only [ifProgram_run, isNatProgram_run, leP_run, natProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    projectFirst_run, projectSecond_run]
  by_cases h0 : (w.run z).1 = 0 <;> by_cases h2 : (w.run z).1 ≤ 2 <;> by_cases h3 : (w.run z).1 = 3 <;>
    by_cases h4 : (w.run z).1 = 4 <;> simp only [h0, h2, h3, h4, decide_true, decide_false, ↓reduceIte] <;>
    rfl

/-- The nodes. -/
def rcNodes : Program CCtx (List NodeC) CCtxB (listBitEncoding NodeB) :=
  mapWithProgram rcIdx (nodeOfWP (wordNodeCodeProgram.comp (getDP (entProgram NB) (inProgram rcTws) .empty)))

/-- The piece of the model from the tuple of a piece, in a body. -/
def segOfPCP {Z : Type} {eZ : BitEncoding Z} : Program (PC × Z) SegC (prodBitEncoding PCB eZ) SegB :=
  let p : Program (PC × Z) PC (prodBitEncoding PCB eZ) PCB := entProgram PCB
  let src : Program (PC × Z) PSC (prodBitEncoding PCB eZ) PSCB := (projectFirst _ _).comp p
  let B : Program (PC × Z) OB (prodBitEncoding PCB eZ) OBB := (projectFirst _ _).comp ((projectSecond _ _).comp src)
  let ic : Program (PC × Z) (ℕ × ℕ) (prodBitEncoding PCB eZ) (prodBitEncoding NB NB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp src)
  let enc : Program (PC × Z) ℕ (prodBitEncoding PCB eZ) NB :=
    natPairP ((projectFirst _ _).comp B) (natPairP ((projectFirst _ _).comp ((projectSecond _ _).comp B))
      (natPairP ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp B)))
        (ifProgram ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp B))) (natProgram 1) (natProgram 0))))
  ifProgram ((projectFirst _ _).comp src)
    ((natProgram 1).fanout (((projectFirst _ _).comp ic).fanout (((projectSecond _ _).comp ic).fanout
      ((projectSecond _ _).comp p))))
    ((natProgram 0).fanout (enc.fanout ((natProgram 0).fanout (constant _ BB false))))

theorem segOfPCP_run {Z : Type} {eZ : BitEncoding Z} (p : PC) (z : Z) :
    (segOfPCP (eZ := eZ)).run (p, z) = segOfPC p := by
  unfold segOfPCP segOfPC encOB
  by_cases h : p.1.1 <;> by_cases h' : p.1.2.1.2.2.2 <;> simp [h, h']

/-- The pieces of the ribbon of a node, in a body over the context. -/
def rcDescP {Z : Type} {eZ : BitEncoding Z} (cx : Program Z CCtx eZ CCtxB) (X : Program Z ℕ eZ NB) :
    Program Z (List SegC) eZ (listBitEncoding SegB) :=
  ifProgram (ltP (natProgram 0) (getDP X ((projectFirst _ _).comp ((projectSecond _ _).comp cx)) 0))
    (optCaseE (getDP X ((chainTableP S).comp cx) none)
      (mapWithProgram ((projectFirst _ _).comp (entProgram CCB)) segOfPCP) (constant _ _ []))
    (constant _ _ [])

/-- The pieces. -/
def rcDesc : Program CCtx (List (List SegC)) CCtxB (listBitEncoding (listBitEncoding SegB)) :=
  mapWithProgram rcIdx (rcDescP S (inProgram rcx) (entProgram NB))

/-- The transitions. -/
def rcTrans : Program CCtx (List (List (List AtomC))) CCtxB (listBitEncoding (listBitEncoding (listBitEncoding AtomB))) :=
  mapWithProgram rcIdx (mapWithProgram ((idxsProgram SegB).comp (rcDescP S (inProgram rcx) (entProgram NB)))
    (singleProgram ((natProgram 0).fanout ((natPairP (natProgram 0) (natPairP (inProgram (entProgram NB)) (entProgram NB))).fanout
      (constant _ BB false)))))

/-- The transitions from the starts. -/
def rcStart : Program CCtx (List (List AtomC)) CCtxB (listBitEncoding (listBitEncoding AtomB)) :=
  mapWithProgram rcIdx (singleProgram ((natProgram 0).fanout ((natPairP (natProgram 1) (entProgram NB)).fanout (constant _ BB false))))

/-- **The code of the data of Lemma 14.47 at `D⁺`, as a program on `D⁺`.** -/
def ribbonCodeP : Program CCtx DCode CCtxB DB :=
  rcNodes.fanout ((rcDesc S).fanout ((rcTrans S).fanout ((constant _ _ []).fanout ((constant _ _ []).fanout rcStart))))

/-- **The sequence of Lemma 14.47 at `D⁺`, as a program on `D⁺`.** -/
def slpRecordP : Program CCtx (List InstrC) CCtxB (listBitEncoding InstrB) := slpProgram.comp (ribbonCodeP S)

end Prog

/-! ## The runs at a record -/

section Runs

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

theorem rIdx_record : rcIdx.run (Record.cctx Cat K r) = List.range (Cat.n0 r.program) := by
  have hn := n0_le_tws Cat K r
  have hl : (wordLens (Record.tws Cat K r)).length = (Record.tws Cat K r).length := by
    rw [SymPlGH.Record.Direct.CoreProg.wordLens_eq, List.length_map, WordProgram.reads,
      WordProgram.length_readsFrom]; simp
  simp [rcIdx, Record.cctx, cctxOf, hl, hn]

theorem rDescP_record (X : ℕ) (hX : X < Cat.n0 r.program) :
    (rcDescP P.R.signature (inProgram rcx) (entProgram NB)).run (X, Record.cctx Cat K r) =
      (Record.descR Cat K r X).map PathSeg.code := by
  have ht := chainTableP_record Cat K r
  have hlen : (wordLens (Record.tws Cat K r)).getD X 0 = Record.flen Cat K r X := (word_length _ X).symm
  unfold rcDescP Record.descR
  simp only [ifProgram_run, ltP_run, natProgram_run, getDP_run, Program.comp_run, inProgram_run, entProgram_run, Program.identity_run,
    projectFirst_run, projectSecond_run, optCaseE_run]
  rw [show (Record.cctx Cat K r).2.1 = wordLens (Record.tws Cat K r) from rfl, hlen, ht]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hX]
  simp only [Option.map_some, Option.getD_some]
  by_cases hL : 0 < Record.flen Cat K r X
  · simp only [hL, decide_true, ↓reduceIte]
    cases hC : Record.chainOfF Cat K r X with
    | none => simp
    | some C =>
      simp only [Option.map_some, mapWithProgram_run, Program.comp_run, entProgram_run, projectFirst_run, Chain.code,
        List.map_map, Option.getD_some]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp, segOfPCP_run, segOfPC_code]
  · simp [hL]

/-- **The program computes the code of the data of Lemma 14.47 at `D⁺`.** -/
theorem ribbonCodeP_record :
    (ribbonCodeP P.R.signature).run (Record.cctx Cat K r) = (Record.ribbonDiagram Cat K r).code := by
  unfold ribbonCodeP RibbonDiagram.code Record.ribbonDiagram
  simp only [Program.fanout_run, constant_run, List.map_nil]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))))
  · simp only [rcNodes, mapWithProgram_run, rIdx_record, List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, nodeOfWP_run, Program.comp_run, wordNodeCodeProgram_run, getDP_run, entProgram_run,
      inProgram_run, Program.identity_run, projectFirst_run, nodeOfW_code]
    rfl
  · simp only [rcDesc, mapWithProgram_run, rIdx_record, List.map_map]
    apply List.map_congr_left
    intro X hX
    exact rDescP_record Cat K r X (List.mem_range.mp hX)
  · simp only [rcTrans, mapWithProgram_run, rIdx_record, List.map_map]
    apply List.map_congr_left
    intro X hX
    simp only [Function.comp, Program.comp_run, idxsProgram_run, rDescP_record Cat K r X (List.mem_range.mp hX),
      List.length_map, List.map_map]
    apply List.map_congr_left
    intro k _
    simp [jointCode, atomCode]
  · simp only [rcStart, mapWithProgram_run, rIdx_record, List.map_map]
    apply List.map_congr_left
    intro X _
    simp [startCode, atomCode]

/-- **The sequence of Lemma 14.47 at `D⁺` is computed from `D⁺`.** -/
theorem slpRecordP_run :
    (slpRecordP P.R.signature).run (Record.cctx Cat K r) = (Record.ribbonDiagram Cat K r).slp.map Instr.code := by
  rw [slpRecordP, Program.comp_run, ribbonCodeP_record, slpProgram_run]

/-- **The sequence of Lemma 14.47 at `D⁺` is computed in polynomial time from `D⁺`.** -/
theorem slpRecord_polytime :
    PolytimeComputable CCtxB (listBitEncoding InstrB) (slpRecordP P.R.signature).run :=
  (slpRecordP P.R.signature).toPolytimeComputable

end Runs

end SymPlGH.Paper.Decorations


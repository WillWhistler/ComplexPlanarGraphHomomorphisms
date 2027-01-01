module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsAsmP
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputLabelsProg

/-!
# The value of the decoration of the current of a transport as a program (Section 14.10, proof of Lemma 14.23)

The codes of the chain from the start of the run through a source letter (`Record.srcSteps`) are read off the search for
the normalised start of the letter (`srcStepCodesP`), and the value of that chain (`Record.srcValM`) is the value of the
chain of codes in the full context (`srcValMP`, `srcValMP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run natProgram natProgram_run)
open SymPlGH.Record.Direct.CompileProg (TB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (optCaseE optCaseE_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {Z : Type} {eZ : BitEncoding Z}
  (sx : Program Z SrC eZ SrCB)

/-- **The codes of the chain from the start of the run through a letter**, from the search for its normalised start. -/
def srcStepCodesP (xP : Program Z (ℕ × ℕ) eZ NNB) : Program Z (List SSC) eZ (listBitEncoding SSCB) :=
  optCaseE (letterNormS (P := P) sx xP) ((projectSecond NNB (listBitEncoding SSCB)).comp (entProgram WCB))
    (constant _ _ [])

theorem srcStepCodesP_run (r : Record) (xP : Program Z (ℕ × ℕ) eZ NNB) (z : Z) (hsx : sx.run z = Record.srCtx Cat K r)
    {o k : ℕ} (hx : xP.run z = (o, k)) :
    (srcStepCodesP (P := P) sx xP).run z = (Record.srcSteps Cat K r o k).map StartStep.code := by
  unfold srcStepCodesP Record.srcSteps Record.srcWalk
  rw [optCaseE_run, letterNormS_record Cat K r sx xP z hsx, hx]
  cases (Record.letterWalk Cat K r (o, k)).bind (Record.normStart Cat K r) with
  | none => simp [constant_run]
  | some w => simp [chainCode, entProgram_run]

variable {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

/-- **The value of the decoration of the current of a transport, as a program**: the value of the chain of codes from
the start of the run through the source letter, in the full context. -/
def srcValMP (xP : Program Z (ℕ × ℕ) eZ NNB) (fc : Program Z (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ
    (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G))) : Program Z (RT.Perms ⋊[actHom hτ.act hτ.mul] G) eZ
    (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) :=
  startValP TL hτ letterP letter_run (srcStepCodesP (P := P) sx xP) fc

theorem srcValMP_run (xP : Program Z (ℕ × ℕ) eZ NNB) (fc : Program Z (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ
    (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G))) (z : Z) (r : Record) (y : List (Fin d))
    (hsx : sx.run z = Record.srCtx Cat K r) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) {o k : ℕ}
    (hx : xP.run z = (o, k)) :
    (srcValMP sx TL hτ letterP letter_run xP fc).run z = Record.srcValM Cat K r TL hτ code y o k := by
  unfold srcValMP Record.srcValM
  rw [startValP_run Cat K TL hτ code letterP letter_run _ fc z r y hfc,
    srcStepCodesP_run Cat K sx r xP z hsx hx, startValK_eq]

/-- **The member value of a cup token in the full context is the value of the decoration of the travelling word of a
transport** (`Record.srcValY`), at a port node that is no literal letter. -/
theorem memberValC_cup_srcValY (r : Record) (y : List (Fin d)) (q : ℕ × Bool) (o : ℕ) (xc : List SSC)
    (hq : ¬((SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD q.1 .empty)).1 = 1 ∨
      (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD q.1 .empty)).1 = 2)) :
    memberValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
        (refTable Cat K TL hτ code r y (Cat.n0 r.program)) xc o (CExpr.cup (S := P.R.signature) q).tokens =
      Record.srcValY Cat K r TL hτ code y q.1 q.2 o := by
  unfold memberValC Record.srcValY Record.memberValD
  have hcc : (Record.cctx Cat K r).1 = Record.tws Cat K r := rfl
  simp only [CExpr.tokens, List.headD_cons, hcc]
  rw [show ((o, 0, 0, q.2) : OB) = (⟨o, 0, 0, q.2⟩ : OccBlock).code from rfl, rootPieceIdxC_eq, refAtC'_eq,
    refAt_refTable]
  rw [if_pos ⟨Or.inl trivial, hq⟩]
  cases Record.rootPieceIdx Cat K r q.1 ⟨o, 0, 0, q.2⟩ with
  | none => rfl
  | some k => simp only [prefixValC_eq]

/-- **The value of the decoration of the travelling word of a transport, as a program**: the member value of the cup
token of the port `qP` at the leaf `oP`, in the full context. -/
def srcValYP (oP : Program Z ℕ eZ NB) (qP : Program Z (ℕ × Bool) eZ PB)
    (fc : Program Z (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G))) :
    Program Z (RT.Perms ⋊[actHom hτ.act hτ.mul] G) eZ (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) :=
  memberValP TL hτ letterP letter_run oP
    (EvenProg.singleProgram ((natProgram 4).fanout ((natProgram 0).fanout (qP.fanout (constant _ PB (0, false)))))) fc

theorem srcValYP_run (oP : Program Z ℕ eZ NB) (qP : Program Z (ℕ × Bool) eZ PB)
    (fc : Program Z (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
    (z : Z) (r : Record) (y : List (Fin d)) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y)
    (hq : ¬((SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD (qP.run z).1 .empty)).1 = 1 ∨
      (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD (qP.run z).1 .empty)).1 = 2)) :
    (srcValYP TL hτ letterP letter_run oP qP fc).run z =
      Record.srcValY Cat K r TL hτ code y (qP.run z).1 (qP.run z).2 (oP.run z) := by
  unfold srcValYP
  rw [memberValP_run Cat K TL hτ code letterP letter_run _ _ fc z r y hfc]
  simp only [EvenProg.singleProgram_run, Program.fanout_run, natProgram_run, constant_run]
  exact memberValC_cup_srcValY Cat K TL hτ code r y (qP.run z) (oP.run z) _ hq

end SymPlGH.Paper.Section14Record

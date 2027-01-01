module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedValuesProgLegs
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsKappaP
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesProg

/-!
# The value at a leg read backwards as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

At a record and a text tuple, the value proposed at the leg `k` read backwards of `D⁺` is a program on `k`, the
record and the tuple (`legValP`, `legValP_run`). The program reads the legs read backwards (`bwdLegsP`), the letter
of the leg, the codes of the chain from the start of its run (`srcStepCodesP`) and their value in the full context
(`startValP`), the label of the start (`startLabelS`) and its start datum (`varStartL` of the kinds and the lifts of
the variables of the leaves), the slot named by the tuple at the start variable, and a finite map for the last step
(`legValF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run inPC outPC tokensP tokensP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run)

section LegVal

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) {RT : RecordDatum P.L} {G : Type}
  [Group G] [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))
  (CP : Cat.Programs) (KP : K.PlusPrograms) (b : ℕ) (a₀ : Fin P.R.letters) (dflt : Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G
local notation "JB" => prodBitEncoding recordData (listBitEncoding (finBitEncoding d))
local notation "JIn" => Record × List (Fin d)
local notation "KB" => prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))

/-- **The last step of the value at a leg**: the slot `yv` at the reader `xs`, moved by the value `V`; the default
`dflt` where the slot or its image is out of range, or where there is no slot. -/
def legValF (V : VG) (xs : Fin RT.letters) (oy : Option (Fin d)) : Fin d :=
  match oy with
  | some yv =>
      if h : yv.val < RT.readerCount xs then
        if h' : (((RT.slotSigma V.left * τ V.right) ⟨RT.letterSort xs, RT.readerSlot xs ⟨yv.val, h⟩⟩).2 : ℕ) < d then
          ⟨_, h'⟩
        else dflt
      else dflt
  | none => dflt

/-- The input of a leg: the record and the tuple. -/
abbrev kIn : Program (ℕ × JIn) JIn KB JB := projectSecond _ _
/-- The record of a leg. -/
abbrev kRec : Program (ℕ × JIn) Record KB recordData := (projectFirst _ _).comp kIn
/-- The full context of a leg. -/
abbrev kFc : Program (ℕ × JIn) (FC G VG) KB (fcB G VG) :=
  (fullCtxP Cat TL hτ code letterP letter_run tagCP withCP flLetterP).comp kIn

/-- The letter of the leg `k` read backwards, as a program. -/
def legLetterP : Program (ℕ × JIn) (ℕ × ℕ) KB NNB :=
  ((projectFirst _ _).comp (getDP (projectFirst _ _)
    (bwdLegsP Cat K CP KP b kRec ((tokensP (R := P.R)).comp (tagCP.comp kRec))) (0, 0, (0, false)))).fanout (natProgram 0)

/-- The label of the start of the run of the leg `k`, as a program. -/
def legLabP : Program (ℕ × JIn) ℕ KB NB :=
  startLabelS (fSr (kFc Cat TL hτ code letterP letter_run tagCP withCP flLetterP))
    (optGetDP (startOfP (letterNormS (P := P) (fSr (kFc Cat TL hτ code letterP letter_run tagCP withCP flLetterP))
      (legLetterP Cat K tagCP CP KP b))) (0, 0))

/-- **The value proposed at the leg `k` read backwards**, as a program on `k`, a record and a text tuple. -/
def legValP : Program (ℕ × JIn) (Fin d) KB (finBitEncoding d) :=
  let fc := kFc Cat TL hτ code letterP letter_run tagCP withCP flLetterP
  let V : Program (ℕ × JIn) VG KB (valB VG) := startValP TL hτ letterP letter_run
    (srcStepCodesP (P := P) (fSr fc) (legLetterP Cat K tagCP CP KP b)) fc
  let lab := legLabP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b
  let lv : Program (ℕ × JIn) (List (LeafE G VG)) KB _ :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (fSvc fc)))
  let st : Program (ℕ × JIn) (G × Fin P.R.letters) KB (startBits P.R G) :=
    getDP (natProgram 0) (labelStartsP a₀ (singleProgram (lab.fanout (natProgram 0))) (varKindsLP (R₀ := P.R) lv) (varLiftsLP TL lv))
      (1, a₀)
  let oy : Program (ℕ × JIn) (Option (Fin d)) KB (optionBitEncoding (finBitEncoding d)) :=
    getDP lab (mapWithProgram ((projectSecond _ _).comp kIn) ((optionSome _).comp (entProgram _))) none
  (ofFiniteDomain (prodBitEncoding (valB VG) (prodBitEncoding (startBits P.R G) (optionBitEncoding (finBitEncoding d))))
    (finBitEncoding d) fun w => legValF TL hτ dflt w.1 (TL.lo w.2.1.1 w.2.1.2) w.2.2).comp (V.fanout (st.fanout oy))

theorem getD_map_some_eq {α : Type} (l : List α) (i : ℕ) : (l.map some).getD i none = l[i]? := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem bwdLegLetter_eq (r : Record) (k : ℕ) :
    Record.bwdLegLetter Cat K r k = (((Record.bwdLegs Cat K r).getD k (0, 0, (0, false))).1, 0) := by
  unfold Record.bwdLegLetter
  rw [List.getD_eq_getElem?_getD]
  cases (Record.bwdLegs Cat K r)[k]? <;> rfl

/-- The leg words of the fixed nodes of a record have total length at most `b`. -/
def LegsBounded (r : Record) (b : ℕ) : ENode → Prop
  | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
  | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
  | _ => True

section Run

variable (r : Record) (y : List (Fin d)) (k : ℕ) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (hflat : Cat.flat r.program = flatD wl r.program)
  (htag : tagCP.run r = (Record.plusTagged Cat K r).2)
  (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
  (hb : ∀ e ∈ r.exprs, LegsBounded r b e)
include hfl hflat htag hwith hb

theorem legLetterP_run : (legLetterP Cat K tagCP CP KP b).run (k, (r, y)) = Record.bwdLegLetter Cat K r k := by
  have hl := bwdLegsP_run Cat K CP KP b (kRec (d := d)) ((tokensP (R := P.R)).comp (tagCP.comp kRec)) (k, (r, y))
    (by simp [htag])
    (fun e he => by have h := hb e he; revert h; cases e <;> simp [LegsBounded])
  simp only [kRec, kIn, Program.comp_run, projectFirst_run, projectSecond_run] at hl
  simp only [legLetterP, Program.fanout_run, Program.comp_run, projectFirst_run, getDP_run, natProgram_run, kRec, kIn,
    projectSecond_run, hl, bwdLegLetter_eq]

omit hb in
theorem kFc_run : (kFc Cat TL hτ code letterP letter_run tagCP withCP flLetterP).run (k, (r, y)) =
    Record.fullCtx Cat K TL hτ code r y := by
  rw [kFc, Program.comp_run, kIn, projectSecond_run]
  exact fullCtxP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith

theorem legLabP_run : (legLabP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b).run (k, (r, y)) =
    (Record.bwdLegLab Cat K r k).1 := by
  have hsx : (fSr (kFc Cat TL hτ code letterP letter_run tagCP withCP flLetterP)).run (k, (r, y)) =
      Record.srCtx Cat K r := by
    simp [fullCtxP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith, Record.fullCtx]
  unfold legLabP
  rw [startLabelS_record Cat K r _ _ _ hsx, optGetDP_run, startOfP_run, letterNormS_record Cat K r _ _ _ hsx,
    legLetterP_run Cat wl K tagCP withCP flLetterP CP KP b r y k hfl hflat htag hwith hb]
  unfold Record.bwdLegLab Record.bwdLegSeed Record.bwdLegWalk
  cases (Record.letterWalk Cat K r (Record.bwdLegLetter Cat K r k)).bind (Record.normStart Cat K r) <;> rfl

/-- **The program computes the value at the leg `k`**: the last step `legValF` at the value of the chain from the
start of its run, the typed letter of the start datum of its label, and the slot of the tuple at the start
variable. -/
theorem legValP_run : (legValP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt).run
    (k, (r, y)) =
    legValF TL hτ dflt (Record.startVal Cat K TL hτ code r y (Record.bwdLegSteps Cat K r k))
      (TL.lo (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).1
        (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).2)
      (y[(Record.bwdLegLab Cat K r k).1]?) := by
  have hfc := kFc_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y k hfl hflat htag hwith
  have hsx : (fSr (kFc Cat TL hτ code letterP letter_run tagCP withCP flLetterP)).run (k, (r, y)) =
      Record.srCtx Cat K r := by simp [fullCtxP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith, Record.fullCtx]
  have hlab := legLabP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b r y k hfl hflat htag
    hwith hb
  have hx := legLetterP_run Cat wl K tagCP withCP flLetterP CP KP b r y k hfl hflat htag hwith hb
  have hcodes := srcStepCodesP_run Cat K _ r (legLetterP Cat K tagCP CP KP b) (k, (r, y)) hsx
    (o := (Record.bwdLegLetter Cat K r k).1) (k := (Record.bwdLegLetter Cat K r k).2) hx
  have hsteps : Record.srcSteps Cat K r (Record.bwdLegLetter Cat K r k).1 (Record.bwdLegLetter Cat K r k).2 =
      Record.bwdLegSteps Cat K r k := rfl
  rw [hsteps] at hcodes
  have hV := startValP_run Cat K TL hτ code letterP letter_run
    (srcStepCodesP (P := P) (fSr (kFc Cat TL hτ code letterP letter_run tagCP withCP flLetterP))
      (legLetterP Cat K tagCP CP KP b)) _ (k, (r, y)) r y hfc
  rw [hcodes, startValK_eq] at hV
  unfold legValP
  simp only [Program.comp_run, Program.fanout_run, ofFiniteDomain_run, hV, getDP_run, natProgram_run, labelStartsP_run,
    singleProgram_run, varKindsLP_run, varLiftsLP_run, fullCtxP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP r y hfl hflat htag hwith, Record.fullCtx, Record.valCtx,
    projectFirst_run, hlab, mapWithProgram_run, entProgram_run, optionSome_run, kIn,
    projectSecond_run]
  rw [getD_map_some_eq]
  unfold Record.plusLeaves
  rw [varStartL_eq hτ P.X (Record.tws Cat K r) code y a₀ (Record.plusD Cat K r)]
  rfl

end Run

end LegVal

end SymPlGH.Paper.Section14Record

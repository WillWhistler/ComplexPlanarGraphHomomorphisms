module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsCrossP
public import SymPlGH.Paper.Section14RecordPlusDecoRunChainTableProg

/-!
# The value of a step of a chain as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The change of lift of a crossing (`crossValC`) and the value of a step of a chain of occurrences of a node
(`stepValC`), read off the witness of the step, the leaves with their regions and the context of the word program, are
programs (`crossValP_run`, `stepValP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run leP leP_run ltP ltP_run subP subP_run
  addP addP_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run wordLens flatMapWithProgram flatMapWithProgram_run)

section StepP

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

local notation "VV" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

/-- **The length of the output of a leaf**, as a program on its tokens and the lengths of the words. -/
def outLenOfToksP {I : Type} {eI : BitEncoding I} (ts : Program I (List CToken) eI TB)
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) : Program I ℕ eI NB :=
  let t : Program I CToken eI ctokenBits := getDP (natProgram 0) ts noTokV
  let tag : Program I ℕ eI NB := (projectFirst _ _).comp t
  let a : Program I ℕ eI NB := (projectFirst _ _).comp ((projectSecond _ _).comp t)
  let q : Program I ℕ eI NB :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t)))
  let qt : Program I ℕ eI NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t)))
  ifProgram (isNatProgram tag 0) (getDP a (constant _ (listBitEncoding NB)
      (List.ofFn fun k : Fin R₀.signature.coupons => (R₀.signature.output k).length)) 0)
    (ifProgram (isNatProgram tag 1) (natProgram 1) (ifProgram (isNatProgram tag 2) (getDP qt lens 0) (ifProgram (isNatProgram tag 3) (getDP q lens 0)
      (ifProgram (isNatProgram tag 4) (addP (getDP q lens 0) (getDP q lens 0))
        (ifProgram (isNatProgram tag 6) (subP (lengthProgram ts) (natProgram 1)) (natProgram 0))))))

theorem outLenOfToksP_run {I : Type} {eI : BitEncoding I} (ts : Program I (List CToken) eI TB)
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (outLenOfToksP (R₀ := R₀) ts lens).run i = outLenOfToksL (R₀ := R₀) (lens.run i) (ts.run i) := by
  simp only [outLenOfToksP, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run,
    constant_run, natProgram_run, addP_run, subP_run, lengthProgram_run, outLenOfToksL]
  rw [List.headD_eq_getD]
  generalize (ts.run i).getD 0 noTokV = t
  obtain ⟨tg, a, q, qt⟩ := t
  by_cases h0 : tg = 0
  · subst h0; simp
  · by_cases h1 : tg = 1
    · subst h1; simp
    · by_cases h2 : tg = 2
      · subst h2; simp
      · by_cases h3 : tg = 3
        · subst h3; simp
        · by_cases h4 : tg = 4
          · subst h4; simp
          · by_cases h6 : tg = 6
            · subst h6; simp
            · simp [h0, h1, h2, h3, h4, h6]

local notation "CI" => prodBitEncoding (prodBitEncoding (prodBitEncoding TB (liftBits H)) (prodBitEncoding NB NB))
  (ppCtxB H)
local notation "CIn" => ((List CToken × H) × (ℕ × ℕ)) × PCtxV H

/-- **The change of lift of a crossing**, as a program on the tokens and right lift of the leaf, the two letters and
the context of the word program. -/
def crossValP : Program CIn VV CI (valB VV) :=
  let ts : Program CIn (List CToken) CI TB := (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let ρ : Program CIn H CI (liftBits H) := (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let js : Program CIn ℕ CI NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let jt : Program CIn ℕ CI NB := (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let cx : Program CIn (PCtxV H) CI (ppCtxB H) := projectSecond _ _
  let lens : Program CIn (List ℕ) CI (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp cx)
  let pre (o : Bool) (j : Program CIn ℕ CI NB) : Program CIn H CI (liftBits H) :=
    (leafPreP T X letterP letter_run).comp ((((constant _ BB o).fanout ts).fanout j).fanout cx)
  let ml (a p : Program CIn H CI (liftBits H)) : Program CIn H CI (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H)) (liftBits H)
      fun z => z.1.1 * permLift z.1.2 z.2).comp ((a.fanout p).fanout ρ)
  let l : Program CIn H CI (liftBits H) := ml (pre false js) (pre false (lenOfToksP (R₀ := R₀) ts lens))
  let l' : Program CIn H CI (liftBits H) := ml (pre true jt) (pre true (outLenOfToksP (R₀ := R₀) ts lens))
  (ofFiniteDomain (liftPairBits H) (valB VV) fun z => liftPair hτ z.1 z.2).comp (l.fanout l')

theorem crossValP_run (ws : WordProgram) (ts : List CToken) (ρ : H) (js jt : ℕ) :
    (crossValP hτ X letterP letter_run).run (((ts, ρ), (js, jt)), (ws, (wordLens ws, wordPermTable T X ws))) =
      crossValC hτ X ws ts ρ js jt := by
  simp only [crossValP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    lenOfToksP_run, outLenOfToksP_run, leafPreP_run T X letterP letter_run, lenOfToksL_eq, outLenOfToksL_eq,
    crossValC]
  rfl

end StepP

/-! ## The value of a step of a chain of occurrences -/

section StepValP

variable {P : PlusData} {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- The value of a band from its context. -/
def bandValL (cx : BCtx G VG) (i k : ℕ) : VG :=
  if i < cx.2.1 then (cumLookup (cx.1.1.filterMap (selRegionL (R₀ := P.R) cx.2.2 (some i))) k).getD 1
  else (cumLookup (cx.1.2.filterMap (selRegionL (R₀ := P.R) cx.2.2 none)) k).getD 1

/-- **The value of a step of a chain of occurrences of `Q`**, from the tuple of its witness, the tuples of the two
occurrences and the context. -/
def stepValK (ws : WordProgram) (cx : BCtx G VG) (sdc : Option SDC) (Q : ℕ) (Bc B'c : OB) : VG :=
  match sdc with
  | none => 1
  | some (false, i, k, fwd) => let v := bandValL TL hτ cx i k; if fwd then v else v⁻¹
  | some (true, o, _, fwd) =>
      match leafOfNum hτ cx.1.1 o with
      | some (ts, ρ) =>
          let Sc := if fwd then Bc else B'c
          let T'c := if fwd then B'c else Bc
          let v := crossValC hτ P.X ws ts ρ (letterC (cx.2.2.getD Q 0) Sc 0).2
            ((letterC (cx.2.2.getD Q 0) T'c 0).2 - lenOfToksL (R₀ := P.R) cx.2.2 ts)
          if fwd then v else v⁻¹
      | none => 1

theorem bandValL_eq (ws : WordProgram) (lv lv₀ : List (LeafE G VG)) (nc i k : ℕ) :
    bandValL TL hτ ((lv, lv₀), (nc, wordLens ws)) i k = bandValC hτ ws lv lv₀ nc i k := by
  unfold bandValL bandValC
  simp only [selRegionL_eq hτ ws]

/-- **The value of a step from the tuples is the value of the step** (`stepValC`). -/
theorem stepValK_eq (ws : WordProgram) (lv lv₀ : List (LeafE G VG)) (nc Q : ℕ) (sd : Option StepData)
    (B B' : OccBlock) :
    stepValK TL hτ ws ((lv, lv₀), (nc, wordLens ws)) (sd.map StepData.code) Q B.code B'.code =
      stepValC TL hτ P.X ws lv lv₀ nc Q sd B B' := by
  unfold stepValK stepValC
  cases sd with
  | none => rfl
  | some sd =>
      cases sd with
      | band i k fwd => simp only [Option.map_some, StepData.code, bandValL_eq]
      | cross o fwd =>
          simp only [Option.map_some, StepData.code]
          cases leafOfNum hτ lv o with
          | none => rfl
          | some e =>
              obtain ⟨ts, ρ⟩ := e
              simp only [blockLetter_code, lenOfToksL_eq]
              cases fwd <;> rfl

theorem find?_congrV {α : Type} (p q : α → Bool) (l : List α) (h : ∀ a, p a = q a) : l.find? p = l.find? q := by
  rw [show p = q from funext h]

theorem flatMap_single_eq_filter {α : Type} (p : α → Prop) [DecidablePred p] (l : List α) :
    (l.flatMap fun a => if p a then [a] else []) = l.filter fun a => decide (p a) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih, List.filter_cons]

/-- The context of the value of a step: the context of the value of a band, of the word program and of the step test. -/
abbrev SVC (G V : Type) := BCtx G V × (PCtxV G × SCtx)

/-- The encoding of the context of the value of a step. -/
abbrev svcB (G V : Type) [Fintype G] [Fintype V] : BitEncoding (SVC G V) :=
  prodBitEncoding (bctxB G V) (prodBitEncoding (ppCtxB G) sCtxB)

local notation "SI" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding OBB OBB)) (svcB G VG)
local notation "SIn" => (ℕ × (OB × OB)) × SVC G VG

/-- The second entry of an occurrence tuple at the place `0` (`letterC L B 0`), as a program. -/
def letter0P {Z : Type} {eZ : BitEncoding Z} (lProgram : Program Z ℕ eZ NB) (B : Program Z OB eZ OBB) : Program Z ℕ eZ NB :=
  addP ((projectFirst _ _).comp ((projectSecond _ _).comp B))
    (ifProgram ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp B)))
      (subP (addP ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp B))) lProgram) (natProgram 1))
      ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp B))))

theorem letter0P_run {Z : Type} {eZ : BitEncoding Z} (lProgram : Program Z ℕ eZ NB) (B : Program Z OB eZ OBB) (z : Z) :
    (letter0P lProgram B).run z = (letterC (lProgram.run z) (B.run z) 0).2 := by
  simp only [letter0P, addP_run, ifProgram_run, subP_run, natProgram_run, Program.comp_run, projectFirst_run, projectSecond_run]
  rcases B.run z with ⟨b1, b2, b3, b4⟩
  cases b4 <;> simp [letterC]

/-- **The value of a step of a chain of occurrences**, as a program on the node, the two occurrence tuples and the
context. -/
def stepValP : Program SIn VG SI (valB VG) :=
  let args : Program SIn (ℕ × (OB × OB)) SI (prodBitEncoding NB (prodBitEncoding OBB OBB)) := projectFirst _ _
  let cx : Program SIn (SVC G VG) SI (svcB G VG) := projectSecond _ _
  let sctx : Program SIn SCtx SI sCtxB := (projectSecond _ _).comp ((projectSecond _ _).comp cx)
  let sd : Program SIn (Option SDC) SI (optionBitEncoding SDCB) :=
    (stepDataP (Program.identity SQB)).comp (args.fanout sctx)
  let E := prodBitEncoding SDCB SI
  let w : Program (SDC × SIn) SDC E SDCB := entProgram _
  let up {B : Type} {eB : BitEncoding B} (p : Program SIn B SI eB) : Program (SDC × SIn) B E eB := inProgram p
  let isX : Program (SDC × SIn) Bool E BB := (projectFirst _ _).comp w
  let i : Program (SDC × SIn) ℕ E NB := (projectFirst _ _).comp ((projectSecond _ _).comp w)
  let k : Program (SDC × SIn) ℕ E NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp w))
  let fwd : Program (SDC × SIn) Bool E BB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp w))
  let bctx : Program (SDC × SIn) (BCtx G VG) E (bctxB G VG) := up ((projectFirst _ _).comp cx)
  let pctx : Program (SDC × SIn) (PCtxV G) E (ppCtxB G) := up ((projectFirst _ _).comp ((projectSecond _ _).comp cx))
  let lv : Program (SDC × SIn) (List (LeafE G VG)) E (listBitEncoding (leB G VG)) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp bctx)
  let lens : Program (SDC × SIn) (List ℕ) E (listBitEncoding NB) := (projectSecond _ _).comp ((projectSecond _ _).comp bctx)
  let Q : Program (SDC × SIn) ℕ E NB := up ((projectFirst _ _).comp args)
  let Bc : Program (SDC × SIn) OB E OBB := up ((projectFirst _ _).comp ((projectSecond _ _).comp args))
  let B'c : Program (SDC × SIn) OB E OBB := up ((projectSecond _ _).comp ((projectSecond _ _).comp args))
  let inv : Program VG VG (valB VG) (valB VG) := ofFiniteDomain _ _ fun v => v⁻¹
  let band : Program (SDC × SIn) VG E (valB VG) := (bandValP (R₀ := P.R)).comp ((i.fanout k).fanout bctx)
  let found : Program (SDC × SIn) (Option (LeafE G VG)) E (optionBitEncoding (leB G VG)) :=
    headOptP (flatMapWithProgram lv (ifProgram (eqNatV ((projectFirst _ _).comp (entProgram _)) (inProgram i)) (singleProgram (entProgram _))
      (constant _ _ [])))
  let F := prodBitEncoding (leB G VG) E
  let le : Program (LeafE G VG × (SDC × SIn)) (LeafE G VG) F (leB G VG) := entProgram _
  let ts : Program (LeafE G VG × (SDC × SIn)) (List CToken) F TB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))
  let ρ : Program (LeafE G VG × (SDC × SIn)) G F (liftBits G) := (projectFirst _ _).comp ((projectSecond _ _).comp le)
  let L : Program (LeafE G VG × (SDC × SIn)) ℕ F NB := getDP (inProgram Q) (inProgram lens) 0
  let Sc : Program (LeafE G VG × (SDC × SIn)) OB F OBB := ifProgram (inProgram fwd) (inProgram Bc) (inProgram B'c)
  let T'c : Program (LeafE G VG × (SDC × SIn)) OB F OBB := ifProgram (inProgram fwd) (inProgram B'c) (inProgram Bc)
  let cv : Program (LeafE G VG × (SDC × SIn)) VG F (valB VG) :=
    (crossValP hτ P.X letterP letter_run).comp (((ts.fanout ρ).fanout ((letter0P L Sc).fanout
      (subP (letter0P L T'c) (lenOfToksP (R₀ := P.R) ts (inProgram lens))))).fanout (inProgram pctx))
  let cross : Program (SDC × SIn) VG E (valB VG) :=
    EvenProg.optCaseE found (ifProgram (inProgram fwd) cv (inv.comp cv)) (constant _ _ 1)
  let body : Program (SDC × SIn) VG E (valB VG) := ifProgram isX cross (ifProgram fwd band (inv.comp band))
  EvenProg.optCaseE sd body (constant _ _ 1)

theorem stepValP_run (ws : WordProgram) (lv lv₀ : List (LeafE G VG)) (nc Q : ℕ) (Bc B'c : OB) (sc : SCtx) :
    (stepValP TL hτ letterP letter_run).run ((Q, (Bc, B'c)),
        (((lv, lv₀), (nc, wordLens ws)), ((ws, (wordLens ws, wordPermTable TL P.X ws)), sc))) =
      stepValK TL hτ ws ((lv, lv₀), (nc, wordLens ws)) ((stepDataP (Program.identity SQB)).run ((Q, (Bc, B'c)), sc))
        Q Bc B'c := by
  simp only [stepValP, EvenProg.optCaseE_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, Program.identity_run]
  cases (stepDataP (Program.identity SQB)).run ((Q, (Bc, B'c)), sc) with
  | none => simp [stepValK, constant_run]
  | some sdc =>
      obtain ⟨b, i, k, fwd⟩ := sdc
      cases b
      · simp only [ifProgram_run, entProgram_run, inProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run, bandValP_run, stepValK, Bool.false_eq_true, ite_false, bandValL]
        cases fwd <;> simp [ofFiniteDomain_run]
      · simp only [ifProgram_run, entProgram_run, inProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run, stepValK, ite_true, headOptP_run, flatMapWithProgram_run, eqNatV_run, singleProgram_run, EvenProg.optCaseE_run,
          constant_run]
        rw [flatMap_single_eq_filter, List.head?_filter]
        unfold leafOfNum
        rw [find?_congrV _ (fun le : LeafE G VG => le.1 == i) lv (fun a => by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => of_decide_eq_true (of_decide_eq_true h), fun h => decide_eq_true (decide_eq_true h)⟩)]
        cases hfd : lv.find? (fun le => le.1 == i) with
        | none => simp [constant_run]
        | some le =>
            obtain ⟨o, ρ, band, acc, ts⟩ := le
            simp only [Option.map_some, getDP_run, inProgram_run, letter0P_run, lenOfToksP_run, subP_run, ifProgram_run,
              crossValP_run hτ P.X letterP letter_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run]
            cases fwd <;> simp [ofFiniteDomain_run]

end StepValP

end SymPlGH.Paper.Section14Record

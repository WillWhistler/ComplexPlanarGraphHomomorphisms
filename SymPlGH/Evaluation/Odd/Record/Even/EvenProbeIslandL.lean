module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeHook
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTokTests
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeCapL

/-!
# The probe walk at the lifts on the environment of the walk at the lifts

Lemma 14.37, read in the labelled frame of
Lemmas 13.25 and 14.24. The probe walk at the lifts of an island core runs on the environment of the walk at the
lifts (`WEnvL`), on the untyped core. Besides the data the walk at the lifts reads there, it reads the length of the
output word of the subterm at a token (`oLELP`, from its input length, its tokens and the lengths of the nodes of the
program of the base at the addresses of their typed copies at the lift `1`, `lensUELP`: `oLELP_root`), and it reads as
blocks the composites recognised by the block test on the tokens of the subterm, as the walk at the lifts reads its
island cores (`islELP`). So on the environment of an expression the programs give the data of the probe walk at the
lifts (`probeLayoutL_envL`). Its blocks read the handle programs at the frame (`probeBlockPL`), and its output-only
blocks and island columns read nothing (`probeBlockOPL`, `probeIslColPL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoProgram WordProgram CompressedExpansion OExpr eraseDecorated
  portWordAt typedAddr)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The output lengths and the blocks at a token -/

section Data

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Fintype H] [DecidableEq H] (d : ℕ)

local notation "EL" => WEnvL T Gl R₀ H d
local notation "ELB" => wenvLBits T LB Gl R₀ H d
local notation "PIL" => EL × ℕ
local notation "PEL" => prodBitEncoding ELB NB

/-- The lengths of the nodes of the program of the base of the environment. -/
def lensELP : Program PIL (List ℕ) PEL (listBitEncoding NB) :=
  (baseLensProgram T LB Gl).comp ((elBaseProgram T LB Gl R₀ H d).comp (projectFirst _ _))

/-- The lengths program at the lifts returns the lengths of the environment. -/
@[simp] theorem lensELP_run (x : PIL) : (lensELP T LB Gl R₀ H d).run x = x.1.2.2.1.1.1.2.1 := rfl

variable [One H]

/-- **The lengths of the nodes of the program of the base at the untyped addresses**: at the address `j`, the length
at the address `typedAddr j 1` of the typed copy of the node `j` at the lift `1`, for every address below the length
of the lengths of the base. -/
def lensUELP : Program PIL (List ℕ) PEL (listBitEncoding NB) :=
  let L := lensELP T LB Gl R₀ H d
  let addr : Program (ℕ × List ℕ) ℕ (prodBitEncoding NB (listBitEncoding NB)) NB :=
    addP (multiplication.comp ((projectFirst _ _).fanout (constant _ NB (Fintype.card H))))
      (constant _ NB (1 + (Fintype.equivFin H 1 : ℕ)))
  (mapFramedList (getDP addr (projectSecond _ _) 0)).comp ((attachRetainedToFramedList NB (listBitEncoding NB)).comp
    (((framedPrefixRange NB).comp (((lengthFramedList NB).comp L).fanout L)).fanout L))

/-- The unit lengths program at the lifts. -/
theorem lensUELP_run (x : PIL) : (lensUELP T LB Gl R₀ H d).run x =
    (List.range x.1.2.2.1.1.1.2.1.length).map fun j => x.1.2.2.1.1.1.2.1.getD (typedAddr j (1 : H)) 0 := by
  simp only [lensUELP, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    framedPrefixRange_run, lengthFramedList_run, lensELP_run, Nat.min_self, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, getDP_run, addP_run, Program.comp_run, Program.fanout_run, multiplication_run,
    projectFirst_run, projectSecond_run, constant_run, typedAddr]
  congr 1
  omega

/-- **The untyped lengths at an address are the lengths of the base at its typed copy at the lift `1`.** -/
theorem lensUELP_getD (x : PIL) (j : ℕ) :
    ((lensUELP T LB Gl R₀ H d).run x).getD j 0 = x.1.2.2.1.1.1.2.1.getD (typedAddr j (1 : H)) 0 := by
  rw [lensUELP_run]
  by_cases hj : j < x.1.2.2.1.1.1.2.1.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  · have hc : 0 < Fintype.card H := Fintype.card_pos
    have ht : x.1.2.2.1.1.1.2.1.length ≤ typedAddr j (1 : H) := by
      unfold typedAddr
      have : j ≤ j * Fintype.card H := Nat.le_mul_of_pos_right j hc
      omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ ht]

/-- **The length of the output word of the subterm at a position**: the input length of its record plus the output
parts of its tokens minus their input parts, the parts read at the untyped lengths of the nodes of the base. -/
def oLELP : Program PIL ℕ PEL NB :=
  let sl := sliceELP T LB Gl R₀ H d
  subP (addP (iLELP T LB Gl R₀ H d) ((partsSumProgram (oPartProgram (R := R₀))).comp (sl.fanout (lensUELP T LB Gl R₀ H d))))
    ((partsSumProgram (iPartProgram (R := R₀))).comp (sl.fanout (lensUELP T LB Gl R₀ H d)))

/-- The output length program at the lifts computes the output length of the slice. -/
theorem oLELP_run (x : PIL) : (oLELP T LB Gl R₀ H d).run x =
    (recAt x.1.1.1.2 x.2).2.2.1 +
      ((sliceAt x.1.1.1.1 x.1.1.1.2 x.2).map (oPart (outK (R := R₀))
        fun j => x.1.2.2.1.1.1.2.1.getD (typedAddr j (1 : H)) 0)).sum -
      ((sliceAt x.1.1.1.1 x.1.1.1.2 x.2).map (iPart (inK (R := R₀))
        fun j => x.1.2.2.1.1.1.2.1.getD (typedAddr j (1 : H)) 0)).sum := by
  simp only [oLELP, subP_run, addP_run, Program.comp_run, Program.fanout_run, iLELP_run, partsSumProgram_run, sliceELP_run,
    oPartProgram_run, iPartProgram_run, lensUELP_getD]


end Data

/-! ## At the roots of the subterms of the expression of the environment -/

section Roots

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type}
  [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {TL : LiftedLetters R R₀.letters H} {X : CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}

/-- **At the root of an expanding subterm the program reads the length of its output word**, on the environment of
an expression whose base has the lengths of the ports of its word program at the typed copies of the nodes at the
lift `1`. -/
theorem oLELP_root (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl)
    (hlen : ∀ w, (portWordAt (eraseDecorated P) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X (eraseDecorated P) c = some (E, ps))
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (oLELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run (((c, P), y), b),
      rootAt q s) = outLenC (eraseDecorated P) s := by
  obtain ⟨E, ps, hE⟩ := SubAt.expands hs hc
  rw [oLELP_run, envLP_run]
  dsimp only
  rw [sliceAt_root code₀ (eraseDecorated P) [] c hs, recAt_root code₀ (eraseDecorated P) [] c hs]
  rw [outLen_eq_parts X (eraseDecorated P) (fun j => b.1.1.1.2.1.getD (typedAddr j (1 : H)) 0) hlen s hE]
  rfl


/-- **On the environment of an expression the programs give the data of the probe walk at the lifts** (Lemma 14.37):
the data of the walk at the lifts, the output lengths at the roots of the first arms of the tensor products, and as
blocks the composites recognised by the block test, when the base has the lengths of the ports at the typed copies of
the nodes at the lift `1` and the expression expands. -/
theorem probeLayoutL_envL (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : TDBase T Gl)
    {locLP stripLP : Program ℕ Bool NB BB} {closeL localL stripL : ℕ → Bool}
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hlen : ∀ w, (portWordAt (eraseDecorated P) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X (eraseDecorated P) c = some (E, ps)) :
    ProbeLayoutL code act (inPC TL X (eraseDecorated P)) (outPC TL X (eraseDecorated P)) (eraseDecorated P)
      (isLocalC closeL localL) (isStripC stripL) c y
      (fun p => (tagELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (startELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (nVELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (oLELP T LB Gl R₀ H d).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (liftInPP (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p => (liftOutPP (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), p))
      (fun p ρ => (liftTopProgram (elLRecs T LB Gl R₀ H d)).run ((envLP T LB Gl TL X letterP letter_run code act code₀).run
        (((c, P), y), b), (p, ρ)))
      (fun p => (islELP T LB Gl R₀ H d (blkTokProgram code₀ locLP stripLP)).run
        ((envLP T LB Gl TL X letterP letter_run code act code₀).run (((c, P), y), b), p)) := by
  have hW := walkLayoutL_envL (T := T) (LB := LB) (Gl := Gl) (TL := TL) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P y b (fun _ => false)
    (probeBlk (isLocalC closeL localL) (isStripC stripL)) (blkTokProgram code₀ locLP stripLP)
    (fun s => blkTokProgram_tokens code₀ locLP stripLP hlocL hstripL s)
  exact {
    tag_comp := hW.tag_comp
    tag_tensor := hW.tag_tensor
    tag_leaf := fun s q v hs hnc hnt => hW.tag_leaf s q v hs (by
      cases s with
      | comp f g => exact absurd rfl (hnc f g)
      | tensor f g => exact absurd rfl (hnt f g)
      | _ => trivial)
    start_comp := hW.start_comp
    start_tensor := hW.start_tensor
    nV_comp := hW.nV_comp
    nV_tensor := hW.nV_tensor
    oL_tensor := fun f g q v hs => oLELP_root c P y b hlen hc (SubAt.tens_l hs)
    inP_tensor := fun f g q v hs => by
      rw [← rootAt_tensor_g]
      exact hW.inP_root g _ _ (SubAt.tens_r hs)
    outProgram_tensor := fun f g q v hs => by
      rw [← rootAt_tensor_g]
      exact hW.outP_root g _ _ (SubAt.tens_r hs)
    top_tensor := hW.top_tensor
    occ_walk := fun f g q v hs h => by
      rw [hW.island_comp f g q v hs]
      rcases h with h | h <;> simp [probeBlk, h]
    occ_block := fun f g q v hs h1 h2 => by
      rw [hW.island_comp f g q v hs]
      simp [probeBlk, h1, h2]
    loc_block := fun f g q v _ hl => by
      obtain ⟨l, s, t, rfl, _⟩ := isLocalC_shape (R := R₀) hl
      exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    strip_shape := fun f g hs => by
      obtain ⟨l, s, t, w₁, C, w₂, rfl, rfl, _⟩ := isStripC_shape (R := R₀) hs
      exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e), w₁, C, w₂, rfl⟩ }

end Roots

/-! ## The blocks of the probe walk at the lifts -/

section BlockL

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Fintype H] [DecidableEq H] (d : ℕ) (PT : ProbeTables M hsize Λ val) {St : Type} (eSt : BitEncoding St)

local notation "EL" => WEnvL T Gl R₀ H d
local notation "ELB" => wenvLBits T LB Gl R₀ H d
local notation "PEL" => prodBitEncoding ELB NB
local notation "ILF" => EL × WFrame (LiftSt H R.Perms) St
local notation "IXF" => prodBitEncoding ELB (wgFrBits (liftStBits R H) eSt)

/-- The environment and the token of the frame. -/
def fPosProgram : Program ILF (EL × ℕ) IXF PEL :=
  (projectFirst _ _).fanout ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- The term of the frame. -/
def fSigProgram : Program ILF St IXF eSt :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (projectSecond _ _)))))

/-- The position program of a frame input at the lifts returns its position fields. -/
@[simp] theorem fPosProgram_run (x : ILF) : (fPosProgram T LB Gl R₀ H d eSt).run x = (x.1, x.2.2.1) := rfl
/-- The signature program of a frame input at the lifts returns its signature field. -/
@[simp] theorem fSigProgram_run (x : ILF) : (fSigProgram T LB Gl R₀ H d eSt).run x = x.2.2.2.2.2.2 := rfl

/-- The number of word nodes of the subterm at the token of the frame. -/
def fWordsProgram : Program ILF ℕ IXF NB :=
  naturalListSum.comp ((mapFramedList wordIndProgram).comp ((sliceELP T LB Gl R₀ H d).comp (fPosProgram T LB Gl R₀ H d eSt)))

/-- The words program at the lifts returns the word indicators of the slice. -/
theorem fWordsProgram_run (x : ILF) :
    (fWordsProgram T LB Gl R₀ H d eSt).run x = ((sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1).map wordInd).sum := by
  have h : wordIndProgram.run = wordInd := funext wordIndProgram_run
  simp [fWordsProgram, sliceELP_run, h]

variable (locLP stripLP : Program ℕ Bool NB BB)

/-- The kind of the block at the frame, as a program. -/
def blockKindPL : Program ILF ℕ IXF NB :=
  let tk := (elTokAt T LB Gl R₀ H d (elPosProgram T LB Gl R₀ H d)).comp (fPosProgram T LB Gl R₀ H d eSt)
  let tag := (projectFirst _ _).comp tk
  let lab := (projectFirst _ _).comp ((projectSecond _ _).comp tk)
  ifProgram (isNatProgram tag 3) (constant _ NB 3)
    (ifProgram (andBP (isNatProgram tag 2) (locLP.comp lab)) (constant _ NB 1)
      (ifProgram (andBP (isNatProgram tag 2) (stripLP.comp lab)) (constant _ NB 2) (constant _ NB 0)))

/-- The block kind program at the lifts computes the kind of the token. -/
theorem blockKindPL_run (x : ILF) :
    (blockKindPL T LB Gl R₀ H d eSt locLP stripLP).run x = blockKind (tokAt x.1.1.1.1 x.2.2.1)
      (locLP.run (tokAt x.1.1.1.1 x.2.2.1).2.1) (stripLP.run (tokAt x.1.1.1.1 x.2.2.1).2.1) := by
  unfold blockKindPL blockKind
  simp only [ifProgram_run, isNatProgram_run, andBP_run, Program.comp_run, projectFirst_run, projectSecond_run, elTokAt_run,
    elPosProgram_run, fPosProgram_run, constant_run]
  by_cases h3 : (tokAt x.1.1.1.1 x.2.2.1).1 = 3
  · simp [h3]
  · by_cases h2 : (tokAt x.1.1.1.1 x.2.2.1).1 = 2
    · cases locLP.run (tokAt x.1.1.1.1 x.2.2.1).2.1 <;> cases stripLP.run (tokAt x.1.1.1.1 x.2.2.1).2.1 <;>
        simp [h2]
    · simp [h3, h2]

/-- The fields of the column of the block at the frame. -/
def blockFieldsPL (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) :
    Program ILF (PCT PT) IXF (pctBits PT LB) :=
  ifProgram (isNatProgram (blockKindPL T LB Gl R₀ H d eSt locLP stripLP) 3)
    ((constant IXF NB 3).fanout ((constant IXF (pcolBits PT LB) fun _ => none).fanout
      ((constant IXF (plBits PT LB) none).fanout (constant IXF (svColBits PT LB) (undefVal PT)))))
    (ifProgram (isNatProgram (blockKindPL T LB Gl R₀ H d eSt locLP stripLP) 1)
      ((constant IXF NB 1).fanout ((constant IXF (pcolBits PT LB) fun _ => none).fanout
        (locHPL.fanout (constant IXF (svColBits PT LB) (undefVal PT)))))
      (ifProgram (isNatProgram (blockKindPL T LB Gl R₀ H d eSt locLP stripLP) 2)
        ((constant IXF NB 2).fanout ((constant IXF (pcolBits PT LB) fun _ => none).fanout
          ((constant IXF (plBits PT LB) none).fanout stripVPL)))
        ((constant IXF NB 0).fanout (leafHPL.fanout
          ((constant IXF (plBits PT LB) none).fanout (constant IXF (svColBits PT LB) (undefVal PT)))))))

/-- The block fields program at the lifts computes the fields of the block. -/
theorem blockFieldsPL_run (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) (x : ILF) :
    (blockFieldsPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run x =
      pcFields PT (blockCol PT ((blockKindPL T LB Gl R₀ H d eSt locLP stripLP).run x) (locHPL.run x)
        (stripVPL.run x) (leafHPL.run x)) := by
  unfold blockFieldsPL blockCol
  simp only [ifProgram_run, isNatProgram_run, Program.fanout_run, constant_run]
  generalize (blockKindPL T LB Gl R₀ H d eSt locLP stripLP).run x = k
  by_cases h3 : k = 3
  · subst h3; simp [pcFields]
  · by_cases h1 : k = 1
    · subst h1; simp [pcFields]
    · by_cases h2 : k = 2
      · subst h2; simp [pcFields]
      · simp [h3, h1, h2, pcFields]

/-- **The block program of the probe walk at the lifts**: the column of the block from the handle programs at the
frame, the term of the frame, the number of word nodes of the subterm. -/
def probeBlockPL (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) :
    Program ILF (WRes (PC PT) St) IXF (wgRsBitsC eSt (pcBits PT LB)) :=
  (pcOfProgram PT LB (blockFieldsPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL)
      (fun x => blockCol PT ((blockKindPL T LB Gl R₀ H d eSt locLP stripLP).run x) (locHPL.run x) (stripVPL.run x)
        (leafHPL.run x))
      (blockFieldsPL_run T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL)).fanout
    ((fSigProgram T LB Gl R₀ H d eSt).fanout (fWordsProgram T LB Gl R₀ H d eSt))

/-- The probe block program at the lifts computes the block of the token. -/
theorem probeBlockPL_run (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) (x : ILF) :
    (probeBlockPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run x =
      (blockCol PT (blockKind (tokAt x.1.1.1.1 x.2.2.1) (locLP.run (tokAt x.1.1.1.1 x.2.2.1).2.1)
          (stripLP.run (tokAt x.1.1.1.1 x.2.2.1).2.1)) (locHPL.run x) (stripVPL.run x) (leafHPL.run x),
        x.2.2.2.2.2.2, ((sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1).map wordInd).sum) := by
  simp only [probeBlockPL, Program.fanout_run, pcOfProgram_run, fSigProgram_run, fWordsProgram_run, blockKindPL_run]

/-- The block program of the output-only walk of the probe walk at the lifts: nothing is read there. -/
def probeBlockOPL : Program ILF (WRes (PC PT) St) IXF (wgRsBitsC eSt (pcBits PT LB)) :=
  (constant _ (pcBits PT LB) (PCol.col fun _ => none)).fanout ((fSigProgram T LB Gl R₀ H d eSt).fanout (constant _ NB 0))

/-- The outer probe block program at the lifts returns the empty column with the signature and
    length `0`. -/
@[simp] theorem probeBlockOPL_run (x : ILF) :
    (probeBlockOPL T LB Gl R₀ H d PT eSt).run x = (PCol.col fun _ => none, x.2.2.2.2.2.2, 0) := rfl

/-- The island columns of the probe walk at the lifts: nothing is read there. -/
def probeIslColPL : Program (EL × (WFrame (LiftSt H R.Perms) St × St)) (PC PT)
    (prodBitEncoding ELB (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (pcBits PT LB) :=
  constant _ (pcBits PT LB) (PCol.col fun _ => none)

/-- The island column program at the lifts returns the empty column. -/
@[simp] theorem probeIslColPL_run (x : EL × (WFrame (LiftSt H R.Perms) St × St)) :
    (probeIslColPL T LB Gl R₀ H d PT eSt).run x = PCol.col fun _ => none := rfl

end BlockL

/-! ## The blocks met by the probe walk at the lifts on the environment -/

section LeavesL

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type}
  [Fintype H] [DecidableEq H] {d : ℕ} {PT : ProbeTables M hsize Λ val} {St : Type} {eSt : BitEncoding St}
  {c : CExpr R₀.signature} {ws : WordProgram} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {e : WEnvL T Gl R₀ H d}

local notation "ILF" => WEnvL T Gl R₀ H d × WFrame (LiftSt H R.Perms) St
local notation "IXF" => prodBitEncoding (wenvLBits T LB Gl R₀ H d) (wgFrBits (liftStBits R H) eSt)

/-- **The block program at the root of a subterm**, on an environment with the tokens of the expression and their
records. -/
theorem probeBlockPL_sub (htoks : e.1.1.1 = c.tokens) (hrecs : e.1.1.2 = recsOf code₀ ws [] c 0 0)
    (locLP stripLP : Program ℕ Bool NB BB) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) {s : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 s q v) (off : ℕ) (st : LiftSt H R.Perms) (σ : St) :
    (probeBlockPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run (e, (0, rootAt q s, v, off, st, σ)) =
      (blockCol PT (blockKind (s.tokens.getLast?.getD (10, 0, (0, false), (0, false)))
          (locLP.run (s.tokens.getLast?.getD (10, 0, (0, false), (0, false))).2.1)
          (stripLP.run (s.tokens.getLast?.getD (10, 0, (0, false), (0, false))).2.1))
        (locHPL.run (e, (0, rootAt q s, v, off, st, σ))) (stripVPL.run (e, (0, rootAt q s, v, off, st, σ)))
        (leafHPL.run (e, (0, rootAt q s, v, off, st, σ))), σ, nWord s) := by
  rw [probeBlockPL_run]
  dsimp only
  rw [htoks, tokAt_root_eq hs, nWord_tokens, ← sliceAt_root code₀ ws [] c hs, ← htoks, ← hrecs]

variable {readers : Fin R₀.letters → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {enc : AL.Sel → St} {Inv : AL.Sel → Prop}
  {closeL localL stripL leafL : ℕ → Bool}
  {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → PT.LEntry}
  {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ → H →
    R.Perms → H → AL.Sel → Fin M.blocks → (Fin M.blocks → PT.Entry) → PT.Entry}
  {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → PT.Entry}

/-- **The blocks of the probe walk at the lifts on the environment**: the programs of the local entries, of the stored
values and of the leaf columns at a frame give the handles at the lifts at the state of the frame, at the blocks met by
the probe walk, the labels being read by tests. -/
theorem probeLeavesL_envL (htoks : e.1.1.1 = c.tokens) (hrecs : e.1.1.2 = recsOf code₀ ws [] c 0 0)
    (y : List (Fin d)) {locLP stripLP : Program ℕ Bool NB BB}
    {locHPL : Program ILF PT.LEntry IXF (plBits PT LB)}
    {leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB)}
    {stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)}
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hloc : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
        locHPL.run (e, (0, rootAt q f, v, off, st, enc σ)) = LH f (yseg y v f) off st.1 st.2.1 st.2.2)
    (hsv : ∀ f w₁ C w₂ q v, SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H R.Perms) σ, Inv σ → ∀ (x : Fin M.blocks → PT.Entry) (col : Fin M.blocks),
        applyVal PT ((stripVPL.run (e, (0, rootAt q f, v, off, st, enc σ))) col) x =
          SH f (.identity w₁) C (.identity w₂)
            (yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1 st.2.2 σ col x)
    (hleafv : ∀ s q v, SubAt c 0 0 s q v → isLeafC leafL s = true → (∀ f g, s ≠ .tensor f g) →
      (∀ f g, s = .comp f g → isLocalC closeL localL f = false ∧ isStripC stripL (.comp f g) = false) →
      ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
        leafHPL.run (e, (0, rootAt q s, v, off, st, enc σ)) =
          fun col => PH s (yseg y v s) off st.1 st.2.1 st.2.2 σ col) :
    ProbeLeavesL AL PT (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) LH SH PH (StripVal PT) (applyVal PT)
      enc Inv c y (fun p yv off st σ => (probeBlockPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run
        (e, (0, p, yv, off, st, σ))) where
  loc f g q v hs hl off st σ hσ := by
    rw [probeBlockPL_sub htoks hrecs locLP stripLP locHPL leafHPL stripVPL (SubAt.compL hs)]
    obtain ⟨l, s, t, rfl, hl'⟩ := isLocalC_shape (R := R₀) hl
    have hk : blockKind ((CExpr.table (S := R₀.signature) l s t).tokens.getLast?.getD (10, 0, (0, false), (0, false)))
        (locLP.run ((CExpr.table (S := R₀.signature) l s t).tokens.getLast?.getD (10, 0, (0, false),
          (0, false))).2.1)
        (stripLP.run ((CExpr.table (S := R₀.signature) l s t).tokens.getLast?.getD (10, 0, (0, false),
          (0, false))).2.1) = 1 := by
      simp [CExpr.tokens, blockKind, hlocL, hl']
    rw [hk, hloc _ g q v hs hl off st σ hσ]
    rfl
  strip f w₁ C w₂ q v hs hl hst off st σ hσ := by
    rw [probeBlockPL_sub htoks hrecs locLP stripLP locHPL leafHPL stripVPL (SubAt.compL hs)]
    obtain ⟨l, s, t, w₁', C', w₂', rfl, he, hsl⟩ := isStripC_shape (R := R₀) hst
    have hl' : (closeL l || localL l) = false := by simpa [isLocalC] using hl
    have hk : blockKind ((CExpr.table (S := R₀.signature) l s t).tokens.getLast?.getD (10, 0, (0, false), (0, false)))
        (locLP.run ((CExpr.table (S := R₀.signature) l s t).tokens.getLast?.getD (10, 0, (0, false),
          (0, false))).2.1)
        (stripLP.run ((CExpr.table (S := R₀.signature) l s t).tokens.getLast?.getD (10, 0, (0, false),
          (0, false))).2.1) = 2 := by
      simp [CExpr.tokens, blockKind, hlocL, hstripL, hl', hsl]
    rw [hk]
    exact ⟨_, rfl, hsv _ w₁ C w₂ q v hs hl hst off st σ hσ⟩
  ident w q v hs off st t := by
    rw [probeBlockPL_sub htoks hrecs locLP stripLP locHPL leafHPL stripVPL hs]
    simp [CExpr.tokens, blockKind, blockCol, nWord]
  block s q v hs hleaf hnt hcomp off st σ hσ := by
    rw [probeBlockPL_sub htoks hrecs locLP stripLP locHPL leafHPL stripVPL hs,
      hleafv s q v hs hleaf hnt hcomp off st σ hσ]
    have hk : blockKind (s.tokens.getLast?.getD (10, 0, (0, false), (0, false)))
        (locLP.run (s.tokens.getLast?.getD (10, 0, (0, false), (0, false))).2.1)
        (stripLP.run (s.tokens.getLast?.getD (10, 0, (0, false), (0, false))).2.1) = 0 := by
      cases s with
      | table l s' t' =>
          obtain ⟨h1, h2⟩ := hdisjF l hleaf
          simp [CExpr.tokens, blockKind, hlocL, hstripL, h1, h2]
      | comp f g => simp [CExpr.tokens, blockKind]
      | tensor f g => exact absurd rfl (hnt f g)
      | _ => exact absurd hleaf (by simp [isLeafC])
    rw [hk]
    rfl

end LeavesL

/-! ## The conditions of the invariant on the environment -/

section CapL

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type}
  [Fintype H] [DecidableEq H] {d : ℕ} {PT : ProbeTables M hsize Λ val} {St : Type} {eSt : BitEncoding St}

/-- The records of the environment at the lifts are bounded by its size. -/
theorem envLRecs_size_le (e : WEnvL T Gl R₀ H d) :
    (listBitEncoding (arecBits R₀)).size e.1.1.2 ≤ (wenvLBits T LB Gl R₀ H d).size e := by
  obtain ⟨⟨⟨toks, recs⟩, ys⟩, rest⟩ := e
  simp only [wenvLBits, prodBitEncoding_size]
  omega

/-- The tokens of the environment at the lifts are bounded by its size. -/
theorem envLToks_size_le (e : WEnvL T Gl R₀ H d) :
    (listBitEncoding ctokenBits).size e.1.1.1 ≤ (wenvLBits T LB Gl R₀ H d).size e := by
  obtain ⟨⟨⟨toks, recs⟩, ys⟩, rest⟩ := e
  simp only [wenvLBits, prodBitEncoding_size]
  omega

local notation "ILF" => WEnvL T Gl R₀ H d × WFrame (LiftSt H R.Perms) St
local notation "IXF" => prodBitEncoding (wenvLBits T LB Gl R₀ H d) (wgFrBits (liftStBits R H) eSt)

variable {readers : Fin R₀.letters → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {enc : AL.Sel → St} {Inv Q : AL.Sel → Prop} {sz : AL.Sel → ℕ}
  {tk dr : St → ℕ → St}

/-- **On the environment the probe walk at the lifts meets the conditions of the invariant**, for the bound `N` of the
environment, a term the encoding of a selected word with the property `Q` of size at most `B0` plus `Kn` per step, the
cuts of the encodings the encodings of the cuts, keeping `Q` and growing the size by at most `Kn`, the size of the
encoding a monotone function `F` of the size, the terms of tensor products joined by keeping the first, and a bound of
the output of the block program. -/
theorem capOpsL_envL (e : WEnvL T Gl R₀ H d) {N : ℕ} (hN : (wenvLBits T LB Gl R₀ H d).size e ≤ N)
    {B0 Kn kmax CL eL : ℕ} {F : ℕ → ℕ} (hF : Monotone F)
    (henc : ∀ τ, Inv τ → Q τ → eSt.size (enc τ) ≤ F (sz τ))
    (htk : ∀ σ k, Inv σ → tk (enc σ) k = enc (AL.take k σ)) (hdr : ∀ σ k, Inv σ → dr (enc σ) k = enc (AL.drop k σ))
    (hinvt : ∀ k σ, Inv σ → Inv (AL.take k σ)) (hinvd : ∀ k σ, Inv σ → Inv (AL.drop k σ))
    (hszt : ∀ k a, Inv a → sz (AL.take k a) ≤ sz a + Kn) (hszd : ∀ k a, Inv a → sz (AL.drop k a) ≤ sz a + Kn)
    (hqt : ∀ k a, Inv a → Q a → Q (AL.take k a)) (hqd : ∀ k a, Inv a → Q a → Q (AL.drop k a))
    (locLP stripLP : Program ℕ Bool NB BB) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB))
    (hLp : ∀ x, (wgRsBitsC eSt (pcBits PT LB)).size
      ((probeBlockPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run x) ≤
        CL * ((IXF).size x + 1) ^ eL) :
    CapOpsL (PT := PT) (LB := LB) (TQ := fun k σ => ∃ τ, σ = enc τ ∧ Inv τ ∧ Q τ ∧ sz τ ≤ B0 + Kn * k)
      (SP := N) (SY := N) (SO := N) (SC := N)
      (Wb := pTabW PT LB + CL * (2 * (wenvLBits T LB Gl R₀ H d).size e + 1 +
        pfrBL R H (F (B0 + Kn * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL)
      (start := fun p => (startELP T LB Gl R₀ H d).run (e, p)) (nV := fun p => (nVELP T LB Gl R₀ H d).run (e, p))
      (leafR := fun p yv off st σ => (probeBlockPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run
        (e, (0, p, yv, off, st, σ)))
      (tk := tk) (dr := dr) (ct := fun a _ => a) kmax := by
  have hrecs := envLRecs_size_le (LB := LB) e
  have hTB : ∀ k σ, (∃ τ, σ = enc τ ∧ Inv τ ∧ Q τ ∧ sz τ ≤ B0 + Kn * k) → eSt.size σ ≤ F (B0 + Kn * k) := by
    rintro k _ ⟨τ, rfl, hi, hq, hs⟩
    exact (henc τ hi hq).trans (hF hs)
  refine {
    tq_mono := fun k σ h => ?_
    start_sz := fun x => ?_
    nV_sz := fun x => ?_
    sc_so := le_rfl
    tab := Nat.le_add_right _ _
    tk_ok := fun k σ n hσ => ?_
    dr_ok := fun k σ n hσ => ?_
    ct_ok := fun k a b ha _ => ?_
    leaf_ok := fun k p yv off s σ hk hfr => ?_ }
  · obtain ⟨τ, rfl, hi, hq, hs⟩ := h
    refine ⟨τ, rfl, hi, hq, ?_⟩
    have : Kn * k ≤ Kn * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have := (recAt_size_le e.1.1.2 x).1
    simp only [startELP_run]
    omega
  · have := (recAt_size_le e.1.1.2 x).2
    simp only [nVELP_run]
    omega
  · obtain ⟨τ, rfl, hi, hq, hs⟩ := hσ
    refine ⟨AL.take n τ, htk τ n hi, hinvt n τ hi, hqt n τ hi hq, ?_⟩
    have := hszt n τ hi
    rw [Nat.mul_succ]
    omega
  · obtain ⟨τ, rfl, hi, hq, hs⟩ := hσ
    refine ⟨AL.drop n τ, hdr τ n hi, hinvd n τ hi, hqd n τ hi hq, ?_⟩
    have := hszd n τ hi
    rw [Nat.mul_succ]
    omega
  · obtain ⟨τ, rfl, hi, hq, hs⟩ := ha
    refine ⟨τ, rfl, hi, hq, ?_⟩
    have : Kn * k ≤ Kn * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · refine ⟨by rw [probeBlockPL_run], ?_, ?_⟩
    · rw [probeBlockPL_run]
      dsimp only
      have h1 := sum_wordInd_le (sliceAt e.1.1.1 e.1.1.2 p)
      have h2 := sliceAt_length_le e.1.1.1 e.1.1.2 p
      have h3 := length_le_listBitEncodingSize ctokenBits e.1.1.1
      have h4 := envLToks_size_le (LB := LB) e
      have h5 := natSize_le_self ((sliceAt e.1.1.1 e.1.1.2 p).map wordInd).sum
      omega
    · have hw := pcWt_le_size (PT := PT) (LB := LB)
        ((probeBlockPL T LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run (e, (0, p, yv, off, s, σ))).1
      have hout := hLp (e, (0, p, yv, off, s, σ))
      have hfr' := frOKL_size_le hTB hfr
      have hmono : pfrBL R H (F (B0 + Kn * k)) N (N + k) (N + k) ≤
          pfrBL R H (F (B0 + Kn * kmax)) N (N + kmax) (N + kmax) := by
        unfold pfrBL
        have : F (B0 + Kn * k) ≤ F (B0 + Kn * kmax) := hF (by have := Nat.mul_le_mul_left Kn hk; omega)
        omega
      have hin : (IXF).size (e, (0, p, yv, off, s, σ)) ≤
          2 * (wenvLBits T LB Gl R₀ H d).size e + 1 + pfrBL R H (F (B0 + Kn * kmax)) N (N + kmax) (N + kmax) := by
        rw [show (IXF).size (e, (0, p, yv, off, s, σ)) = 2 * (wenvLBits T LB Gl R₀ H d).size e + 1 +
          (wgFrBits (liftStBits R H) eSt).size (0, p, yv, off, s, σ) from prodBitEncoding_size _ _ _]
        omega
      have hpow : CL * ((IXF).size (e, (0, p, yv, off, s, σ)) + 1) ^ eL ≤
          CL * (2 * (wenvLBits T LB Gl R₀ H d).size e + 1 +
            pfrBL R H (F (B0 + Kn * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL := by
        gcongr
      rw [prodBitEncoding_size] at hout
      omega

end CapL

end SymPlGH.Evaluation.Odd.Record.EvenProg

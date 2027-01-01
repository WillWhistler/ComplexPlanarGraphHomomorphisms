module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoLabels
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearch

/-!
# The chain of a letter of a leaf as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The chain of the letter `k` of a leaf (`islLeafChain`) is fixed by its data (`islLeafData`): the variable of its start
and the two bands it runs along (`islLeafChain_eq`). The partner of a letter along a band (`bandTlPartner`), the
variable of a letter of a reader (`varAt`) and the data of the chain are programs on the context of the step test and
the letters of the readers of the expression (`bandTlPartnerP`, `varAtLP`, `islLeafDataP`, with their `_run` lemmas).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run notP notP_run)

/-! ## The data of the chain of a letter of a leaf -/

section Data

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

/-- **The data of the chain of the letter `k` of a leaf** at the leaf `o` on the source `s`: the variable of its start,
the band from the letter of the reader of the decoder and the band to the source letter of the leaf. -/
def islLeafData (c : CExpr R₀.signature) (o : ℕ) (s : ℕ × Bool) (k : ℕ) : Option (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :=
  (bandTlPartner ws c (o, tableCont ws s (portWordAt ws s).length k)).bind fun b₁ =>
    (bandTlPartner ws c b₁.1).bind fun b₂ => (varAt c b₂.1).map fun v => (v, b₂.2, b₁.2)

/-- **The chain of a letter of a leaf from its data.** -/
theorem islLeafChain_eq (c : CExpr R₀.signature) (o : ℕ) (s : ℕ × Bool) (k : ℕ) :
    islLeafChain ws c o s k = (islLeafData ws c o s k).map fun dt =>
      (dt.1, [(some (FlowStep.band dt.2.1.1 dt.2.1.2), true), (some (FlowStep.band dt.2.2.1 dt.2.2.2), true),
        (some (FlowStep.cross o k), true)]) := by
  unfold islLeafChain islLeafData
  cases bandTlPartner ws c (o, tableCont ws s (portWordAt ws s).length k) with
  | none => rfl
  | some b₁ =>
      simp only [Option.bind_some]
      cases bandTlPartner ws c b₁.1 with
      | none => rfl
      | some b₂ =>
          simp only [Option.bind_some]
          cases varAt c b₂.1 <;> rfl

end Data

/-! ## The programs -/

section Prog

variable {Y : Type} {eY : BitEncoding Y} (sx : Program Y SCtx eY sCtxB)
  (vl : Program Y (List ((ℕ × ℕ) × ℕ)) eY (listBitEncoding (prodBitEncoding NNB NB)))

/-- The encoding of a band partner: the letter, the composite and the place. -/
abbrev PTB : BitEncoding ((ℕ × ℕ) × ℕ × ℕ) := prodBitEncoding NNB (prodBitEncoding NB NB)

/-- The encoding of the data of a chain of a letter of a leaf. -/
abbrev LDB : BitEncoding (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) := prodBitEncoding NB (prodBitEncoding NNB NNB)

/-- **The partner of a letter along a band** (`bandTlPartner`), as a program. -/
def bandTlPartnerP (x : Program Y (ℕ × ℕ) eY NNB) : Program Y (Option ((ℕ × ℕ) × ℕ × ℕ)) eY (optionBitEncoding PTB) :=
  let e : Program (((ℕ × ℕ) × ℕ × ℕ × Bool) × Y) ((ℕ × ℕ) × ℕ × ℕ × Bool) _ BNB := entProgram BNB
  let d : Program (((ℕ × ℕ) × ℕ × ℕ × Bool) × Y) Bool _ BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NNB _).comp e))
  obindProgram (findP (bandNbrsCP (x.fanout sx)) (notP d) ((0, 0), 0, 0, false)) ((0, 0), 0, 0, false)
    ((optionSome PTB).comp (((projectFirst NNB _).comp e).fanout
      (((projectFirst NB _).comp ((projectSecond NNB _).comp e)).fanout
        ((projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NNB _).comp e))))))

theorem bandTlPartnerP_run {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
    (c : CExpr R₀.signature) (x : Program Y (ℕ × ℕ) eY NNB) (y : Y) (hsx : sx.run y = sctxOf ws c) :
    (bandTlPartnerP sx x).run y = bandTlPartner ws c (x.run y) := by
  simp only [bandTlPartnerP, obindProgram_run, findP_run, bandNbrsCP_run, Program.fanout_run, hsx, sctxOf,
    bandNbrsC_spec, bandTlPartner, notP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run]
  cases (bandNbrs ws c 0 0 (x.run y)).find? (fun e => !e.2.2.2) <;> rfl

/-- **The variable carried by a letter of a reader** (`varAt`), as a program. -/
def varAtLP (x : Program Y (ℕ × ℕ) eY NNB) : Program Y (Option ℕ) eY (optionBitEncoding NB) :=
  let e : Program (((ℕ × ℕ) × ℕ) × Y) ((ℕ × ℕ) × ℕ) _ (prodBitEncoding NNB NB) := entProgram _
  obindProgram (findP vl (eqPairP ((projectFirst NNB NB).comp e) (inProgram x)) ((0, 0), 0)) ((0, 0), 0)
    ((optionSome NB).comp ((projectSecond NNB NB).comp e))

theorem varAtLP_run {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
    (c : CExpr R₀.signature) (x : Program Y (ℕ × ℕ) eY NNB) (y : Y) (hvl : vl.run y = varLetters c 0 0) :
    (varAtLP vl x).run y = varAt c (x.run y) := by
  simp only [varAtLP, obindProgram_run, findP_run, hvl, eqPairP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    entProgram_run, inProgram_run, varAt, beq_pair]
  have hb : ∀ o : Option ((ℕ × ℕ) × ℕ), (o.bind fun a => (optionSome NB).run a.2) = o.map Prod.snd := by
    intro o; cases o <;> rfl
  rw [hb]
  congr

/-- **The data of the chain of a letter of a leaf** (`islLeafData`), as a program on the leaf, its source and the
letter. -/
def islLeafDataP (o : Program Y ℕ eY NB) (s : Program Y (ℕ × Bool) eY PB) (k : Program Y ℕ eY NB) :
    Program Y (Option (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) eY (optionBitEncoding LDB) :=
  let ws : Program Y WordProgram eY programBits := (projectFirst programBits _).comp sx
  let lens : Program Y (List ℕ) eY LNB := (projectFirst LNB _).comp ((projectSecond programBits _).comp sx)
  let m := getDP ((projectFirst NB BB).comp s) lens 0
  let x₀ : Program Y (ℕ × ℕ) eY NNB := o.fanout (tableContCP ws lens s m k)
  let b₁ : Program (((ℕ × ℕ) × ℕ × ℕ) × Y) ((ℕ × ℕ) × ℕ × ℕ) _ PTB := entProgram PTB
  let b₂ : Program (((ℕ × ℕ) × ℕ × ℕ) × (((ℕ × ℕ) × ℕ × ℕ) × Y)) ((ℕ × ℕ) × ℕ × ℕ) _ PTB := entProgram PTB
  let v : Program (ℕ × (((ℕ × ℕ) × ℕ × ℕ) × (((ℕ × ℕ) × ℕ × ℕ) × Y))) ℕ _ NB := entProgram NB
  let b₂' := b₂.comp (projectSecond NB _)
  let b₁' := b₁.comp ((projectSecond PTB _).comp (projectSecond NB _))
  obindProgram (bandTlPartnerP sx x₀) ((0, 0), 0, 0)
    (obindProgram (bandTlPartnerP (inProgram sx) ((projectFirst NNB _).comp b₁)) ((0, 0), 0, 0)
      (obindProgram (varAtLP (inProgram (inProgram vl)) ((projectFirst NNB _).comp b₂)) 0
        ((optionSome LDB).comp (v.fanout (((projectSecond NNB _).comp b₂').fanout ((projectSecond NNB _).comp b₁'))))))

theorem islLeafDataP_run {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
    (c : CExpr R₀.signature) (o : Program Y ℕ eY NB) (s : Program Y (ℕ × Bool) eY PB) (k : Program Y ℕ eY NB) (y : Y)
    (hsx : sx.run y = sctxOf ws c) (hvl : vl.run y = varLetters c 0 0) :
    (islLeafDataP sx vl o s k).run y = islLeafData ws c (o.run y) (s.run y) (k.run y) := by
  unfold islLeafDataP islLeafData
  rw [obindProgram_run, bandTlPartnerP_run sx ws c _ y hsx]
  have hx : (o.fanout (tableContCP ((projectFirst programBits _).comp sx)
      ((projectFirst LNB _).comp ((projectSecond programBits _).comp sx))
      s (getDP ((projectFirst NB BB).comp s) ((projectFirst LNB _).comp ((projectSecond programBits _).comp sx)) 0)
      k)).run y = (o.run y, tableCont ws (s.run y) (portWordAt ws (s.run y)).length (k.run y)) := by
    simp only [Program.fanout_run, tableContCP_run, Program.comp_run, projectFirst_run, projectSecond_run,
      getDP_run, hsx, sctxOf, tableCont_eq, lenPortV]
  rw [hx]
  cases bandTlPartner ws c (o.run y, tableCont ws (s.run y) (portWordAt ws (s.run y)).length (k.run y)) with
  | none => rfl
  | some b₁ =>
      simp only [Option.bind_some]
      rw [obindProgram_run, bandTlPartnerP_run (inProgram sx) ws c _ (b₁, y) (by simpa using hsx)]
      simp only [Program.comp_run, projectFirst_run, entProgram_run]
      cases bandTlPartner ws c b₁.1 with
      | none => rfl
      | some b₂ =>
          simp only [Option.bind_some]
          rw [obindProgram_run, varAtLP_run (inProgram (inProgram vl)) c _ (b₂, b₁, y) (by simpa using hvl)]
          simp only [Program.comp_run, projectFirst_run, entProgram_run]
          cases varAt c b₂.1 <;> rfl

end Prog

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeStep
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeafOK

/-!
# The island hook as a program

Lemma 14.37 (the column `u_c` at an outer column `c` is computed with one ledger; the island coefficient is
`d_Q^(-1/2) x_(i_0) Λ_N(w)`). At the end of an island core
the walk of the row evaluator holds the frame of the core and its output selected word. The hook reads the selected
letter of the input of the core (`islandSelP`), runs the probe walk on the core from the visit of its root at the twist
`1` with the output selected word (`probeFoldP`), and reads the column of the probe evaluator off the result at every
outer column (`islandHookP`):

* the data at the tokens are those of the row evaluator, the cut of a tensor product at the length of the output word
  of its first arm (`oLP`), and the composites walked are the local maps and the word subdivisions (`probeLayout_env`);
* the blocks read the entry of a local map, the stored values of a word subdivision and the column of a leaf from three
  programs, and the identities around the child of a subdivision give nothing (`probeBlockP`, `probeLeaves_env`).

Where every state of the fold fits its cap, the program gives the island hook (`islandHookP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion OExpr DecoProgram eraseDecorated portWordAt)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The word nodes of a token -/

section Words

variable {n : ℕ} {S : CouponSignature n}

/-- Whether a token is a word node: a table entry, an identity, a cup or a cap. -/
def wordInd (t : CToken) : ℕ := if 2 ≤ t.1 ∧ t.1 ≤ 5 then 1 else 0

/-- **The number of word nodes of a subterm is the number of its word tokens.** -/
theorem nWord_tokens : ∀ s : CExpr S, nWord s = (s.tokens.map wordInd).sum
  | .occ _ => by simp [nWord, CExpr.tokens, wordInd]
  | .read _ => by simp [nWord, CExpr.tokens, wordInd]
  | .table _ _ _ => by simp [nWord, CExpr.tokens, wordInd]
  | .identity _ => by simp [nWord, CExpr.tokens, wordInd]
  | .cup _ => by simp [nWord, CExpr.tokens, wordInd]
  | .cap _ => by simp [nWord, CExpr.tokens, wordInd]
  | .select ls => by
      have h : (ls.map SymPlGH.Record.Direct.CExpr.letterTok).map wordInd = ls.map fun _ => 0 := by
        simp [Function.comp_def, wordInd]
      simp only [nWord, CExpr.tokens, List.map_cons, List.sum_cons, h]
      simp [wordInd]
  | .comp f g => by
      rw [nWord, nWord_tokens f, nWord_tokens g]
      simp [CExpr.tokens, wordInd]
  | .tensor f g => by
      rw [nWord, nWord_tokens f, nWord_tokens g]
      simp [CExpr.tokens, wordInd]

/-- Whether a token is a word node, as a program. -/
def wordIndProgram : Program CToken ℕ ctokenBits NB :=
  ifProgram (andBP (leP (constant _ NB 2) (projectFirst _ _)) (leP (projectFirst _ _) (constant _ NB 5)))
    (constant _ NB 1) (constant _ NB 0)

/-- The word indicator program computes the word indicator of a token. -/
@[simp] theorem wordIndProgram_run (t : CToken) : wordIndProgram.run t = wordInd t := by
  unfold wordIndProgram wordInd
  by_cases h : 2 ≤ t.1 ∧ t.1 ≤ 5
  · simp [h.1, h.2]
  · rcases not_and_or.mp h with h' | h'
    · simp [h']
    · simp [h']

end Words

/-! ## The blocks of the probe walk -/

section Block

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (PT : ProbeTables M hsize Λ val)

local notation "LI" => LIn T Gl d
local notation "LX" => linBits T LB Gl d

/-- The tokens of the subterm at the token of the frame. -/
def lSliceProgram : Program LI (List CToken) LX (listBitEncoding ctokenBits) :=
  let st := rStart T LB Gl d (lRec T LB Gl d (lProgram T LB Gl d))
  (takeFramedList _).comp ((subP (addP (lProgram T LB Gl d) (constant _ NB 1)) st).fanout
    ((dropVariableFramedList _).comp (st.fanout (lToks T LB Gl d))))

/-- The slice program returns the slice of the tokens at the position. -/
theorem lSliceProgram_run (x : LI) : (lSliceProgram T LB Gl d).run x = sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1 := by
  simp [lSliceProgram, sliceAt]

/-- The number of word nodes of the subterm at the token of the frame. -/
def lWordsProgram : Program LI ℕ LX NB := naturalListSum.comp ((mapFramedList wordIndProgram).comp (lSliceProgram T LB Gl d))

/-- The words program returns the word indicators of the slice. -/
theorem lWordsProgram_run (x : LI) :
    (lWordsProgram T LB Gl d).run x = ((sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1).map wordInd).sum := by
  have h : wordIndProgram.run = wordInd := funext wordIndProgram_run
  simp [lWordsProgram, lSliceProgram_run, h]

variable (locHP : Program (LIn T Gl d) PT.LEntry (linBits T LB Gl d) (plBits PT LB))
  (leafHP : Program (LIn T Gl d) (Fin M.blocks → PT.Entry) (linBits T LB Gl d) (pcolBits PT LB))
  (stripVP : Program (LIn T Gl d) (Fin M.blocks → StripVal PT) (linBits T LB Gl d) (svColBits PT LB))
  (locLP stripLP : Program ℕ Bool NB BB)

/-- The kind of the block at the frame: an identity (`3`), a local map (`1`), a word subdivision (`2`) or a leaf
(`0`). -/
def blockKind (tk : CToken) (loc strip : Bool) : ℕ :=
  if tk.1 = 3 then 3 else if tk.1 = 2 ∧ loc = true then 1 else if tk.1 = 2 ∧ strip = true then 2 else 0

/-- **The column of the block at the frame**: nothing at an identity, the entry of a local map, the stored values of a
word subdivision, the column of a leaf. -/
def blockCol (k : ℕ) (a : PT.LEntry) (v : Fin M.blocks → StripVal PT) (x : Fin M.blocks → PT.Entry) : PC PT :=
  if k = 3 then .pass else if k = 1 then .loc a else if k = 2 then .strip v else .col x

end Block

/-! ## The probe walk on the environment -/

section Walk

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (PT : ProbeTables M hsize Λ val)
  (locHP : Program (LIn T Gl d) PT.LEntry (linBits T LB Gl d) (plBits PT LB))
  (leafHP : Program (LIn T Gl d) (Fin M.blocks → PT.Entry) (linBits T LB Gl d) (pcolBits PT LB))
  (stripVP : Program (LIn T Gl d) (Fin M.blocks → StripVal PT) (linBits T LB Gl d) (svColBits PT LB))
  (locLP stripLP : Program ℕ Bool NB BB)
  (blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)

end Walk

/-! ## The data and blocks of the probe walk on the environment -/

section Env

/-- **The composites read as one block by the probe walk**: neither a local map nor a word subdivision. -/
def probeBlk (isLocal isStripP : CExpr R.signature → Bool) : CExpr R.signature → Bool
  | .comp f g => !(isLocal f || isStripP (.comp f g))
  | _ => false

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ} {code : R.Perms ↪ Fin d}
  {y : List (Fin d)} {c : CExpr R.signature} {P : DecoProgram} {D : DecoReading R} {lens : List ℕ}
  {vals : List R.Perms} {Ks : ℕ} {env : WEnv T Gl d}

/-- A local composite has a closing or local first arm. -/
theorem isLocalC_shape {closeL localL : ℕ → Bool} {f : CExpr R.signature} (hl : isLocalC closeL localL f = true) :
    ∃ l s t, f = .table l s t ∧ (closeL l || localL l) = true := by
  cases f with
  | table l s t => exact ⟨l, s, t, rfl, hl⟩
  | _ => exact absurd hl (by simp [isLocalC])

/-- A strip composite has the shape of a strip. -/
theorem isStripC_shape {stripL : ℕ → Bool} {f g : CExpr R.signature} (hs : isStripC stripL (.comp f g) = true) :
    ∃ l s t w₁ C w₂, f = .table l s t ∧ g = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧ stripL l = true := by
  unfold isStripC at hs
  split at hs
  · rename_i l s t w₁ C w₂ he
    cases he
    exact ⟨l, s, t, w₁, C, w₂, rfl, rfl, hs⟩
  · exact absurd hs (by simp)

variable (T LB Gl d) (PT : ProbeTables M hsize Λ val)
  (locHP : Program (LIn T Gl d) PT.LEntry (linBits T LB Gl d) (plBits PT LB))
  (leafHP : Program (LIn T Gl d) (Fin M.blocks → PT.Entry) (linBits T LB Gl d) (pcolBits PT LB))
  (stripVP : Program (LIn T Gl d) (Fin M.blocks → StripVal PT) (linBits T LB Gl d) (svColBits PT LB))
  (locLP stripLP : Program ℕ Bool NB BB)

variable {PT} {closeL localL stripL leafL : ℕ → Bool}
  {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → PT.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → (decoAlg P D).Sel → Fin M.blocks → (Fin M.blocks → PT.Entry) → PT.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → (decoAlg P D).Sel → Fin M.blocks → PT.Entry}

end Env

/-! ## The program of the island hook -/

section Island

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (PT : ProbeTables M hsize Λ val) (Rd : ReadTables PT T)
  (locHP : Program (LIn T Gl d) PT.LEntry (linBits T LB Gl d) (plBits PT LB))
  (leafHP : Program (LIn T Gl d) (Fin M.blocks → PT.Entry) (linBits T LB Gl d) (pcolBits PT LB))
  (stripVP : Program (LIn T Gl d) (Fin M.blocks → StripVal PT) (linBits T LB Gl d) (svColBits PT LB))
  (locLP stripLP : Program ℕ Bool NB BB)
  (blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (Cp ep : ℕ)

local notation "II" => WEnv T Gl d × (WFr R × List (Tok R))
local notation "IX" => prodBitEncoding (wenvBits T LB Gl d) (prodBitEncoding (wfrBits R) (termBits R))

/-- The environment of an island input. -/
def iEnvProgram : Program II (WEnv T Gl d) IX (wenvBits T LB Gl d) := projectFirst _ _
/-- The token of the frame of an island input. -/
def iPosProgram : Program II ℕ IX NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
  (projectSecond _ _)))
/-- The variable offset of the frame of an island input. -/
def iYvProgram : Program II ℕ IX NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
  ((projectFirst _ _).comp (projectSecond _ _))))
/-- The turn offset of the frame of an island input. -/
def iOffProgram : Program II ℕ IX NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
  ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))))
/-- The input term of the frame of an island input. -/
def iSigProgram : Program II (List (Tok R)) IX (termBits R) := (projectSecond _ _).comp ((projectSecond _ _).comp
  ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
    (projectSecond _ _))))))
/-- The output term of an island input. -/
def iSvProgram : Program II (List (Tok R)) IX (termBits R) := (projectSecond _ _).comp (projectSecond _ _)

/-- The environment field program of an island input returns its environment component. -/
@[simp] theorem iEnvProgram_run (x : II) : (iEnvProgram T LB Gl d).run x = x.1 := rfl
/-- The position field program of an island input returns its position component. -/
@[simp] theorem iPosProgram_run (x : II) : (iPosProgram T LB Gl d).run x = x.2.1.2.1 := rfl
/-- The tuple field program of an island input returns its tuple component. -/
@[simp] theorem iYvProgram_run (x : II) : (iYvProgram T LB Gl d).run x = x.2.1.2.2.1 := rfl
/-- The offset field program of an island input returns its offset component. -/
@[simp] theorem iOffProgram_run (x : II) : (iOffProgram T LB Gl d).run x = x.2.1.2.2.2.1 := rfl
/-- The signature field program of an island input returns its signature component. -/
@[simp] theorem iSigProgram_run (x : II) : (iSigProgram T LB Gl d).run x = x.2.1.2.2.2.2.2 := rfl
/-- The stored value field program of an island input returns its stored value component. -/
@[simp] theorem iSvProgram_run (x : II) : (iSvProgram T LB Gl d).run x = x.2.2 := rfl

/-- **The initial state of the probe walk**: the visit of the root of the core at the twist `1` with the output
selected word, no results. -/
def probeStartProgram : Program II (GSt R (PC PT)) IX (gstBits R (PC PT) (pcBits PT LB)) :=
  (singleProgram ((constant _ NB 0).fanout ((iPosProgram T LB Gl d).fanout ((iYvProgram T LB Gl d).fanout ((iOffProgram T LB Gl d).fanout
    ((constant _ permsBits 1).fanout (iSvProgram T LB Gl d))))))).fanout (constant _ _ [])

/-- The start program of the probe walk returns its initial frame. -/
@[simp] theorem probeStartProgram_run (x : II) :
    (probeStartProgram T LB Gl d PT).run x = ([(0, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, 1, x.2.2)], []) := by
  simp [probeStartProgram]

end Island

/-! ## The program gives the island hook -/

section Hook

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ} {PT : ProbeTables M hsize Λ val}
  {Rd : ReadTables PT T} {code : R.Perms ↪ Fin d} {y : List (Fin d)} {c : CExpr R.signature} {P : DecoProgram}
  {D : DecoReading R} {lens : List ℕ} {vals : List R.Perms} {Ks : ℕ} {env : WEnv T Gl d}
  {closeL localL stripL leafL : ℕ → Bool}
  {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → PT.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → (decoAlg P D).Sel → Fin M.blocks → (Fin M.blocks → PT.Entry) → PT.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → (decoAlg P D).Sel → Fin M.blocks → PT.Entry}
  {locHP : Program (LIn T Gl d) PT.LEntry (linBits T LB Gl d) (plBits PT LB)}
  {leafHP : Program (LIn T Gl d) (Fin M.blocks → PT.Entry) (linBits T LB Gl d) (pcolBits PT LB)}
  {stripVP : Program (LIn T Gl d) (Fin M.blocks → StripVal PT) (linBits T LB Gl d) (svColBits PT LB)}
  {locLP stripLP : Program ℕ Bool NB BB} {blkTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB}
  {Cp ep : ℕ}

end Hook

end SymPlGH.Evaluation.Odd.Record.EvenProg

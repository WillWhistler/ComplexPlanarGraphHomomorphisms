module

public import SymPlGH.Paper.Section14PlusHidTurnMapD
public import SymPlGH.Paper.Section14PlusHidKappaP

/-!
# The pair indices of the variables of the disc of the root as a program (Lemma 14.36)

At a variable `w` of the closed text `D` of the disc of the root read off the variable `v` of the closed text `T` of
the expansion through the keys (`B.κ = keyVarMap` at the keys of `T` and of `D`), the pair index `plusHidTau` is the
odd index `2 v + 1`. The program `plusVarTauP` prints it from the tokens of the keys of `D` (`kD`) and the variable
of `T` with the same key (`kappaP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB TB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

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
/-- The programs of the catalogue. -/
local notation "𝐂𝐏" => concreteCataloguePrograms X
/-- The programs of the kit. -/
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
/-- The input of the program of the pair indices: an input and a variable. -/
local notation "𝐈𝐂" => prodBitEncoding (InputBits D) NB
/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" => Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r

variable (kD : Program (Input D) (List CToken) (InputBits D) TB)

/-- **The variable of the expansion read at a variable of the disc**, as a program on the input and the variable. -/
def plusHidKappaVP : Program (Input D × ℕ) (Option ℕ) (𝐈𝐂) (optionBitEncoding NB) :=
  kappaP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 ((plusRecP X S).comp (projectFirst (InputBits D) NB)) (kD.comp (projectFirst (InputBits D) NB))
    (projectSecond (InputBits D) NB)

/-- **The pair index of a variable of the disc**, as a program: `2 v + 1` at the variable `v` of the expansion read
there. -/
def plusVarTauP : Program (Input D × ℕ) ℕ (𝐈𝐂) NB :=
  addP (addP ((optionGetD NB 0).comp (plusHidKappaVP X S kD)) ((optionGetD NB 0).comp (plusHidKappaVP X S kD)))
    (natProgram 1)

theorem plusVarTauP_run (y : Input D × ℕ) :
    (plusVarTauP X S kD).run y = 2 * ((plusHidKappaVP X S kD).run y).getD 0 + 1 := by
  simp only [plusVarTauP, addP_run, Program.comp_run, optionGetD_run, natProgram_run]
  omega

/-- **The program prints the pair index of every variable of the disc read off a variable of the expansion** (`2 v + 1`,
`plusHidTau` at the variable, whatever the turn indices), at an outcome of the run, when `kD` prints the tokens of the
keys of `D`, the bridge reads the variables through the keys, and the keys of the expansion name its variables. -/
theorem plusVarTauP_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE) (keysD : List PlusVarKey)
    (hD : kD.run x = keysD.map keyTok) (hκ : ∀ w, B.κ w = keyVarMap (psT := t.ps) (𝐤𝐓) keysD w)
    (hlen : (𝐤𝐓).length = t.ps.length) (f : ℕ → ℕ) (w : Fin tD.ps.length) {v : Fin t.ps.length}
    (hv : B.κ w = some v) :
    (plusVarTauP X S kD).run (x, w) = 2 * (v : ℕ) + 1 ∧
      plusTurnTau X B f (tD.ps.get w) = some ((plusVarTauP X S kD).run (x, w)) := by
  obtain ⟨hcl, -, -, -, hinv, -⟩ := S.pieces.outcome_spec h
  have hbelow := below_nodup_outcome X Cp.tagPeriod hinv hcl
  have hk := kappaP_run 𝐂 𝐊 𝐂𝐏 𝐊𝐏 ((plusRecP X S).comp (projectFirst (InputBits D) NB))
    (kD.comp (projectFirst (InputBits D) NB)) (projectSecond (InputBits D) NB) (psT := t.ps) keysD (x, (w : ℕ))
    (by rw [Program.comp_run, projectFirst_run, plusRecP_run X S h]) hinv hbelow hlen
    (by rw [Program.comp_run, projectFirst_run, hD]) w (by rw [projectSecond_run])
  have hrun : (plusVarTauP X S kD).run (x, w) = 2 * (v : ℕ) + 1 := by
    rw [plusVarTauP_run]
    unfold plusHidKappaVP
    rw [hk, ← hκ w, hv]
    rfl
  refine ⟨hrun, ?_⟩
  unfold plusTurnTau
  refine (plusHidTau_var B _ w).trans ?_
  rw [hv, hrun]
  rfl

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusC1KeyP

/-!
# The numbers of the key with names of an entry of Rule 1 read by the decoder, as programs (proof of Lemma 14.36)

The decoder of the names (`c1Q1NameDec`) reads the number `nA` of the atoms of the key, the number `nN` of its names,
and the places `P0` of the first further variable and `P1` of the first variable at a start in the name component of
`c1KeyT` (after the even and the odd pair indices of the legs, and after the further variables). They are programs
(`c1NAP`, `c1P0P`, `c1P1P`, `c1NNP`), with `c1NNP` printing the length of the name component (`c1NNP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run filterWithProgram filterWithProgram_run
  entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run isNatProgram isNatProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable {I : Type} {eI : BitEncoding I}
  (q1P : Program I (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) eI (listBitEncoding (prodBitEncoding OccB NB)))
  (tiP jsP : Program I (List ℕ) eI (listBitEncoding NB))

/-- The number of the atoms of the key, as a program. -/
def c1NAP : Program I ℕ eI NB := lengthProgram (c1Q1AtomsP X q1P)

theorem c1NAP_run (y : I) : (c1NAP X q1P).run y = (c1Q1Atoms X (q1P.run y)).length := by
  simp [c1NAP, c1Q1AtomsP_run]

/-- The place of the first further variable in the name component: the even and the odd pair indices of the legs. -/
def c1P0P : Program I ℕ eI NB :=
  addP (lengthProgram (filterWithProgram tiP (isNatProgram (c1Mod2P (entProgram NB)) 0)))
    (lengthProgram (filterWithProgram tiP (isNatProgram (c1Mod2P (entProgram NB)) 1)))

theorem c1P0P_run (y : I) : (c1P0P tiP).run y =
    ((tiP.run y).filter fun i => i % 2 == 0).length + ((tiP.run y).filter fun i => i % 2 == 1).length := by
  simp only [c1P0P, addP_run, lengthProgram_run, filterWithProgram_run, isNatProgram_run, c1Mod2P_run,
    entProgram_run]
  congr 2 <;> (apply List.filter_congr; intro i _; simp)

/-- The place of the first variable at a start in the name component. -/
def c1P1P : Program I ℕ eI NB := addP (c1P0P tiP) (lengthProgram jsP)

theorem c1P1P_run (y : I) : (c1P1P tiP jsP).run y = (c1P0P tiP).run y + (jsP.run y).length := by
  simp [c1P1P]

/-- The number of the names of the key, as a program. -/
def c1NNP : Program I ℕ eI NB := addP (c1P1P tiP jsP) (lengthProgram q1P)

/-- **The program prints the length of the name component of the key with names.** -/
theorem c1NNP_run (y : I) : (c1NNP q1P tiP jsP).run y =
    (c1KeyT X (c1Q1Atoms X (q1P.run y)) (tiP.run y) (jsP.run y ++ (q1P.run y).map Prod.snd)).2.length := by
  simp only [c1NNP, addP_run, c1P1P_run, c1P0P_run, lengthProgram_run, c1KeyT, List.length_append, List.length_map]
  omega

end SymPlGH.Paper.Section14Record

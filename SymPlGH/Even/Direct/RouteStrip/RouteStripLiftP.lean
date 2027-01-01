module

public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKey
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The lift of the typed copy of a node as a program

See Lemma 14.36 (the word tables of the nodes, read at the keys of the typed tables), at the typed datum of
Lemma 13.25 with the keys of Lemma 14.37.

The lift of the typed copy of a node `(j, b)` read at a right lift `ρ` (`stripLift`) is `ρ` in the orientation `false`
and `ρ` moved back over the permutation of the word of the node in the orientation `true`. As a program it reads the
permutation of the word off the table of the permutations of the words of the nodes (`stripLiftTP`,
`stripLiftTP_run`); at a table of the permutations of the words of a program it is `stripLift`
(`stripLiftTP_run_eq`), and at the route the table is that of the program of the context (`routeStripLiftProgram`,
`routeStripLiftProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Generic

variable {H : Type} [Group H] [Fintype H] {I : Type} {eI : BitEncoding I}
  (tabP : Program I (List (H × H)) eI (liftTableBits H))
  (jbP : Program I (ℕ × Bool) eI (prodBitEncoding NB BB)) (ρP : Program I H eI (liftBits H))

/-- **The lift of the typed copy of a node, as a program**: at the node `jb` read by `jbP` and the right lift read by
`ρP`, the right lift in the orientation `false`, and the right lift moved back over the permutation of the word of the
node, read off the table `tabP`, in the orientation `true`. -/
def stripLiftTP : Program I H eI (liftBits H) :=
  ifProgram ((projectSecond _ _).comp jbP)
    ((mulHProgram (H := H)).comp (((ofFiniteDomain (liftBits H) (liftBits H) fun h : H => h⁻¹).comp
      ((projectFirst _ _).comp (EvenProg.getDP ((projectFirst _ _).comp jbP) tabP (1, 1)))).fanout ρP))
    ρP

/-- Running the strip lift program multiplies by the inverse table lift when the subdivision flag is
set. -/
theorem stripLiftTP_run (i : I) :
    (stripLiftTP tabP jbP ρP).run i =
      if (jbP.run i).2 then (((tabP.run i).getD (jbP.run i).1 (1, 1)).1)⁻¹ * ρP.run i else ρP.run i := by
  simp only [stripLiftTP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.getDP_run, mulHProgram_run, ofFiniteDomain_run]

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (T : LiftedLetters RT R₀.letters H)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **At a table of the permutations of the words of a program the program reads `stripLift`.** -/
theorem stripLiftTP_run_eq (i : I)
    (htab : ∀ j, ((tabP.run i).getD j (1, 1)).1 = wordPerm T.σ (tabNodeLetters lo P j)) :
    (stripLiftTP tabP jbP ρP).run i = stripLift T lo P (jbP.run i).1 (jbP.run i).2 (ρP.run i) := by
  rw [stripLiftTP_run, htab]
  rfl

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open scoped Notation.𝔗 Notation.𝔛

variable {Ctx : Type} {bits : BitEncoding Ctx} (PP : Program Ctx DecoProgram bits decoProgramBits)
  {I : Type} {eI : BitEncoding I} (ctxP : Program I Ctx eI bits)
  (jbP : Program I (ℕ × Bool) eI (prodBitEncoding NB BB))
  (ρP : Program I (Equiv.Perm (ClassVariant D DL DR C)) eI (liftBits (Equiv.Perm (ClassVariant D DL DR C))))

/-- **The lift of the typed copy of a node at the route, as a program**: at the table of the permutations of the words
of the program of the context read by `ctxP`. -/
abbrev routeStripLiftProgram : Program I (Equiv.Perm (ClassVariant D DL DR C)) eI
    (liftBits (Equiv.Perm (ClassVariant D DL DR C))) :=
  stripLiftTP ((routeWordWPT X PP).comp ctxP) jbP ρP

/-- **The program reads the lift of the typed copy of the node** (`stripLift` at the program of the context). -/
theorem routeStripLiftProgram_run (i : I) (x : Ctx) (hctx : ctxP.run i = x) :
    (routeStripLiftProgram X PP ctxP jbP ρP).run i =
      stripLift 𝔗 (𝔛).letterOf (PP.run x) (jbP.run i).1 (jbP.run i).2 (ρP.run i) := by
  refine stripLiftTP_run_eq _ jbP ρP 𝔗 (𝔛).letterOf (PP.run x) i fun j => ?_
  rw [Program.comp_run, hctx]
  exact routeWordWPT_getD X PP x j

end Route

end SymPlGH.Record.Direct

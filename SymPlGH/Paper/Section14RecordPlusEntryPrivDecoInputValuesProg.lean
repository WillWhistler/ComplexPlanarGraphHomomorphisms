module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsBase
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsPrinter

/-!
# The values and twists of the decorations with the input references as programs (Section 14.10, Lemma 14.37)

From a printer of an expression with its decorated program `P`, a program of the values of the decorations of `P`
(of length `|P|`) and programs of the values of the two decorations of an input reference in the context of a word
node, the values `vz` and the twists of the decorations of `P` followed by the input nodes are programs
(`inputsVzP`, `inputsTwP`, with `inputsVzP_run`, `inputsTwP_run`): the left and the right parts of `inVals`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run permsBits)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {G : Type} [Group G]
  [Fintype G] [DecidableEq G] [Fintype RT.Perms] [DecidableEq RT.Perms] {act : G →* MulAut RT.Perms}
  {Ctx : Type} {cb : BitEncoding Ctx} {d : ℕ}
  (edP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))
  (trL : ℕ)

/-- The input with a tuple. -/
local notation "ZB" => prodBitEncoding cb (listBitEncoding (finBitEncoding d))

/-- **The values of the decorations with the input nodes**, as a program on the input with a tuple. -/
def inputsValsP (valsProgram : Program (Ctx × List (Fin d)) (List (RT.Perms ⋊[act] G)) ZB
      (listBitEncoding (valB (RT.Perms ⋊[act] G))))
    (vYP vMP : Program (EX (Ctx × List (Fin d))) (RT.Perms ⋊[act] G) (EXB ZB) (valB (RT.Perms ⋊[act] G))) :
    Program (Ctx × List (Fin d)) (List (RT.Perms ⋊[act] G)) ZB (listBitEncoding (valB (RT.Perms ⋊[act] G))) :=
  inValsP ((edToksP edP).comp (projectFirst _ _)) ((edWsP edP).comp (projectFirst _ _)) trL 1 valsProgram vYP vMP

theorem inputsValsP_run (valsProgram : Program (Ctx × List (Fin d)) (List (RT.Perms ⋊[act] G)) ZB
      (listBitEncoding (valB (RT.Perms ⋊[act] G))))
    (vYP vMP : Program (EX (Ctx × List (Fin d))) (RT.Perms ⋊[act] G) (EXB ZB) (valB (RT.Perms ⋊[act] G)))
    (vY vM : ℕ → ℕ → RT.Perms ⋊[act] G) (z : Ctx × List (Fin d))
    (hlen : (valsProgram.run z).length = (edP.run z.1).2.length)
    (hY : ∀ e ∈ wordNodesFrom (edP.run z.1).1 0 0, vYP.run ((e.1, e.2.1, nodeTok e.2.2), z) = vY e.1 e.2.1)
    (hM : ∀ e ∈ wordNodesFrom (edP.run z.1).1 0 0, vMP.run ((e.1, e.2.1, nodeTok e.2.2), z) = vM e.1 e.2.1) :
    (inputsValsP edP trL valsProgram vYP vMP).run z =
      inVals (eraseDecorated (edP.run z.1).2) trL 1 (valsProgram.run z) (edP.run z.1).2.length vY vM (edP.run z.1).1 := by
  unfold inputsValsP
  rw [inValsP_run _ _ trL 1 valsProgram vYP vMP (edP.run z.1).1 _ vY vM z (by simp [tokensP_run]) hlen hY hM]
  simp [eraseProgram_run]

/-- **The values `vz` of the decorations with the input nodes**: the left parts. -/
def inputsVzP (valsProgram : Program (Ctx × List (Fin d)) (List (RT.Perms ⋊[act] G)) ZB
      (listBitEncoding (valB (RT.Perms ⋊[act] G))))
    (vYP vMP : Program (EX (Ctx × List (Fin d))) (RT.Perms ⋊[act] G) (EXB ZB) (valB (RT.Perms ⋊[act] G))) :
    Program (Ctx × List (Fin d)) (List RT.Perms) ZB (listBitEncoding (permsBits (R := RT))) :=
  mapWithProgram (inputsValsP edP trL valsProgram vYP vMP)
    ((ofFiniteDomain (valB (RT.Perms ⋊[act] G)) (permsBits (R := RT)) fun v => v.left).comp (entProgram _))

theorem inputsVzP_run (valsProgram : Program (Ctx × List (Fin d)) (List (RT.Perms ⋊[act] G)) ZB
      (listBitEncoding (valB (RT.Perms ⋊[act] G))))
    (vYP vMP : Program (EX (Ctx × List (Fin d))) (RT.Perms ⋊[act] G) (EXB ZB) (valB (RT.Perms ⋊[act] G)))
    (z : Ctx × List (Fin d)) :
    (inputsVzP edP trL valsProgram vYP vMP).run z = ((inputsValsP edP trL valsProgram vYP vMP).run z).map (·.left) := by
  simp [inputsVzP, mapWithProgram_run, ofFiniteDomain_run]

/-- **The twists of the decorations with the input nodes**: the right parts. -/
def inputsTwP (valsProgram : Program (Ctx × List (Fin d)) (List (RT.Perms ⋊[act] G)) ZB
      (listBitEncoding (valB (RT.Perms ⋊[act] G))))
    (vYP vMP : Program (EX (Ctx × List (Fin d))) (RT.Perms ⋊[act] G) (EXB ZB) (valB (RT.Perms ⋊[act] G))) :
    Program (Ctx × List (Fin d)) (List G) ZB (listBitEncoding (liftBits G)) :=
  mapWithProgram (inputsValsP edP trL valsProgram vYP vMP)
    ((ofFiniteDomain (valB (RT.Perms ⋊[act] G)) (liftBits G) fun v => v.right).comp (entProgram _))

theorem inputsTwP_run (valsProgram : Program (Ctx × List (Fin d)) (List (RT.Perms ⋊[act] G)) ZB
      (listBitEncoding (valB (RT.Perms ⋊[act] G))))
    (vYP vMP : Program (EX (Ctx × List (Fin d))) (RT.Perms ⋊[act] G) (EXB ZB) (valB (RT.Perms ⋊[act] G)))
    (z : Ctx × List (Fin d)) :
    (inputsTwP edP trL valsProgram vYP vMP).run z = ((inputsValsP edP trL valsProgram vYP vMP).run z).map (·.right) := by
  simp [inputsTwP, mapWithProgram_run, ofFiniteDomain_run]

end SymPlGH.Paper.Section14Record

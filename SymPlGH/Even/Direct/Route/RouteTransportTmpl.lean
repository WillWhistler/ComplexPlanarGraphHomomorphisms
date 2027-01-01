module

public import SymPlGH.Even.Direct.Route.RouteLeafFields
public import SymPlGH.Even.Direct.Route.RouteLeafTablesT
public import SymPlGH.Even.Direct.Seed.SeedProgramKit

/-!
# The program of the blocks of the transports

Theorem 14.1 and Lemma 14.36 (the programs of the walk).

With the fibres of the slots after a base, the fibres of the directions passing the test after a second base, keyed by
the column, the slot and the value, and the word table of the output after a third base, the block of a transport of a
fixed shape is two templates placed at the bases (`transportTBlock_eq`), the support part at the first two and the
output part at the third, so its program places the two templates at the bases read by programs
(`transportTBlockProgram`, `transportTBlockProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

section Templates

variable {r : ℕ} (nb nC dS nP : ℕ)

/-- **The template of the support part of a transport**: at a column, at every slot `a` and every value `b`, the key
`a` after the first base and the key of the column, the slot and the value after the second. -/
def transportTmplS : List (List (List (Bool × ℕ))) :=
  List.ofFn fun col : Fin nb => (List.finRange dS).flatMap fun a : Fin dS => (List.finRange nP).map fun b : Fin nP =>
    [(false, (a : ℕ)), (true, ((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ))]

/-- **The template of the output part of a transport**: at a column and a class, the key of the column and the class. -/
def transportTmplO : List (List (List (Bool × ℕ))) :=
  List.ofFn fun p : Fin (nb * nC) => [[(false, (outCol nb nC p : ℕ) * nC + (outCls nb nC p : ℕ))]]

/-- **The block of a transport of a fixed shape at three bases is the two templates placed at them.** -/
theorem transportTBlock_eq (bA bO bW : ℕ) :
    transportTBlock (r₀ := r) nb nC dS nP (fun a => bA + (a : ℕ))
        (fun col a b => bO + (((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ))) (wordKeyAt nb nC bW) =
      EvenProg.placeTemplate bA bO (transportTmplS nb dS nP) ++
        EvenProg.placeTemplate bW bW (transportTmplO nb nC) := by
  simp [transportTBlock, unionBlock, EvenProg.placeTemplate, transportTmplS, transportTmplO, List.map_ofFn,
    Function.comp_def, List.map_flatMap]

end Templates

section Program

variable {H : Type} [Fintype H] {r : ℕ} {E : Type} {eE : BitEncoding E} (nb nC dS nP : ℕ)

/-- The bits of the input of a leaf block: an environment and a site. -/
local notation "IB" => prodBitEncoding eE (EvenProg.siteDBits H)

/-- **The program of the block of a transport**: the two templates placed at the bases read by three programs. -/
def transportTBlockProgram (bAP bOP bWP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r) :=
  SeedKit.appendBoth (EvenProg.placeTemplateProgram bAP bOP (constant _ _ (transportTmplS nb dS nP)))
    (EvenProg.placeTemplateProgram bWP bWP (constant _ _ (transportTmplO nb nC)))

/-- **The program of the block of a transport runs the block of a fixed shape of the table entry** at the bases its
programs read. -/
theorem transportTBlockProgram_run {Context CE : Type} (bA bO bW : Context → ℕ → ℕ)
    (bAP bOP bWP : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB) (x : Context) (c : CE) (e : E) (t off : ℕ) (ρ σ : H)
    (hA : bAP.run (e, (t, off, ρ, σ)) = bA x t) (hO : bOP.run (e, (t, off, ρ, σ)) = bO x t)
    (hW : bWP.run (e, (t, off, ρ, σ)) = bW x t) :
    (transportTBlockProgram (r := r) nb nC dS nP bAP bOP bWP).run (e, (t, off, ρ, σ)) =
      tableLeafBlkT nb nC dS nP (fun x t a => bA x t + (a : ℕ))
        (fun x t col a b => bO x t + (((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ)))
        (fun x t => wordKeyAt nb nC (bW x t)) x c t off ρ σ := by
  rw [transportTBlockProgram, SeedKit.appendBoth_run, EvenProg.placeTemplateProgram_run, EvenProg.placeTemplateProgram_run, constant_run,
    constant_run, hA, hO, hW, tableLeafBlkT, transportTBlock_eq]

end Program

end SymPlGH.Record.Direct

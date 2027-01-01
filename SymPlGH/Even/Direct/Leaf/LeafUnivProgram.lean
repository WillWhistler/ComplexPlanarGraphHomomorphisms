module

public import SymPlGH.Even.Direct.Seed.SeedWords
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTabs
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes

/-!
# The leaves of the probe evaluator over a universal word program

Lemma 14.37. The table of the leaves of the probe evaluator is read at shape keys,
which carry the shape and the port words of a leaf. Moving the addresses of an expression to addresses carrying the
same port words keeps its shape key (`shapeKey_mapAddr`). The universal word program spells every word of at most `K`
letters over a list of letters `L₀` (`univProgram`, `word_univAddr`); its length is at most `2 K + 1` times the number
of words of at most `K` letters over `L₀`, whatever the input. Over it every expression whose port words are such words,
`L₀` being closed under duals, has its shape key (`shapeKey_univ`), the same expansion and the same coordinates
(`expOfKey_univ`, `coordsOfKey_univ`, by `turnCoords_congr₂` and `wordCoords_eq_of_shape₂` over two word programs). So
the table of the leaves over the universal word program has the value of the table over the word program of the input at
the key of every leaf (`leafKeyVal_univ`), and the leaf program over the universal word program runs as over the word
program of the input (`leafHPK_univ_run_eq`): one leaf program for all inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Moving the addresses of an expression -/

namespace CExpr

variable {n : ℕ} {S : CouponSignature n}

/-- The expression with the addresses of its word nodes moved by a map. -/
def mapAddr (f : ℕ × Bool → ℕ × Bool) : CExpr S → CExpr S
  | occ k => occ k
  | read a => read a
  | table l s t => table l (f s) (f t)
  | identity q => identity (f q)
  | cup q => cup (f q)
  | cap q => cap (f q)
  | select ls => select ls
  | comp a b => comp (mapAddr f a) (mapAddr f b)
  | tensor a b => tensor (mapAddr f a) (mapAddr f b)

end CExpr

section Keys

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

end Keys

/-! ## The universal word program -/

section Univ

open SymPlGH.Evaluation.Odd.Record.EvenProg (listsUpTo mem_listsUpTo)

end Univ

/-! ## The leaves over the universal word program -/

section Leaves

open SymPlGH.Evaluation.Odd.Record.EvenProg (listsUpTo)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  {L₀ : List Letter} {K : ℕ}

end Leaves

/-! ## The leaf program over the universal word program -/

section Program

open SymPlGH.Evaluation.Odd.Record.EvenProg
open SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (windowsOf ifProgram_run)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (PT : ProbeTables M hsize Λ val) (ML : MultLines M hsize) (code : R.Perms ↪ Fin d)
  (X : CompressedExpansion R.signature) (wt : Λ → ℕ) (KLF : List (List CToken × List (Word × Word)))
  (NV NW KT KO KW : ℕ) {L₀ : List Letter}

end Program

end SymPlGH.Record.Direct

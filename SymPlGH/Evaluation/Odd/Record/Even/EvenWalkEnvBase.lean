module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP

/-!
# The base of the environment of the walk as a program

Lemma 14.37. The environment of the walk (`envProgram`) holds the tokens of the term with
their records and the tuple of its variables, and a base: the decorated program with the lengths of its nodes and the
values of its decorations, the slot data, the tables of the nodes, of the identities and of the other line keys, the
windows of the port words and the oracle tables. The base does not depend on the term and the tuple: the base program
(`envBaseProgram`) reads it off the environment program, and at a reading whose values and selected letters are those given
it is the base of the environment of every term and tuple (`envBase_tdEnv`). This is the base on which the evaluator at
the typed datum reads every typed core and block at the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoNode DecoProgram Letter Word eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB lensOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Base

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : R.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB)) (FbW Ks K : ℕ)

/-- **The base of the environment as a program**: the second part of the environment program, the context with the
passes over the program, the tables of the other line keys, the windows of the port words and the oracle tables. -/
def envBaseProgram : Program (EIn R d) (TDBase T Gl) (einBits R d) (tdBaseBits T LB Gl) :=
  (projectSecond _ (tdBaseBits T LB Gl)).comp (envProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K)

/-- **The base of the environment of one term is the base of the environment of every term and tuple**
(`EnvBase` on `tdEnv`), at a reading whose values of the decorations and selected letters of the letter nodes are those
given. -/
theorem envBase_tdEnv (c₀ : CExpr R.signature) (P : DecoProgram) (y₀ : List (Fin d)) (vals : List R.Perms)
    (xs : List (DecoNode × Option (Slot R × Slot R))) (o i : OTab R) (D : DecoReading R)
    (hvals : ∀ k, D.decoVal k = vals.getD k 1) (hxs1 : xs.map Prod.fst = P)
    (hxs2 : ∀ x ∈ xs, x.2 = letterSlots D x.1) (hKs : 1 ≤ Ks) (c : CExpr R.signature) (y : List (Fin d)) :
    EnvBase T Gl code y c P D (lensOf P) vals Ks (tdEnv T Gl code P c y
      ((envBaseProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run
        (((c₀, P), y₀), (vals, (xs, (o, i)))))) := by
  have he : tdEnv T Gl code P c y ((envBaseProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run
      (((c₀, P), y₀), (vals, (xs, (o, i))))) =
      (envProgram T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run (((c, P), y), (vals, (xs, (o, i)))) := by
    simp only [tdEnv, envBaseProgram, Program.comp_run, projectSecond_run, envProgram_run, recsProgram_recsOf]
  rw [he]
  exact envProgram_base T LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K c P y vals xs o i D hvals hxs1 hxs2 hKs

end Base

end SymPlGH.Evaluation.Odd.Record.EvenProg

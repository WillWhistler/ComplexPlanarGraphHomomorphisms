module

public import SymPlGH.Even.Direct.Compile.CompileProgramDeco

/-!
# The program of the terminal compilation

Lemma 14.34 (the compressed expression of a state), Lemmas 14.23 and 14.37 (positions are never
expanded), Lemma 14.23 (the
elimination). The compressed expression `compressReplay` of a replay state is computed by one structured program
(`compressProgram`, run lemma `compressProgram_run`) from: the decorated program of the replay and its two address
tables (ribbons, recipe addresses), the representative starts of the state (`labelStarts`) and the cuts at them
(`cutStarts`), the table data of the node expressions (`NodeTablePrograms`) and the datum letter of a letter. A recipe
address `w` is read at `min w L` for a bound `L` computed from the state (`ReplayPrograms.raBound`). The program reads
the windows of the cut word program, prints the tokens of every node with its reads, runs the elimination and prints the
closing tensor product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]

/-- Cutting the starts gives one entry for every strand start. -/
theorem length_cutStarts (z : ℕ) (addr : ℕ → ℕ) : ∀ (ps : DecoProgram) (sts : List StrandStart),
    (cutStarts z addr ps sts).2.length = sts.length
  | _, [] => rfl
  | ps, s :: rest => by
    simp only [cutStarts, List.length_cons]
    rw [length_cutStarts]

/-- Pairing each entry with the entry of a list of the same length is zipping. -/
theorem mapIdx_getD_eq_zip {α β : Type} (d : β) : ∀ (l : List α) (l' : List β), l.length = l'.length →
    (l.mapIdx fun i a => (a,l'[i]?.getD d)) = l.zip l'
  | [], _, _ => rfl
  | a :: l, [], h => by simp at h
  | a :: l, b :: l', h => by
    rw [List.mapIdx_cons, List.zip_cons_cons]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    rw [mapIdx_getD_eq_zip d l l' (by simpa using h)]

/-- The encoding of the cut input: a decorated program, the ribbon address table, the strand starts and
the address of the empty word. -/
abbrev cutInB : BitEncoding (DecoProgram × (List (ℕ × ℕ) × (List StrandStart × ℕ))) :=
  prodBitEncoding decoProgramBits (prodBitEncoding tableB (prodBitEncoding (listBitEncoding
      (prodBitEncoding NB NB)) NB))

/-- The encoding of the cut output: the cut program and the addresses of the pieces of every start. -/
abbrev cutOutB : BitEncoding (DecoProgram × List (ℕ × ℕ × ℕ)) := prodBitEncoding decoProgramBits (listBitEncoding CodeB)

/-- **The data of the compilation as programs** (Lemmas 14.23, 14.34 and 14.37): the decorated program of
the state, the table of the ribbon addresses, the bound `L` of the recipe addresses (a recipe address
`w` is read at `min w L`), the representative starts of the state, the cuts at given starts, the datum letter of a
letter. -/
structure ReplayPrograms (X : CompressedExpansion S) (progOf : MacroState → DecoProgram)
    (addrOf raOf : MacroState → ℕ → ℕ) where
  prog : Program MacroState DecoProgram macroStateBits decoProgramBits
  prog_run : ∀ p, prog.run p = progOf p
  addr : Program MacroState (List (ℕ × ℕ)) macroStateBits tableB
  addr_run : ∀ p, addrOf p = tableAddr (addr.run p)
  raBound : Program MacroState ℕ macroStateBits NB
  ra_run : ∀ p w, raOf p w = min w (raBound.run p)
  starts : Program MacroState (List StrandStart) macroStateBits (listBitEncoding (prodBitEncoding NB NB))
  starts_run : ∀ p, starts.run p = labelStarts p
  cuts : Program (DecoProgram × (List (ℕ × ℕ) × (List StrandStart × ℕ))) (DecoProgram × List (ℕ × ℕ × ℕ)) cutInB cutOutB
  cuts_run : ∀ ps tbl sts z, cuts.run (ps,(tbl,(sts,z))) = cutStarts z (tableAddr tbl) ps sts
  letter : Program (ℕ × Bool) ℕ PB NB
  letter_run : ∀ x, letter.run x = (X.letterOf x).val

/-- The bit encoding of a macro state. -/
abbrev MSB : BitEncoding MacroState := macroStateBits
/-- The bit encoding of a macro vertex. -/
abbrev vertB : BitEncoding MacroVertex := macroVertexBits

section Assembly

variable {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (T : ReplayTable K)

variable {X : CompressedExpansion S} {progOf : MacroState → DecoProgram} {addrOf raOf : MacroState → ℕ → ℕ}
  (R : ReplayPrograms X progOf addrOf raOf)

end Assembly

end SymPlGH.Record.Direct.CompileProg

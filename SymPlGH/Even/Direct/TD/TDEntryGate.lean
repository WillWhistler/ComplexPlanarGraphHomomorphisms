module

public import SymPlGH.Even.Direct.Compile.CompileProgramBasic
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams

/-!
# The entry gated by the domain and the carried positions

Lemmas 14.34 and 14.36 (the domain `Z_*` is a conjunction of
polynomially many conditions `g(i) = i` read off a witness function) and Lemma 14.37.

The record of the text vanishes at the tuples whose positions are not carried, so the entry program returns no entry
there: it runs the walk only where the test of the domain of the tuple (`domP`) and the test of the carried positions
(`zstarProgram`) both hold (`gatedEntryP`). When the two tests decide their conditions, the second on the domain of the
first, the gated entry is the entry of the walk on the tuples satisfying both and no entry elsewhere
(`gatedEntryProgram_run_of`, `gatedEntryProgram_run_of_not`, `gatedEntryP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (andBP andBP_run)

variable {Q O : Type} {eQ : BitEncoding Q} {eO : BitEncoding O}

/-- **The entry gated by the domain and the carried positions** (Lemmas 14.36 and 14.37): the entry of the walk where
both tests hold, and no entry elsewhere. -/
def gatedEntryP (domP zstarProgram : Program Q Bool eQ BB) (walkP : Program Q (Option O) eQ (optionBitEncoding eO)) :
    Program Q (Option O) eQ (optionBitEncoding eO) :=
  ifProgram (andBP domP zstarProgram) walkP (constant _ _ none)

variable {domP zstarProgram : Program Q Bool eQ BB} {walkP : Program Q (Option O) eQ (optionBitEncoding eO)}
  {Dom₀ Zs : Q → Prop}

/-- **Where both tests hold the gated entry is the entry of the walk.** -/
theorem gatedEntryProgram_run_of (hdom : ∀ q, domP.run q = true ↔ Dom₀ q)
    (hzs : ∀ q, Dom₀ q → (zstarProgram.run q = true ↔ Zs q)) {q : Q} (h : Dom₀ q ∧ Zs q) :
    (gatedEntryP domP zstarProgram walkP).run q = walkP.run q := by
  have hb : (domP.run q && zstarProgram.run q) = true := by
    rw [(hdom q).mpr h.1, (hzs q h.1).mpr h.2]
    rfl
  simp only [gatedEntryP, ifProgram_run, andBP_run, hb, ↓reduceIte]

/-- **Off the tuples where both tests hold the gated entry is absent.** -/
theorem gatedEntryProgram_run_of_not (hdom : ∀ q, domP.run q = true ↔ Dom₀ q)
    (hzs : ∀ q, Dom₀ q → (zstarProgram.run q = true ↔ Zs q)) {q : Q} (h : ¬ (Dom₀ q ∧ Zs q)) :
    (gatedEntryP domP zstarProgram walkP).run q = none := by
  have hb : (domP.run q && zstarProgram.run q) = false := by
    rcases hd : domP.run q <;> rcases hz : zstarProgram.run q
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨(hdom q).mp hd, (hzs q ((hdom q).mp hd)).mp hz⟩ h
  simp only [gatedEntryP, ifProgram_run, andBP_run, hb, Bool.false_eq_true, ↓reduceIte, constant_run]

end SymPlGH.Record.Direct

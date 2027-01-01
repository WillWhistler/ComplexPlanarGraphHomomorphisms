module

public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The datum letters of a route datum as a program

Lemma 14.34 (the datum letter of a letter of the replay: its name among the names of the datum, in its
orientation). The datum letter of a letter (`EvenDatumCore.lo`) is read off the list of the names: the position of
its name, and the datum letter of that name in the orientation of the letter.

* `EvenDatumCore.loProgram`: **the datum letter of a letter as a program**; `EvenDatumCore.loProgram_run`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)

/-- The datum letters of the names in the two orientations, in the order of the names. -/
def nameLetterPairs (names : List ℕ) : List (Fin (2 * names.length) × Fin (2 * names.length)) :=
  (List.finRange names.length).map fun i => (nameLetter i false, nameLetter i true)

/-- **The datum letter of a letter as a program** (`EvenDatumCore.lo`): the position of its name in the list of the
names, read off the list of the datum letters of the names in its orientation. -/
def loProgram : Program Letter (Fin (2 * names.length)) (prodBitEncoding NB BB) (finBitEncoding (2 * names.length)) :=
  let pairP : Program Letter (Fin (2 * names.length) × Fin (2 * names.length)) (prodBitEncoding NB BB)
      (prodBitEncoding (finBitEncoding (2 * names.length)) (finBitEncoding (2 * names.length))) :=
    getDP (idxOfProgram (projectFirst _ _) (constant _ (listBitEncoding NB) names))
      (constant _ (listBitEncoding (prodBitEncoding (finBitEncoding (2 * names.length))
        (finBitEncoding (2 * names.length)))) (nameLetterPairs names))
      (nameLetter ⟨0, C.names_pos⟩ false, nameLetter ⟨0, C.names_pos⟩ true)
  ifProgram (projectSecond _ _) ((projectSecond _ _).comp pairP) ((projectFirst _ _).comp pairP)

/-- Running the program `C.loProgram` on `a` returns `C.lo a`. -/
theorem loProgram_run (a : Letter) : C.loProgram.run a = C.lo a := by
  obtain ⟨n, o⟩ := a
  simp only [loProgram, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run, idxOfProgram_run,
    constant_run]
  unfold lo nameIdx
  by_cases h : names.idxOf n < names.length
  · rw [List.getD_eq_getElem _ _ (by simpa [nameLetterPairs] using h)]
    simp only [nameLetterPairs, List.getElem_map, List.getElem_finRange, h, ↓reduceDIte]
    cases o <;> rfl
  · rw [List.getD_eq_default _ _ (by simpa [nameLetterPairs] using h)]
    simp only [h, ↓reduceDIte]
    cases o <;> rfl

end EvenDatumCore

end SymPlGH.Record.Direct

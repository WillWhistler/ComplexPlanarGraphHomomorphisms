module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The segment of the legs of the tokens

Lemma 12.9 (at a node of kind F: the readings of the bounded local legs of the leaves),
with the quotient lemma (Lemma 12.4).

Every token of the text has `B` legs, so the legs are as many labels as `B` markers per token (`legMarkersProgram`,
`length_legMarkersP_run`): the label `ℓ` is the leg `ℓ % B` of the token `ℓ / B`. The query of a label reads the codes
of the variables off the tuple and runs the program of the legs at the token and the leg (`legQueryProgram`,
`legQueryProgram_run`), so the leg `j < B` of the token `p` is the label `p * B + j` (`legQueryP_run_leg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

section Legs

variable {Context : Type} {bits : BitEncoding Context} {q r d : ℕ} {α : Type} {eα : BitEncoding α} (B : ℕ)

/-- **The markers of the legs**: `B` markers per token of a program. -/
def legMarkersProgram (toksP : Program Context (List α) bits (listBitEncoding eα)) :
    Program Context (List Unit) bits (listBitEncoding unitBitEncoding) :=
  (flattenFramedList unitBitEncoding).comp
    ((mapFramedList (constant eα (listBitEncoding unitBitEncoding) (List.replicate B ()))).comp toksP)

/-- The leg markers have `B` entries per token. -/
theorem length_legMarkersP_run (toksP : Program Context (List α) bits (listBitEncoding eα)) (x : Context) :
    ((legMarkersProgram B toksP).run x).length = (toksP.run x).length * B := by
  simp only [legMarkersProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, constant_run, List.length_flatten,
    List.map_map, Function.comp_def, List.length_replicate, List.map_const', List.sum_replicate, smul_eq_mul]

variable (codesP : Program (Context × List (Fin q)) (List (Fin d))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding d)))
  (legP : Program (((Context × List (Fin d)) × ℕ) × ℕ) (Fin r)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB) NB)
    (finBitEncoding r))

/-- **The query of the legs**: at a label `ℓ` and a tuple, the program of the legs at the codes of the tuple, the token
`ℓ / B` and the leg `ℓ % B`. -/
def legQueryProgram : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r) :=
  let xP : Program ((Context × ℕ) × List (Fin q)) Context (labelQueryBits bits q) bits :=
    (projectFirst _ _).comp (projectFirst _ _)
  let ℓP : Program ((Context × ℕ) × List (Fin q)) ℕ (labelQueryBits bits q) NB :=
    (projectSecond _ _).comp (projectFirst _ _)
  let dm := naturalDivMod.comp (ℓP.fanout (constant _ NB B))
  legP.comp (((xP.fanout (codesP.comp (xP.fanout (projectSecond _ _)))).fanout ((projectFirst _ _).comp dm)).fanout
    ((projectSecond _ _).comp dm))

/-- Running the leg query reads the leg at the quotient and remainder of `ℓ` by `B`. -/
theorem legQueryProgram_run (x : Context) (ℓ : ℕ) (a : List (Fin q)) :
    (legQueryProgram B codesP legP).run ((x, ℓ), a) = legP.run (((x, codesP.run (x, a)), ℓ / B), ℓ % B) := by
  simp [legQueryProgram]

end Legs

end SymPlGH.Evaluation.Odd.Record

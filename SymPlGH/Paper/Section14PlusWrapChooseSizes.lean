module

public import SymPlGH.Paper.Section14PlusWrapChooseAct

/-!
# Lemma 14.36 at the table of `D⁺`: the table and the rows of the wraps read off the choice, and the sizes

The table of the shape of the wraps reads the map of the codes of the directions off the choice (`plusWrapOut`), and
the row of a wrap is the one entry of the station read off the choice (`plusWrapRowOf`); at the choice `(H, f)` they
are `plusWrapOutOf` at `f` and the entry of `H` (`plusWrapOut_choiceOf`, `plusWrapRowOf_choiceOf`). The codes of the
fold hold the choices when `r' ≥ |Cls| · nD ^ nD` (`plusWrapChoiceBound`), and then also the codes of the directions
(`plusWrap_hn_of_hrC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

section Sizes

variable {r' nD : ℕ} [NeZero r'] (hn : nD ≤ r') (π : Fin r' → Fin nD) {Cls : Type} [Fintype Cls]

/-- **The table of the shape of the wraps**: at a choice, `plusWrapOutOf` at the map read off it. -/
def plusWrapOut (c : Fin r') (cs : List (Fin r')) : Fin r' := plusWrapOutOf hn π (plusWrapChoiceMap nD c) cs

/-- The table of the wraps at the choice `(H, f)` is `plusWrapOutOf` at `f`. -/
theorem plusWrapOut_choiceOf (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω : Cls) (f : Fin nD → Fin nD)
    (cs : List (Fin r')) : plusWrapOut hn π (plusWrapChoiceOf hrC ω f) cs = plusWrapOutOf hn π f cs := by
  rw [plusWrapOut, plusWrapChoiceMap_choiceOf]

/-- **The row of a wrap read off the choice**: the one entry `idx` of the station read off the choice (`ω₀` out of
range). -/
def plusWrapRowOf (ω₀ : Cls) (idx : Cls → ℕ) (c : Fin r') : List ℕ := [idx (plusWrapChoiceStation nD ω₀ c)]

/-- The row at the choice `(H, f)` is the entry of `H`. -/
theorem plusWrapRowOf_choiceOf (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω₀ ω : Cls) (idx : Cls → ℕ)
    (f : Fin nD → Fin nD) : plusWrapRowOf (nD := nD) ω₀ idx (plusWrapChoiceOf hrC ω f) = [idx ω] := by
  rw [plusWrapRowOf, plusWrapChoiceStation_choiceOf]

variable (Cls) in
/-- **The bound of the codes of the fold for the choices of the wraps**: `|Cls| · nD ^ nD`. -/
def plusWrapChoiceBound (nD : ℕ) : ℕ := Fintype.card Cls * nD ^ nD

/-- **The codes of the directions fit when the choices do** (a nonempty set of stations). -/
theorem plusWrap_hn_of_hrC (hC : 0 < Fintype.card Cls) (hrC : Fintype.card Cls * nD ^ nD ≤ r') : nD ≤ r' := by
  rcases Nat.eq_zero_or_pos nD with h0 | hpos
  · omega
  · calc nD ≤ nD ^ nD := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hpos) nD
      _ ≤ Fintype.card Cls * nD ^ nD := Nat.le_mul_of_pos_left _ hC
      _ ≤ r' := hrC

/-- **The table and the row at a choice `(H, f)`** (the second and third facts of the premise `hW` of
`plusWrap_hWC_of_choice`): when the table of the shape of the wraps is `plusWrapOut` and the rows are read off the
choice by `plusWrapRowOf`, at the choice `(H, f)` the table is `plusWrapOutOf` at the map read off the choice and the
row is the entry of `H`. -/
theorem plusWrap_out_row_of_choice (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω₀ ω : Cls) (idx : Cls → ℕ)
    (f : Fin nD → Fin nD) (out : Fin r' → List (Fin r') → Fin r') (rows : Fin r' → List ℕ) (c : Fin r')
    (hout : ∀ c cs, out c cs = plusWrapOut hn π c cs) (hrows : ∀ c, rows c = plusWrapRowOf (nD := nD) ω₀ idx c)
    (hc : c = plusWrapChoiceOf hrC ω f) :
    (∀ cs, out c cs = plusWrapOutOf hn π (plusWrapChoiceMap nD c) cs) ∧ rows c = [idx ω] := by
  refine ⟨fun cs => hout c cs, ?_⟩
  rw [hrows, hc, plusWrapRowOf_choiceOf]

end Sizes

end SymPlGH.Paper.Section14Record

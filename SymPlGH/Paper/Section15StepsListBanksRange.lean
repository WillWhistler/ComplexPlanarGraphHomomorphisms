module

public import SymPlGH.Paper.Section13LabelPassageBank
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank

/-!
# Section 15.11, group D5: the finite-type input of Lemma 13.3 for a realisable passage

Lemma 13.3 (`RangeTransport.range_eq_kronecker`, `RangeTransport.projection_eq_of_anchor`) needs the
powers of the transported projection `P' = |X|^{-1} tr_X (h (1 ⊗ P) h^*)` to lie on finitely many lines.
When the passage `h : X ⊗ A → B ⊗ X` and the projection `P` are realisable, so is `P'`: `h (1 ⊗ P) h^*` is
the passage, the projection beside the identity of `X` and the adjoint passage in series, closing the
leg `X` is its partial trace, and dividing by `|X|` keeps it realisable. At finite type at the boundary
of `B` its powers then lie on finitely many lines.

* `transportedProjection_mem_bank_of_passage`: `P'` is realisable.
* `finitePowerRays_transportedProjection_of_passage`: the input of Lemma 13.3.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {uX : Fin a → Bool} {pX : Fin a → R.PortCurrent} {CX : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ}
  {uA : Fin b → Bool} {pA : Fin b → R.PortCurrent} {CA : Matrix (Fin b → Fin l ⊕ Fin r) A ℂ}
  {uB : Fin c → Bool} {pB : Fin c → R.PortCurrent} {CB : Matrix (Fin c → Fin l ⊕ Fin r) B ℂ}

/-- **The transported projection of a realisable projection by a realisable passage is realisable**:
for `h : X ⊗ A → B ⊗ X` realisable from the leg `X` beside `A` to `B` beside `X`, the identity of `X`
realisable and `P` realisable on `A`, the map `P' = |X|^{-1} tr_X (h (1 ⊗ P) h^*)` is realisable on `B`. -/
theorem transportedProjection_mem_bank_of_passage [Nonempty X] (Mi : BankAdjointData R)
    (isoX : CXᴴ * CX = 1) (isoA : CAᴴ * CA = 1) {h : Matrix (B × X) (X × A) ℂ}
    (hmem : h ∈ R.currentCodeMapBank (Fin.append uX uA) (Fin.append uB uX) (Fin.append pX pA)
      (Fin.append pB pX) (orderedProductChart CX CA) (orderedProductChart CB CX))
    (wireX : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank uX uX pX pX CX CX)
    {Q : Matrix A A ℂ} (hQ : Q ∈ R.currentCodeMapBank uA uA pA pA CA CA) :
    transportedProjection h Q ∈ R.currentCodeMapBank uB uB pB pB CB CB := by
  have cutIso := orderedProductChart_isometry CX CA isoX isoA
  have tensor := R.currentCodeMapBank_parallel wireX hQ
  have first := R.currentCodeMapBank_series (by convert cutIso) tensor hmem
  have second := R.currentCodeMapBank_series (by convert cutIso) (Mi.adjoint_mem hmem) first
  have closed := R.currentCodeMapBank_traceLastCharged isoX second
  have scaled := R.currentCodeMapBank_invNatSmul closed (Fintype.card_ne_zero (α := X))
  unfold transportedProjection transportedRange
  convert scaled using 2
  ext y x
  rfl

/-- **The finite-type input of Lemma 13.3** for a realisable passage and a realisable projection:
at finite type at the boundary of `B`, the powers of the transported projection lie on finitely many
lines. -/
theorem finitePowerRays_transportedProjection_of_passage [Nonempty X] (Mi : BankAdjointData R)
    (isoX : CXᴴ * CX = 1) (isoA : CAᴴ * CA = 1) (isoB : CBᴴ * CB = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour uB uB)).Finite) {h : Matrix (B × X) (X × A) ℂ}
    (hmem : h ∈ R.currentCodeMapBank (Fin.append uX uA) (Fin.append uB uX) (Fin.append pX pA)
      (Fin.append pB pX) (orderedProductChart CX CA) (orderedProductChart CB CX))
    (wireX : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank uX uX pX pX CX CX)
    {Q : Matrix A A ℂ} (hQ : Q ∈ R.currentCodeMapBank uA uA pA pA CA CA) :
    FinitePowerRays (transportedProjection h Q) :=
  SymPlGH.Evaluation.Odd.Codes.finitePowerRays_of_mem_bank R isoB finite
    (transportedProjection_mem_bank_of_passage Mi isoX isoA hmem wireX hQ)

end SymPlGH.Paper.Section15Steps

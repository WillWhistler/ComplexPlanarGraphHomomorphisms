module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperTypes
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBraidedAtDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBranchesOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionCupStandardDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSectorVac
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionMatrixDatum
public import SymPlGH.Assembly.OpenInputs

/-!
# The record tags with the inputs at the cut at every presentation

At every presentation the opening datum of the palette is plain or not. The plain case gives the inputs
at the cut by its producers (`cutInputs_of_branches`). Outside it a neutral fermion label is braided at the cut
(`cutFermionBraidedAt`), the read cup is standard at the cut (`cutFermionCupStandardAt`), the range projection of the
neutral sector at the cut is the read vacuum pin (`cutSectorVacPinAt`, which gives the pin data of the super points,
`cutFermionSuperPinsAt_of`), and with the shared data of the records assembly at the cut the inputs of type M and of
type Q at super points of the neutral sector exist (`cutFermionMatrixInputsAt_of`, `cutFermionQueerInputsAt_of`); so
the record tags carry inputs at the cut at every presentation, of every class size
(`cutInputsEveryAll_of_fermion`, `cutInputsEveryP_of_fermion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

/-- **The record tags with the inputs at the cut at every presentation, of every class size**: every presentation of
the normal form of order at least two has record tags with the inputs at the cut. -/
def CutInputsEveryAll : Prop :=
  ∀ {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
    2 ≤ Lf.order → ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, Nonempty (CutRecordInputs T)

theorem CutInputsEveryAll.toP (h : CutInputsEveryAll) : CutInputsEveryP := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ _ hord
  exact h P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord

/-- **The record tags with the inputs at the cut at every presentation, of every class size**, from the shared data of the records assembly at the fermionic cut at every presentation. -/
theorem cutInputsEveryAll_of_fermion
    (hsh : ∀ {q : ℕ} (P : Presentation q)
      (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
      {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
      2 ≤ Lf.order → CutFermionSharedAt Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    CutInputsEveryAll := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ hord
  refine cutInputs_of_branches (fun {_} P Lf hdiag scale frt {_} hr₀ hrh₀ hW₀ _ hord => ?_)
    P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have hs := hsh P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord
  exact cutBranchesAt_of_fermion Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutFermionBraidedAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (cutFermionInputsAt_of_superPoints Lf hdiag scale frt hr₀ hrh₀ hW₀
      (cutFermionCupStandardAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (cutFermionSuperInputsAt_of_types Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin
        (cutFermionMatrixInputsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin hs)
        (cutFermionQueerInputsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin hs)))

/-- **The record tags with the inputs at the cut at every presentation**, from the
shared data of the records assembly at the fermionic cut at every presentation. -/
theorem cutInputsEveryP_of_fermion
    (hsh : ∀ {q : ℕ} (P : Presentation q)
      (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
      {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
      2 ≤ Lf.order → CutFermionSharedAt Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    CutInputsEveryP :=
  CutInputsEveryAll.toP (cutInputsEveryAll_of_fermion hsh)

end SymPlGH.Assembly.OuterJoin

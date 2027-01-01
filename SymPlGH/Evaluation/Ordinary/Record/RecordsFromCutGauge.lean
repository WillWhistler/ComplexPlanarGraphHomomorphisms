module

public import SymPlGH.Evaluation.Ordinary.Record.RecordsFromCutProof
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeExists
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQExists

/-!
# The records assembly at the cut and the records input of the frontier

Coherent matrix-unit gauges exist at the cut (`exists_cutGaugeM`), so with the assembly on blocks of type Q
(`Ribbon.CutAssemblyQExists`) and on balanced blocks of type M with odd matrix units (`Ribbon.CutAssemblyOddExists`)
the records assembly at the cut holds (`Ribbon.cutAssemblyStatement`) and the records
input of the frontier follows from the inputs at the cut (`recordsFromCut`). The assembly on blocks of type Q follows
from the gauges of type Q, the twists of the odd generator and the data of type Q
(`Ribbon.cutAssemblyQExists_of_gauge`; `recordsFromCut_of_gaugeQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity

namespace Ribbon

/-- **Coherent matrix-unit gauges exist at the cut** for all their data (`exists_cutGaugeM`). -/
theorem cut_gauge_m_exists : CutGaugeMExists := by
  intro N _ W Lp T ρ ι F J₀ _ _ line neutral evenSort reader R P σ' LB Blk _ _ _ B _ ML MR G' _ _ TA ιg blkOf PX K
  exact exists_cutGaugeM ρ P σ' LB ML MR TA ιg blkOf PX (K := K)

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **The records assembly at the cut** (Lemma 17.27): with the assembly on blocks of type Q (`hQ`) and on balanced
blocks of type M with odd matrix units (`hO`), every presentation of the normal form with record tags and the inputs
at the cut has a typed record evaluation. -/
theorem cutAssemblyStatement (hQ : CutAssemblyQExists) (hO : CutAssemblyOddExists) :
    CutAssemblyStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀) :=
  cutAssemblyStatement_of_gauge cut_gauge_m_exists hQ hO

/-- **The records assembly at the cut, with the entries at the face labels**: with the assembly on
blocks of type Q (`hQ`) and on balanced blocks of type M with odd matrix units (`hO`) with their entries at the face
labels, every presentation of the normal form with record tags and the inputs at the cut has face entries. -/
theorem cutAssemblyFaceStatement (hQ : CutAssemblyQFaceExists) (hO : CutAssemblyOddFaceExists) :
    CutAssemblyFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := hrh₀)
      (hW₀ := hW₀) :=
  cutAssemblyFaceStatement_of_gauge cut_gauge_m_exists hQ hO

end Ribbon

/-- **The records input of the frontier from the inputs at the cut** (Lemma 17.27), with the assembly on blocks of
type Q (`hQ`) and on balanced blocks of type M with odd matrix units (`hO`). -/
theorem recordsFromCut (hQ : Ribbon.CutAssemblyQExists) (hO : Ribbon.CutAssemblyOddExists) : RecordsFromCut :=
  recordsFromCut_of_gauge Ribbon.cut_gauge_m_exists hQ hO

end SymPlGH.Evaluation.Ordinary.TypedRecord

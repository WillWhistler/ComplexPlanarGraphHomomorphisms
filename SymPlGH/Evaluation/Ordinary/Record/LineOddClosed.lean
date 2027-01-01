module

public import SymPlGH.Evaluation.Ordinary.Record.LineOddRange
public import SymPlGH.Evaluation.Ordinary.ProbeOddPlace

/-!
# The odd lines commute on the aggregate probe

Lemmas 17.8 and 17.7, on an
ordinary sheet at the normal form with a reference odd residue `r₀` of nonzero moment. The closed
operator of Lemma 17.7 has finite type (`oddRangeRays_lift`), so the transports of the line letters
commute on the aggregate probe (`oddProbeTransportsCommute_lift`) and generate the finite abelian
group `Γ_E` (`lineProbeGroup_finite_lift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The transports of two odd lines commute on the aggregate probe** (for Lemma 17.8). -/
theorem oddProbeTransportsCommute_lift :
    OddProbeTransportsCommute Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀ :=
  oddProbeTransportsCommute_of_rays Lf hdiag scale frt hr₀ hrh₀ hW₀
    (oddRangeRays_lift Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **`Γ_E` is finite** (Lemma 17.8). -/
theorem lineProbeGroup_finite_lift :
    Finite (lineProbeGroup Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀) :=
  lineProbeGroup_finite_of_rays Lf hdiag scale frt hr₀ hrh₀ hW₀
    (oddRangeRays_lift Lf hdiag scale frt hr₀ hrh₀ hW₀)

end SymPlGH.Evaluation.Ordinary.TypedRecord

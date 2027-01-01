module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts

/-!
# Opened maps of a datum read in the datum with the wire adjoined

Lemma 15.17; the tie between the verification at a datum `R` and the support pieces on
`R⁺ = R.adjoinWire W`.

The words of the old letters are words of `R⁺` (`wemb`), with the same coordinates (`WireLetters.wordEquiv`). So an
opened map `R.OMap u v` is an opened map `R⁺.OMap (u.map wemb) (v.map wemb)` (`adjoinWireMap`, a linear
equivalence), and the composition, the cuts and the adjoint are carried (`adjoinWire_map_ocomp`,
`adjoinWire_map_ocut`, `adjoinWire_map_oadj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **An opened map of `R` read in `R⁺ = R.adjoinWire W`**, on the embedded words. -/
def adjoinWireMap (u v : List (Fin R.letters)) :
    R.OMap u v ≃ₗ[L.K] (R.adjoinWire W).OMap (u.map wemb) (v.map wemb) :=
  Matrix.reindexLinearEquiv L.K L.K (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv v))
    (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (W.wordEquiv u))

/-- The entries of the embedded map read the original matrix at the pulled-back indices. -/
theorem adjoinWire_map_apply {u v : List (Fin R.letters)} (f : R.OMap u v) (p q) :
    adjoinWireMap W u v f p q =
      f (p.1, (W.wordEquiv v).symm p.2) (q.1, (W.wordEquiv u).symm q.2) := rfl

/-- **The cut is carried.** -/
theorem adjoinWire_map_ocut {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u v) :
    adjoinWireMap W u v (ocut R z f) = ocut (R.adjoinWire W) z (adjoinWireMap W u v f) := by
  ext p q
  rfl

variable {W} (laws : R.Laws) (hW : W.Laws)

/-- **The composition is carried.** -/
theorem adjoinWire_map_ocomp {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) :
    adjoinWireMap W u w (ocomp laws g f) =
      ocomp (adjoinWire_laws laws hW) (adjoinWireMap W v w g) (adjoinWireMap W u v f) := by
  ext p q
  change ∑ t : R.Reg, ∑ x : WordIdx R.letterDim v, g (p.1, (W.wordEquiv w).symm p.2) ((q.1.1, t), x) *
      ∑ s, R.unit s * f (t, x) ((s, q.1.2), (W.wordEquiv u).symm q.2) = _
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (Fintype.sum_equiv (W.wordEquiv v).symm _ _ fun y => rfl).symm

/-- **The adjoint is carried.** -/
theorem adjoinWire_map_oadj {u v : List (Fin R.letters)} (f : R.OMap u v) :
    adjoinWireMap W v u (oadj laws f) = oadj (adjoinWire_laws laws hW) (adjoinWireMap W u v f) := by
  ext p q
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

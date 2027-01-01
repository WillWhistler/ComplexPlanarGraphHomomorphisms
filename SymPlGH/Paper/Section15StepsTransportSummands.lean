module

public import SymPlGH.Paper.Section15StepsTransportCarried
public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua

/-!
# Lemma 15.75 ((T2) transport along a string): the numbered summands are kept

For realized vacua (the host of a cell at the positions of its slot pair, `WireCell.lifts`), a whole type
`t = (v, i, j, d)` is the part of the lift `A₀ = B ⊗ B` at the two numbered summands `i`, `j` (the global
block labels) of the vacuum `v`, cut by the incidence `d`: its unit is `√b⁻¹` times the product
`p_i ⊗ p_j` of the units `p_i = Q_i u` of the two summands (`RecordVacua.wholeLifts_unit`, `wunitR`), and
its range projection is the part of `A₀` at the two summands.

* `tpAlong_numbered_summands`: in any whole lifts, the unit and the range projection of a whole type are
  passed unchanged by every letter (`R (p ⊗ 1) = 1 ⊗ p`), and the transport along a string carries their
  cuts by `e` to their cuts by `k`, the transport along the dual direction carrying them back.
* `vacua_numbered_summands`: **the transport keeps the numbered summands** at the vacua: for the summands
  `i`, `j` of the vacuum `v` and the incidence `d`, the part `p_i ⊗ p_j` of the lift at the two numbered
  summands (cut by the incidence and normalized), cut by `e`, is carried onto the part at the same two
  numbered summands, cut by `k`, and so is the projection onto that part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Generic

variable {W : R.WholeLifts laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hCh hW snake hR hrd hri hra

/-- **The units and projections of the whole types are kept** (Lemma 15.75): every letter passes the unit
of a whole type unchanged, and the transport along a string carries the unit and the range projection of
`t`, cut by `e`, to their cuts by `k`; the transport along the dual direction carries them back. -/
theorem tpAlong_numbered_summands {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k) (t : W.T) :
    (∀ c, W.LetterPasses (V := []) (V' := [t]) c (ocast R rfl (wword_single t).symm (W.unit t))) ∧
    tpAlong Ch Lw (U := []) (ocut R e.1 (ocast R rfl (wword_single t).symm (W.unit t))) =
      ocut R k.1 (ocast R rfl (wword_single t).symm (W.unit t)) ∧
    W.transportPath Ch Lw (U := []) (ocut R k.1 (ocast R rfl (wword_single t).symm (W.unit t))) =
      ocut R e.1 (ocast R rfl (wword_single t).symm (W.unit t)) ∧
    tpAlong Ch Lw (ocut R e.1 (W.projWord [t])) = ocut R k.1 (W.projWord [t]) ∧
    W.transportPath Ch Lw (ocut R k.1 (W.projWord [t])) = ocut R e.1 (W.projWord [t]) := by
  obtain ⟨-, -, -, -, -, -, hLift⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  have pu : ∀ c, W.LetterPasses (V := []) (V' := [t]) c (ocast R rfl (wword_single t).symm (W.unit t)) :=
    fun c => letterPasses_unit hW c t
  have hu := hLift (U := []) _ (neutralMap_unit hW t) pu
  have hp := hLift _ (neutralMap_projWord hW [t]) (fun c => letterPasses_projWord hW c [t])
  exact ⟨pu, hu.2, hu.1, hp.2, hp.1⟩

end Generic

section Vacua

variable (X : RecordVacua laws) {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : X.wholeLifts.LocalCharts rd} (hCh : Ch.Laws) (hW : X.wholeLifts.Laws) (snake : R.Snake)
  (hR : X.wholeLifts.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hCh hW snake hR hrd hri hra

/-- **The transport keeps the numbered summands** (Lemma 15.75) at realized vacua: for the numbered
summands `i`, `j` of the vacuum `v` and the incidence `d`, the part of the lift of `B ⊗ B` at the two
summands, `√b⁻¹` times `p_i ⊗ p_j` with `p_i = Q_i u` cut by the incidence, is passed unchanged by every
letter; cut by `e` it is carried by the transport onto the part at the same two numbered summands cut by
`k`, and the projection onto that part, cut by `e`, onto the projection cut by `k`. -/
theorem vacua_numbered_summands {Lw : List (Fin p)} {e k : X.wholeLifts.Atom}
    (hek : X.wholeLifts.trm rd e Lw = some k) (v : X.V) (i j : X.ι v) (d : X.Inc v) :
    X.wholeLifts.unit ⟨v, i, j, d⟩ = ocut R (X.z v d) ((X.sqrtb v)⁻¹ • ocast R (List.nil_append []) rfl
      (otensor laws (ocomp laws (X.Q v i) (X.unit v)) (ocomp laws (X.Q v j) (X.unit v)))) ∧
    (∀ c, X.wholeLifts.LetterPasses (V := []) (V' := [⟨v, i, j, d⟩]) c
      (ocast R rfl (wword_single (W := X.wholeLifts) ⟨v, i, j, d⟩).symm (X.wholeLifts.unit ⟨v, i, j, d⟩))) ∧
    tpAlong Ch Lw (U := []) (ocut R e.1 (ocast R rfl (wword_single (W := X.wholeLifts) ⟨v, i, j, d⟩).symm
        (X.wholeLifts.unit ⟨v, i, j, d⟩))) =
      ocut R k.1 (ocast R rfl (wword_single (W := X.wholeLifts) ⟨v, i, j, d⟩).symm (X.wholeLifts.unit ⟨v, i, j, d⟩)) ∧
    tpAlong Ch Lw (ocut R e.1 (X.wholeLifts.projWord [⟨v, i, j, d⟩])) =
      ocut R k.1 (X.wholeLifts.projWord [⟨v, i, j, d⟩]) := by
  obtain ⟨pu, hu, -, hp, -⟩ := tpAlong_numbered_summands hCh hW snake hR hrd hri hra hek ⟨v, i, j, d⟩
  exact ⟨rfl, pu, hu, hp⟩

end Vacua

end SymPlGH.Paper.Section15Steps

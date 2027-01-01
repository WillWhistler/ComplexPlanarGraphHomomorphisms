module

public import SymPlGH.Evaluation.Odd.Record.PathAction
public import SymPlGH.Evaluation.Odd.Record.HullRankOne

/-!
# The rank-one bent density and the density of an interval on a path

See Section 15.

For a state `v` on a path `U` of pieces, fixed by the readers of the path and twisted by `α_g`, with the path live from
the member `e = α_g(e₀)`, the bend `x = bend_U(v v^*)` acts as `v v^*` (`act_bend`), so the pairing of the unit with
`x` is the bend trace of `v v^*` (`bendTrace_act`): when that pairing is the scalar `c` on `e`, the density `v^* v` is
`c` on the input cut `e₀` (`WholeLifts.oadj_ocomp_of_bentDensity`). On a path `L M R'` along which `e` reaches
`k = α_g(k₀)` after `L`, the action of the cut bend `k bend_M(v_B v_B^*)` of a state `v_B` of the interval, between
the readers of `L` and `R'`, multiplies the state `(Θ_L ⊗ v_B ⊗ Θ_{R'}) y` cut by `e` by the scalar `c` of `v_B` on `k₀`
(`WholeLifts.ocut_sandwich_act_bend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- The density of a state is a bimodule map when the state is twisted, right-linear and left-linear. -/
theorem obimod_ocomp_oadj_twisted {w : List (Fin R.letters)} (v : R.OMap [] w) {g : R.Perms}
    (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvl : R.OLin laws v) (hvL : R.LeftLinear v) :
    R.OBimod laws (ocomp laws v (oadj laws v)) :=
  ⟨R.leftLinear_compNode laws hvL _, leftComm_ocomp_oadj laws v hv, olin_ocomp hvl (olin_oadj hvl)⟩

/-- The density of a state fixed by the readers of its path is fixed by the readers on both sides. -/
theorem readerWord_density {U : List (Fin p)} (hra : oadj laws (readerWord laws rd U) = readerWord laws rd U)
    (v : R.OMap [] (U.map base)) (hvr : ocomp laws (readerWord laws rd U) v = v) :
    ocomp laws (readerWord laws rd U) (ocomp laws (ocomp laws v (oadj laws v)) (readerWord laws rd U)) =
      ocomp laws v (oadj laws v) := by
  have hvr' : ocomp laws (oadj laws v) (readerWord laws rd U) = oadj laws v := by
    rw [← hra, ← oadj_ocomp, hvr]
  rw [← ocomp_assoc laws v (oadj laws v), hvr', ocomp_assoc, hvr]

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)

include hW hC hRd hrb hri hra snake in
/-- **The scalar of the bent density** (Section 15): for a state `v` of a path `U` live from `e = α_g(e₀)`, fixed by
the readers of the path, twisted by `α_g` and linear on both sides, with `x = bend_U(v v^*)` neutral, if the pairing of
the unit with `x` is the scalar `c` on `e` then `v^* v` is `c` on `e₀`. -/
theorem oadj_ocomp_of_bentDensity (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    (v : R.OMap [] (U.map base)) {g : R.Perms} (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v))
    (hvl : R.OLin laws v) (hvL : R.LeftLinear v) (hvr : ocomp laws (readerWord laws rd U) v = v)
    {e₀ : R.Reg → L.K} (he₀ : R.IsCentral e₀) (hge : R.slotAction g *ᵥ e₀ = e.1)
    (hx : W.NeutralMap (U := []) (W.bend Ch U (ocomp laws v (oadj laws v)))) {c : L.K}
    (hc : ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) (W.bend Ch U (ocomp laws v (oadj laws v)))) =
      c • ocut R e.1 (oid laws [])) :
    ocut R e₀ (ocomp laws (oadj laws v) v) = c • ocut R e₀ (oid laws []) := by
  have h1 := bendTrace_act hW hC hrb snake hri hra hlsupp U he hx
  rw [act_bend hW hC hRd hrb snake U (obimod_ocomp_oadj_twisted v hv hvl hvL),
    readerWord_density (oadj_readerWord_of hrb hra U) v hvr, hc, ← hge] at h1
  exact ocut_oadj_ocomp_of_bendTrace snake hb v hv hvl he₀ c h1

include hW hC hRd hrb hri hra snake in
/-- **The action of the cut density of an interval fixes the state up to its scalar** (Theorem 15.20, the range identity
`J f = f`): on a path `L M R'` along which `e` reaches `k = α_g(k₀)` after `L`, for a state `v_B` of `M` fixed by its
readers, twisted by `α_g` and linear on both sides, with `v_B^* v_B` equal to `c` on `k₀`, the action of
`k bend_M(v_B v_B^*)` between the readers of `L` and `R'` multiplies `(Θ_L ⊗ v_B ⊗ Θ_{R'}) y` cut by `e` by `c`. -/
theorem ocut_sandwich_act_bend (Lw Mw Rw : List (Fin p)) {e k : W.Atom} (he : W.trm rd e Lw = some k)
    (vB : R.OMap [] (Mw.map base)) {g : R.Perms} (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) vB))
    (hvl : R.OLin laws vB) (hvL : R.LeftLinear vB) (hvr : ocomp laws (readerWord laws rd Mw) vB = vB)
    {k₀ : R.Reg → L.K} (hk₀ : R.IsCentral k₀) (hkk : R.prod k₀ k₀ = k₀) (hgk : R.slotAction g *ᵥ k₀ = k.1)
    {c : L.K} (hc : ocut R k₀ (ocomp laws (oadj laws vB) vB) = c • ocut R k₀ (oid laws []))
    (y : R.OMap [] (Lw.map base ++ [] ++ Rw.map base)) :
    ocut R e.1 (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw)
        (W.act Ch Mw (ocut R k.1 (W.bend Ch Mw (ocomp laws vB (oadj laws vB)))))) (readerWord laws rd Rw))
      (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) vB) (readerWord laws rd Rw)) y)) =
    c • ocut R e.1 (ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) vB) (readerWord laws rd Rw)) y) := by
  have hPL := obimod_readerWord_of laws hrb Lw
  have hPR := obimod_readerWord_of laws hrb Rw
  have hP : ocut R e.1 (readerWord laws rd Lw) = rcut laws (R.slotAction g *ᵥ k₀) (readerWord laws rd Lw) := by
    rw [hgk]
    exact W.trm_some rd e Lw k he
  rw [act_ocut hW hC Mw k.2.1.1, act_bend hW hC hRd hrb snake Mw (obimod_ocomp_oadj_twisted vB hv hvl hvL),
    readerWord_density (oadj_readerWord_of hrb hra Mw) vB hvr, ← hgk]
  exact ocut_sandwich_density _ _ vB hv hvl hvL hk₀ hkk hc hPL.2.2 (readerWord_idem_of laws hrb hri Lw) hPR.2.1
    (readerWord_idem_of laws hrb hri Rw) e.2.1.1 hP y

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

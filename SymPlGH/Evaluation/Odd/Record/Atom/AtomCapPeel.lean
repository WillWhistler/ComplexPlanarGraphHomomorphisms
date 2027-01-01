module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapContraction
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue

@[expose] public section

attribute [local simp] Function.swap

/-!
# Peeling a genuine cap off a cut density

Lemma 15.23 (the block densities are marginals of the actual whole density), Lemma 15.17.

For the physical cap `J = Θ_L ⊗ σ ⊗ Θ_R` of a genuine cap on `[b, a]` between `Lw` and `Rw`, at an atom `e` from which
`Lw` reaches the atom `k` where the Gram of the cup is `a₀`, and a density `X` on `Lw ++ Rw` fixed by the readers:

* the trace of the cut `e (J X J^†)` is `a₀` times the trace of `e X` (`trace_ocut_capJ_conj`), by `J^† J = a₀ Θ`;
* against the action of an exterior state `ι y` with the unit on the cap, the trace of `e (J X J^†)` is `a₀` times
  the trace of `e X` against the action of `y` (`trace_act_capJ_conj`), by `J act(y) = act(ι y) J`;
* against the action of the placed transport `z̃` of the normalized density of the cap, the trace of
  `e (J X J^†)` is the trace of `e (J X J^†)` (`trace_mid_capJ_conj`), by `J J^† = a₀ act(z̃)`.

So the trace of a placed state against a cut cup density is kept by peeling a cap off the cup state, the other
placed states being exterior to the cap, and the placed density of the peeled cap keeps it.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- The trace at the unit of a composite does not depend on the order. -/
alias trace_atUnit_ocomp_comm := SymPlGH.Evaluation.Odd.Record.RecordDatum.trace_ocomp_comm

/-- The trace at the unit of a multiple. -/
theorem trace_atUnit_smul {u : List (Fin R.letters)} (c : L.K) (f : R.OMap u u) :
    Matrix.trace (atUnit (R.regAlgebra laws) (c • f)) = c * Matrix.trace (atUnit (R.regAlgebra laws) f) := by
  have h : atUnit (R.regAlgebra laws) (c • f) = c • atUnit (R.regAlgebra laws) f := by
    ext p q
    simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h, Matrix.trace_smul, smul_eq_mul]

/-- **A bimodule map passes the cut by a central element inside a trace**: `Tr(A (z B)) = Tr(z (A B))`. -/
theorem trace_ocomp_ocut {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z) {A : R.OMap v u}
    (hA : R.OBimod laws A) (B : R.OMap u v) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws A (ocut R z B))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws A B))) := by
  rw [ocomp_ocut_right laws hz _ _ hA.1 hA.2.1]

namespace WholeLifts

variable {W : R.WholeLifts laws} {rd : R.PieceReaders base}

section Peel

variable (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hrb in
/-- The cap `capJ` of a pair of dual pieces is a bimodule map. -/
theorem obimod_capJ (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) :
    R.OBimod laws (capJ laws rd b a hba Lw Rw) :=
  obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_readerWord_of laws hrb Lw)
    (obimod_capState hrb b a hba)) (obimod_readerWord_of laws hrb Rw))

include hrb hri hra in
/-- **Peeling a cap off a cut density multiplies its trace by the Gram** (Section 15): `Tr(e (J X J^†)) =
a₀ Tr(e X)` for `X` fixed by the readers of the surviving word, `J^† J = a₀ Θ` at `e`. -/
theorem trace_ocut_capJ_conj (b a : Fin p) (hba : base a = R.dual (base b)) (e k : W.Atom) (Lw Rw : List (Fin p))
    (hek : W.trm rd e Lw = some k) (a₀ : L.K)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    (X : R.OMap ((Lw ++ Rw).map base) ((Lw ++ Rw).map base))
    (hX : ocomp laws (readerWord laws rd (Lw ++ Rw)) X = X) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws (ocomp laws (capJ laws rd b a hba Lw Rw) X)
        (oadj laws (capJ laws rd b a hba Lw Rw))))) =
      a₀ * Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 X)) := by
  have hJ := obimod_capJ hrb b a hba Lw Rw
  have hJa := obimod_oadj laws hJ
  rw [ocut_ocomp, trace_atUnit_ocomp_comm, trace_ocomp_ocut e.2.1.1 hJa, ocomp_assoc, ocut_ocomp,
    capJ_adj_capJ hrb hri hra b a hba e k Lw Rw hek a₀ hgram, ocomp_smul_left, trace_atUnit_smul, ← ocut_ocomp, hX]

include hrb hri hra in
/-- **Peeling a cap keeps the traces against the exterior states, up to the Gram** (Section 15): for an exterior
state `y` on the surviving word with `J act(y) = act(ι y) J`, `Tr(act(ι y)^† e (J X J^†)) = a₀ Tr(act(y)^† e X)`. -/
theorem trace_act_capJ_conj (b a : Fin p) (hba : base a = R.dual (base b)) (e k : W.Atom) (Lw Rw : List (Fin p))
    (hek : W.trm rd e Lw = some k) (a₀ : L.K)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    (X : R.OMap ((Lw ++ Rw).map base) ((Lw ++ Rw).map base))
    (hX : ocomp laws (readerWord laws rd (Lw ++ Rw)) X = X)
    (A : R.OMap ((Lw ++ [b, a] ++ Rw).map base) ((Lw ++ [b, a] ++ Rw).map base))
    (A' : R.OMap ((Lw ++ Rw).map base) ((Lw ++ Rw).map base))
    (hcomm : ocomp laws A (capJ laws rd b a hba Lw Rw) = ocomp laws (capJ laws rd b a hba Lw Rw) A') :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws A) (ocut R e.1 (ocomp laws
        (ocomp laws (capJ laws rd b a hba Lw Rw) X) (oadj laws (capJ laws rd b a hba Lw Rw)))))) =
      a₀ * Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws A') (ocut R e.1 X))) := by
  have hJ := obimod_capJ hrb b a hba Lw Rw
  have hJa := obimod_oadj laws hJ
  -- the adjoint of the intertwining
  have hcomm' : ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw)) (oadj laws A) =
      ocomp laws (oadj laws A') (oadj laws (capJ laws rd b a hba Lw Rw)) := by
    have h := congrArg (oadj laws) hcomm
    rwa [oadj_ocomp, oadj_ocomp] at h
  -- the cut after the cap, the adjoint of the cap cycled to the front and moved past the action
  rw [ocut_ocomp, ocomp_assoc, trace_atUnit_ocomp_comm, ocomp_assoc, hcomm', ← ocomp_assoc,
    ocomp_ocut_right laws e.2.1.1 _ _ hJa.1 hJa.2.1, ocomp_assoc, ocut_ocomp,
    capJ_adj_capJ hrb hri hra b a hba e k Lw Rw hek a₀ hgram, ocomp_smul_left, ocomp_smul_right, trace_atUnit_smul,
    ← ocut_ocomp, hX]

include hrb hri hra in
/-- **The placed density of the peeled cap keeps the trace** (Section 15): for a bimodule map `A` acting at `e` as
`J J^† / a₀` (`J J^† = a₀ act(z̃)`), `Tr(A^† e (J X J^†)) = Tr(e (J X J^†))` for `X` fixed by the readers of the
surviving word, the Gram `a₀ ≠ 0` being self-conjugate. -/
theorem trace_mid_capJ_conj (b a : Fin p) (hba : base a = R.dual (base b)) (e k : W.Atom) (Lw Rw : List (Fin p))
    (hek : W.trm rd e Lw = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0) (ha₀c : R.conj a₀ = a₀)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    (X : R.OMap ((Lw ++ Rw).map base) ((Lw ++ Rw).map base))
    (hX : ocomp laws (readerWord laws rd (Lw ++ Rw)) X = X)
    (A : R.OMap ((Lw ++ [b, a] ++ Rw).map base) ((Lw ++ [b, a] ++ Rw).map base)) (hA : R.OBimod laws A)
    (hJJ : ocut R e.1 (ocomp laws (capJ laws rd b a hba Lw Rw) (oadj laws (capJ laws rd b a hba Lw Rw))) =
      a₀ • ocut R e.1 A) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws A) (ocut R e.1 (ocomp laws
        (ocomp laws (capJ laws rd b a hba Lw Rw) X) (oadj laws (capJ laws rd b a hba Lw Rw)))))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws
        (ocomp laws (capJ laws rd b a hba Lw Rw) X) (oadj laws (capJ laws rd b a hba Lw Rw))))) := by
  have hJ : R.OBimod laws (capJ laws rd b a hba Lw Rw) := obimod_capJ hrb b a hba Lw Rw
  have hadj := capJ_adj_capJ hrb hri hra b a hba e k Lw Rw hek a₀ hgram
  generalize capJ laws rd b a hba Lw Rw = J at hJ hadj hJJ ⊢
  have hJa := obimod_oadj laws hJ
  have hAa := obimod_oadj laws hA
  have hec : R.IsCentral e.1 := e.2.1.1
  -- the cut adjoint of `A` is `a₀⁻¹ e (J J^†)`
  have hJJa : oadj laws (ocomp laws J (oadj laws J)) = ocomp laws J (oadj laws J) := by
    rw [oadj_ocomp, oadj_oadj laws _ hJ.1]
  have hcA : ocut R e.1 A = a₀⁻¹ • ocut R e.1 (ocomp laws J (oadj laws J)) := by
    rw [hJJ, smul_smul, inv_mul_cancel₀ ha₀, one_smul]
  have hcAa : ocut R e.1 (oadj laws A) = a₀⁻¹ • ocut R e.1 (ocomp laws J (oadj laws J)) := by
    have h1 : ocut R e.1 (oadj laws A) = oadj laws (ocut R e.1 A) := by
      rw [oadj_ocut laws hec A hA.2.1, e.2.2.1]
    have hJJb : R.OBimod laws (ocomp laws J (oadj laws J)) := obimod_ocomp hJ hJa
    rw [h1, hcA, oadj_smul, oadj_ocut laws hec _ hJJb.2.1, e.2.2.1, hJJa, map_inv₀, ha₀c]
  -- `J J^† J X J^† = a₀ J X J^†` at `e`, by `J^† J = a₀ Θ`
  have hmid : ocut R e.1 (ocomp laws (ocomp laws J (oadj laws J)) (ocomp laws (ocomp laws J X) (oadj laws J))) =
      a₀ • ocut R e.1 (ocomp laws (ocomp laws J X) (oadj laws J)) := by
    have e1 : ocomp laws (ocomp laws J (oadj laws J)) (ocomp laws (ocomp laws J X) (oadj laws J)) =
        ocomp laws J (ocomp laws (ocomp laws (oadj laws J) J) (ocomp laws X (oadj laws J))) := by
      simp only [ocomp_assoc]
    have e2 : ocomp laws (readerWord laws rd (Lw ++ Rw)) (ocomp laws X (oadj laws J)) =
        ocomp laws X (oadj laws J) := by
      rw [ocomp_assoc, hX]
    rw [e1, ← ocomp_ocut_right laws hec _ _ hJ.1 hJ.2.1, ocut_ocomp, hadj, ocomp_smul_left, ← ocut_ocomp, e2,
      ocomp_smul_right, ocomp_ocut_right laws hec _ _ hJ.1 hJ.2.1, ocomp_assoc]
  rw [trace_ocomp_ocut hec hAa, ocut_ocomp, hcAa, ocomp_smul_left, trace_atUnit_smul, ← ocut_ocomp, hmid,
    trace_atUnit_smul, ← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]

end Peel

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

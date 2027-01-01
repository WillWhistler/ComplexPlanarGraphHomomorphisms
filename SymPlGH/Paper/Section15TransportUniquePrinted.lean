module

public import SymPlGH.Paper.Section15StepsTransportUnique
public import SymPlGH.Evaluation.Odd.Record.Verification

/-!
# Lemma 15.75 (T2a) at the readers of the pieces

The readers of the pieces (Lemma 15.17) are bimodule maps, idempotent and self-adjoint (`VerShared.obimod_reader`,
`VerShared.reader_idem`, `VerShared.oadj_reader`), so the transport clause (T2a) of Lemma 15.75 holds at them with no
hypothesis on the readers.

* `lemma_15_75_T2a_printed`: Lemma 15.75 (T2a) at the readers of the pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **Lemma 15.75 (T2a)** at the readers of the pieces: let `e T₁ = T₁ k ≠ 0`. For every map `g` of the lifts from
`X♮` to `X′♮` cut by `e`, the transport `tp_{T₁}(g)` is a map of the lifts cut by `k` with
`R_{X′,T₁}(g ⊗ 1) = (1 ⊗ tp_{T₁}(g)) R_{X,T₁}`; it is the only map of bimodules from `k X♮` to `k X′♮` with this
equation on `e X♮ ⊗ T₁`; and it is realisable when `g` is. The clauses are those of `lemma_15_75_T2a`. -/
theorem lemma_15_75_T2a_printed (V : VerShared R laws)
    {Ch : W.LocalCharts V.reader} (hC : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws V.reader)
    {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} (hA : W.Actual CL X Ch)
    {Lw : List (Fin V.pieces)} {e k : W.Atom} (hek : W.trm V.reader e Lw = some k) {U U' : List W.T}
    (g : R.OMap (W.wword U) (W.wword U')) (hg : W.NeutralAt e g) :
    W.NeutralAt k (tpAlong Ch Lw g) ∧
    ocomp laws (W.rpassWord V.reader Lw U') (otensor laws g (oid laws (Lw.map V.base))) =
      ocomp laws (otensor laws (oid laws (Lw.map V.base)) (tpAlong Ch Lw g)) (W.rpassWord V.reader Lw U) ∧
    (∀ h : R.OMap (W.wword U) (W.wword U'), R.OBimod laws h → ocut R k.1 h = h →
      ocomp laws h (W.projWord U) = h →
      ocut R e.1 (ocomp laws (W.rpassWord V.reader Lw U') (otensor laws g (oid laws (Lw.map V.base)))) =
        ocut R e.1 (ocomp laws (otensor laws (oid laws (Lw.map V.base)) h) (W.rpassWord V.reader Lw U)) →
      h = tpAlong Ch Lw g) ∧
    (g ∈ W.actSpan CL X e.1 U U' → tpAlong Ch Lw g ∈ W.actSpan CL X k.1 U U') :=
  lemma_15_75_T2a hC hW snake hR V.obimod_reader V.reader_idem V.oadj_reader hA hek g hg

end SymPlGH.Paper.Section15Steps

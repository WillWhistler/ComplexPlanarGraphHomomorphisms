module

public import SymPlGH.Paper.Section15StepsTransportAlong
public import SymPlGH.Paper.Section15StepsTransportCore

/-!
# Lemma 15.73 ((T0) passing a piece), as printed

* `lemma_15_73`: **Lemma 15.73**: for whole lifts with their laws and readers of pieces passed by every lift (bimodule
  maps that are self-adjoint idempotents), the passage of a word of lifts through a piece is a unitary bimodule map
  between the two cut products, passed by every lift and commuting with the lifted maps (`piecePassage_unitary`), also
  for the readers cut by a central self-adjoint idempotent (`piecePassageUnitary_cut`); and tensoring with a piece is
  faithful on the maps cut at either of its ends (`piece_tensor_faithful`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **Lemma 15.73** ((T0) passing a piece): with the laws of the whole lifts, of their local charts and of the readers
of the pieces (bimodule maps, self-adjoint idempotents, passed by every lift), (a) for every piece `a` and word `U` of
lifts the passage `R_{U,a}` is a unitary from `U ⊗ Θ_a` onto `Θ_a ⊗ U`, a bimodule map, passed by every lift, and it
commutes with every map of the lifts that the letters pass; the same holds for the readers cut by any central
self-adjoint idempotent; and (b) at a cut `e` from which the reader of `a` reaches the cut `k`, tensoring with the
piece is faithful on the maps of the lifts cut by `e` and on the bimodule maps cut by `k`. -/
theorem lemma_15_73_core {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
    (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) :
    PiecePassageUnitary W rd ∧
    (∀ {rd₀ : R.PieceReaders base} {e : R.Reg → L.K}, W.ReaderLaws (cutReaders R e rd₀) →
      (∀ a, R.OBimod laws (rd₀ a)) → (∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) → (∀ a, oadj laws (rd₀ a) = rd₀ a) →
      R.IsCentral e → R.prod e e = e → R.star e = e → PiecePassageUnitary W (cutReaders R e rd₀)) ∧
    ∀ (a : Fin p) (e k : W.Atom), W.reach rd a e = some k → PieceTensorFaithful W rd a e k :=
  ⟨fun a U => piecePassage_unitary hW hR hrd hri hra a U,
    fun hR' hrd₀ hri₀ hra₀ hc hcc hcs => piecePassageUnitary_cut hW hR' hrd₀ hri₀ hra₀ hc hcc hcs,
    fun _ _ _ hek => piece_tensor_faithful hCh hW snake hR hrd hri hra hek⟩

end SymPlGH.Paper.Section15Steps

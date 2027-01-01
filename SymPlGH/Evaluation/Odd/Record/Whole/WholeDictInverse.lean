module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsTransport

/-!
# The stored block of an inverse transport

Theorem 15.20 (the block densities are actual normalized projection states on finitely many rays,
each stored once), Lemma 15.17 (the transport through a piece and its inverse by the mate),
Lemma 15.24 (one common index set, each block tagged by its member; the transport lookups).

Along a path of pieces from an atom `e` reaching an atom `k`, let the inverse transport carry the neutral maps at `e`
to neutral maps and be inverse to the transport on the neutral maps at the two atoms (the inverse laws of the
transport between the atoms). Then:

* `normProj_transportPathInv`: the inverse transport of a normalized projection state at `e` is a normalized
  projection state at `k` (the transport is injective on the neutral maps at `k` and carries products of states, the
  unit trace, the norm pairing and the unit at `k` to those at `e`);
* `StoredTable.op_transportPathInv`: it is read at `k` as `β_b β_b^†` for a stored block `b` at `k` on the same word,
  `β_b` homogeneous.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- **The inverse transport of a normalized projection state is one** (Section 15): along a path from `e`
reaching `k`, given the inverse laws of the transport between the atoms, a normalized projection state at `e` goes to
one at `k`. -/
theorem normProj_transportPathInv (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hT : W.TransportStateLaws Ch)
    (neutral_inv : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
      ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
        W.NeutralMap (W.transportPathInv Ch Lw g))
    (inv_transport : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
      ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt k f →
        W.transportPathInv Ch Lw (W.transportPath Ch Lw f) = f)
    (transport_inv : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
      ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
        W.transportPath Ch Lw (W.transportPathInv Ch Lw g) = g)
    (Lw : List (Fin p)) {e k : W.Atom} (hek : W.trm rd e Lw = some k) {M : List (Fin p)}
    {x : R.OMap [] (W.wword (M.map Ch.ty))} (hx : W.NormProj CL X Ch e M x) :
    W.NormProj CL X Ch k M (W.transportPathInv Ch (U := []) Lw x) := by
  have hxN := hx.neutralAt
  have hyN : W.NeutralAt k (U := []) (W.transportPathInv Ch (U := []) Lw x) :=
    ⟨neutral_inv hek hxN, (transportPathInv_ocut hW hrdb Lw hek (U := []) x hxN.1.1).symm.trans
      (congrArg (W.transportPathInv Ch Lw) hxN.2)⟩
  have hτy : W.transportPath Ch (U := []) Lw (W.transportPathInv Ch (U := []) Lw x) = x := transport_inv hek hxN
  have hinj : ∀ {U U' : List W.T} {f g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt k f → W.NeutralAt k g →
      W.transportPath Ch Lw f = W.transportPath Ch Lw g → f = g := fun hf hg h =>
    (inv_transport hek hf).symm.trans ((congrArg (W.transportPathInv Ch Lw) h).trans (inv_transport hek hg))
  have hcomp : ∀ {g : R.OMap (W.wword (M.map Ch.ty)) (W.wword [])}, W.NeutralMap g →
      W.NeutralAt k (U := []) (U' := []) (ocomp laws g (W.transportPathInv Ch (U := []) Lw x)) := fun hg =>
    ⟨neutralMap_ocomp hW hyN.1 hg, (ocomp_ocut_right laws k.2.1.1 _ _ hg.1.1 hg.1.2.1).symm.trans
      (congrArg (ocomp laws _) hyN.2)⟩
  have hunit : W.NeutralAt k (U := []) (U' := []) (ocut R k.1 (oid laws [])) :=
    ⟨neutralMap_ocut hW k.2.1 (neutralMap_oid_nil hW), ocut_ocut_atom k _⟩
  refine ⟨hA.transportInv hW hrdb hrdadj Lw hek hx.1 hyN.1, ?_, ?_, ?_⟩
  · refine hinj (neutralAt_stateMul hW M hyN hyN) hyN ((hT.stateMul Lw hek hyN hyN).trans ?_)
    exact (congrArg (fun z => W.stateMul _ z z) hτy).trans (hx.2.1.trans hτy.symm)
  · refine hinj (hcomp (neutralMap_oadj hW (neutralMap_unitWord hW _))) hunit
      ((hT.unitTrace Lw hek hyN).symm.trans ?_)
    exact (congrArg (ocomp laws (oadj laws (W.unitWord (M.map Ch.ty)))) hτy).trans
      (hx.2.2.1.trans (hT.cutUnit Lw hek).symm)
  · refine hinj (hcomp (neutralMap_oadj hW hyN.1)) hunit ((hT.pairing Lw hek hyN hyN).symm.trans ?_)
    exact (congrArg (fun z => ocomp laws (oadj laws z) z) hτy).trans (hx.2.2.2.trans (hT.cutUnit Lw hek).symm)

variable {sp : Fin p → ℕ} {par : W.Atom → Fin p → ℕ → ZMod 2} {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e}
  {bound : ℕ} {F : W.Atom → Prop}

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

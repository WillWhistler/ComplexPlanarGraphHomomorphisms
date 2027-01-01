module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholePrefixFacts
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.PathNeutral
public import SymPlGH.Evaluation.Odd.Record.PathMul
public import SymPlGH.Evaluation.Odd.Record.WindowFusedAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPrefix
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws

/-!
# The laws of the whole lifts along a prefix of caps, proved

See Section 15.

The three groups of laws used along a prefix of caps hold for the whole lifts with local charts whose readers are
idempotent self-adjoint bimodule maps, with standard snakes:

* the transport law along a path (`transportFacts_of`), by the transport square on the readers
  (`transportPath_gap`);
* the gap law, the neutrality of bends, the exterior gap law and the multiplicativity of the action (`w3Facts_of`);
  the bend of a reader-fixed bimodule map passed by every whole type is neutral once the passage with the identity of
  a whole type is turned into the passage with its range projection (`passesMap_of_passPhys`);
* the laws of the readings (`readingFacts_of`), given a reading with its laws at every atom: the compression by a
  placed idempotent state of counit one is read at the atom (`AtomReading.compress_placeMidP`), the transport of
  products, of the counit and of the cut unit are those of the whole lifts, and products of states at an atom are
  states at the atom (`neutralAt_stateMulW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The passage of a whole type with its identity is its passage with its range projection**: a left-linear
endomorphism passed by a whole type through its identity is passed through its range projection. -/
theorem passesMap_of_passPhys (hW : W.Laws) (t : W.T) {w : List (Fin R.letters)} {B : R.OMap w w}
    (hB : R.LeftLinear B)
    (h : ocomp laws (W.passPhys t w) (otensor laws (oid laws (W.word t)) B) =
      ocomp laws (otensor laws B (oid laws (W.word t))) (W.passPhys t w)) : W.PassesMap t B := by
  unfold PassesMap
  rw [otensor_eq_ocomp_left (W.proj t) B hB, ocomp_assoc, passPhys_proj hW, h,
    otensor_eq_ocomp_left B (W.proj t) (hW.obimod_proj t).1, ← ocomp_assoc, passPhys_range hW]

/-- **The product of two states at an atom is a state at the atom.** -/
theorem neutralAt_stateMulW (hW : W.Laws) {e : W.Atom} {U : List W.T} {x y : R.OMap [] (W.wword U)}
    (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    W.NeutralAt e (U := []) (W.stateMul U x y) := by
  rw [LocalCharts.stateMul_eq U x y]
  exact neutralAt_ocomp_of_neutralMap hW (LocalCharts.neutralAt_otensor hW hx hy) (neutralMap_mulWord hW U)

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)

include hW hC hR hrb hri hra snake in
/-- **The transport law along a path holds** (Lemma 15.17). -/
theorem transportFacts_of : TransportFacts Ch :=
  ⟨transportPath_gap hW hrb hri hR hra snake hC⟩

include hW hC hR hrb hri hra snake in
/-- **The gap laws and the multiplicativity of the action hold** (for Lemma 15.23). -/
theorem w3Facts_of : W3Facts Ch where
  act_gap := act_gap hW hC hrb hR hri snake (transportPath_gap hW hrb hri hR hra snake hC)
  neutralMap_bend U _ hB _ hp := neutralMap_bend hW hC U hB fun t => passesMap_of_passPhys hW t hB.1 (hp t)
  act_placeExt_comm := act_placeExt_comm hW hC hrb hR hri snake
  act_stateMul U e _ _ _ _ hx hy := congrArg (ocut R e.1) (act_stateMul hW hC U hx.1.1 hy.1.1)

end WholeLifts

end RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd}

/-- **The laws of the readings at the atoms hold** (for Lemma 15.23), given a reading with its laws at every
atom with the spin dimensions and parities of `V`. -/
theorem readingFacts_of (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    (z : R.Reg → L.K) (hread : ∀ e : W.Atom, R.prod e.1 z = e.1 → ∃ ρ : W.AtomReading Ch.ty V.spin V.parity e, ρ.Laws) :
    ReadingFacts Ch z where
  compress e he Lw M Rw _ hy hyy hyt _ hx :=
    Exists.elim (hread e he) fun _ hρ => AtomReading.compress_placeMidP hW hρ Lw M Rw hy hyy hyt hx
  transport_stateMul := LocalCharts.transportPath_stateMul hC hW snake hR hrb hri hra
  transport_counit := LocalCharts.transportPath_unitTrace hC hW snake hR hrb hri hra
  transport_cut := LocalCharts.transportPath_cutUnit hC hW snake hR hrb hri hra
  neutralAt_stateMul _ _ _ _ hx hy := neutralAt_stateMulW hW hx hy
  neutralAt_placeMid _ Lw M Rw _ hy := neutralAt_placeMidP hW Ch.ty Lw M Rw hy
  neutralAt_placeExt _ Lw M Rw _ hy := neutralAt_placeExtP hW Ch.ty Lw M Rw hy
  neutralAt_midTrace _ Lw M Rw _ _ hy hx := neutralAt_midTraceP hW Ch.ty Lw M Rw hy hx

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.PathSplit
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPieces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the whole lifts used along a prefix of caps

Lemma 15.17 (the transport through a path; the letter algebras), Theorem 15.20 and Lemma 15.23 (the gap law; a
state supported on a rank-one projection of a subsystem is a product across it),
Lemma 15.24 (the action of the states).

Contracting the genuine caps of a prefix at an atom uses three groups of laws of the whole lifts with local charts:

* `TransportFacts`: the transport law along a path (Lemma 15.17): along a path from `e` reaching `k`, the transport of a
  neutral map at `k` is a neutral map at `e`, and the passage through the readers of the path carries the transport
  beside the readers to the readers beside the map;
* `W3Facts`: the gap law of the action (Section 15), the neutrality of the bend of a reader-fixed bimodule map passed by
  every whole type, the exterior gap law of a map passed by every whole word, and the multiplicativity of the action
  on the states at an atom (Section 15);
* `ReadingFacts`: the compression by a placed idempotent state of counit one (Section 15), the transport of products,
  of the counit and of the cut unit, and the neutrality at an atom of products, placements and middle traces.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The transport law along a path** (Lemma 15.17): along a path `M` from `e` reaching `k`, the transport of a neutral
map at `k` is a neutral map at `e`, and the passage through the readers of `M` carries the transport beside the readers
to the readers beside the map. -/
structure TransportFacts {rd : R.PieceReaders base} (Ch : W.LocalCharts rd) : Prop where
  spec : ∀ (M : List (Fin p)) {e k : W.Atom}, W.trm rd e M = some k →
    ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
      W.NeutralMap (transportPath Ch M f) ∧ ocut R e.1 (transportPath Ch M f) = transportPath Ch M f ∧
        ocomp laws (W.rpassWord rd M U') (otensor laws (transportPath Ch M f) (readerWord laws rd M)) =
          ocomp laws (otensor laws (readerWord laws rd M) f) (W.rpassWord rd M U)

/-- **The gap laws and the multiplicativity of the action** (for Lemma 15.23): the gap law, the neutrality of
the bend of a reader-fixed bimodule map passed by every whole type, the exterior gap law of a map passed by every whole
word, and the action of the product of two states at an atom. -/
structure W3Facts {rd : R.PieceReaders base} (Ch : W.LocalCharts rd) : Prop where
  act_gap : ∀ (Lw M Rw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {x : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralMap (U := []) x → ocut R k.1 x = x →
      ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) x))) =
        ocut R e.1 (ocast R (by simp) (by simp)
          (otensor laws (otensor laws (readerWord laws rd Lw) (W.act Ch M x)) (readerWord laws rd Rw)))
  neutralMap_bend : ∀ (U : List (Fin p)) {B : R.OMap (U.map base) (U.map base)}, R.OBimod laws B →
    ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U)) = B →
    (∀ t : W.T, ocomp laws (W.passPhys t (U.map base)) (otensor laws (oid laws (W.word t)) B) =
      ocomp laws (otensor laws B (oid laws (W.word t))) (W.passPhys t (U.map base))) →
    W.NeutralMap (U := []) (W.bend Ch U B)
  act_placeExt_comm : ∀ (Lw M Rw : List (Fin p)) {s : R.OMap [] (M.map base)}, R.OBimod laws s →
    (∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
        (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U)) →
    ∀ {y : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))}, R.OBimod laws y →
      ocomp laws (W.act Ch (Lw ++ M ++ Rw) (W.placeExtP Ch.ty Lw M Rw y))
          (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
            (otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw))) =
        ocomp laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
            (otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw)))
          (W.act Ch (Lw ++ Rw) y)
  act_stateMul : ∀ (U : List (Fin p)) {e k : W.Atom}, W.trm rd e U = some k →
    ∀ {x y : R.OMap [] (W.wword (U.map Ch.ty))}, W.NeutralAt e (U := []) x → W.NeutralAt e (U := []) y →
      ocut R e.1 (W.act Ch U (W.stateMul _ x y)) = ocut R e.1 (ocomp laws (W.act Ch U x) (W.act Ch U y))

/-- **The laws of the readings at the atoms used along a prefix** (for Lemma 15.23): a placed idempotent state of
counit one compresses every state at the atom, the transport carries products, the counit and the cut unit, and
products, placements and middle traces of states at an atom are states at the atom. -/
structure ReadingFacts {rd : R.PieceReaders base} (Ch : W.LocalCharts rd) (z : R.Reg → L.K) : Prop where
  compress : ∀ (e : W.Atom), R.prod e.1 z = e.1 → ∀ (Lw M Rw : List (Fin p)) {y : R.OMap [] (W.wword (M.map Ch.ty))},
    W.NeutralAt e (U := []) y → W.stateMul _ y y = y →
    ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) y = ocut R e.1 (oid laws []) →
    ∀ {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))}, W.NeutralAt e (U := []) x →
      W.stateMul _ (W.stateMul _ (W.placeMidP Ch.ty Lw M Rw y) x) (W.placeMidP Ch.ty Lw M Rw y) =
        W.stateMul _ (W.placeExtP Ch.ty Lw M Rw (W.midTraceP Ch.ty Lw M Rw y x)) (W.placeMidP Ch.ty Lw M Rw y)
  transport_stateMul : ∀ (Lw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U : List W.T} {x y : R.OMap [] (W.wword U)}, W.NeutralAt k (U := []) x → W.NeutralAt k (U := []) y →
      transportPath Ch Lw (U := []) (W.stateMul U x y) =
        W.stateMul U (transportPath Ch Lw (U := []) x) (transportPath Ch Lw (U := []) y)
  transport_counit : ∀ (Lw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U : List W.T} {x : R.OMap [] (W.wword U)}, W.NeutralAt k (U := []) x →
      ocomp laws (oadj laws (W.unitWord U)) (transportPath Ch Lw (U := []) x) =
        transportPath Ch Lw (U := []) (U' := []) (ocomp laws (oadj laws (W.unitWord U)) x : R.OMap [] [])
  transport_cut : ∀ (Lw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k →
    transportPath Ch Lw (U := []) (U' := []) (ocut R k.1 (oid laws []) : R.OMap [] []) = ocut R e.1 (oid laws [])
  neutralAt_stateMul : ∀ (e : W.Atom) {U : List W.T} {x y : R.OMap [] (W.wword U)},
    W.NeutralAt e (U := []) x → W.NeutralAt e (U := []) y → W.NeutralAt e (U := []) (W.stateMul U x y)
  neutralAt_placeMid : ∀ (e : W.Atom) (Lw M Rw : List (Fin p)) {y : R.OMap [] (W.wword (M.map Ch.ty))},
    W.NeutralAt e (U := []) y → W.NeutralAt e (U := []) (W.placeMidP Ch.ty Lw M Rw y)
  neutralAt_placeExt : ∀ (e : W.Atom) (Lw M Rw : List (Fin p)) {y : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))},
    W.NeutralAt e (U := []) y → W.NeutralAt e (U := []) (W.placeExtP Ch.ty Lw M Rw y)
  neutralAt_midTrace : ∀ (e : W.Atom) (Lw M Rw : List (Fin p)) {y : R.OMap [] (W.wword (M.map Ch.ty))}
    {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map Ch.ty))}, W.NeutralAt e (U := []) y → W.NeutralAt e (U := []) x →
      W.NeutralAt e (U := []) (W.midTraceP Ch.ty Lw M Rw y x)

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

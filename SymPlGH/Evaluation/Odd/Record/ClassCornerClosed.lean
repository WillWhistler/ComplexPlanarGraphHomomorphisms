module

public import SymPlGH.Evaluation.Odd.Record.ClassCornerSums
public import SymPlGH.Evaluation.Odd.Record.EntryRoute
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.AlgebraAtomSplit

/-!
# Corners passing their readers are closed below (Lemma 15.17)

Lemma 15.17 (a class closed under the transport of the readers passes them; the transported
cut is an atom of the class), Lemma 15.24.

A scalar idempotent `c` of the whole lifts passing the readers `Θ_a` has the atoms below it closed under the paths of
the readers cut by it (`RecordDatum.WholeLifts.closedBelow_cutReaders_of_passes`): if an atom `e` is carried by
`c Θ_a` to an atom `k`, then `e (c Θ_a) = (c Θ_a) k = Θ_a (c k)` is nonzero, and `c k` is a scalar central idempotent
below the atom `k`, hence `k` itself. At the wire datum, passing the readers of the slot pieces and of the genuine dual
pieces gives passing the readers of the slot pieces (`RecordDatum.ocut_eq_rcut_wireSlotReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Passing the readers of the slot pieces and genuine dual pieces gives passing the readers of the slot pieces** at
the wire datum. -/
theorem ocut_eq_rcut_wireSlotReader {W : R.WireLetters} (laws : R.Laws) (hW : W.Laws) {c : (R.adjoinWire W).Reg → L.K}
    (h : ∀ p, ocut (R.adjoinWire W) c (wireSmReader W laws p) =
      rcut (adjoinWire_laws laws hW) c (wireSmReader W laws p))
    (a : Fin R.slotPieces) :
    ocut (R.adjoinWire W) c (wireSlotReader W (adjoinWire_laws laws hW) a) =
      rcut (adjoinWire_laws laws hW) c (wireSlotReader W (adjoinWire_laws laws hW) a) :=
  ocut_eq_rcut_of_heq (congrArg (fun x => [x]) (congrFun (wemb_smBase_smSlotPiece (R := R)) a).symm)
    (congrArg (fun x => [x]) (congrFun (wemb_smBase_smSlotPiece (R := R)) a).symm)
    (heq_apply_of_heq_fun (wemb_smBase_smSlotPiece (R := R)) (F := fun x => (R.adjoinWire W).OMap [x] [x])
      (heq_wireSmReader_smSlotPiece laws hW) a).symm (h _)

namespace WholeLifts

variable {laws : R.Laws} {W : R.WholeLifts laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **A scalar idempotent passing the readers lies above every atom reached by the readers cut by it**
(Lemma 15.17). -/
theorem prod_reach_cutReaders_of_passes (rd : R.PieceReaders base) {c : R.Reg → L.K} (hcS : W.Scalar c)
    (hcc : R.prod c c = c) (hpass : ∀ a, ocut R c (rd a) = rcut laws c (rd a)) {a : Fin p} {e k : W.Atom}
    (hk : W.reach (cutReaders R c rd) a e = some k) : R.prod k.1 c = k.1 := by
  obtain ⟨hne, hek⟩ := W.reach_some hk
  have hcen : R.IsCentral c := hcS.1
  have hkA := k.2
  have hkc : R.IsCentral k.1 := hkA.1.1
  have hzi := prod_central_idem laws (e := k.1) (f := c) ⟨hkc, hkA.2.2.1⟩ ⟨hcen, hcc⟩
  have hz := hkA.2.2.2.2 (R.prod k.1 c) (W.scalar_prod hkA.1 hcS) (star_eq_of_centralIdem laws hzi.1 hzi.2) hzi.2
    (by rw [← R.prod_assoc laws, hkA.2.2.1])
  refine hz.resolve_left fun h0 => hne ?_
  have e1 : cutReaders R c rd a = rcut laws c (rd a) := hpass a
  rw [hek, e1, rcut_rcut hcen hkc, R.prod_comm_of_central hcen, h0, rcut_zero_left]

/-- **The atoms below a scalar idempotent passing the readers are closed under the paths of the readers cut by it**
(Lemma 15.17). -/
theorem closedBelow_cutReaders_of_passes (rd : R.PieceReaders base) {c : R.Reg → L.K} (hcS : W.Scalar c)
    (hcc : R.prod c c = c) (hpass : ∀ a, ocut R c (rd a) = rcut laws c (rd a)) :
    ClosedBelow W (cutReaders R c rd) c := by
  intro Lw
  induction Lw with
  | nil =>
    intro e k h he
    rw [trm_nil, Option.some.injEq] at h
    subst h
    exact he
  | cons a Lw ih =>
    intro e k h _
    rw [trm_cons, Option.bind_eq_some_iff] at h
    obtain ⟨k₀, hk₀, hU⟩ := h
    exact ih hU (prod_reach_cutReaders_of_passes rd hcS hcc hpass hk₀)

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

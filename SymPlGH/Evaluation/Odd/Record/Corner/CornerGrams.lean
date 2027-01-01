module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCutGrams
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapLaws
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces

/-!
# The Grams of the cut readers at a corner from the Grams of the readers

Lemmas 15.16 and 15.17 (central cuts; the bent Grams of the readers are the block dimension times
central idempotents), Lemma 15.17 (the dimensions of the selected pieces), notes: the reader
Grams `N_Y d = b p d`, `N_Yᵗ d = b q d`.

* The Gram of a map from the empty word cut by a central self-adjoint idempotent `c` is `c` times its Gram
  (`gramValue_ocut`).
* The Gram of an opened map of a datum read in the datum with wire letters is its Gram (`gramValue_adjoinWire_map`);
  the two bends of a reader carried to the datum with wire letters are the carried bends (`pieceCup_adjoinWire_map`,
  `pieceCap_adjoinWire_map`).
* When the two bent Grams of bimodule readers are `β_a P_a` and `β_a Q_a` with central idempotents `P_a`, `Q_a`, the
  readers cut by `c` passing the dual letters have the bent Grams `β_a (c P_a)` and `β_a (c Q_a)`, with `c P_a` and
  `c Q_a` central idempotents and `c P_a` below `c` (`cutGrams_of_grams`): the Grams of the cut readers of
  `ExteriorActions.cut_charts_laws`; the same for readers of a datum carried to the datum with wire letters
  (`wireCutGrams_of_grams`), the case of the corner of the bend datum with the wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

open WholeLifts (cutReaders)

/-- **The Gram of a cut map is the cut of the Gram**, for a central self-adjoint idempotent cut. -/
theorem gramValue_ocut {c : R.Reg → L.K} (hc : R.IsCentral c) (hcs : R.star c = c) (hcc : R.prod c c = c)
    {w : List (Fin R.letters)} {f : R.OMap [] w} (hf : R.OBimod laws f) :
    R.gramValue (atUnit (R.regAlgebra laws) (ocut R c f)) =
      R.prod c (R.gramValue (atUnit (R.regAlgebra laws) f)) := by
  obtain ⟨-, h1⟩ := oadj_ocomp_eq_ocut_gramValue (obimod_ocut hc hf)
  obtain ⟨-, h2⟩ := oadj_ocomp_eq_ocut_gramValue hf
  have hA := obimod_oadj laws hf
  have h : ocomp laws (oadj laws (ocut R c f)) (ocut R c f) =
      ocut R (R.prod c (R.gramValue (atUnit (R.regAlgebra laws) f))) (oid laws []) := by
    rw [oadj_ocut laws hc f hf.2.1, hcs, ← ocut_ocomp, ocomp_ocut_right laws hc _ _ hA.1 hA.2.1, h2,
      ocut_ocut laws, ocut_ocut laws, hcc]
  rw [h1] at h
  exact ocut_oid_nil_injective h

section Wire

variable (W : R.WireLetters) (laws) (hW : W.Laws)

/-- **The Gram of a carried map is its Gram.** -/
theorem gramValue_adjoinWire_map {w : List (Fin R.letters)} {f : R.OMap [] w} (hf : R.OBimod laws f) :
    (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
      (adjoinWireMap W [] w f)) = R.gramValue (atUnit (R.regAlgebra laws) f) := by
  have hF := (obimod_adjoinWire_map_iff laws hW f).mpr hf
  obtain ⟨-, h1⟩ := oadj_ocomp_eq_ocut_gramValue hF
  obtain ⟨-, h2⟩ := oadj_ocomp_eq_ocut_gramValue hf
  have h := congrArg (adjoinWireMap W [] [] ) h2
  rw [adjoinWire_map_ocomp laws hW, adjoinWire_map_oadj laws hW, adjoinWire_map_ocut,
    adjoinWire_map_oid laws hW] at h
  rw [h1] at h
  exact ocut_oid_nil_injective h

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The left bend of a carried reader is the carried left bend.** -/
theorem pieceCup_adjoinWire_map (rd : R.PieceReaders base) (a : Fin p) :
    pieceCup (adjoinWire_laws laws hW) (fun a => adjoinWireMap W [base a] [base a] (rd a)) a =
      adjoinWireMap W [] [base a, R.dual (base a)] (pieceCup laws rd a) := by
  have h1 : otensor (adjoinWire_laws laws hW) (adjoinWireMap W [base a] [base a] (rd a))
      (oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))]) =
      adjoinWireMap W [base a, R.dual (base a)] [base a, R.dual (base a)]
        (otensor laws (rd a) (oid laws [R.dual (base a)])) := by
    rw [show oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))] =
        adjoinWireMap W [R.dual (base a)] [R.dual (base a)] (oid laws [R.dual (base a)]) from
        (adjoinWire_map_oid laws hW [R.dual (base a)]).symm, adjoinWire_map_otensor laws hW]
    rfl
  show ocomp (adjoinWire_laws laws hW) (otensor (adjoinWire_laws laws hW) (adjoinWireMap W [base a] [base a] (rd a))
      (oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))])) (ocup (adjoinWire_laws laws hW) (wemb (base a))) = _
  rw [h1, ← adjoinWire_map_ocup W laws hW]
  exact (adjoinWire_map_ocomp laws hW _ _).symm

/-- **The right bend of a carried reader is the carried right bend.** -/
theorem pieceCap_adjoinWire_map (rd : R.PieceReaders base) (a : Fin p) :
    pieceCap (adjoinWire_laws laws hW) (fun a => adjoinWireMap W [base a] [base a] (rd a)) a =
      adjoinWireMap W [R.dual (base a), base a] [] (pieceCap laws rd a) := by
  have h1 : otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))])
      (adjoinWireMap W [base a] [base a] (rd a)) =
      adjoinWireMap W [R.dual (base a), base a] [R.dual (base a), base a]
        (otensor laws (oid laws [R.dual (base a)]) (rd a)) := by
    rw [show oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))] =
        adjoinWireMap W [R.dual (base a)] [R.dual (base a)] (oid laws [R.dual (base a)]) from
        (adjoinWire_map_oid laws hW [R.dual (base a)]).symm, adjoinWire_map_otensor laws hW]
    rfl
  show ocomp (adjoinWire_laws laws hW) (ocap (adjoinWire_laws laws hW) (wemb (base a)))
      (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))])
        (adjoinWireMap W [base a] [base a] (rd a))) = _
  rw [h1, ← adjoinWire_map_ocap W laws hW]
  exact (adjoinWire_map_ocomp laws hW _ _).symm

end Wire

section Cut

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {c : R.Reg → L.K}

/-- **The Grams of the cut readers from the Grams of the readers** (Section 15): for bimodule readers
whose bent Grams are `β_a P_a` and `β_a Q_a` with central idempotents `P_a`, `Q_a`, and a central self-adjoint
idempotent `c` passing the dual letters of the pieces, the readers cut by `c` have the bent Grams `β_a (c P_a)` and
`β_a (c Q_a)`; `c P_a` is a central idempotent below `c` and `c Q_a` an idempotent. -/
theorem cutGrams_of_grams (hc : R.IsCentral c) (hcs : R.star c = c) (hcc : R.prod c c = c)
    (hrdb : ∀ a, R.OBimod laws (rd a))
    (hcd : ∀ a, ocut R c (oid laws [R.dual (base a)]) = rcut laws c (oid laws [R.dual (base a)]))
    (β : Fin p → L.K) {P Q : Fin p → R.Reg → L.K} (hP : ∀ a, R.IsCentralIdem (P a)) (hQ : ∀ a, R.IsCentralIdem (Q a))
    (hGp : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = β a • P a)
    (hGq : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) = β a • Q a) :
    (∀ a, R.IsCentral (R.prod c (P a))) ∧ (∀ a, R.prod (R.prod c (P a)) (R.prod c (P a)) = R.prod c (P a)) ∧
      (∀ a, R.prod (R.prod c (Q a)) (R.prod c (Q a)) = R.prod c (Q a)) ∧
      (∀ a, R.prod c (R.prod c (P a)) = R.prod c (P a)) ∧
      (∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws (fun a => ocut R c (rd a)) a)) =
        β a • R.prod c (P a)) ∧
      (∀ a, R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws (fun a => ocut R c (rd a)) a))) =
        β a • R.prod c (Q a)) := by
  have hcI : R.IsCentralIdem c := ⟨hc, hcc⟩
  refine ⟨fun a => (prod_central_idem laws hcI (hP a)).1, fun a => (prod_central_idem laws hcI (hP a)).2,
    fun a => (prod_central_idem laws hcI (hQ a)).2, fun a => by rw [← R.prod_assoc laws, hcc], fun a => ?_,
    fun a => ?_⟩
  · have e : pieceCup laws (fun a => ocut R c (rd a)) a = ocut R c (pieceCup laws rd a) := by
      show ocomp laws (otensor laws (ocut R c (rd a)) (oid laws [R.dual (base a)])) (ocup laws (base a)) = _
      rw [otensor_ocut_left laws hc, ← ocut_ocomp]
      rfl
    rw [e, gramValue_ocut hc hcs hcc (WholeLifts.obimod_pieceCup hrdb a), hGp, R.prod_smul_right]
  · have hκ := WholeLifts.obimod_pieceCap hrdb a
    have e : oadj laws (pieceCap laws (fun a => ocut R c (rd a)) a) = ocut R c (oadj laws (pieceCap laws rd a)) := by
      rw [show pieceCap laws (fun a => ocut R c (rd a)) a = pieceCap laws (cutReaders R c rd) a from rfl,
        pieceCap_cutReaders hc hrdb a (hcd a), oadj_ocut laws hc _ hκ.2.1, hcs]
    rw [e, gramValue_ocut hc hcs hcc (obimod_oadj laws hκ), hGq, R.prod_smul_right]

/-- **The Grams of the cut carried readers at the datum with wire letters** (Section 15): the readers
of a datum with bent Grams `β_a P_a`, `β_a Q_a` (`P_a`, `Q_a` central idempotents), carried to the datum with wire
letters and cut by a central self-adjoint idempotent `c` passing the duals of their letters, have the bent Grams
`β_a (c P_a)` and `β_a (c Q_a)` there, with `c P_a` a central idempotent below `c` and `c Q_a` an idempotent. -/
theorem wireCutGrams_of_grams (W : R.WireLetters) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hc : (R.adjoinWire W).IsCentral c) (hcs : (R.adjoinWire W).star c = c) (hcc : (R.adjoinWire W).prod c c = c)
    (hcd : ∀ a, ocut (R.adjoinWire W) c (oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))]) =
      rcut (adjoinWire_laws laws hW) c (oid (adjoinWire_laws laws hW) [wemb (R.dual (base a))]))
    (β : Fin p → L.K) {P Q : Fin p → R.Reg → L.K} (hP : ∀ a, R.IsCentralIdem (P a)) (hQ : ∀ a, R.IsCentralIdem (Q a))
    (hGp : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = β a • P a)
    (hGq : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) = β a • Q a) :
    let rdW : (R.adjoinWire W).PieceReaders (wemb ∘ base) := fun a => adjoinWireMap W [base a] [base a] (rd a)
    (∀ a, (R.adjoinWire W).IsCentral ((R.adjoinWire W).prod c (P a))) ∧
      (∀ a, (R.adjoinWire W).prod ((R.adjoinWire W).prod c (P a)) ((R.adjoinWire W).prod c (P a)) =
        (R.adjoinWire W).prod c (P a)) ∧
      (∀ a, (R.adjoinWire W).prod ((R.adjoinWire W).prod c (Q a)) ((R.adjoinWire W).prod c (Q a)) =
        (R.adjoinWire W).prod c (Q a)) ∧
      (∀ a, (R.adjoinWire W).prod c ((R.adjoinWire W).prod c (P a)) = (R.adjoinWire W).prod c (P a)) ∧
      (∀ a, (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (pieceCup (adjoinWire_laws laws hW) (fun a => ocut (R.adjoinWire W) c (rdW a)) a)) =
          β a • (R.adjoinWire W).prod c (P a)) ∧
      (∀ a, (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (oadj (adjoinWire_laws laws hW)
          (pieceCap (adjoinWire_laws laws hW) (fun a => ocut (R.adjoinWire W) c (rdW a)) a))) =
          β a • (R.adjoinWire W).prod c (Q a)) := by
  intro rdW
  have hrdW : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (rdW a) := fun a =>
    (obimod_adjoinWire_map_iff laws hW (rd a)).mpr (hrdb a)
  refine cutGrams_of_grams (rd := rdW) hc hcs hcc hrdW hcd β hP hQ (fun a => ?_) (fun a => ?_)
  · rw [show pieceCup (adjoinWire_laws laws hW) rdW a = adjoinWireMap W [] [base a, R.dual (base a)]
        (pieceCup laws rd a) from pieceCup_adjoinWire_map laws W hW rd a]
    exact (gramValue_adjoinWire_map laws W hW (WholeLifts.obimod_pieceCup hrdb a)).trans (hGp a)
  · have hκ := WholeLifts.obimod_pieceCap hrdb a
    rw [show pieceCap (adjoinWire_laws laws hW) rdW a = adjoinWireMap W [R.dual (base a), base a] []
        (pieceCap laws rd a) from pieceCap_adjoinWire_map laws W hW rd a]
    erw [← adjoinWire_map_oadj laws hW]
    exact (gramValue_adjoinWire_map laws W hW (obimod_oadj laws hκ)).trans (hGq a)

end Cut

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

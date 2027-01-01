module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerGrams
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsTransport

/-!
# The Grams of the readers cut by a member

Lemma 15.17 (minimal available projections `h ≤ p`, `k ≤ q` correspond by `h Y = Y k`),
Lemma 15.17 (the bent Grams of the readers are the block dimension times central idempotents).

A member need not pass the letters, so the right Gram of a reader cut by a member is not the cut of the right Gram by
the member. It is the cut by the member reached through the piece: when `e Θ_a = Θ_a k`, the left bend of the cut
reader is the left bend of the reader cut by `k` (`pieceCap_ocut_of_transport`). So the readers cut by `e` have bent
Grams `β_a (e P_a)` and `β_a (k_a Q_a)` (`memberGrams_of_grams`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base}

/-- **The left bend of a reader cut by a member is the left bend of the reader cut by the member it reaches**
(Lemma 15.17): if `e Θ_a = Θ_a k`, then `cap (1 ⊗ e Θ_a) = k cap (1 ⊗ Θ_a)`. -/
theorem pieceCap_ocut_of_transport (hrdb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) {e k : R.Reg → L.K}
    (hk : R.IsCentral k) (h : ocut R e (rd a) = rcut laws k (rd a)) :
    pieceCap laws (fun a => ocut R e (rd a)) a = ocut R k (pieceCap laws rd a) := by
  have h1 : R.OBimod laws (otensor laws (oid laws [R.dual (base a)]) (rd a)) :=
    obimod_otensor (obimod_oid laws _) (hrdb a)
  show ocomp laws (ocap laws (base a)) (otensor laws (oid laws [R.dual (base a)]) (ocut R e (rd a))) = _
  rw [h, otensor_rcut_right, ocomp_rcut hk _ _ (obimod_ocap laws _).1 h1]
  exact rcut_eq_ocut_of_nil hk (obimod_ocomp (obimod_ocap laws _) h1)

/-- **The Grams of the readers cut by a member** (Section 15): for bimodule readers with bent Grams
`β_a P_a` and `β_a Q_a`, `P_a` and `Q_a` central idempotents, a central self-adjoint idempotent `e` and central
self-adjoint idempotents `k_a` with `e Θ_a = Θ_a k_a`, the readers cut by `e` have bent Grams `β_a (e P_a)` and
`β_a (k_a Q_a)`; `e P_a` is a central idempotent below `e` and `k_a Q_a` an idempotent. -/
theorem memberGrams_of_grams (hrdb : ∀ a, R.OBimod laws (rd a)) {e : R.Reg → L.K} (he : R.IsCentral e)
    (hes : R.star e = e) (hee : R.prod e e = e) {k : Fin p → R.Reg → L.K} (hk : ∀ a, R.IsCentral (k a))
    (hks : ∀ a, R.star (k a) = k a) (hkk : ∀ a, R.prod (k a) (k a) = k a)
    (hT : ∀ a, ocut R e (rd a) = rcut laws (k a) (rd a))
    (β : Fin p → L.K) {P Q : Fin p → R.Reg → L.K} (hP : ∀ a, R.IsCentralIdem (P a)) (hQ : ∀ a, R.IsCentralIdem (Q a))
    (hGp : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = β a • P a)
    (hGq : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) = β a • Q a) :
    (∀ a, R.IsCentral (R.prod e (P a))) ∧ (∀ a, R.prod (R.prod e (P a)) (R.prod e (P a)) = R.prod e (P a)) ∧
      (∀ a, R.prod (R.prod (k a) (Q a)) (R.prod (k a) (Q a)) = R.prod (k a) (Q a)) ∧
      (∀ a, R.prod e (R.prod e (P a)) = R.prod e (P a)) ∧
      (∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws (fun a => ocut R e (rd a)) a)) =
        β a • R.prod e (P a)) ∧
      (∀ a, R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws (fun a => ocut R e (rd a)) a))) =
        β a • R.prod (k a) (Q a)) := by
  have heI : R.IsCentralIdem e := ⟨he, hee⟩
  refine ⟨fun a => (prod_central_idem laws heI (hP a)).1, fun a => (prod_central_idem laws heI (hP a)).2,
    fun a => (prod_central_idem laws ⟨hk a, hkk a⟩ (hQ a)).2, fun a => by rw [← R.prod_assoc laws, hee],
    fun a => ?_, fun a => ?_⟩
  · have h : pieceCup laws (fun a => ocut R e (rd a)) a = ocut R e (pieceCup laws rd a) := by
      show ocomp laws (otensor laws (ocut R e (rd a)) (oid laws [R.dual (base a)])) (ocup laws (base a)) = _
      rw [otensor_ocut_left laws he, ← ocut_ocomp]
      rfl
    rw [h, gramValue_ocut he hes hee (WholeLifts.obimod_pieceCup hrdb a), hGp, R.prod_smul_right]
  · have hκ := WholeLifts.obimod_pieceCap hrdb a
    rw [pieceCap_ocut_of_transport hrdb a (hk a) (hT a), oadj_ocut laws (hk a) _ hκ.2.1, hks,
      gramValue_ocut (hk a) (hks a) (hkk a) (obimod_oadj laws hκ), hGq, R.prod_smul_right]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

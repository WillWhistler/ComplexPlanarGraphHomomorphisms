module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerGrams
public import SymPlGH.Evaluation.Odd.Record.Member.MemberGrams

/-!
# The Grams of the carried readers cut at a member below a corner of the bend datum

Lemma 15.17 (minimal available projections `h ≤ p`, `k ≤ q` correspond by `h Y = Y k`),
Lemmas 15.17 and 15.24.

The member form of `wireCutGrams_of_grams`: the readers of a datum with bent Grams `β_a P_a`, `β_a Q_a`, carried to
the datum with wire letters and cut by a member `e` with `e Θ_a = Θ_a k_a`, have the bent Grams `β_a (e P_a)` and
`β_a (k_a Q_a)` there (`RecordDatum.wireMemberGrams_of_grams`, from `memberGrams_of_grams`). No passage of a letter by
`e` is used: the right Gram is read at the member `k_a` reached through the piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The Grams of the carried readers cut at a member** (Section 15): the readers of a datum with bent
Grams `β_a P_a`, `β_a Q_a` (`P_a`, `Q_a` central idempotents), carried to the datum with wire letters and cut by a
central self-adjoint idempotent `e` carried through each reader to a central self-adjoint idempotent `k_a`
(`e Θ_a = Θ_a k_a`), have the bent Grams `β_a (e P_a)` and `β_a (k_a Q_a)` there, with `e P_a` a central idempotent
below `e` and `k_a Q_a` an idempotent. -/
theorem wireMemberGrams_of_grams (W : R.WireLetters) (hW : W.Laws) {rd : R.PieceReaders base}
    (hrdb : ∀ a, R.OBimod laws (rd a)) {e : (R.adjoinWire W).Reg → L.K} (he : (R.adjoinWire W).IsCentral e)
    (hes : (R.adjoinWire W).star e = e) (hee : (R.adjoinWire W).prod e e = e)
    {k : Fin p → (R.adjoinWire W).Reg → L.K} (hk : ∀ a, (R.adjoinWire W).IsCentral (k a))
    (hks : ∀ a, (R.adjoinWire W).star (k a) = k a) (hkk : ∀ a, (R.adjoinWire W).prod (k a) (k a) = k a)
    (hT : ∀ a, ocut (R.adjoinWire W) e (adjoinWireMap W [base a] [base a] (rd a)) =
      rcut (adjoinWire_laws laws hW) (k a) (adjoinWireMap W [base a] [base a] (rd a)))
    (β : Fin p → L.K) {P Q : Fin p → R.Reg → L.K} (hP : ∀ a, R.IsCentralIdem (P a)) (hQ : ∀ a, R.IsCentralIdem (Q a))
    (hGp : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = β a • P a)
    (hGq : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) = β a • Q a) :
    let rdW : (R.adjoinWire W).PieceReaders (wemb ∘ base) := fun a => adjoinWireMap W [base a] [base a] (rd a)
    (∀ a, (R.adjoinWire W).IsCentral ((R.adjoinWire W).prod e (P a))) ∧
      (∀ a, (R.adjoinWire W).prod ((R.adjoinWire W).prod e (P a)) ((R.adjoinWire W).prod e (P a)) =
        (R.adjoinWire W).prod e (P a)) ∧
      (∀ a, (R.adjoinWire W).prod ((R.adjoinWire W).prod (k a) (Q a)) ((R.adjoinWire W).prod (k a) (Q a)) =
        (R.adjoinWire W).prod (k a) (Q a)) ∧
      (∀ a, (R.adjoinWire W).prod e ((R.adjoinWire W).prod e (P a)) = (R.adjoinWire W).prod e (P a)) ∧
      (∀ a, (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (pieceCup (adjoinWire_laws laws hW) (fun a => ocut (R.adjoinWire W) e (rdW a)) a)) =
          β a • (R.adjoinWire W).prod e (P a)) ∧
      (∀ a, (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (oadj (adjoinWire_laws laws hW)
          (pieceCap (adjoinWire_laws laws hW) (fun a => ocut (R.adjoinWire W) e (rdW a)) a))) =
          β a • (R.adjoinWire W).prod (k a) (Q a)) := by
  intro rdW
  have hrdW : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (rdW a) := fun a =>
    (obimod_adjoinWire_map_iff laws hW (rd a)).mpr (hrdb a)
  refine memberGrams_of_grams (rd := rdW) hrdW he hes hee hk hks hkk hT β hP hQ (fun a => ?_) (fun a => ?_)
  · rw [show pieceCup (adjoinWire_laws laws hW) rdW a = adjoinWireMap W [] [base a, R.dual (base a)]
        (pieceCup laws rd a) from pieceCup_adjoinWire_map laws W hW rd a]
    exact (gramValue_adjoinWire_map laws W hW (WholeLifts.obimod_pieceCup hrdb a)).trans (hGp a)
  · have hκ := WholeLifts.obimod_pieceCap hrdb a
    rw [show pieceCap (adjoinWire_laws laws hW) rdW a = adjoinWireMap W [R.dual (base a), base a] []
        (pieceCap laws rd a) from pieceCap_adjoinWire_map laws W hW rd a]
    erw [← adjoinWire_map_oadj laws hW]
    exact (gramValue_adjoinWire_map laws W hW (obimod_oadj laws hκ)).trans (hGq a)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

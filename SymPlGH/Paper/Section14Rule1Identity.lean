module

public import SymPlGH.Paper.Section14Rule1Lemma

/-!
# Rule 1 without a local tensor (Lemma 14.50)

A construction (C1) may have no local tensor: its term is the juxtaposition `T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}` of the terms of its
discs, and the local tensor in its port is the identity of the ports of the discs. Its value at a station is then the
map `Λ_𝐥` of Rule 1 at the identity, with no local labels: the term of the arrangement is the composite of the identity
with it, at the list of the term.

* `stationRow_comp_id`: the value of the composite of an identity at the list `1` with a term, at the list of the term
  after the identity, is the value of the term;
* `rule1_identity`: **the value of the term of an arrangement is `Λ_𝐥` at the identity local tensor.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

section Identity

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

variable {ML T mat A readers hreaders act}

variable (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
include hA hT

/-- **The identity in front of a term does not change its value**: at the list `1` of the identity and the list of the
term after it, the value of the composite at a station is the value of the term. -/
theorem stationRow_comp_id (ρ : H) {w v : List (Fin n)} (e : Expr S w v) (μ : Expr.Labels R.Perms readers e)
    (tw : TSel readers) (htw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp (Expr.id w) e)
        (Expr.top e μ * act (nodeTwist T.σ w v ρ) (Expr.top (readers := readers) (Expr.id (S := S) w) (1 : R.Perms)), (1 : R.Perms), μ)
        tw htw c =
      stationRow ML T mat A readers hreaders ρ e μ tw htw c := by
  classical
  by_cases hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e μ
  · have hcc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp (Expr.id w) e)
        (Expr.top e μ * act (nodeTwist T.σ w v ρ) (Expr.top (readers := readers) (Expr.id (S := S) w) (1 : R.Perms)), (1 : R.Perms), μ) :=
      ⟨rfl, hc, rfl⟩
    unfold stationRow
    rw [mrow_typedVal_lin (mul_one _), mrow_typedVal_lin (mul_one _)]
    rw [T.typedVal_comp hA _ ρ (Expr.id w) e _ hcc, T.typedVal_id_one (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ w
      (show Expr.Labels R.Perms readers (Expr.id (S := S) w) from (1 : R.Perms)) (show (1 : R.Perms) = 1 from rfl),
      Matrix.mul_one]
  · have hnc : ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp (Expr.id w) e)
        (Expr.top e μ * act (nodeTwist T.σ w v ρ) (Expr.top (readers := readers) (Expr.id (S := S) w) (1 : R.Perms)), (1 : R.Perms), μ) :=
      fun h => hc h.2.1
    rw [stationRow_eq_zero_of_not_consistent hA hT ρ _ _ _ _ c hnc,
      stationRow_eq_zero_of_not_consistent hA hT ρ _ _ _ _ c hc]

/-- **Rule 1 without a local tensor** (Lemma 14.50): the value of the term of an arrangement `F` at a station, at the
labels of its discs and its local labels, is the map `Λ_𝐥` of Rule 1 at the identity of the ports of the discs with the
list `1`, the list of the term after the identity and the local labels whose lists of the discs are those of their
ports, at the values of the discs at their stations. -/
theorem rule1_identity [Finite H] {w v : List (Fin n)} (F : C1Front S w v)
    (hfront : ∀ a ∈ v, ∀ l, M.isLine (T.lo l a)) (ρ : H) (c : Fin M.blocks) (lab : F.Local readers R.Perms)
    (x : F.Filling readers R.Perms) :
    stationRow ML T mat A readers hreaders ρ (F.expr x) (F.labels lab x) (F.tsel lab) (F.tsel_letters lab) c =
      rule1Lam ML T mat A readers hreaders act ρ c (Expr.id w) (1 : R.Perms)
        (Expr.top (F.expr x) (F.labels lab x) * act (nodeTwist T.σ w v ρ) (Expr.top (readers := readers) (Expr.id (S := S) w) (1 : R.Perms)))
        F (F.fillLocal lab x) (c1Vals ML T mat A readers hreaders ρ c F lab x) := by
  rw [← stationRow_comp_id hA hT ρ (F.expr x) (F.labels lab x) (F.tsel lab) (F.tsel_letters lab) c]
  exact (lemma_14_50 hA hT (Expr.id w) F hfront).1 ρ c (1 : R.Perms) _ lab x

end Identity

end SymPlGH.Paper.StepsDiscs

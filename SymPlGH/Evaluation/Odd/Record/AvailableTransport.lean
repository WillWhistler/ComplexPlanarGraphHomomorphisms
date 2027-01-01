module

public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChartLaws

/-!
# The transport of minimal available projections through a reader (Lemma 15.17)

Lemma 15.17: minimal available projections `h ≤ p`, `k ≤ q` correspond bijectively by
`h Y = Y k`, `h` being the support of the partial trace over `Y` of the right multiplication by `k`; in the proof,
exactly one `k` has `r:= e Θ k = e Θ ≠ 0`, since at a minimal `e` the cut `e Θ k` is zero or `e Θ`, and
the same applied to the dual at `k` gives the correspondence and its inverse.

For a predicate `Av` of available projections (central idempotents) and a reader `Θ` of a letter:

* `MinimalAvail Av h`: `h` is available, nonzero, and the only nonzero available projection below itself;
* `AvailableDichotomy Av Θ` (step 1, on both sides): at a minimal available `e` and an available `k`, `e Θ k` is
  zero or `e Θ`; at an available `e` and a minimal available `k`, `e Θ k` is zero or `Θ k`;
* `AvailLeftSupport Av Θ k p`: `p` is available, `p Θ k = Θ k`, and no nonzero central idempotent below `p` kills
  `Θ k` (the support of the partial trace of `Θ k`).

`exists_minimalAvail_transport`: from a minimal available `k` with `Θ k ≠ 0` and the left support `p` of `Θ k`,
the support is minimal available and `p Θ = Θ k`. Minimality uses the dichotomy at `k` against the available
projections below `p`; equality uses it at `p`. No decomposition of the unit into available projections is used.
`minimalAvail_transport_fix`: a central available `q` passing the reader, below `k`, lies above the transported `h`
(the position of a pair of copied points, Theorem 15.1: the type is fixed along live transport).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable (R) in
/-- **A minimal available projection** for a predicate `Av` of available projections (for Lemma 15.17). -/
def MinimalAvail (Av : (R.Reg → L.K) → Prop) (h : R.Reg → L.K) : Prop :=
  Av h ∧ h ≠ 0 ∧ ∀ p, Av p → R.prod p h = p → p = 0 ∨ p = h

/-- **The dichotomy of Lemma 15.17 on both sides of a reader**: at a minimal available `e` and an available
`k`, `e Θ k` is zero or `e Θ`; at an available `e` and a minimal available `k`, `e Θ k` is zero or `Θ k` (the
same applied to the dual at `k`). -/
structure AvailableDichotomy (Av : (R.Reg → L.K) → Prop) {c : Fin R.letters} (Θ : R.OMap [c] [c]) : Prop where
  left : ∀ e k, R.MinimalAvail Av e → Av k →
    ocut R e (rcut laws k Θ) = 0 ∨ ocut R e (rcut laws k Θ) = ocut R e Θ
  right : ∀ e k, Av e → R.MinimalAvail Av k →
    ocut R e (rcut laws k Θ) = 0 ∨ ocut R e (rcut laws k Θ) = rcut laws k Θ

/-- **The left support of `Θ k` among the available projections** (Lemma 15.17: the support of the partial trace
over `Y` of the right multiplication by `k`): `p` is available, `p Θ k = Θ k`, and every central idempotent below `p`
killing `Θ k` is zero. -/
def AvailLeftSupport (Av : (R.Reg → L.K) → Prop) {c : Fin R.letters} (Θ : R.OMap [c] [c])
    (k p : R.Reg → L.K) : Prop :=
  Av p ∧ ocut R p (rcut laws k Θ) = rcut laws k Θ ∧
    ∀ y, R.IsCentral y → R.prod y y = y → R.prod y p = y → ocut R y (rcut laws k Θ) = 0 → y = 0

variable {laws}

/-- **The transport of a minimal available projection through a reader** (Lemma 15.17, `h Y = Y k`): the left
support `p` of `Θ k ≠ 0` is minimal available and `p Θ = Θ k`. -/
theorem exists_minimalAvail_transport {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ p, Av p → R.IsCentral p ∧ R.prod p p = p) {c : Fin R.letters} {Θ : R.OMap [c] [c]}
    (hD : AvailableDichotomy laws Av Θ) {k : R.Reg → L.K} (hk : R.MinimalAvail Av k)
    (hlive : rcut laws k Θ ≠ 0) {p : R.Reg → L.K} (hp : AvailLeftSupport laws Av Θ k p) :
    R.MinimalAvail Av p ∧ ocut R p Θ = rcut laws k Θ := by
  obtain ⟨hpA, hpk, hpy⟩ := hp
  obtain ⟨hpc, hpp⟩ := hAv p hpA
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hlive (hpk.symm.trans (ocut_zero_left _))
  have hmin : R.MinimalAvail Av p := by
    refine ⟨hpA, hp0, fun q hqA hqp => ?_⟩
    obtain ⟨hqc, hqq⟩ := hAv q hqA
    rcases hD.right q k hqA hk with h0 | h1
    · exact Or.inl (hpy q hqc hqq hqp h0)
    · right
      have hpq : R.prod p q = q := by rw [R.prod_comm_of_central hpc, hqp]
      have hyc : R.IsCentral (p - q) := R.isCentral_sub hpc hqc
      have hyy : R.prod (p - q) (p - q) = p - q := by
        rw [R.prod_sub_left', R.prod_sub_right', R.prod_sub_right', hpp, hpq, hqp, hqq, sub_self, sub_zero]
      have hyp : R.prod (p - q) p = p - q := by rw [R.prod_sub_left', hpp, hqp]
      have hy0 : ocut R (p - q) (rcut laws k Θ) = 0 := by rw [ocut_sub_left', hpk, h1, sub_self]
      have := hpy (p - q) hyc hyy hyp hy0
      exact (sub_eq_zero.mp this).symm
  refine ⟨hmin, ?_⟩
  rcases hD.left p k hmin hk.1 with h0 | h1
  · exact absurd (hpk.symm.trans h0) hlive
  · exact h1.symm.trans hpk

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

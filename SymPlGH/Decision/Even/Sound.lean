module

public import SymPlGH.Decision.Even.Flat
public import SymPlGH.Decision.Even.Reading
public import SymPlGH.Problem.Cyclic.CyclicBoundaryGadgets
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Problem.Local.LocalPeriodBoundaryRays
public import SymPlGH.Assembly.FiniteType

@[expose] public section

noncomputable section

/-!
# Soundness of the even branch from containment

Theorem 42.1 (by Theorem 7.1 only connected gadgets with an edge and two
distinct marks on the left shore, both of degree divisible by `h`, are needed) and Theorem 41.3
(for the converse it suffices that the tested space contain the replicas of the connected bare
tables with these two terminals and both degrees divisible by `h`; a passing test makes them
flat, giving finite raw type by Theorem 7.1).

* `neutralTables`: the tables, read on left colours, of the connected gadgets of a cyclic palette
  with two distinct bare left terminals of terminal tag `0` (degree divisible by the period).
* `FramedCyclicPresentation.leftNeutralTables`: these tables at the cyclic palette of a cyclic
  datum.
* `neutralTables_flat`: when the reading of every such table is a nonzero multiple of a table `g` with values in
  `ℚ(ζ_N)` (the original representative) whose mixed replica, times a nonzero scalar, is read in the tested space
  `T_LL` of Section 42, and a spanning set of `T_LL` passes the head and tail tests at digit exponents detecting
  torsion, every such table has torsion ratios.
* `frt_of_containment`: with the boundary criterion at the cyclic datum (Theorem 7.1) and the
  transfer of finite raw type from the cyclic datum to the sheet (Theorem 11.1) as hypotheses,
  the sheet has finite raw type.
-/

namespace SymPlGH.Decision.Even

open SymPlGH.TwoSorted SymPlGH.Decision.Replica SymPlGH.Decision.Arithmetic

section Tables

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (period : ℕ)
  (positive : 0 < period) (leftDivides : R.leftOrder ∣ period)
  (rightDivides : R.rightOrder ∣ period)

/-- The two ports of a gadget lie in one component, and every component meets a port. -/
def CyclicBoundaryGadget.Connected {word : Fin 2 → Bool} (G : CyclicBoundaryGadget R period word) :
    Prop :=
  G.graph.ReachesBoundary G.ports ∧
    Relation.EqvGen
      (SymPlGH.Algorithm.Pfaffian.EndpointStep
        (G.graph.val.toGraph (Classical.choose G.graph.property)).src
        (G.graph.val.toGraph (Classical.choose G.graph.property)).dst)
      (G.ports 0) (G.ports 1)

/-- **The neutral tables** (for Theorem 11.1): tables, read on left colours, of connected
gadgets with two distinct left terminals that carry no field and have terminal tag `0`. -/
def neutralTables : Set (Fin l × Fin l → P.field.K) :=
  {f | ∃ G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false),
    CyclicBoundaryGadget.Connected R period G ∧
    (∀ i v, G.ports i = Sum.inl v → G.left v = []) ∧
    G.terminalTag positive = (fun _ => ⟨0, positive⟩) ∧
    f = fun p => (G.toLocal leftDivides rightDivides).tensor ![Sum.inl p.1, Sum.inl p.2]}

/-- Torsion ratios pull back along an injective ring map. -/
theorem hasTorsionRatios_of_map {I K L : Type*} [Field K] [Field L] (e : K →+* L) (f : I → K)
    (h : SymPlGH.HasTorsionRatios fun i => e (f i)) : SymPlGH.HasTorsionRatios f := by
  intro a b ha hb
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (h a b ((map_ne_zero e).mpr ha) ((map_ne_zero e).mpr hb))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, e.injective ?_⟩
  rw [map_pow, map_div₀, hpow, map_one]

/-- **Flatness of the neutral tables from the tested space** (Theorem 42.1 with Theorem 41.3): read in `ℂ` by `e`,
if the reading of every neutral table is a nonzero multiple of a table `g` with values in `ℚ(ζ_N)` whose mixed
replica,
times a nonzero scalar, is the reading of a vector of the tested space `T`, and a set spanning `T` passes the head and
tail tests at digit exponents detecting torsion, then every neutral table has torsion ratios. -/
theorem neutralTables_flat (e : P.field.K →+* ℂ) {N p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    (T : Submodule ℂ (Matrix (Fin (p + 1) → Fin l) (Fin (p + 1) → Fin l) ℂ))
    (S : Set (Matrix (Fin (p + 1) → Fin l) (Fin (p + 1) → Fin l) ℂ))
    (hT : T ≤ Submodule.span ℂ S)
    (tests : ∀ v ∈ S, ∀ x y, zipL (p + 1) v (replicaHead p x y) = zipL (p + 1) v (replicaTail p x y))
    (contain : ∀ f ∈ neutralTables R period positive leftDivides rightDivides,
      ∃ (g : Fin l × Fin l → cycField N) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ t ∈ T, zipL (p + 1) t = c • mixedReplica N lam g) :
    ∀ f ∈ neutralTables R period positive leftDivides rightDivides, SymPlGH.HasTorsionRatios f := by
  intro f hf
  obtain ⟨g, κ, hκ, hg, c, hc, t, ht, read⟩ := contain f hf
  exact hasTorsionRatios_of_map e f (hasTorsionRatios_of_fieldRep hκ hg
    (hasTorsionRatios_of_tests hlam T S hT tests g hc t ht read))

end Tables

section Cyclic

variable {q entryPeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} (C : FramedCyclicPresentation D entryPeriod)

/-- The neutral tables of a cyclic datum: at its cyclic palette and its tag period. -/
def _root_.SymPlGH.TwoSorted.FramedCyclicPresentation.leftNeutralTables :=
  neutralTables C.palette C.tagPeriod C.tag_period_positive
    ((Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans C.leftDivides)
    ((Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans C.rightDivides)

end Cyclic

end SymPlGH.Decision.Even

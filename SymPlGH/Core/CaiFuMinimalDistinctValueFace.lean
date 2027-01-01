module

public import SymPlGH.Core.CaiFuMinimalParityFace

/-!
# Minimum-distance face for distinct nonzero values

The second part of Cai–Fu's distinct-value lemma chooses two
nonzero coefficients of different value at minimum Hamming distance.
After pinning every coordinate on which they agree, no third
nonzero coefficient remains on that face. The proof uses both
distance-to-endpoint inequalities; no parity premise is required.
-/

@[expose] public section

namespace SymPlGH.Core.CaiFu

open SymPlGH.Statement

variable {n : ℕ}

/-- An exact ordered table has two distinct nonzero coefficients. -/
def DistinctNonzeroValueSupport
    {K : Type} [Zero K]
    (table : (Fin n → Fin 2) → K) : Prop :=
  ∃ first second, table first ≠ 0 ∧ table second ≠ 0 ∧
    table first ≠ table second

/-- Choose a pair of distinct nonzero values at minimum Boolean
Hamming distance over the entire finite table. -/
theorem exists_minimal_distinctNonzeroValue_pair
    {K : Type} [Zero K]
    (table : (Fin n → Fin 2) → K)
    (hpair : DistinctNonzeroValueSupport table) :
    ∃ first second,
      table first ≠ 0 ∧ table second ≠ 0 ∧
      table first ≠ table second ∧
      ∀ u v, table u ≠ 0 → table v ≠ 0 →
        table u ≠ table v →
          booleanHammingDistance first second ≤
            booleanHammingDistance u v := by
  classical
  let feasible : ℕ → Prop := fun distance =>
    ∃ first second, table first ≠ 0 ∧ table second ≠ 0 ∧
      table first ≠ table second ∧
      booleanHammingDistance first second = distance
  have hex : ∃ distance, feasible distance := by
    obtain ⟨first, second, hfirst, hsecond, hdiff⟩ := hpair
    exact ⟨booleanHammingDistance first second,
      first, second, hfirst, hsecond, hdiff, rfl⟩
  obtain ⟨first, second, hfirst, hsecond, hdiff, hdistance⟩ :=
    Nat.find_spec hex
  refine ⟨first, second, hfirst, hsecond, hdiff, ?_⟩
  intro u v hu hv huv
  rw [hdistance]
  exact Nat.find_min' hex ⟨u, v, hu, hv, huv, rfl⟩

/-- Pinning the coordinates shared by a minimum distinct-value
pair leaves exactly its two nonzero endpoints. This is the support
argument needed before the planar all-one/equality readout. -/
theorem minimal_distinctNonzeroValue_face_support
    {K : Type} [Zero K]
    (table : (Fin n → Fin 2) → K)
    (first second : Fin n → Fin 2)
    (hfirst : table first ≠ 0)
    (hsecond : table second ≠ 0)
    (hdiff : table first ≠ table second)
    (hminimal : ∀ u v, table u ≠ 0 → table v ≠ 0 →
      table u ≠ table v →
        booleanHammingDistance first second ≤
          booleanHammingDistance u v)
    (point : Fin n → Fin 2)
    (hfixed : ∀ port, first port = second port →
      point port = first port)
    (hneFirst : point ≠ first)
    (hneSecond : point ≠ second) :
    table point = 0 := by
  by_contra hnonzero
  have hsum := booleanHammingDistance_face_sum
    first second point hfixed
  have hpointFirst : booleanHammingDistance point first ≠ 0 := by
    intro hzero
    exact hneFirst
      ((booleanHammingDistance_eq_zero_iff point first).mp hzero)
  have hpointSecond : booleanHammingDistance point second ≠ 0 := by
    intro hzero
    exact hneSecond
      ((booleanHammingDistance_eq_zero_iff point second).mp hzero)
  by_cases hvalue : table point = table first
  · have hdiffSecond : table point ≠ table second := by
      rw [hvalue]
      exact hdiff
    have hle := hminimal point second hnonzero hsecond
      hdiffSecond
    omega
  · have hle := hminimal point first hnonzero hfirst hvalue
    omega

end SymPlGH.Core.CaiFu

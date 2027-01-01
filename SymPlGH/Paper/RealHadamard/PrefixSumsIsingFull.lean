module

public import SymPlGH.Paper.RealHadamard.PrefixSumsLabelEval

/-!
# The Ising sums of the transfer

For Lemma 49.4: the word stage. The Ising sums of `restricted_formula` carry at every vertex
the character sign times the indicator of the read bit. A read bit contributes its sign as a
constant, so in the word stage the product of the Ising sums is the product of these signs
times the pinned Ising sums of the flat graph computed by `isingPrefixProgram`
(`isingSums_word`). Once every bit is read, the Ising sums are the signs times the word factors
of the edges (`isingSums_full`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open SymPlGH.Structure
open scoped BigOperators

section Unary

variable {K : Type} [Field K] {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : MultiGraph V E)

theorem map_unaryIsingSum {K' : Type} [Field K'] (φ : K →+* K') (κ : K) (w : V → Fin 2 → K) :
    φ (unaryIsingSum G κ w) = unaryIsingSum G (φ κ) (fun v c => φ (w v c)) := by
  unfold unaryIsingSum
  simp only [map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem unaryIsingSum_smul (κ : K) (a : V → K) (w : V → Fin 2 → K) :
    unaryIsingSum G κ (fun v c => a v * w v c) = (∏ v, a v) * unaryIsingSum G κ w := by
  unfold unaryIsingSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- **An Ising sum with every spin pinned** is the product of the pinned weights and of the
edge factors of the pinned spins. -/
theorem unaryIsingSum_pinned (κ : K) (t₀ : V → Fin 2) :
    unaryIsingSum G κ (fun v c => if c = t₀ v then 1 else 0) =
      ∏ ε, if t₀ (G.src ε) = t₀ (G.dst ε) then 1 else κ := by
  unfold unaryIsingSum
  rw [Finset.sum_eq_single t₀]
  · simp
  · intro t _ ht
    obtain ⟨v, hv⟩ : ∃ v, t v ≠ t₀ v := by
      by_contra h
      push Not at h
      exact ht (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
  · simp

end Unary

/-! ### The Ising sums with read bits -/

variable {F : ExactFieldPresentation} {e : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : MultiGraph V E)

/-- The sign carried by a read bit: `(-1)^{b}` at a site, one at an unread bit. -/
def pinSign (site : Bool) (o : Option Bool) : F.K :=
  match o with
  | some b => if site = true ∧ b = true then -1 else 1
  | none => 1

theorem readBitWeight_eq (site : ℕ → Fin e → Bool) (d : ℕ) (j : Fin e) (o : Option Bool) (c : Bool) :
    readBitWeight site d j o c =
      F.complexEmbedding (pinSign (site d j) o) * F.complexEmbedding (pinnedBitWeight (site d j) o c) := by
  cases o with
  | none => simp [readBitWeight, readWeight, pinSign, pinnedBitWeight]; split_ifs <;> simp
  | some b =>
    unfold readBitWeight readWeight pinSign pinnedBitWeight
    by_cases hc : c = b
    · subst hc; simp only [ite_true, mul_one]; split_ifs <;> simp
    · simp [hc]

/-- **The Ising sums in the word stage**: the signs of the read bits times the pinned Ising
sums. -/
theorem isingSums_word (κ : Fin e → F.K) (siteV : V → ℕ → Fin e → Bool) (P : V → Fin e → Option Bool) :
    ∏ j, unaryIsingSum G (F.complexEmbedding (κ j))
        (fun v c => readBitWeight (siteV v) (G.degree v) j (P v j) (decide (c = 1))) =
      F.complexEmbedding ((∏ v, ∏ j, pinSign (siteV v (G.degree v) j) (P v j)) *
        ∏ j, pinnedSiteIsingSum G (κ j) (fun v => siteV v (G.degree v) j) (fun v => P v j)) := by
  rw [map_mul, map_prod, map_prod]
  simp only [map_prod]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [readBitWeight_eq (F := F), unaryIsingSum_smul]
  unfold pinnedSiteIsingSum
  rw [map_unaryIsingSum]
  rfl

/-- **The Ising sums with every bit read** are the signs of the words times the word factors of
the edges. -/
theorem isingSums_full (κ : Fin e → F.K) (siteV : V → ℕ → Fin e → Bool) (B : V → Fin e → Bool) :
    ∏ j, unaryIsingSum G (F.complexEmbedding (κ j))
        (fun v c => readBitWeight (siteV v) (G.degree v) j (some (B v j)) (decide (c = 1))) =
      F.complexEmbedding ((∏ v, wordSignIn (siteV v (G.degree v)) (B v)) *
        ∏ ε, wordFactorIn κ (B (G.src ε)) (B (G.dst ε))) := by
  have hpin : ∀ j, unaryIsingSum G (F.complexEmbedding (κ j))
      (fun v c => readBitWeight (siteV v) (G.degree v) j (some (B v j)) (decide (c = 1))) =
        (∏ v, F.complexEmbedding (pinSign (siteV v (G.degree v) j) (some (B v j)))) *
          ∏ ε, if B (G.src ε) j = B (G.dst ε) j then 1 else F.complexEmbedding (κ j) := by
    intro j
    simp only [readBitWeight_eq (F := F), unaryIsingSum_smul]
    congr 1
    have : ∀ v (c : Fin 2), F.complexEmbedding (pinnedBitWeight (siteV v (G.degree v) j) (some (B v j))
        (decide (c = 1))) = if c = (if B v j then 1 else 0) then 1 else 0 := by
      intro v c
      unfold pinnedBitWeight
      cases hb : B v j <;> fin_cases c <;> simp
    simp only [this]
    rw [unaryIsingSum_pinned]
    refine Finset.prod_congr rfl fun ε _ => ?_
    cases h1 : B (G.src ε) j <;> cases h2 : B (G.dst ε) j <;> simp
  simp only [hpin]
  rw [Finset.prod_mul_distrib, Finset.prod_comm, map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    unfold wordSignIn pinSign
    rw [map_prod]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun ε _ => ?_
    unfold wordFactorIn
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp

end SymPlGH.Paper.RealHadamard

module

public import SymPlGH.Evaluation.Odd.Selection.LoopLiveComm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram of the product of the pair units (Lemma 15.17)

See Lemma 15.17.

For a loop algebra `L` over block units `Z` of a matching cut, the pair units `t^{ab}_g = u_{ag}ᵀ ⊗ u_{b,-g}` of the
live grades `g` of the pair (`pairLive a b`, of cardinality `pairCount a b`):

* `pairLive_sub`: the live grades of a pair form a group (closed under differences);
* `trace_pairUnitL`: the pair units are orthogonal for the trace form, of squared norm `Tr p_a Tr p_b`;
* `pairUnitL_mul`: **the product of two pair units is a unimodular multiple of the pair unit of the sum of the
  grades**;
* `pairUnitL_gram`: **the Gram of the product on the pair units**: `Σ_{g,h} ⟨t_g t_h, t_k⟩ t_g t_h =
  Tr p_a Tr p_b · pairCount a b · t_k`; in the orthonormal basis `t / (Tr p_a Tr p_b)^(1/2)` the Gram `v v^*` of the
  product is `pairCount a b / (Tr p_a Tr p_b)` on `J_{ab}`, the input of `pairCount_eq_of_weighted`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S)

open Classical in
variable (Z L) in
/-- **The live grades of the pair `(a, b)`**: `L_{ag}` and `L_{b,-g}` both nonzero. -/
def pairLive (a b : Fin Z.r) : Finset A.G :=
  Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥ ∧ loopSpace Z L b (-g) ≠ ⊥

theorem pairCount_eq_card (a b : Fin Z.r) : pairCount Z L a b = (pairLive Z L a b).card := rfl

theorem mem_pairLive {a b : Fin Z.r} {g : A.G} :
    g ∈ pairLive Z L a b ↔ loopSpace Z L a g ≠ ⊥ ∧ loopSpace Z L b (-g) ≠ ⊥ := by
  classical
  unfold pairLive
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

include hzero in
/-- The live grades of a block are closed under sums. -/
theorem loopSpace_add_ne_bot {a : Fin Z.r} {g h : A.G} (hg : loopSpace Z L a g ≠ ⊥) (hh : loopSpace Z L a h ≠ ⊥) :
    loopSpace Z L a (g + h) ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨_, loopSpace_mul_mem (loopUnit_mem hzero a g) (loopUnit_mem hzero a h),
    loopUnit_mul_ne_zero hzero hg hh⟩

include hzero in
/-- **The live grades of a pair are closed under differences.** -/
theorem pairLive_sub {a b : Fin Z.r} {g k : A.G} (hg : g ∈ pairLive Z L a b) (hk : k ∈ pairLive Z L a b) :
    k - g ∈ pairLive Z L a b := by
  rw [mem_pairLive] at hg hk ⊢
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact loopSpace_add_ne_bot hzero hk.1 (loopSpace_neg_ne_bot.mpr hg.1)
  · rw [neg_sub, sub_eq_add_neg]
    exact loopSpace_add_ne_bot hzero (loopSpace_neg_ne_bot.mp hg.2) hk.2

/-- The trace form of two loop units of one block. -/
theorem trace_loopUnit {a : Fin Z.r} {g h : A.G} (hg : loopSpace Z L a g ≠ ⊥) :
    ((loopUnit Z L hzero a g)ᴴ * loopUnit Z L hzero a h).trace = if g = h then (Z.p a).trace else 0 := by
  split_ifs with e
  · subst e
    rw [(loopUnit_spec hzero hg).1]
  · exact A.orthogonal e (loopUnit_mem hzero a g).1 (loopUnit_mem hzero a h).1

/-- **The pair units are orthogonal for the trace form, of squared norm `Tr p_a Tr p_b`.** -/
theorem trace_pairUnitL {a b : Fin Z.r} {g h : A.G} (hg : g ∈ pairLive Z L a b) :
    ((pairUnitL Z L hzero a b g)ᴴ * pairUnitL Z L hzero a b h).trace =
      if g = h then (Z.p a).trace * (Z.p b).trace else 0 := by
  rw [mem_pairLive] at hg
  unfold pairUnitL
  rw [MatchingCutAlgebra.pairOp_star, MatchingCutAlgebra.pairOp_mul, trace_kronecker, trace_transpose,
    trace_loopUnit hzero hg.2]
  rw [trace_mul_comm, trace_loopUnit hzero hg.1]
  by_cases e : g = h
  · subst e; simp
  · have e' : -g ≠ -h := fun h' => e (neg_injective h')
    simp [e, e']

/-- The product of two live loop units is a unimodular multiple of the loop unit of the sum. -/
theorem loopUnit_mul_eq {a : Fin Z.r} {g h : A.G} (hg : loopSpace Z L a g ≠ ⊥) (hh : loopSpace Z L a h ≠ ⊥) :
    ∃ α : ℂ, loopUnit Z L hzero a g * loopUnit Z L hzero a h = α • loopUnit Z L hzero a (g + h) ∧
      star α * α = 1 := by
  obtain ⟨α, hα⟩ := loopSpace_eq_smul_loopUnit hzero
    (loopSpace_mul_mem (loopUnit_mem hzero a g) (loopUnit_mem hzero a h))
  refine ⟨α, hα, ?_⟩
  have hu := loopUnit_spec hzero hg
  have hw := loopUnit_spec hzero hh
  have pw : Z.p a * loopUnit Z L hzero a h = loopUnit Z L hzero a h := (loopUnit_mem hzero a h).2.2.1
  have hl : (loopUnit Z L hzero a g * loopUnit Z L hzero a h)ᴴ * (loopUnit Z L hzero a g * loopUnit Z L hzero a h) =
      Z.p a := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (loopUnit Z L hzero a g)ᴴ, hu.1, pw, hw.1]
  rw [hα, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (loopUnit_spec hzero (loopSpace_add_ne_bot hzero hg hh)).1] at hl
  exact smul_eq_self_iff (Z.ne_zero a) hl

/-- **The product of two pair units is a unimodular multiple of the pair unit of the sum of the grades.** -/
theorem pairUnitL_mul {a b : Fin Z.r} {g h : A.G} (hg : g ∈ pairLive Z L a b) (hh : h ∈ pairLive Z L a b) :
    ∃ cl : ℂ, pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h = cl • pairUnitL Z L hzero a b (g + h) ∧
      star cl * cl = 1 := by
  rw [mem_pairLive] at hg hh
  obtain ⟨α, hα, nα⟩ := loopUnit_mul_eq hzero hh.1 hg.1
  obtain ⟨α', hα', nα'⟩ := loopUnit_mul_eq hzero hg.2 hh.2
  refine ⟨α * α', ?_, ?_⟩
  · unfold pairUnitL
    rw [MatchingCutAlgebra.pairOp_mul, hα, hα', transpose_smul, smul_kronecker, kronecker_smul, smul_smul, add_comm h g,
      neg_add]
  · rw [star_mul']
    calc star α * star α' * (α * α') = (star α * α) * (star α' * α') := by ring
      _ = 1 := by rw [nα, nα', one_mul]

/-- **The Gram of the product on the pair units** (Lemma 15.17): `Σ_{g,h} ⟨t_g t_h, t_k⟩ t_g t_h =
Tr p_a Tr p_b · pairCount a b · t_k` for a live grade `k` of the pair. -/
theorem pairUnitL_gram {a b : Fin Z.r} {k : A.G} (hk : k ∈ pairLive Z L a b) :
    ∑ g ∈ pairLive Z L a b, ∑ h ∈ pairLive Z L a b,
        ((pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h)ᴴ * pairUnitL Z L hzero a b k).trace •
          (pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h) =
      ((Z.p a).trace * (Z.p b).trace * (pairCount Z L a b : ℂ)) • pairUnitL Z L hzero a b k := by
  have hterm : ∀ g ∈ pairLive Z L a b, ∀ h ∈ pairLive Z L a b,
      ((pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h)ᴴ * pairUnitL Z L hzero a b k).trace •
          (pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h) =
        if g + h = k then ((Z.p a).trace * (Z.p b).trace) • pairUnitL Z L hzero a b k else 0 := by
    intro g hg h hh
    obtain ⟨cl, hcl, ncl⟩ := pairUnitL_mul hzero hg hh
    have hgh : g + h ∈ pairLive Z L a b := by
      have := pairLive_sub hzero (pairLive_sub hzero hh (show (0 : A.G) ∈ pairLive Z L a b from ?_)) hg
      · rwa [zero_sub, sub_neg_eq_add] at this
      · have h0 := pairLive_sub hzero hg hg
        rwa [sub_self] at h0
    rw [hcl, conjTranspose_smul, Matrix.smul_mul, trace_smul, trace_pairUnitL hzero hgh]
    split_ifs with e
    · subst e
      rw [smul_eq_mul, smul_smul]
      congr 1
      calc star cl * ((Z.p a).trace * (Z.p b).trace) * cl = (star cl * cl) * ((Z.p a).trace * (Z.p b).trace) := by
            ring
        _ = _ := by rw [ncl, one_mul]
    · rw [smul_zero, zero_smul]
  rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun h hh => hterm g hg h hh]
  have hinner : ∀ g ∈ pairLive Z L a b, (∑ h ∈ pairLive Z L a b,
      if g + h = k then ((Z.p a).trace * (Z.p b).trace) • pairUnitL Z L hzero a b k else 0) =
        ((Z.p a).trace * (Z.p b).trace) • pairUnitL Z L hzero a b k := by
    intro g hg
    rw [Finset.sum_eq_single (k - g)]
    · split_ifs with e
      · rfl
      · exact absurd (by abel) e
    · intro h _ hne
      split_ifs with e
      · exact absurd (by rw [← e]; abel) hne
      · rfl
    · intro hn
      exact absurd (pairLive_sub hzero hg hk) hn
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, ← pairCount_eq_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  ring

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection

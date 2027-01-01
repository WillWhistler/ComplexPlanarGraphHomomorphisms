module

public import SymPlGH.Evaluation.Odd.Selection.LoopPairRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The common live set and the commutation scalars from one eigenvalue of the read Gram and of the centre diagram
(Lemma 15.17)

See Lemma 15.17.

For an isometric multiplicative reading `Φ` of the vectors of the pair (`read_gram_blocks`), vectors `w_{ab,g}` reading
the pair units, and orthonormal normalisations `n_{ab}` (`|n_{ab}|² Tr p_a Tr p_b = 1`):

* `zero_mem_pairLive`, `zero_mem_pairCentre`: the grade zero is live for every pair, and its pair unit is central;
* `pairCount_eq_of_read_gram`: **if the Gram `prod (E ⊗ E) prod^*` of the read range `E` acts on the pair units by
  one scalar `ρ`, then `pairCount a b = ρ Tr p_a Tr p_b`**; `hlive_of_read_gram`: hence the live set is common to
  the blocks (the input `hlive` of `LoopSystem.ofLoopAlgebra`);
* `hcomm_of_read_centre`: **if the diagram of F5 2, `prod (Z ⊗ Z) prod^*` on the span `Z` of the central pair units,
  acts on the central pair units by one scalar, the commutation scalars of the loops multiply to one** (the input
  `hcomm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S)

theorem zero_mem_pairLive (hblock : ∀ a, Z.p a ∈ L) (a b : Fin Z.r) : (0 : A.G) ∈ pairLive Z L a b := by
  have h : ∀ c, loopSpace Z L c 0 ≠ ⊥ := fun c =>
    (Submodule.ne_bot_iff _).mpr ⟨_, block_mem_loopSpace hblock c, Z.ne_zero c⟩
  rw [mem_pairLive, neg_zero]
  exact ⟨h a, h b⟩

/-- The loop unit of grade zero is a multiple of the block unit. -/
theorem loopUnit_zero_eq (a : Fin Z.r) : ∃ s : ℂ, loopUnit Z L hzero a 0 = s • Z.p a :=
  loopSpace_zero_eq hzero (loopUnit_mem hzero a 0)

/-- **The pair unit of grade zero is central.** -/
theorem zero_mem_pairCentre (hblock : ∀ a, Z.p a ∈ L) (a b : Fin Z.r) : (0 : A.G) ∈ pairCentre Z L hzero a b := by
  rw [mem_pairCentre]
  refine ⟨(mem_pairLive.mp (zero_mem_pairLive hblock a b)).1, fun h _ => ?_⟩
  obtain ⟨s, hs⟩ := loopUnit_zero_eq hzero a
  obtain ⟨s', hs'⟩ := loopUnit_zero_eq hzero b
  unfold pairUnitL
  rw [neg_zero, hs, hs', MatchingCutAlgebra.pairOp_mul, MatchingCutAlgebra.pairOp_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, (loopUnit_mem hzero a h).2.2.2,
    (loopUnit_mem hzero a h).2.2.1, (loopUnit_mem hzero b (-h)).2.2.1, (loopUnit_mem hzero b (-h)).2.2.2]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The real part of a trace of a block unit is positive and the trace is real. -/
theorem trace_p_eq_re (a : Fin Z.r) : (Z.p a).trace = (((Z.p a).trace.re : ℝ) : ℂ) ∧ 0 < (Z.p a).trace.re := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.mp (Z.trace_pos a)
  exact ⟨Complex.ext rfl (by simp [← h2]), h1⟩

/-- **The count of a pair from one eigenvalue of the read Gram**: `pairCount a b = ρ Tr p_a Tr p_b`. -/
theorem pairCount_eq_of_read_gram (hblock : ∀ a, Z.p a ∈ L) (prod : Matrix V (V × V) ℂ)
    (Φ : (V → ℂ) →ₗ[ℂ] Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)
    (hinner : ∀ u v : V → ℂ, ((Φ u)ᴴ * Φ v).trace = star u ⬝ᵥ v)
    (hmul : ∀ u v : V → ℂ, Φ (prod *ᵥ pairFun u v) = Φ u * Φ v)
    (S : Fin Z.r × Fin Z.r → Finset A.G) (hS : ∀ ab, S ab ⊆ pairLive Z L ab.1 ab.2)
    (hsub : ∀ ab, ∀ g ∈ S ab, ∀ k ∈ S ab, k - g ∈ S ab) (h0 : ∀ ab, (0 : A.G) ∈ S ab)
    (w : Fin Z.r × Fin Z.r → A.G → (V → ℂ))
    (hw : ∀ ab, ∀ g ∈ S ab, Φ (w ab g) = pairUnitL Z L hzero ab.1 ab.2 g)
    (n : Fin Z.r × Fin Z.r → ℂ) (hn : ∀ ab, star (n ab) * n ab * ((Z.p ab.1).trace * (Z.p ab.2).trace) = 1)
    (ρ : ℂ) (hρ : ∀ ab, prod *ᵥ ((∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0))) ⊗ₖ
        (∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ S i.1 then n i.1 • w i.1 i.2 else 0))) *ᵥ (prodᴴ *ᵥ w ab 0)) = ρ • w ab 0)
    (ab : Fin Z.r × Fin Z.r) :
    ((S ab).card : ℂ) = ρ * ((Z.p ab.1).trace * (Z.p ab.2).trace) := by
  have e := read_gram_blocks hzero prod Φ hinner hmul S hS hsub w hw n (h0 ab)
  rw [hρ ab, map_smul, hw ab 0 (h0 ab)] at e
  have ht0 : pairUnitL Z L hzero ab.1 ab.2 0 ≠ 0 := by
    have hl := zero_mem_pairLive hblock ab.1 ab.2
    rw [mem_pairLive] at hl
    unfold pairUnitL
    refine kronecker_ne_zero' (fun h' => loopUnit_ne_zero hzero hl.1 ?_) (loopUnit_ne_zero hzero hl.2)
    rw [← transpose_transpose (loopUnit Z L hzero ab.1 0), h', transpose_zero]
  have hsc : ρ = (star (n ab) * n ab) ^ 2 * ((Z.p ab.1).trace * (Z.p ab.2).trace) * ((S ab).card : ℂ) := by
    obtain ⟨i, j, hij⟩ : ∃ i j, pairUnitL Z L hzero ab.1 ab.2 0 i j ≠ 0 := by
      by_contra hc
      exact ht0 (Matrix.ext fun i j => by by_contra hne; exact hc ⟨i, j, hne⟩)
    have := congrFun (congrFun e i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hij this
  have hN := hn ab
  rw [hsc]
  calc ((S ab).card : ℂ) = (star (n ab) * n ab * ((Z.p ab.1).trace * (Z.p ab.2).trace)) ^ 2 * (S ab).card := by
        rw [hN, one_pow, one_mul]
    _ = _ := by ring

/-- **The live set is common to the blocks when the read Gram has one eigenvalue on the pair units** (Lemma 15.17). -/
theorem hlive_of_read_gram (hblock : ∀ a, Z.p a ∈ L) (prod : Matrix V (V × V) ℂ)
    (Φ : (V → ℂ) →ₗ[ℂ] Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)
    (hinner : ∀ u v : V → ℂ, ((Φ u)ᴴ * Φ v).trace = star u ⬝ᵥ v)
    (hmul : ∀ u v : V → ℂ, Φ (prod *ᵥ pairFun u v) = Φ u * Φ v)
    (w : Fin Z.r × Fin Z.r → A.G → (V → ℂ))
    (hw : ∀ ab, ∀ g ∈ pairLive Z L ab.1 ab.2, Φ (w ab g) = pairUnitL Z L hzero ab.1 ab.2 g)
    (n : Fin Z.r × Fin Z.r → ℂ) (hn : ∀ ab, star (n ab) * n ab * ((Z.p ab.1).trace * (Z.p ab.2).trace) = 1)
    (ρ : ℂ) (hρ : ∀ ab, prod *ᵥ ((∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0))) ⊗ₖ
        (∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0))) *ᵥ (prodᴴ *ᵥ w ab 0)) =
        ρ • w ab 0) :
    ∀ a b g, loopSpace Z L a g ≠ ⊥ → loopSpace Z L b g ≠ ⊥ := by
  have hc := pairCount_eq_of_read_gram hzero hblock prod Φ hinner hmul (fun ab => pairLive Z L ab.1 ab.2)
    (fun _ => subset_refl _) (fun _ _ hg _ hk => pairLive_sub hzero hg hk)
    (fun ab => zero_mem_pairLive hblock ab.1 ab.2) w hw n hn ρ hρ
  refine hlive_of_pairCount (fun a b => pairCount_eq_of_weighted (w := fun c => (Z.p c).trace.re)
    (fun c => (trace_p_eq_re c).2) (ρ := ρ.re) (fun a b => ?_) a b)
  have e := hc (a, b)
  rw [(trace_p_eq_re a).1, (trace_p_eq_re b).1] at e
  have e' := congrArg Complex.re e
  rw [pairCount_eq_card]
  simpa [Complex.mul_re, mul_assoc] using e'

/-- **The commutation scalars of the loops multiply to one when the centre diagram has one eigenvalue on the central
pair units** (Lemma 15.17), given the common live set. -/
theorem hcomm_of_read_centre (hblock : ∀ a, Z.p a ∈ L)
    (hlive : ∀ a b g, loopSpace Z L a g ≠ ⊥ → loopSpace Z L b g ≠ ⊥) (prod : Matrix V (V × V) ℂ)
    (Φ : (V → ℂ) →ₗ[ℂ] Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)
    (hinner : ∀ u v : V → ℂ, ((Φ u)ᴴ * Φ v).trace = star u ⬝ᵥ v)
    (hmul : ∀ u v : V → ℂ, Φ (prod *ᵥ pairFun u v) = Φ u * Φ v)
    (w : Fin Z.r × Fin Z.r → A.G → (V → ℂ))
    (hw : ∀ ab, ∀ g ∈ pairCentre Z L hzero ab.1 ab.2, Φ (w ab g) = pairUnitL Z L hzero ab.1 ab.2 g)
    (n : Fin Z.r × Fin Z.r → ℂ) (hn : ∀ ab, star (n ab) * n ab * ((Z.p ab.1).trace * (Z.p ab.2).trace) = 1)
    (ρ : ℂ) (hρ : ∀ ab, prod *ᵥ ((∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ pairCentre Z L hzero i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ pairCentre Z L hzero i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0))) ⊗ₖ
        (∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ pairCentre Z L hzero i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ pairCentre Z L hzero i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0))) *ᵥ
          (prodᴴ *ᵥ w ab 0)) = ρ • w ab 0)
    {a b : Fin Z.r} {g h : A.G} {x y x' y' : Matrix A.ι A.ι ℂ}
    (hx : x ∈ loopSpace Z L a g) (hy : y ∈ loopSpace Z L a h) (hx' : x' ∈ loopSpace Z L b (-g))
    (hy' : y' ∈ loopSpace Z L b (-h)) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx0' : x' ≠ 0) (hy0' : y' ≠ 0) :
    ∃ β β' : ℂ, x * y = β • (y * x) ∧ y' * x' = β' • (x' * y') ∧ β * β' = 1 := by
  have hc := pairCount_eq_of_read_gram hzero hblock prod Φ hinner hmul
    (fun ab => pairCentre Z L hzero ab.1 ab.2) (fun ab => pairCentre_sub_pairLive hzero hlive ab.1 ab.2)
    (fun _ _ hg _ hk => pairCentre_sub hzero hlive hg hk) (fun ab => zero_mem_pairCentre hzero hblock ab.1 ab.2)
    w hw n hn ρ hρ
  refine hcomm_of_pairCentre hzero (fun a b => pairCentre_card_eq_of_weighted hzero hlive
    (w := fun c => (Z.p c).trace.re) (fun c => (trace_p_eq_re c).2) (ρ := ρ.re) (fun a b => ?_) a b)
    hx hy hx' hy' hx0 hy0 hx0' hy0'
  have e := hc (a, b)
  rw [(trace_p_eq_re a).1, (trace_p_eq_re b).1] at e
  have e' := congrArg Complex.re e
  simpa [Complex.mul_re, mul_assoc] using e'

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection

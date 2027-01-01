module

public import SymPlGH.Hardness.Ordinary.ResidualNoPumpProof

/-!
# Unaries of the residual calculus have torsion ratios (Lemma 36.2)

Lemma 36.2: every unary `u` of `Σ` has
torsion ratios, since its lift `J_F u` is an even physical unary, adjoinable (Lemma 31.1).
Here the lift is approximable (`residualCalculus_lift`); the ratio of two
nonzero entries of an approximable unary is a limit of ratios of entries of
actual unaries, which lie in the finite set of roots of unity of the field of
the presentation, so it is a root of unity (`ApproxEven.unary_torsion`).
This gives `ResidualTorsion C ι` with no drawn atom (`residualTorsion`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **(Lemma 31.1) for approximable unaries, complex form**: the ratio of two
nonzero entries is a root of unity. -/
theorem ApproxEven.unary_torsion (nh : ¬ IsTuringHard P) {T : (Fin 1 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 1) {a b : Fin 1 → Fin L.order} (ha : T a ≠ 0) (hb : T b ≠ 0) :
    IsOfFinOrder (T a / T b) := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  rw [approxEven_eq_closure] at hT
  obtain ⟨S, hS, lim⟩ := mem_closure_iff_seq_limit.mp hT
  choose c A hA hSA using hS
  have limA := tendsto_pi_nhds.mp lim a
  have limB := tendsto_pi_nhds.mp lim b
  have evA : ∀ᶠ j in atTop, S j a ≠ 0 := limA.eventually (isOpen_ne.mem_nhds ha)
  have evB : ∀ᶠ j in atTop, S j b ≠ 0 := limB.eventually (isOpen_ne.mem_nhds hb)
  set Z : Set ℂ := P.field.complexEmbedding '' {z : P.field.K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}
  have hZ : Z.Finite := (SymPlGH.Problem.finite_roots_of_unity_in_number_field P.field.K).image _
  have inZ : ∀ᶠ j in atTop, S j a / S j b ∈ Z := by
    filter_upwards [evA, evB] with j hja hjb
    obtain ⟨f, hf, c', hc', hfA⟩ := hA j
    have hSa : S j a = c j * A j a := by rw [hSA j]
    have hSb : S j b = c j * A j b := by rw [hSA j]
    let rep : Fin L.order → Fin q := classRep P L
    have hrep : ∀ x : Fin 1 → Fin L.order, (fun i => L.rowClass (rep (x i))) = x := fun x => by
      funext i; exact classRep_spec P L _
    have ea := hfA (fun i => rep (a i))
    have eb := hfA (fun i => rep (b i))
    rw [hrep] at ea eb
    have hAa : A j a ≠ 0 := fun h => hja (by rw [hSa, h, mul_zero])
    have hAb : A j b ≠ 0 := fun h => hjb (by rw [hSb, h, mul_zero])
    have hfa : f (fun i => rep (a i)) ≠ 0 := fun h => by
      rw [h, map_zero] at ea; exact (mul_ne_zero hc' hAa) ea.symm
    have hfb : f (fun i => rep (b i)) ≠ 0 := fun h => by
      rw [h, map_zero] at eb; exact (mul_ne_zero hc' hAb) eb.symm
    have htor := Structure.Rectangular.ordinary_unaryTest P L nh f hf _ _ hfa hfb
    obtain ⟨k, hk, hzk⟩ := isOfFinOrder_iff_pow_eq_one.mp htor
    refine ⟨_, ⟨k, hk, hzk⟩, ?_⟩
    have hcj : c j ≠ 0 := fun h => hja (by rw [hSa, h, zero_mul])
    rw [map_div₀, ea, eb, hSa, hSb]
    field_simp
  have limQ : Tendsto (fun j => S j a / S j b) atTop (𝓝 (T a / T b)) := limA.div limB hb
  obtain ⟨z, ⟨k, hk, hzk⟩, hz⟩ := hZ.isClosed.mem_of_tendsto limQ inZ
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
  rw [← hz, ← map_pow, hzk, map_one]

/-- **(Lemma 36.2): every unary of the residual calculus has torsion ratios.** -/
theorem residualTorsion (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) : ResidualTorsion C ι := by
  intro u hu α β hα hβ
  have hlift := residualCalculus_lift C ι (approxEven_fIndicator nh hX C) hu
  have e : ∀ z : Fin C.h × Fin C.s,
      u (List.ofFn fun (_ : Fin 1) => fClass C (fRep C z)) = u [z] := by
    intro z
    simp [List.ofFn_succ, fClass_fRep]
  have := ApproxEven.unary_torsion nh hlift (a := fun _ => fRep C α) (b := fun _ => fRep C β)
    (by rw [e]; exact hα) (by rw [e]; exact hβ)
  rwa [e, e] at this

end SymPlGH.Hardness.Ordinary

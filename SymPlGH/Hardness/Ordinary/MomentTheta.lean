module

public import SymPlGH.Hardness.Ordinary.MomentModulus
public import SymPlGH.Hardness.Ordinary.OCalculus

/-!
# Schur powers of members on two cables (Lemma 37.4)

See Section 37.

* `schurRays_of_cableMember`: with the mixed crossing of an `F`-wire and an
  `O`-wire in `Σ`, a function of two cables that is, up to a nonzero factor,
  the `F`-reading of a member at four slots `F, O, F, O` has Schur powers on
  finitely many rays (pointwise powers by `cablePow_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open Residual
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **Schur powers of a compressed member on two cables** (Lemma 37.4):
with the mixed crossing `κ [a = c] [b.1 = d.1]` of an `F`-wire and an
`O`-wire in `Σ`, a function of two cables that is, up to a nonzero factor,
the `F`-reading of a member at four slots ordered `F, O, F, O` (depending
only on the outer labels at the `O`-slots) has Schur powers on finitely many
rays. -/
theorem schurRays_of_cableMember {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z))
    (noPump : ResidualNoPump C ι) (torsion : ResidualTorsion C ι)
    {κ : ℂ} (hκ : κ ≠ 0) {χ : List (Fin C.h × Fin C.s) → ℂ} (hχ : χ ∈ (residualCalculus C ι).mem 4)
    (cross : ∀ a b c d : Fin C.h × Fin C.s, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0)
    {f : List (Fin C.h × Fin C.s) → ℂ} (hf : f ∈ (residualCalculus C ι).mem 4) {κf : ℂ} (hκf : κf ≠ 0)
    {v : (Fin C.h × Fin C.s × Fin C.h) × (Fin C.h × Fin C.s × Fin C.h) → ℂ}
    (hv : ∀ i p k r i' p' k' r', f [(i, p), (k, r), (i', p'), (k', r')] = κf * v ((i, p, k), (i', p', k'))) :
    (projectiveRay ℂ '' Set.range (fun N : ℕ => fun b => v b ^ (N + 1))).Finite := by
  have : Nonempty (Fin C.s) := ⟨⟨0, C.s_pos⟩⟩
  let Pc := residualCalculus C ι
  have f1 : ∀ x0 y0 x1 y1 (s : Fin C.s), f [x0, (y0.1, s), x1, y1] = f [x0, y0, x1, y1] := by
    intro x0 y0 x1 y1 s
    rw [hv, hv]
  have f3 : ∀ x0 y0 x1 y1 (s : Fin C.s), f [x0, y0, x1, (y1.1, s)] = f [x0, y0, x1, y1] := by
    intro x0 y0 x1 y1 s
    rw [hv, hv]
  have fin := residualCalculus_finiteRays C ι conjι noPump torsion 4
  let S4 : Set ((Fin 4 → Fin C.h × Fin C.s) → ℂ) :=
    {F | ∃ g ∈ Pc.mem 4, ∀ a, F a = g (List.ofFn a)}
  let T : Set ((Fin 4 → Fin C.h × Fin C.s) → ℂ) := {G | ∃ F ∈ S4, ∃ c : ℂ, c ≠ 0 ∧ G = c • F}
  have finT : (projectiveRay ℂ '' T).Finite := by
    refine fin.subset ?_
    rintro _ ⟨_, ⟨F, hF, c, hc, rfl⟩, rfl⟩
    exact ⟨F, hF, (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) F).symm⟩
  let Φ : ((Fin C.h × Fin C.s × Fin C.h) × (Fin C.h × Fin C.s × Fin C.h) → ℂ) →ₗ[ℂ]
      ((Fin 4 → Fin C.h × Fin C.s) → ℂ) :=
    { toFun := fun w a => w (((a 0).1, (a 0).2, (a 1).1), ((a 2).1, (a 2).2, (a 3).1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective Φ := by
    intro w w' h
    funext b
    have := congrFun h ![(b.1.1, b.1.2.1), (b.1.2.2, ⟨0, C.s_pos⟩), (b.2.1, b.2.2.1), (b.2.2.2, ⟨0, C.s_pos⟩)]
    simpa [Φ] using this
  refine Residual.finite_rays_of_injective Φ inj _ T ?_ finT
  rintro _ ⟨N, rfl⟩
  obtain ⟨c, hc, hg⟩ := cablePow_mem Pc hκ hχ cross hf f1 f3 N
  refine ⟨fun a => c * f (List.ofFn a) ^ (N + 1), ⟨_, hg, fun _ => rfl⟩, (c * κf ^ (N + 1))⁻¹,
    inv_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκf)), ?_⟩
  funext a
  have e4 : List.ofFn a = [a 0, a 1, a 2, a 3] := by simp [List.ofFn_succ]
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, e4, hv]
  field_simp
  ring

end SymPlGH.Hardness.Ordinary

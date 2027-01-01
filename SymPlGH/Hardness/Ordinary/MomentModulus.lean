module

public import SymPlGH.Hardness.Ordinary.ResidualCalculus

/-!
# The moduli lines of the moment form from the residual finite type (Lemma 37.4)

Lemmas 37.2 and 37.4: the cabled
unary `u_f(b, k) = h^{1/2} |d_k(b)|²`, compressed to `F ⊗ O`, has Schur
powers on finitely many rays by the residual finite type 3.8(e).

* `modulusReader C n i p k x = d_k(i, p, x) = h⁻¹ Σ_a conj U_i(a, k) γ^n W(n)`
  at the class with labels `(i, p, x, a)`;
* `modulusValue C n (i, p, k) = Σ_x |d_k(i, p, x)|²`;
* `modulusBinary C n (u, w) = |d_{i(w)}(b(u))|²`, the class binary of the
  reader and its conjugate at one vertex with the tag led to a second mark;
* `compressF_modulusBinary`: its `F`-reading at `((i, p), (k, p'))` is
  `h · h 2^e · modulusValue C n (i, p, k)`;
* `schurRays_of_member`: a cable function that is, up to a nonzero factor,
  the `F`-reading of a member of `Σ` constant in the residual label of its
  second port has Schur powers on finitely many rays;
* `modulusValue_schurRays`: hence the moduli lines, once `modulusBinary` is
  an approximable even binary with values in the number field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open Residual
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The reader coefficient `d_k(i, p, x)` of the gauged moment of degree `n`. -/
def modulusReader (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Cube C.e) : ℂ :=
  (C.h : ℂ)⁻¹ * ∑ a, conj (C.U i a k) *
    (C.gauge (C.label.symm (i, p, x, a)) ^ n * classMoment L n (C.label.symm (i, p, x, a)))

/-- The compressed cabled unary `Σ_x |d_k(i, p, x)|²`. -/
def modulusValue (n : ℕ) (b : Fin C.h × Fin C.s × Fin C.h) : ℂ :=
  ((∑ x, Complex.normSq (modulusReader C n b.1 b.2.1 b.2.2 x) : ℝ) : ℂ)

/-- The class binary `|d_{i(w)}(b(u))|²`. -/
def modulusBinary (n : ℕ) (u : Fin 2 → Fin L.order) : ℂ :=
  (Complex.normSq (modulusReader C n (C.label (u 0)).1 (C.label (u 0)).2.1 (C.label (u 1)).1
    (C.label (u 0)).2.2.1) : ℂ)

/-- Sums over the classes of one `F`-class. -/
theorem sum_fClass (g : Fin L.order → ℂ) (f : Fin C.h × Fin C.s) :
    ∑ u, (if fClass C u = f then (1 : ℂ) else 0) * g u =
      ∑ x : Cube C.e, ∑ a : Fin C.h, g (C.label.symm (f.1, f.2, x, a)) := by
  rw [← C.label.symm.sum_comp]
  simp only [fClass, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single f.1]
  · rw [Finset.sum_eq_single f.2]
    · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
      simp [Prod.ext_iff, hp]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
    simp [Prod.ext_iff, hi]
  · simp

/-- **The `F`-reading of the modulus binary.** -/
theorem compressF_modulusBinary (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (p' : Fin C.s) :
    compressF C (modulusBinary C n) [(i, p), (k, p')] =
      ((C.h : ℂ) * ((C.h : ℂ) * 2 ^ C.e)) * modulusValue C n (i, p, k) := by
  unfold compressF
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, ↓reduceDIte]
  rw [← (piFinTwoEquiv fun _ => Fin L.order).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.prod_univ_two, List.get_eq_getElem, Fin.val_cast,
    Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, Fin.cons_zero, Fin.cons_one]
  have hM : ∀ u0 x a, modulusBinary C n (Fin.cons u0 (Fin.cons (C.label.symm (k, p', x, a)) finZeroElim)) =
      (Complex.normSq (modulusReader C n (C.label u0).1 (C.label u0).2.1 k (C.label u0).2.2.1) : ℂ) := by
    intro u0 x a
    simp [modulusBinary]
  have inner : ∀ u0, ∑ u1 : Fin L.order, (if fClass C u1 = (k, p') then (1 : ℂ) else 0) *
      modulusBinary C n (Fin.cons u0 (Fin.cons u1 finZeroElim)) =
      ((C.h : ℂ) * 2 ^ C.e) *
        (Complex.normSq (modulusReader C n (C.label u0).1 (C.label u0).2.1 k (C.label u0).2.2.1) : ℂ) := by
    intro u0
    rw [sum_fClass C (fun u1 => modulusBinary C n (Fin.cons u0 (Fin.cons u1 finZeroElim))) (k, p')]
    simp only [hM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    simp [Cube, ZMod.card]
    ring
  calc _ = ∑ u0 : Fin L.order, (if fClass C u0 = (i, p) then (1 : ℂ) else 0) *
        ∑ u1 : Fin L.order, (if fClass C u1 = (k, p') then (1 : ℂ) else 0) *
          modulusBinary C n (Fin.cons u0 (Fin.cons u1 finZeroElim)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = ∑ u0 : Fin L.order, (if fClass C u0 = (i, p) then (1 : ℂ) else 0) *
        (((C.h : ℂ) * 2 ^ C.e) *
          (Complex.normSq (modulusReader C n (C.label u0).1 (C.label u0).2.1 k (C.label u0).2.2.1) : ℂ)) := by
        simp only [inner]
    _ = _ := by
        rw [sum_fClass C (fun u0 => ((C.h : ℂ) * 2 ^ C.e) *
          (Complex.normSq (modulusReader C n (C.label u0).1 (C.label u0).2.1 k (C.label u0).2.2.1) : ℂ)) (i, p)]
        simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          modulusValue]
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

/-- **Schur powers of a compressed member** (Theorem 36.5 with the parallel
products through the equality trees). -/
theorem schurRays_of_member {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z))
    (noPump : ResidualNoPump C ι) (torsion : ResidualTorsion C ι)
    {f : List (Fin C.h × Fin C.s) → ℂ} (hf : f ∈ (residualCalculus C ι).mem 2) {κ : ℂ} (hκ : κ ≠ 0)
    {v : Fin C.h × Fin C.s × Fin C.h → ℂ} (hv : ∀ i p k p', f [(i, p), (k, p')] = κ * v (i, p, k)) :
    (projectiveRay ℂ '' Set.range (fun N : ℕ => fun b => v b ^ (N + 1))).Finite := by
  let Pc := residualCalculus C ι
  have hbin : Pc.IsBin (fun x y => f [x, y]) := ⟨f, hf, fun _ _ => rfl⟩
  have fin := residualCalculus_finiteRays C ι conjι noPump torsion 2
  let S2 : Set ((Fin 2 → Fin C.h × Fin C.s) → ℂ) :=
    {F | ∃ g ∈ Pc.mem 2, ∀ a, F a = g (List.ofFn a)}
  let T : Set ((Fin 2 → Fin C.h × Fin C.s) → ℂ) := {G | ∃ F ∈ S2, ∃ c : ℂ, c ≠ 0 ∧ G = c • F}
  have finT : (projectiveRay ℂ '' T).Finite := by
    refine fin.subset ?_
    rintro _ ⟨_, ⟨F, hF, c, hc, rfl⟩, rfl⟩
    exact ⟨F, hF, (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) F).symm⟩
  let Φ : (Fin C.h × Fin C.s × Fin C.h → ℂ) →ₗ[ℂ] ((Fin 2 → Fin C.h × Fin C.s) → ℂ) :=
    { toFun := fun w a => w ((a 0).1, (a 0).2, (a 1).1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective Φ := by
    intro w w' h
    funext b
    have := congrFun h ![(b.1, b.2.1), (b.2.2, ⟨0, C.s_pos⟩)]
    simpa [Φ] using this
  refine Residual.finite_rays_of_injective Φ inj _ T ?_ finT
  rintro _ ⟨N, rfl⟩
  obtain ⟨g, hg, rg⟩ := Pc.isBin_pow hbin (N + 1) (Nat.succ_pos N)
  refine ⟨fun a => g (List.ofFn a), ⟨g, hg, fun _ => rfl⟩, (κ ^ (N + 1))⁻¹, inv_ne_zero (pow_ne_zero _ hκ), ?_⟩
  funext a
  have e2 : List.ofFn a = [a 0, a 1] := by simp [List.ofFn_succ]
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, e2, rg, hv]
  rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hκ), one_mul]

/-- **The moduli lines** (Lemma 37.4) from the residual finite type, once
the modulus binary is an approximable even binary over the number field. -/
theorem modulusValue_schurRays {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z))
    (noPump : ResidualNoPump C ι) (torsion : ResidualTorsion C ι) (n : ℕ)
    (hS : modulusBinary C n ∈ ApproxEven P L 2) (hSι : ∀ u, modulusBinary C n u ∈ Set.range ι) :
    (projectiveRay ℂ '' Set.range (fun N : ℕ => fun b => modulusValue C n b ^ (N + 1))).Finite := by
  have hh : (C.h : ℂ) ≠ 0 := by have := C.two_le_h; exact_mod_cast (by omega : C.h ≠ 0)
  have hκ : (C.h : ℂ) * ((C.h : ℂ) * 2 ^ C.e) ≠ 0 :=
    mul_ne_zero hh (mul_ne_zero hh (pow_ne_zero _ two_ne_zero))
  exact schurRays_of_member C ι conjι noPump torsion (f := compressF C (modulusBinary C n))
    (PlaneGen.gen ⟨_, ⟨hS, hSι⟩, rfl⟩) hκ (fun i p k p' => compressF_modulusBinary C n i p k p')

end SymPlGH.Hardness.Ordinary

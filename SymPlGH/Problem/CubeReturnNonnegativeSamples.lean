module

public import SymPlGH.Problem.CubePolynomialFrame
public import SymPlGH.Problem.CubeIntervalCard
public import SymPlGH.Problem.Directed.DirectedCubeReturnPolynomial
public import PlanarHom.Structures
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Recurring Boolean frames of nonnegative return samples

When the diagonal and the cube edges are live, the nonnegative
structural class has a single positive block. The coordinate
projections of those product charts form a finite set. Polynomial
root bounds preserve infinitely many samples with the necessary
entries, and a finite pigeonhole gives one recurring projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open PlanarHom.Structures
open scoped BigOperators Classical

variable {d : ℕ}

private theorem cubeFunction_eq_of_edges {V : Type} (f : Cube d → V)
    (edge : ∀ (x y : Cube d) (j : Fin d), x j ≠ y j →
      (∀ i, i ≠ j → x i = y i) → f x = f y) (x y : Cube d) :
    f x = f y := by
  have h (n : ℕ) (u v : Cube d) (count : (cubeDifferences u v).card = n) : f u = f v := by
    induction n using Nat.strong_induction_on generalizing u v with
    | ind n ih =>
      by_cases eq : u = v
      · rw [eq]
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
        by_contra! h
        exact eq (funext h)
      let w := Function.update u j (v j)
      have hw : (cubeDifferences w v).card + 1 = n := by
        change (cubeDifferences (Function.update u j (v j)) v).card + 1 = n
        rw [cubeDifferences_update, Finset.card_erase_add_one (mem_cubeDifferences.mpr hj), count]
      exact (edge u w j (by simpa [w] using hj) (fun i ne => by simp [w, ne])).trans
        (ih _ (by omega) w v rfl)
  exact h _ x y rfl

/-- A classified sample with nonzero diagonal and cube edges is
one positive block, with a surjective projection to its cube. -/
theorem cubeProductSample_of_nonnegativeClass
    (P : Cube d → Cube d → Polynomial ℂ) (t : ℝ)
    (realValue : ∀ x y, (P x y).eval (t : ℂ) = (((P x y).eval (t : ℂ)).re : ℂ))
    (diagonal : ∀ x, (P x x).eval (t : ℂ) ≠ 0)
    (edge : ∀ (x y : Cube d) (j : Fin d), x j ≠ y j →
      (∀ i, i ≠ j → x i = y i) → (P x y).eval (t : ℂ) ≠ 0)
    (classified : NonnegativeClass (fun x y => ((P x y).eval (t : ℂ)).re)) :
    ∃ (k : ℕ) (frame : Cube d → Cube k),
      Function.Surjective frame ∧ CubeProductSample P frame (t : ℂ) := by
  obtain ⟨_, block, _, separates, readBlock⟩ := classified
  let base : Cube d := fun _ => false
  have same (x : Cube d) : block x = block base := by
    apply cubeFunction_eq_of_edges block ?_ x base
    intro u v j diff agrees
    by_contra! distinct
    have h : ((P u v).eval (t : ℂ)).re = 0 := separates u v distinct
    exact edge u v j diff agrees ((realValue u v).trans (by rw [h, Complex.ofReal_zero]))
  let e := (Equiv.subtypeUnivEquiv same).symm
  cases readBlock (block base) with
  | zero _ zero =>
    have h : ((P base base).eval (t : ℂ)).re = 0 := zero (e base) (e base)
    exact False.elim (diagonal base ((realValue base base).trans (by rw [h, Complex.ofReal_zero])))
  | bipartite m n k _ _ a b ρ _ _ _ equivalence shape =>
    have read := shape (e base) (e base)
    change ((P base base).eval (t : ℂ)).re = _ at read
    have amplitudeZero (c : Fin m ⊕ Fin n) : bipartiteAmplitude a b c c = 0 := by
      cases c <;> rfl
    exact False.elim (diagonal base ((realValue base base).trans
      (by rw [read, amplitudeZero, zero_mul, Complex.ofReal_zero])))
  | positive m k positive a ρ aPositive ρPositive equivalence shape =>
    let full := e.trans equivalence
    let profile (x : Cube d) := (full x).2
    have read (x y : Cube d) :
        ((P x y).eval (t : ℂ)).re =
          a (full x).1 * a (full y).1 * PlanarHom.Boolean.tensor ρ (profile x) (profile y) :=
      shape (e x) (e y)
    refine ⟨k, profile, ?_, fun x => a (full x).1, fun i => ρ i, ?_, ?_⟩
    · intro u
      obtain ⟨x, hx⟩ := full.surjective (⟨0, positive⟩, u)
      exact ⟨x, congrArg Prod.snd hx⟩
    · intro x y
      rw [realValue x y, read]
      exact_mod_cast mul_ne_zero (mul_ne_zero (aPositive _).ne' (aPositive _).ne')
        (PlanarHom.Boolean.tensor_pos ρPositive _ _).ne'
    · intro x y
      rw [realValue x y, read]
      simp only [Complex.ofReal_mul]
      unfold cubeCoordinateProduct PlanarHom.Boolean.tensor PlanarHom.Boolean.W
      congr 1
      change Complex.ofRealHom (∏ i : Fin k, if profile x i = profile y i then 1 else ρ i) = _
      rw [map_prod Complex.ofRealHom]
      apply Finset.prod_congr rfl
      intro j _
      split <;> simp_all

/-- Infinitely many product samples with individually chosen cube
charts contain infinitely many samples of one chart. -/
theorem recurrent_cube_product_sample {K : Type} [Field K]
    (P : Cube d → Cube d → Polynomial K)
    (samples : Set.Infinite {t | ∃ (k : ℕ) (frame : Cube d → Cube k),
      Function.Surjective frame ∧ CubeProductSample P frame t}) :
    ∃ (k : ℕ) (frame : Cube d → Cube k),
      Function.Surjective frame ∧ Set.Infinite {t | CubeProductSample P frame t} := by
  let T := {t // ∃ (k : ℕ) (frame : Cube d → Cube k),
    Function.Surjective frame ∧ CubeProductSample P frame t}
  let Codes := Σ k : Fin (d + 1), Cube d → Cube k.val
  let Works (t : K) (code : Codes) :=
    Function.Surjective code.2 ∧ CubeProductSample P code.2 t
  have existsCode (t : T) : ∃ code : Codes, Works t.val code := by
    obtain ⟨k, f, surj, hf⟩ := t.property
    have card := Fintype.card_le_of_surjective f surj
    have le : k ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using card)
    exact ⟨⟨⟨k, Nat.lt_succ_of_le le⟩, f⟩, surj, hf⟩
  choose code read using existsCode
  let : Infinite T := Set.infinite_coe_iff.mpr samples
  obtain ⟨good, infinite⟩ := Finite.exists_infinite_fiber code
  let : Infinite (code ⁻¹' {good}) := infinite
  let get : (code ⁻¹' {good}) → K := fun t => t.val.val
  have hget : Function.Injective get := Subtype.val_injective.comp Subtype.val_injective
  have produce (t : (code ⁻¹' {good})) : Works (get t) good := by
    have assigned : code t.val = good := t.property
    rw [← assigned]
    exact read t.val
  obtain ⟨t⟩ := (inferInstance : Nonempty (code ⁻¹' {good}))
  refine ⟨good.1.val, good.2, (produce t).1, (Set.infinite_range_of_injective hget).mono ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (produce u).2

/-- Roots of the known nonzero entries exclude only finitely many
real samples, so each remaining classified sample has a cube chart. -/
theorem recurrentCubeProductSample_of_nonnegativeClass
    (P : Cube d → Cube d → Polynomial ℂ)
    (realValue : ∀ (t : ℝ) x y, (P x y).eval (t : ℂ) = (((P x y).eval (t : ℂ)).re : ℂ))
    (diagonal : ∀ x, P x x ≠ 0)
    (edge : ∀ (x y : Cube d) (j : Fin d), x j ≠ y j →
      (∀ i, i ≠ j → x i = y i) → P x y ≠ 0)
    (samples : Set.Infinite {t : ℝ | NonnegativeClass (fun x y => ((P x y).eval (t : ℂ)).re)}) :
    ∃ (k : ℕ) (frame : Cube d → Cube k),
      Function.Surjective frame ∧ Set.Infinite {t | CubeProductSample P frame t} := by
  let discarded : Set ℂ := ⋃ x : Cube d, ⋃ y : Cube d,
    {z | P x y ≠ 0 ∧ (P x y).IsRoot z}
  have finite : discarded.Finite := by
    apply Set.finite_iUnion
    intro x
    apply Set.finite_iUnion
    intro y
    by_cases nonzero : P x y = 0
    · simp [nonzero]
    · exact (Polynomial.finite_setOfPred_isRoot nonzero).subset (fun _ hz => by exact hz.2)
  have good := (samples.image Complex.ofReal_injective.injOn).sdiff finite
  apply recurrent_cube_product_sample P
  apply good.mono
  rintro z ⟨⟨t, classified, rfl⟩, kept⟩
  have live (x y : Cube d) (hnz : P x y ≠ 0) : (P x y).eval (t : ℂ) ≠ 0 := by
    intro vanish
    apply kept
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, hnz, vanish⟩⟩
  exact cubeProductSample_of_nonnegativeClass P t (realValue t)
    (fun x => live x x (diagonal x))
    (fun x y j different agree => live x y (edge x y j different agree)) classified

end SymPlGH.TwoSorted

module

public import SymPlGH.Hardness.Sorted.CyclesScalar

/-!
# (Lemma 27.12): the network value at one group is a power of a Boolean value

Lemma 27.12: the network value is a scaled power of the Boolean value. Put the Walsh parameters of every link to
zero outside the group `g` (eigenvalues `(1, 0)` on the other groups).
Then the network polynomial evaluates to the `m_g`-th power of the
one-bit network polynomial `bpoly g` of the group, whose value is the
plane Boolean network with signatures `φ_{c,g}` (Walsh form) and link
eigenvalues `(1, z_a)` (`Net.Factorization.eval_Z_group`). This is the
identity used to reduce the Boolean planar CSP with `φ_g` to the network
of `Q`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open MvPolynomial
open scoped Classical

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable {N : Net Lk Cn V}

/-- Evaluating the monomial of the set `T` at group `h` gives the coefficient times the product of
    the variables of `T` at `h`. -/
theorem eval_monomial_eS (h : G) (T : Finset Lk) (c : ℂ) (z : Lk × G → ℂ) :
    eval z (monomial (eS h T) c) = c * ∏ a ∈ T, z (a, h) := by
  rw [eval_monomial, eS, ← Finsupp.prod_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by rw [pow_add])]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finsupp.prod_single_index (by simp), pow_one]

/-- A Boolean factor of another group evaluates to one at parameters vanishing on that group. -/
theorem eval_Bpoly_other {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) (h : Grp group)
    {z : Lk × G → ℂ} (hz : ∀ a, z (a, h.1) = 0) : eval z (bpoly F₁ h) = 1 := by
  rw [bpoly, map_sum, Finset.sum_eq_single ∅]
  · rw [eval_monomial_eS, Finset.prod_empty, mul_one]
    have hV : N.VarEven ∅ := fun v => by simp
    simp only [hV, ↓reduceIte, Phi]
    refine Finset.prod_eq_one fun c _ => ?_
    have : N.restr c ∅ = ∅ := by simp [restr]
    rw [phi, this, show eS h.1 (∅ : Finset (Fin (N.ar c))) = 0 by simp [eS],
      ← constantCoeff_eq, (F₁ c).one]
  · intro T _ hT
    rw [eval_monomial_eS]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    rw [Finset.prod_eq_zero ha (hz a), mul_zero]
  · simp

/-- **(for Lemma 27.12).** At parameters vanishing outside the group `g`,
the network polynomial is the `m_g`-th power of the one-bit network of
`g`. -/
theorem Factorization.eval_Z_group {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c))
    (g : Grp group) {z : Lk × G → ℂ} (hz : ∀ a h, h ≠ g.1 → z (a, h) = 0) :
    eval z (N.Z group A) = eval z (bpoly F₁ g) ^ mult group g.1 := by
  rw [F.Z_eq_prodFn hA F₁, z_prodFn, map_prod]
  rw [Finset.prod_eq_single g]
  · rw [map_pow]
  · intro h _ hne
    rw [map_pow, eval_Bpoly_other F₁ h (fun a => hz a h.1 (fun e' => hne (Subtype.ext e'))),
      one_pow]
  · simp

end Net

end SymPlGH.Hardness.Sorted.Cycles

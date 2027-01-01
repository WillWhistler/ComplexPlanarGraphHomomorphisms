module

public import SymPlGH.Paper.Section14PlusDiscPrograms

/-!
# The shapes of the crossing wraps (Rule 2 at the colour slot, proof of Lemma 14.36)

At a crossing wrap the value of the disc is, where the reading is live, a nonzero multiple of a linear map
`Ω_{Γ′} ∘ π_k` of the value of the disc inside it, and zero elsewhere (Lemma 14.51, with the value of the inner disc at
the colour slot `k`). These are shapes with one hole: finitely many linear maps up to a nonzero scalar
(`WrapMapsFinite`) give shapes (`wrapShapes`) at which the recursion of the values holds (`wrap_hval`).

* `oneHole`: a linear map as a multilinear map of one value;
* `WrapMapsFinite`: **finitely many linear maps up to a nonzero scalar**;
* `wrapShapes`: the shapes of the members of a finite family, at the choices at which the reading is live, the zero
  shape elsewhere;
* `wrap_hval`: **the value of a wrap in the form of its shape**, from the value identity on the live choices and the
  vanishing off them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

attribute [local instance] Classical.propDecidable

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- **A linear map as a multilinear map of one value.** -/
def oneHole (f : V →ₗ[K] V) : MultilinearMap (RingHom.id K) (fun _ : Fin 1 => V) V :=
  MultilinearMap.ofSubsingleton (RingHom.id K) V V (0 : Fin 1) f

theorem oneHole_apply (f : V →ₗ[K] V) (x : Fin 1 → V) : oneHole f x = f (x 0) := rfl

/-- **Finitely many linear maps up to a nonzero scalar**: a finite family `ω` such that every map of the set is a
nonzero multiple of a member. -/
def WrapMapsFinite (S : Set (V →ₗ[K] V)) : Prop :=
  ∃ (m : ℕ) (ω : Fin m → V →ₗ[K] V), ∀ Ω ∈ S, ∃ (i : Fin m) (a : K), a ≠ 0 ∧ Ω = a • ω i

variable (K) in
/-- **The shapes of the crossing wraps**: for the members of a family `ω` of linear maps, one hole at every choice, the
member where the choice is live and zero elsewhere. -/
def wrapShapes {r m : ℕ} (ω : Fin m → V →ₗ[K] V) (live : Fin r → Prop) : DiscShapes K V r where
  count := m
  holes _ _ := 1
  map s v := if live v then oneHole (ω s) else 0

variable {r m : ℕ} (ω : Fin m → V →ₗ[K] V) (live : Fin r → Prop)

/-- **The value of a wrap in the form of its shape** (Lemma 14.51 at the colour slot, the hypothesis `hval` of the
recursion of the values): let the value `w` of the wrap be, at a live choice `v`, a nonzero multiple of `Ω` of the value
`w'` of the disc inside it, with `Ω` a nonzero multiple of the member `ω i`, and zero at a choice that is not live. Then
`w` is a nonzero multiple of the shape `i` at the choice `v` at the value `w'`. -/
theorem wrap_hval (i : Fin m) (v : Fin r) (Ω : V →ₗ[K] V) (a : K) (ha : a ≠ 0) (hΩ : Ω = a • ω i) (w w' : V)
    (hlive : live v → ∃ c : K, c ≠ 0 ∧ w = c • Ω w') (hdead : ¬ live v → w = 0) :
    ∃ c : K, c ≠ 0 ∧ w = c • (wrapShapes K ω live).map i v (fun _ => w') := by
  by_cases hv : live v
  · obtain ⟨c, hc, hw⟩ := hlive hv
    refine ⟨c * a, mul_ne_zero hc ha, ?_⟩
    simp only [wrapShapes, hv, ite_true, hw, hΩ, LinearMap.smul_apply, smul_smul]
    rfl
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [wrapShapes, hv, ite_false, hdead hv]
    rw [one_smul]
    rfl

/-- **The table of Rule 1 at a wrap shape** (the pieces of the set `R` of a crossing wrap): an option is good exactly
when its choice is live and the member of the family does not vanish at the direction of the code of the inner disc. -/
theorem rule1Good_wrapShapes (dir : Fin r → V) (s : Fin m) (o : Rule1Option (wrapShapes K ω live) s) :
    rule1Good (wrapShapes K ω live) dir s o ↔ live o.1 ∧ ω s (dir (o.2 ⟨0, show 0 < 1 from Nat.one_pos⟩)) ≠ 0 := by
  unfold rule1Good
  by_cases hv : live o.1
  · simp only [wrapShapes, hv, ite_true, true_and]
    rfl
  · simp only [wrapShapes, hv, ite_false, false_and, iff_false, not_not]
    rfl

end SymPlGH.Paper.Section14Record

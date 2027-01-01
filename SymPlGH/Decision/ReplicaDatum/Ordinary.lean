module

public import SymPlGH.Decision.ReplicaDatum.Gadget
public import SymPlGH.FiniteType.Basic

/-!
# The mixed replica of an ordinary matrix

Section 41: each colour is replaced by a `d`-tuple and each generator `G` over `K` by the grouped product
`⊗_i σ_{λ_i}(G)`, each wire carrying the ordered tuple along its original arc, `K = ℚ(ζ_N)`; the grouped
product on a matrix with entries in `μ_N` is the digit product of the entrywise powers
`M^{∘λ_i}`. In ordinary mode the palette
is the single edge `M`, so its mixed replica is the digit product `∏_t M(X_t, Y_t)^{λ_t}`.

* `msDigits q d`: the colours of the replica of order `d` over `q` colours numbered by their `d`
  digits in base `q`, the position `0` most significant (the numbering of Section 43
  in `OrdPal.digitN` and `OrdPal.classAt`).
* `replicaOn e λ M`: the digit product of the powers `M^{∘λ_t}` on colours `C'` numbered by
  `e : C' ≃ (Fin d → C)`; `replicaMatrix d λ M` is the case `C' = Fin (q ^ d)` with `msDigits`.
* Finite raw type of the mixed replica is `ordinaryFRT_of_digitPowers` (`ReplicaDatum/OrdinaryMixed`), with
  `ordinaryFRT_replicaMatrix` there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open PlanarHom SymPlGH SymPlGH SymPlGH.FiniteType
open scoped BigOperators

/-! ### The numbering of the replica colours -/

/-- **The digits of a replica colour**: the colours of the replica of order `d` over `q` colours are
the `d`-tuples of colours, numbered in base `q` with the position `0` most significant. -/
def msDigits (q d : ℕ) : Fin (q ^ d) ≃ (Fin d → Fin q) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin q)))

/-! ### The replica of a matrix -/

section Matrix

variable {C C' K : Type} {d : ℕ}

/-- **The mixed replica of a matrix** (for Theorem 43.9): the digit product of the entrywise powers `M^{∘λ_t}` on
colours numbered by `d`-tuples of colours through `e`. -/
def replicaOn [CommMonoid K] (e : C' ≃ (Fin d → C)) (lam : Fin d → ℕ) (M : Matrix C C K) : Matrix C' C' K :=
  Matrix.of fun X Y => ∏ t, M (e X t) (e Y t) ^ lam t

/-- The replica of a matrix along an equivalence is the product of the entries at the coordinates
    to the powers `λ_t`. -/
theorem replicaOn_apply [CommMonoid K] (e : C' ≃ (Fin d → C)) (lam : Fin d → ℕ) (M : Matrix C C K) (X Y : C') :
    replicaOn e lam M X Y = ∏ t, M (e X t) (e Y t) ^ lam t := rfl

/-- A ring homomorphism commutes with the mixed replica of a matrix. -/
theorem map_replicaOn [CommSemiring K] {L : Type} [CommSemiring L] (φ : K →+* L)
    (e : C' ≃ (Fin d → C)) (lam : Fin d → ℕ) (M : Matrix C C K) (X Y : C') :
    φ (replicaOn e lam M X Y) = ∏ t, φ (M (e X t) (e Y t)) ^ lam t := by
  rw [replicaOn_apply, map_prod]
  simp only [map_pow]

end Matrix

/-! ### The replica on the numbered colours -/

section Numbered

variable {q : ℕ} {K : Type}

/-- **The mixed replica matrix** on `Fin (q ^ d)`: the digit product of the powers `M^{∘λ_t}`, the colours numbered by
their digits, the position `0` most significant. -/
def replicaMatrix [CommMonoid K] (d : ℕ) (lam : Fin d → ℕ) (M : Matrix (Fin q) (Fin q) K) :
    Matrix (Fin (q ^ d)) (Fin (q ^ d)) K :=
  replicaOn (msDigits q d) lam M

/-- A ring homomorphism commutes with the mixed replica matrix. -/
theorem map_replicaMatrix [CommSemiring K] {L : Type} [CommSemiring L] (φ : K →+* L) (d : ℕ) (lam : Fin d → ℕ)
    (M : Matrix (Fin q) (Fin q) K) (X Y : Fin (q ^ d)) :
    φ (replicaMatrix d lam M X Y) = ∏ t, φ (M (msDigits q d X t) (msDigits q d Y t)) ^ lam t :=
  map_replicaOn φ (msDigits q d) lam M X Y

end Numbered

end SymPlGH.Decision.ReplicaDatum

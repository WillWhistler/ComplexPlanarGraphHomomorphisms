module

public import SymPlGH.Evaluation.Ordinary.FermionPairOdd

/-!
# The source relations of an edge on a regular fibre

Lemma 17.20: in a fibre (Lemma 17.16), for `z` in `X_(bc)` and homogeneous `a`, `U` is even and `U(a_b z) =
(-1)^(|a||z|) (U z) Φ_c(a_c)`, `U(z a_c) = (-1)^(|a||z|) Ψ_b(a_b) (U z)`, the sign coming from the passage of
the neutral coefficient.

On a regular fibre let a family `y` of vectors of the strand `A` (one at every label) lie in the range of a map `Q` of
the strand and pass a crossing `c : A ⊗ X → X ⊗ A` with an operator `G` on `X`:
`c J(y_a ⊗ z) = J(G z ⊗ y_e)` (for a homogeneous neutral coefficient `G` is the grading to the power of its degree).

* If `U ρ (U* ⊗ 1) c (1 ⊗ P) (Q ⊗ 1) = λ (Ψ ⊗ 1) (Q ⊗ 1)` (the source relation after the read projection `P`),
  then `U R_{y_e} U* G P = L_{Ψ y_a}` on the fibre `X(a, e)` (`source_right_fibre`).
* If `U λ (1 ⊗ U*) c* (P ⊗ 1) (1 ⊗ Q) = ρ (1 ⊗ Φ) (1 ⊗ Q)` (the source relation), `c` is an isometry and `G`
  an involution, then `U L_{y_a} U* G P = R_{Φ y_e}` (`source_left_fibre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- A map tensored with the identity on the right acts on the first factor of a join. -/
theorem map_tensor_one_J {X X' Y : Word L} (f : F.homSpan X X') {a c b : Lab} (x : R.Idx X a b → ℂ)
    (y : R.Idx Y b c → ℂ) :
    R.map ⟨f.1 ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem f.2 (F.one_mem Y)⟩ a c *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
      R.J X' Y a c *ᵥ relTensorVec b (R.map f a b *ᵥ x) y := by
  rw [R.j_natural f ⟨1, F.one_mem Y⟩ a c b x y, R.map_one, one_mulVec]

/-- A map tensored with the identity on the left acts on the second factor of a join. -/
theorem map_one_tensor_J {X Y Y' : Word L} (g : F.homSpan Y Y') {a c b : Lab} (x : R.Idx X a b → ℂ)
    (y : R.Idx Y b c → ℂ) :
    R.map ⟨(1 : Mat F.dim X X) ⊗ₖ g.1, F.tensor_mem (F.one_mem X) g.2⟩ a c *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
      R.J X Y' a c *ᵥ relTensorVec b x (R.map g b c *ᵥ y) := by
  rw [R.j_natural ⟨1, F.one_mem X⟩ g a c b x y, R.map_one, one_mulVec]

/-- The adjoint of a map as a map. -/
abbrev adjMap {X Y : Word L} (f : F.homSpan X Y) : F.homSpan Y X := ⟨f.1ᴴ, F.adjoint_mem f.2⟩

variable {A X : Word L} (U P : F.homSpan X X) (c : F.homSpan (.tensor A X) (.tensor X A))
  (ρ : F.homSpan (.tensor X A) X) (lam : F.homSpan (.tensor A X) X) (Ψ Q : F.homSpan A A)
  (y : ∀ a, R.Idx A a a → ℂ) (G : ∀ a e, Matrix (R.Idx X a e) (R.Idx X a e) ℂ)

/-- **The source relation on the fibre** (Section 17): `U R_{y_e} U* G P = L_{Ψ y_a}` on `X(a, e)`. -/
theorem source_right_fibre
    (H : U.1 * (ρ.1 * ((U.1ᴴ ⊗ₖ (1 : Mat F.dim A A)) * (c.1 * (((1 : Mat F.dim A A) ⊗ₖ P.1) *
        (Q.1 ⊗ₖ (1 : Mat F.dim X X)))))) =
      lam.1 * ((Ψ.1 ⊗ₖ (1 : Mat F.dim X X)) * (Q.1 ⊗ₖ (1 : Mat F.dim X X))))
    (hy : ∀ a, R.map Q a a *ᵥ y a = y a)
    (hpass : ∀ a e (z : R.Idx X a e → ℂ), R.map c a e *ᵥ (R.J A X a e *ᵥ relTensorVec a (y a) z) =
      R.J X A a e *ᵥ relTensorVec e (G a e *ᵥ z) (y e))
    (a e : Lab) :
    R.map U a e * R.rightMulMat ρ (y e) a * R.map (adjMap U) a e * G a e * R.map P a e =
      R.leftMulMat lam (R.map Ψ a a *ᵥ y a) e := by
  set tQ : F.homSpan (.tensor A X) (.tensor A X) := ⟨Q.1 ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem Q.2 (F.one_mem X)⟩
  set tP : F.homSpan (.tensor A X) (.tensor A X) := ⟨(1 : Mat F.dim A A) ⊗ₖ P.1, F.tensor_mem (F.one_mem A) P.2⟩
  set tU : F.homSpan (.tensor X A) (.tensor X A) :=
    ⟨U.1ᴴ ⊗ₖ (1 : Mat F.dim A A), F.tensor_mem (F.adjoint_mem U.2) (F.one_mem A)⟩
  set tΨ : F.homSpan (.tensor A X) (.tensor A X) := ⟨Ψ.1 ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem Ψ.2 (F.one_mem X)⟩
  have hmap : R.map U a e * (R.map ρ a e * (R.map tU a e * (R.map c a e * (R.map tP a e * R.map tQ a e)))) =
      R.map lam a e * (R.map tΨ a e * R.map tQ a e) := by
    rw [← R.map_comp tQ tP, ← R.map_comp _ c, ← R.map_comp _ tU, ← R.map_comp _ ρ, ← R.map_comp _ U,
      ← R.map_comp tQ tΨ, ← R.map_comp _ lam]
    congr 1
    exact Subtype.ext H
  refine Matrix.ext_of_mulVec_single fun j => ?_
  set z : R.Idx X a e → ℂ := Pi.single j 1
  have hv := congrArg (· *ᵥ (R.J A X a e *ᵥ relTensorVec a (y a) z)) hmap
  simp only [← mulVec_mulVec] at hv
  rw [map_tensor_one_J R Q (y a) z, hy, map_one_tensor_J R P (y a) z, hpass, map_tensor_one_J R (adjMap U),
    map_tensor_one_J R Ψ (y a) z] at hv
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, rightMulMat_mulVec, leftMulMat_mulVec]
  exact hv

/-- **The passage of the inverse crossing** from the passage of an isometric crossing with an involution. -/
theorem pass_adjoint (hc : c.1ᴴ * c.1 = 1) (hG : ∀ a e, G a e * G a e = 1)
    (hpass : ∀ a e (z : R.Idx X a e → ℂ), R.map c a e *ᵥ (R.J A X a e *ᵥ relTensorVec a (y a) z) =
      R.J X A a e *ᵥ relTensorVec e (G a e *ᵥ z) (y e))
    (a e : Lab) (w : R.Idx X a e → ℂ) :
    R.map (adjMap c) a e *ᵥ (R.J X A a e *ᵥ relTensorVec e w (y e)) =
      R.J A X a e *ᵥ relTensorVec a (y a) (G a e *ᵥ w) := by
  have h1 : R.map (adjMap c) a e * R.map c a e = 1 := by
    rw [← R.map_comp]
    have e1 : (⟨(adjMap c).1 * c.1, F.comp_mem c.2 (adjMap c).2⟩ : F.homSpan (.tensor A X) (.tensor A X)) =
        ⟨1, F.one_mem _⟩ := Subtype.ext hc
    rw [e1, R.map_one]
  have h2 := hpass a e (G a e *ᵥ w)
  have hw : G a e *ᵥ (G a e *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hG, one_mulVec]
  rw [hw] at h2
  rw [← h2, mulVec_mulVec, h1, one_mulVec]

/-- **The source relation on the fibre** (Section 17): `U L_{y_a} U* G P = R_{Φ y_e}` on `X(a, e)`. -/
theorem source_left_fibre (Φ : F.homSpan A A)
    (H : U.1 * (lam.1 * (((1 : Mat F.dim A A) ⊗ₖ U.1ᴴ) * (c.1ᴴ * ((P.1 ⊗ₖ (1 : Mat F.dim A A)) *
        ((1 : Mat F.dim X X) ⊗ₖ Q.1))))) =
      ρ.1 * (((1 : Mat F.dim X X) ⊗ₖ Φ.1) * ((1 : Mat F.dim X X) ⊗ₖ Q.1)))
    (hc : c.1ᴴ * c.1 = 1) (hG : ∀ a e, G a e * G a e = 1)
    (hy : ∀ a, R.map Q a a *ᵥ y a = y a)
    (hpass : ∀ a e (z : R.Idx X a e → ℂ), R.map c a e *ᵥ (R.J A X a e *ᵥ relTensorVec a (y a) z) =
      R.J X A a e *ᵥ relTensorVec e (G a e *ᵥ z) (y e))
    (a e : Lab) :
    R.map U a e * R.leftMulMat lam (y a) e * R.map (adjMap U) a e * G a e * R.map P a e =
      R.rightMulMat ρ (R.map Φ e e *ᵥ y e) a := by
  set tQ : F.homSpan (.tensor X A) (.tensor X A) := ⟨(1 : Mat F.dim X X) ⊗ₖ Q.1, F.tensor_mem (F.one_mem X) Q.2⟩
  set tP : F.homSpan (.tensor X A) (.tensor X A) := ⟨P.1 ⊗ₖ (1 : Mat F.dim A A), F.tensor_mem P.2 (F.one_mem A)⟩
  set tU : F.homSpan (.tensor A X) (.tensor A X) :=
    ⟨(1 : Mat F.dim A A) ⊗ₖ U.1ᴴ, F.tensor_mem (F.one_mem A) (F.adjoint_mem U.2)⟩
  set tΦ : F.homSpan (.tensor X A) (.tensor X A) := ⟨(1 : Mat F.dim X X) ⊗ₖ Φ.1, F.tensor_mem (F.one_mem X) Φ.2⟩
  have hmap : R.map U a e * (R.map lam a e * (R.map tU a e * (R.map (adjMap c) a e * (R.map tP a e *
      R.map tQ a e)))) = R.map ρ a e * (R.map tΦ a e * R.map tQ a e) := by
    rw [← R.map_comp tQ tP, ← R.map_comp _ (adjMap c), ← R.map_comp _ tU, ← R.map_comp _ lam, ← R.map_comp _ U,
      ← R.map_comp tQ tΦ, ← R.map_comp _ ρ]
    congr 1
    exact Subtype.ext H
  refine Matrix.ext_of_mulVec_single fun j => ?_
  set z : R.Idx X a e → ℂ := Pi.single j 1
  have hv := congrArg (· *ᵥ (R.J X A a e *ᵥ relTensorVec e z (y e))) hmap
  simp only [← mulVec_mulVec] at hv
  rw [map_one_tensor_J R Q z (y e), hy, map_tensor_one_J R P z (y e),
    pass_adjoint R c y G hc hG hpass, map_one_tensor_J R (adjMap U), map_one_tensor_J R Φ z (y e)] at hv
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, leftMulMat_mulVec, rightMulMat_mulVec]
  exact hv

end RegularFibre

end SymPlGH.Evaluation.Ordinary

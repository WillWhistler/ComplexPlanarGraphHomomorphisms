module

public import SymPlGH.Paper.OrderEight.AlgebraGauss

/-!
# Lemma 50.6: Gauss sums on a finite affine space over `𝔽₂`

For every finite affine space `W` over `𝔽₂` and every function `φ : W → ℤ/4` all of whose third
differences vanish, the sum `∑_{y ∈ W} i^φ(y)` lies in `{0} ∪ {u (1 + i)^k : u⁴ = 1}`.

An affine space is a torsor `P` under a vector space `V` over `𝔽₂`; the third difference of `φ`
at a point `p` in the directions `a, b, c ∈ V` is the alternating sum of the values of `φ` at
the eight points `p + εa a + εb b + εc c`. Choosing a base point `p₀` identifies `P` with `V`
by translation, `v ↦ v + p₀`, and carries third differences to third differences; the statement
for vector spaces then applies.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open SymPlGH.Paper.OrderEight

/-- The third difference of a function on an affine space, at the point `p` in the directions
`a`, `b`, `c`. -/
def affineThirdDiff {V P : Type} [AddCommGroup V] [AddTorsor V P] (φ : P → ZMod 4) (p : P)
    (a b c : V) : ZMod 4 :=
  φ ((a + b + c) +ᵥ p) - φ ((a + b) +ᵥ p) - φ ((a + c) +ᵥ p) - φ ((b + c) +ᵥ p) +
    φ (a +ᵥ p) + φ (b +ᵥ p) + φ (c +ᵥ p) - φ p

/-- **Lemma 50.6 (Gauss sums).** For every finite affine space `P` over `𝔽₂` and every function
`φ : P → ℤ/4` all of whose third differences vanish, `∑_{y ∈ P} i^φ(y)` lies in
`{0} ∪ {u (1 + i)^k : u⁴ = 1}`. -/
theorem gaussSum_isGaussValue_affine {V P : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddTorsor V P] [Fintype P] (φ : P → ZMod 4)
    (hφ : ∀ (p : P) (a b c : V), affineThirdDiff φ p a b c = 0) :
    IsGaussValue (∑ y, ipow (φ y)) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  let e : V ≃ P := Equiv.vaddConst p₀
  let _ : Fintype V := Fintype.ofEquiv P e.symm
  let ψ : V → ZMod 4 := fun v => φ (v +ᵥ p₀)
  have hsum : ∑ y, ipow (φ y) = ∑ v, ipow (ψ v) :=
    (e.sum_comp (fun y => ipow (φ y))).symm
  rw [hsum]
  refine gaussSum_isGaussValue _ V rfl ψ fun x a b c => ?_
  have h := hφ (x +ᵥ p₀) a b c
  simp only [affineThirdDiff, vadd_vadd] at h
  simp only [thirdDiff, ψ]
  rw [show x + a + b + c = a + b + c + x by abel, show x + a + b = a + b + x by abel,
    show x + a + c = a + c + x by abel, show x + b + c = b + c + x by abel,
    show x + a = a + x by abel, show x + b = b + x by abel, show x + c = c + x by abel]
  exact h

end SymPlGH.Paper.PrintedForms

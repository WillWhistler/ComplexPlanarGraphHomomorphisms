module

public import SymPlGH.Paper.RealHadamard.Failures

/-!
# What fails, in the sharper form (Lemma 49.2)

The proof of Lemma 49.2 gives both of its assertions in a sharper form.

* The phase of the cubic example with its pins on two faces, read on the six free bits of the
  solutions of the linear systems, is a polynomial of degree exactly three: it is given by a
  polynomial of degree at most three, its third difference in the directions of `s₁`, `t₂` and
  `y_{q,1}` at `0` is `1`, and it is given by no polynomial of degree at most two.
* The tables of the gadgets obtained by joining `k` copies of the pinned star at their two
  terminals lie on pairwise different rays: two different numbers of copies never give
  proportional tables.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

section Degree

variable {n : ℕ}

/-- A function on `𝔽₂ⁿ` given by a polynomial of degree at most three. -/
def DegreeLeThree (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (c : ZMod 2) (l : Fin n → ZMod 2) (p : Fin n → Fin n → ZMod 2)
    (q : Fin n → Fin n → Fin n → ZMod 2), ∀ z,
    f z = c + ∑ k, l k * z k + ∑ k, ∑ m, p k m * z k * z m +
      ∑ k, ∑ m, ∑ r, q k m r * z k * z m * z r

/-- A function on `𝔽₂ⁿ` of degree exactly three: given by a polynomial of degree at most
three, and by no polynomial of degree at most two. -/
def DegreeEqThree (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  DegreeLeThree f ∧ ¬ DegreeLeTwo f

end Degree

/-- The cubic coefficients of the phase `(s₁t₂ + s₂t₁) y_{q,1}` in the bits
`(s₁, s₂, t₁, t₂, y_{q,1}, y_{q,2})`. -/
def cubicPhaseCoeff (k m r : Fin 6) : ZMod 2 :=
  if (k = 0 ∧ m = 3 ∧ r = 4) ∨ (k = 1 ∧ m = 2 ∧ r = 4) then 1 else 0

theorem sum_cubicPhaseCoeff (z : Fin 6 → ZMod 2) :
    ∑ k, ∑ m, ∑ r, cubicPhaseCoeff k m r * z k * z m * z r = (z 0 * z 3 + z 1 * z 2) * z 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cubicPhaseCoeff]
  simp
  ring

/-- The phase of the cubic example is given by a polynomial of degree at most three. -/
theorem degreeLeThree_cubicPhase : DegreeLeThree cubicPhaseOfParams :=
  ⟨0, 0, 0, cubicPhaseCoeff, fun z => by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, sum_cubicPhaseCoeff,
      cubicPhaseOfParams_eq]⟩

/-- The third difference of the phase of the cubic example in the directions of `s₁`, `t₂`
and `y_{q,1}`, at `0`, is `1`. -/
theorem thirdDifference_cubicPhase :
    thirdDifference cubicPhaseOfParams (Pi.single 0 1) (Pi.single 3 1) (Pi.single 4 1) 0 = 1 := by
  simp only [thirdDifference, cubicPhaseOfParams_eq]
  decide

/-- **Lemma 49.2(i), sharper form.** For the cubic example, whose eight pins lie on two faces
and whose free vertices have degree four, the phase on the solutions of the linear systems,
as a function of the six free bits, has degree exactly three. -/
theorem cubic_phase_degree_eq_three :
    (faceApexGraph cubicGraph cubicPinSet cubicFace).IsPlane ∧
      (∀ w ∈ cubicFree, degree cubicGraph w = 4) ∧ DegreeEqThree cubicPhaseOfParams :=
  ⟨cubic_pins_on_two_faces, degree_cubicGraph_free, degreeLeThree_cubicPhase,
    not_degreeLeTwo_cubicPhase⟩

/-- **Lemma 49.2(ii), sharper form.** For distinct pinned labels `a ≠ b`, the tables of the
gadgets obtained by joining `k` copies of the pinned star at their two terminals lie on
pairwise different rays. -/
theorem starCopies_pairwise_different_rays (a b : Bits) (hab : a ≠ b) :
    Pairwise fun k m => ¬ SameRay (starCopies a b k) (starCopies a b m) :=
  fun _ _ hkm => starCopies_not_sameRay a b hab hkm

end SymPlGH.Paper.RealHadamard

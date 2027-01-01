module

public import SymPlGH.Problem.Twin.TwinMomentFiniteCheck
public import PlanarHom.Boolean

/-!
# Isolating squared phases inside amplitude fibres

Powers of one parity give an exponential sum over the distinct
squared phases in a fixed amplitude fibre. Inverting that finite
system recovers each of its component translation equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube xor)
open scoped BigOperators Classical

variable {d : ℕ} {K : Type} [Field K]

/-- Exact recovery of the squared-phase fibres from amplitude
equations at positive powers of a fixed parity. -/
theorem cubeMoment_squaredPhaseFibres_of_amplitudeFibres {B : Type}
    (amplitude : Cube d → B) (phase E : Cube d → K) (r start : ℕ)
    (phaseLive : ∀ v, phase v ≠ 0) (anchor : Cube d) (anchorLive : E anchor ≠ 0)
    (amplitudeEquations : ∀ (k : ℕ) (b : B), ∃ c : K, ∀ x : Cube d,
      (∑ v ∈ Finset.univ.filter (fun v => amplitude v = b),
        phase v ^ (r + 2 * (start + k)) * E (xor x v)) = c * E x) :
    ∀ b z, ∃ c : K, ∀ x : Cube d,
      (∑ v ∈ Finset.univ.filter (fun v => amplitude v = b ∧ phase v ^ 2 = z),
        phase v ^ r * E (xor x v)) = c * E x := by
  intro b z
  let support := Finset.univ.image (fun v : Cube d => phase v ^ 2)
  let S := (support : Type)
  let index (v : Cube d) : S := ⟨phase v ^ 2, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  let coefficient (x : Cube d) (p : K) :=
    ∑ v ∈ Finset.univ.filter (fun v => amplitude v = b ∧ phase v ^ 2 = p),
      phase v ^ r * E (xor x v)
  have decompose (x : Cube d) (k : ℕ) :
      (∑ v ∈ Finset.univ.filter (fun v => amplitude v = b),
        phase v ^ (r + 2 * (start + k)) * E (xor x v)) =
        ∑ p : S, coefficient x p.val * p.val ^ (start + k) := by
    let term (v : Cube d) := phase v ^ (r + 2 * (start + k)) * E (xor x v)
    have grouped := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun v => amplitude v = b)) (t := Finset.univ)
      (g := index) (fun v _ => Finset.mem_univ (index v)) term
    rw [← grouped]
    apply Finset.sum_congr rfl
    intro p _
    have same : ((Finset.univ : Finset (Cube d)).filter (fun v => amplitude v = b)).filter
        (fun v => index v = p) =
        Finset.univ.filter (fun v => amplitude v = b ∧ phase v ^ 2 = p.val) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
      intro _
      exact Subtype.ext_iff
    rw [same]
    unfold coefficient
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have tone : phase v ^ 2 = p.val := (Finset.mem_filter.mp hv).2.2
    rw [← tone]
    simp only [term, pow_add, pow_mul]
    ring
  by_cases present : z ∈ support
  · let p : S := ⟨z, present⟩
    have pLive : p.val ≠ 0 := by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp p.property
      rw [← hv]
      exact pow_ne_zero _ (phaseLive v)
    refine ⟨coefficient anchor z / E anchor, fun x => ?_⟩
    let left (p : S) := coefficient x p.val * E anchor * p.val ^ start
    let right (p : S) := coefficient anchor p.val * E x * p.val ^ start
    have powers (k : Fin (Fintype.card S)) :
        (∑ p : S, left p * p.val ^ (k : ℕ)) = ∑ p : S, right p * p.val ^ (k : ℕ) := by
      obtain ⟨c, hc⟩ := amplitudeEquations k b
      have hx := (decompose x k).symm.trans (hc x)
      have h0 := (decompose anchor k).symm.trans (hc anchor)
      calc
        _ = (∑ p : S, coefficient x p.val * p.val ^ (start + (k : ℕ))) * E anchor := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          simp only [left, pow_add]
          ring
        _ = (∑ p : S, coefficient anchor p.val * p.val ^ (start + (k : ℕ))) * E x := by
          rw [hx, h0]
          ring
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          simp only [right, pow_add]
          ring
    have equal := SymPlGH.GHStatement.finitePowerMoment_coefficients_eq_of_initial
      (fun p : S => p.val) left right Subtype.val_injective powers
    have cancelled : coefficient x z * E anchor = coefficient anchor z * E x :=
      mul_right_cancel₀ (pow_ne_zero start pLive) (congrFun equal p)
    change coefficient x z = _
    exact ((eq_div_iff_mul_eq anchorLive).mpr cancelled).trans (by ring)
  · refine ⟨0, fun x => ?_⟩
    rw [zero_mul]
    apply Finset.sum_eq_zero
    intro v h
    exact (present (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩)).elim

end SymPlGH.TwoSorted

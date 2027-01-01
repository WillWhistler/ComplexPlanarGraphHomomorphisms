module

public import SymPlGH.Paper.Section20ValueWithoutMagnitudesFull

/-!
# Reading the printed multiplicity at the level indices of the exact lift

The printed multiplicity is indexed by the norm divided by the minimum norm.
For the profile test the finite index belongs to the *squared* norm.
The embedding of a reference coefficient differs from the printed profile
component by a common factor. A surviving component witnesses that this
factor is nonzero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure SymPlGH.GHStatement
open scoped BigOperators Classical

private theorem profile_nonzero_at_levels {l r t : ℕ} {K : Type} [Field K]
    (ι : K →+* ℂ) {B : Fin l → Fin r → ℂ} {n : ℝ → ℕ} (adm : Admissible B n)
    (L : Fin t → ℚ) (hinj : Function.Injective L)
    (ht : ∀ a, ∃ x, rowLevel B x = (L a : ℝ))
    (hs : ∀ x, ∃ a, rowLevel B x = (L a : ℝ))
    (p : Fin t → K) (hp : ∃ a, p a ≠ 0)
    (x : Fin l) (d : ℕ) (z : ℂ)
    (he : ∀ a, ι (p a) = z * rowProfile B x d (L a : ℝ)) :
    (∑ a, p a * (n (levelMagnitude B (L a : ℝ)) : K)) ≠ 0 := by
  obtain ⟨b, hb⟩ := hp
  have h := (map_ne_zero ι).mpr hb
  rw [he] at h
  have hne : rowProfile B x d ≠ 0 := by
    intro hz
    exact h (by simp [hz])
  have hsum := adm.2 x d hne
  let f := fun v => (n (levelMagnitude B v) : ℂ) * rowProfile B x d v
  have hindex : ∑ a, f (L a : ℝ) = ∑ v ∈ Finset.univ.image (rowLevel B), f v := by
    apply Finset.sum_bij (fun a _ => (L a : ℝ))
    · intro a _
      obtain ⟨y, hy⟩ := ht a
      exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩
    · intro a _ b _ h
      exact hinj (by exact_mod_cast h)
    · intro v hv
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a, ha⟩ := hs y
      exact ⟨a, Finset.mem_univ _, ha.symm⟩
    · intro a _
      rfl
  apply (map_ne_zero ι).mp
  rw [map_sum]
  have hp' : ∀ a, ι (p a * (n (levelMagnitude B (L a : ℝ)) : K)) = z * f (L a : ℝ) := by
    intro a
    rw [map_mul, map_natCast, he, mul_assoc, mul_comm (rowProfile _ _ _ _)]
  simp_rw [hp']
  rw [← Finset.mul_sum, hindex]
  exact mul_ne_zero (left_ne_zero_of_mul h) hsum

end SymPlGH.Paper.Magnitudes

namespace SymPlGH.Structure.OrdinaryLift.Input

open SymPlGH.Paper.Magnitudes SymPlGH.GHStatement
open scoped Classical

variable {q : ℕ} (I : Input q)

/-- The multiplicity at each level, in the numbering used by `liftWith`. -/
def printedMultiplicity (n : ℝ → ℕ) (a : Fin I.n) : ℕ :=
  n (levelMagnitude I.A (I.value a : ℝ))

theorem printedMultiplicity_levIdx (n : ℝ → ℕ) (x : Fin q) :
    I.printedMultiplicity n (I.levIdx x) = n (magnitude I.A x) := by
  rw [printedMultiplicity, magnitude, I.value_levIdx, I.rowLevel_eq]

theorem printedMultiplicity_admissible {n : ℝ → ℕ} (adm : Admissible I.A n) :
    AdmissibleProfileMultiplicity I.p (I.printedMultiplicity n) := by
  intro d hd
  have active : I.Active d.val := by
    obtain ⟨b, hb⟩ := hd
    by_contra h
    exact hb (by simp [p, h])
  let c := (I.ref d.val active).1
  refine profile_nonzero_at_levels I.ι adm I.value I.value_injective
    (fun a => ⟨I.row a, by rw [I.rowLevel_eq, I.L_row]⟩)
    (fun x => ⟨I.levIdx x, by rw [I.rowLevel_eq, I.value_levIdx]⟩)
    (I.p d) hd (I.mem c) d.val (I.ι (I.ξ (rowRep I.A (I.mem c))) ^ d.val) ?_
  intro a
  simpa only [p, active, ↓reduceDIte, c] using I.ι_coefK c d.val a

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Structure.SortedLift.Shore

open SymPlGH.Paper.Magnitudes SymPlGH.GHStatement
open scoped Classical

variable {l r : ℕ} (S : Shore l r)

/-- The multiplicity at each level of a shore, in the numbering used by `liftWith`. -/
def printedMultiplicity (n : ℝ → ℕ) (a : Fin S.n) : ℕ :=
  n (levelMagnitude S.A (S.value a : ℝ))

theorem printedMultiplicity_levIdx (n : ℝ → ℕ) (x : Fin l) :
    S.printedMultiplicity n (S.levIdx x) = n (magnitude S.A x) := by
  rw [printedMultiplicity, magnitude, S.value_levIdx, S.rowLevel_eq]

theorem printedMultiplicity_admissible (H : ℕ) {n : ℝ → ℕ} (adm : Admissible S.A n) :
    AdmissibleProfileMultiplicity (S.p H) (S.printedMultiplicity n) := by
  intro d hd
  have active : S.Active d.val := by
    obtain ⟨b, hb⟩ := hd
    by_contra h
    exact hb (by simp [p, h])
  let c := (S.ref d.val active).1
  refine profile_nonzero_at_levels S.ι adm S.value S.value_injective
    (fun a => ⟨S.row a, by rw [S.rowLevel_eq, S.L_row]⟩)
    (fun x => ⟨S.levIdx x, by rw [S.rowLevel_eq, S.value_levIdx]⟩)
    (S.p H d) hd (S.mem c) d.val (S.ι (S.ξ (rowRep S.A (S.mem c))) ^ d.val) ?_
  intro a
  simpa only [p, active, ↓reduceDIte, c] using S.ι_coefK c d.val a

end SymPlGH.Structure.SortedLift.Shore

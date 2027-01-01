module

public import SymPlGH.Paper.Choices.TransportEntry

/-!
# Weighted moments over the colours of the purification

Section 47, from the comparison to the lifted moments. Fix a
presentation of the lift `D = copyTable B E E' w w'`, in which the colour `x` has
`M(l_x)` copies for multiplicities `M` of the level, and one copy `ι x` of
each colour. For a weight `F(l_x)` depending only on the level, the sum

  `∑_{x : labels(ι x) = (a, s)} θ_{ι x}^d F(l_x)`

over the colours of `B` is `ρ(d)` times the moment of the presentation at
`(a, s)`, for one `ρ(d)` common to all labels (`weightedMoment_eqWith`;
`weightedMoment_eq` for the multiplicities `(c l_x)^k`). The
weight may depend on `d`. This is the weighted form of
`momentRatio_of_classRatio`: it gives the moments of every other lift of
`B` and of every purification compared with `B` (the weight `(c l')^{k'}`
times a level-dependent root of unity to the power `d`).

The multiplicities are admissible (`AdmissibleLevelMultiplicity`, Section 20.3) when the class
sum `∑_{x'} ξ_{x'}^d M(l_{x'})` is not zero at every class and degree with a nonzero profile;
the power multiplicities at an admissible power are
(`admissibleLevelMultiplicity_power`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators

variable {l r m n : ℕ}

open Classical in
/-- At one degree, the class sums of `F(l)` are `ρ` times the class sums of
the multiplicities `(c l)^k`, for one `ρ` common to all classes. -/
theorem exists_weightedRatio (B : Fin l → Fin r → ℂ) (law : RowProfileLaw B) (k : ℕ)
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) (c : ℝ) (hc : 0 < c)
    (F : ℝ → ℂ) (d : ℕ) :
    ∃ ρ : ℂ, ∀ o, (∑ x, if RowsProportional B x o then rowPhase B x ^ d * F (rowLevel B x) else 0) =
      ρ * ∑ x, if RowsProportional B x o then
        rowPhase B x ^ d * ((c * rowLevel B x : ℝ) : ℂ) ^ k else 0 := by
  obtain ⟨ρ, hρ⟩ := exists_classRatio B law k power c hc F d
  refine ⟨ρ, fun o => ?_⟩
  rw [classSum_eq_levelSum B o d F, classSum_eq_levelSum B o d (fun L => ((c * L : ℝ) : ℂ) ^ k)]
  exact hρ o

open Classical in
/-- **Admissible multiplicities, indexed by the row levels** (Section 20.3): for every twin
class and degree at which the profile is not zero, the class sum `∑_{x'} ξ_{x'}^d M(l_{x'})`,
which is `∑_ρ n_ρ π_C(d)_ρ` for the multiplicity `M` of the level of the magnitude `ρ`, is not
zero. -/
def AdmissibleLevelMultiplicity (B : Fin l → Fin r → ℂ) (M : ℝ → ℂ) : Prop :=
  ∀ x d, RowActive B x d →
    (∑ x', if RowsProportional B x' x then rowPhase B x' ^ d * M (rowLevel B x') else 0) ≠ 0

open Classical in
/-- The class sum of the power multiplicities `(c l)^k` is `c^k` times the profile value. -/
theorem classSum_power (B : Fin l → Fin r → ℂ) (c : ℝ) (k : ℕ) (x : Fin l) (d : ℕ) :
    (∑ x', if RowsProportional B x' x then rowPhase B x' ^ d * ((c * rowLevel B x' : ℝ) : ℂ) ^ k
      else 0) = (c : ℂ) ^ k * rowProfileValue B x d k := by
  unfold rowProfileValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · push_cast
    ring
  · rw [mul_zero]

/-- The power multiplicities `(c l)^k` at an admissible power are admissible. -/
theorem admissibleLevelMultiplicity_power {B : Fin l → Fin r → ℂ} {k : ℕ}
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) {c : ℝ} (hc : 0 < c) :
    AdmissibleLevelMultiplicity B fun L => ((c * L : ℝ) : ℂ) ^ k := by
  intro x d act
  rw [classSum_power]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hc.ne')) (power x d act)

section Lift

variable (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
  (w : Fin l → ℂ) (w' : Fin r → ℂ) (G : GridPresentation (copyTable B E E' w w'))

open Classical in
/-- **Weighted moments** (Section 47): with multiplicities `M(l_x)`, a weight `F(l_x)` of the
level gives, over the colours of `B` read on one copy of each, `ρ` times the moment of the
presentation at every label. -/
theorem weightedMoment_eqWith (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ)) (M : ℝ → ℂ)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) = M (rowLevel B x))
    (F : ℝ → ℂ) (d : ℕ) (ρ : ℂ)
    (ratio : ∀ o, (∑ x, if RowsProportional B x o then rowPhase B x ^ d * F (rowLevel B x)
        else 0) =
      ρ * ∑ x, if RowsProportional B x o then rowPhase B x ^ d * M (rowLevel B x) else 0)
    (a : G.Core) (s : G.Axis → Bool) :
    (∑ x, if G.leftCore (Function.surjInv onto x) = a ∧ G.leftWord (Function.surjInv onto x) = s
        then G.leftPhase (Function.surjInv onto x) ^ d * F (rowLevel B x) else 0) =
      ρ * labelMoment G.leftCore G.leftWord G.leftPhase a s d := by
  set ι := Function.surjInv onto
  have hι : ∀ x, E (ι x) = x := Function.surjInv_eq onto
  set lab : Fin l → G.Core := fun x => G.leftCore (ι x)
  set wd : Fin l → G.Axis → Bool := fun x => G.leftWord (ι x)
  set θ : Fin l → ℂ := fun x => G.leftPhase (ι x)
  set rep := rowRep B
  let T : (Fin l → ℂ) → ℂ := fun f =>
    ∑ x, if lab x = a ∧ wd x = s then θ x ^ d * f x else 0
  have twin : ∀ x, lab x = lab (rep x) ∧ wd x = wd (rep x) ∧
      θ x = rowPhase B x * θ (rep x) := by
    intro x
    have h := twin_labels B E E' w w' G hr live onto' t ht hw (i := ι x) (i' := ι (rep x))
      (by rw [hι, hι])
    rw [hι] at h
    exact h
  have repRep : ∀ x, rep (rep x) = rep x := fun x =>
    (rowRep_eq_of_proportional (rowsProportional_rowRep B x)).symm
  have group : ∀ f : Fin l → ℂ, T f =
      ∑ o ∈ Finset.univ.image rep, (if lab o = a ∧ wd o = s then θ o ^ d else 0) *
        ∑ x, if RowsProportional B x o then rowPhase B x ^ d * f x else 0 := by
    intro f
    have hterm : ∀ x, (if lab x = a ∧ wd x = s then θ x ^ d * f x else 0) =
        (if lab (rep x) = a ∧ wd (rep x) = s then θ (rep x) ^ d else 0) *
          (rowPhase B x ^ d * f x) := by
      intro x
      obtain ⟨h1, h2, h3⟩ := twin x
      rw [h1, h2, h3]
      split_ifs <;> ring
    simp only [T, hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := Finset.univ.image rep)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun o ho => ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp ho
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have iff : rep x = rep z ↔ RowsProportional B x (rep z) := by
      rw [rowsProportional_iff_rowRep_eq]
      change rep x = rep z ↔ rep x = rep (rep z)
      rw [repRep]
    by_cases hx : rep x = rep z
    · simp only [hx, iff.mp hx, ↓reduceIte]
    · have hp : ¬ RowsProportional B x (rep z) := fun h => hx (iff.mpr h)
      simp only [hx, hp, ↓reduceIte, mul_zero]
  have liftSide : labelMoment G.leftCore G.leftWord G.leftPhase a s d =
      T (fun x => M (rowLevel B x)) := by
    unfold labelMoment
    refine Eq.trans (b := ∑ i, if lab (E i) = a ∧ wd (E i) = s then θ (E i) ^ d else 0)
      (Finset.sum_congr rfl fun i _ => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := copy_labels B E E' w w' G hn (i := i) (i' := ι (E i)) (hι _).symm
      simp only [lab, wd, θ]
      rw [h1, h2, h3]
      split_ifs <;> rfl
    simp only [T]
    rw [← Finset.sum_fiberwise_of_maps_to (g := E) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i => E i = x),
        (if lab (E i) = a ∧ wd (E i) = s then θ (E i) ^ d else 0) =
          if lab x = a ∧ wd x = s then θ x ^ d else 0 := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mult x]
    split_ifs <;> ring
  change T (fun x => F (rowLevel B x)) = _
  rw [liftSide, group, group, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [ratio o]
  ring

open Classical in
/-- **Weighted moments** (Section 47) with the multiplicities `(c l_x)^k`. -/
theorem weightedMoment_eq (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ)) (k : ℕ) (c : ℝ)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((c * rowLevel B x : ℝ) : ℂ) ^ k)
    (F : ℝ → ℂ) (d : ℕ) (ρ : ℂ)
    (ratio : ∀ o, (∑ x, if RowsProportional B x o then rowPhase B x ^ d * F (rowLevel B x)
        else 0) =
      ρ * ∑ x, if RowsProportional B x o then
        rowPhase B x ^ d * ((c * rowLevel B x : ℝ) : ℂ) ^ k else 0)
    (a : G.Core) (s : G.Axis → Bool) :
    (∑ x, if G.leftCore (Function.surjInv onto x) = a ∧ G.leftWord (Function.surjInv onto x) = s
        then G.leftPhase (Function.surjInv onto x) ^ d * F (rowLevel B x) else 0) =
      ρ * labelMoment G.leftCore G.leftWord G.leftPhase a s d :=
  weightedMoment_eqWith B E E' w w' G hr hn live onto onto' t ht hw
    (fun L => ((c * L : ℝ) : ℂ) ^ k) mult F d ρ ratio a s

end Lift

end SymPlGH.Paper.Choices

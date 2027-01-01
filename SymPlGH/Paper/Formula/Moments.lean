module

public import SymPlGH.Paper.Formula.Copies

/-!
# The local factor `r(d)`

Theorem 4.1. Let the lift `D = copyTable B E E' w w'` repeat each
colour `x` of the purified edge `B` exactly `(c l_x)^k` times, with `l_x`
the level of `x`, `k` a power admissible for the profile law (2), and
positive real endpoint factors `w`. Fix a presentation of `D` and one copy
`ι x` of each colour. For a weight `u_x` depending only on the level of `x`,
at every degree `d` there is one number `r(d)` with

  `∑_{x ∈ (a, s)} (θ_{ι x} u_x)^d = r(d) ∑_{i ∈ (a, s)} θ_i^d`

for every class `(a, s)` of the presentation, the right side summed over the
colours of the lift (`exists_momentRatio`). Here `u_x` is the image
`J(b_{l_x})` of the base and
`r(d) = (∑_l c_n(l) u_l^d) / F_n(k)` at an active residue.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open SymPlGH.Structure
open scoped BigOperators

variable {l r m n : ℕ}

section Profile

variable (B : Fin l → Fin r → ℂ)

open Classical in
/-- A class sum of twin phases against a function of the level is the level
sum of the profile. -/
theorem classSum_eq_levelSum (o : Fin l) (d : ℕ) (f : ℝ → ℂ) :
    (∑ x, if RowsProportional B x o then rowPhase B x ^ d * f (rowLevel B x) else 0) =
      ∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * f L := by
  classical
  unfold rowProfile
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul]
  by_cases hx : RowsProportional B x o
  · simp only [hx, true_and]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hx]

open Classical in
/-- A function of the colours that depends only on the level, as a function
of the level. -/
def levelFunction (u : Fin l → ℂ) (L : ℝ) : ℂ :=
  if h : ∃ x, rowLevel B x = L then u (Classical.choose h) else 0

theorem levelFunction_eq (u : Fin l → ℂ)
    (hu : ∀ x x', rowLevel B x = rowLevel B x' → u x = u x') (x : Fin l) :
    levelFunction B u (rowLevel B x) = u x := by
  have h : ∃ x', rowLevel B x' = rowLevel B x := ⟨x, rfl⟩
  unfold levelFunction
  simp only [h, ↓reduceDIte]
  exact hu _ _ (Classical.choose_spec h)

/-- At every degree the class sums of `u^d` and of the multiplicities
`(c l)^k` are proportional with one ratio for all classes. -/
theorem exists_classRatio (law : RowProfileLaw B) (k : ℕ)
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) (c : ℝ) (hc : 0 < c)
    (f : ℝ → ℂ) (d : ℕ) :
    ∃ ρ : ℂ, ∀ o, (∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * f L) =
      ρ * ∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * ((c * L : ℝ) : ℂ) ^ k := by
  classical
  set S := Finset.univ.image (rowLevel B)
  rcases law d with zero | ⟨cv, hcv, hω⟩
  · refine ⟨0, fun o => ?_⟩
    simp [zero o]
  · choose ω _ hprof using hω
    have split : ∀ o (g : ℝ → ℂ), (∑ L ∈ S, rowProfile B o d L * g L) =
        ω o * ∑ L ∈ S, cv L * g L := by
      intro o g
      rw [hprof o, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    set ΦD := ∑ L ∈ S, cv L * ((c * L : ℝ) : ℂ) ^ k
    by_cases hD : ΦD = 0
    · refine ⟨0, fun o => ?_⟩
      rw [zero_mul]
      have value : rowProfileValue B o d k = ω o * ∑ L ∈ S, cv L * (L : ℂ) ^ k := by
        rw [rowProfileValue_eq_levelSum]
        exact split o (fun L => (L : ℂ) ^ k)
      have hck : ((c : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc.ne')
      have hΦ : ∑ L ∈ S, cv L * (L : ℂ) ^ k = 0 := by
        have : ΦD = (c : ℂ) ^ k * ∑ L ∈ S, cv L * (L : ℂ) ^ k := by
          simp only [ΦD, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          push_cast
          ring
        rw [this] at hD
        exact (mul_eq_zero.mp hD).resolve_left hck
      have inactive : ¬ RowActive B o d := fun active =>
        power o d active (by rw [value, hΦ, mul_zero])
      have hz : rowProfile B o d = 0 := not_not.mp inactive
      simp [hz]
    · refine ⟨(∑ L ∈ S, cv L * f L) / ΦD, fun o => ?_⟩
      rw [split o f, split o]
      field_simp
      rfl

end Profile

section Lift

variable (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
  (w : Fin l → ℂ) (w' : Fin r → ℂ) (G : GridPresentation (copyTable B E E' w w'))

open Classical in
/-- The moment comparison from a class ratio: if at every degree the class
sums of `u^d` are `r(d)` times the class sums of the multiplicities, then the
moments over the colours of the purified edge, read on one copy of each
colour with weight `u`, are `r(d)` times the moments of the lift. -/
theorem momentRatio_of_classRatio (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ)) (k : ℕ) (c : ℝ)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((c * rowLevel B x : ℝ) : ℂ) ^ k)
    (u : Fin l → ℂ) (R : ℕ → ℂ)
    (ratio : ∀ d o, (∑ x, if RowsProportional B x o then rowPhase B x ^ d * u x ^ d else 0) =
      R d * ∑ x, if RowsProportional B x o then
        rowPhase B x ^ d * ((c * rowLevel B x : ℝ) : ℂ) ^ k else 0) :
    ∀ a s d,
      classMoment (fun x => G.leftCore (Function.surjInv onto x))
          (fun x => G.leftWord (Function.surjInv onto x))
          (fun x => G.leftPhase (Function.surjInv onto x) * u x) a s d =
        R d * labelMoment G.leftCore G.leftWord G.leftPhase a s d := by
  classical
  set ι := Function.surjInv onto
  have hι : ∀ x, E (ι x) = x := Function.surjInv_eq onto
  set lab : Fin l → G.Core := fun x => G.leftCore (ι x)
  set wd : Fin l → G.Axis → Bool := fun x => G.leftWord (ι x)
  set θ : Fin l → ℂ := fun x => G.leftPhase (ι x)
  set rep := rowRep B
  let T : (Fin l → ℂ) → G.Core → (G.Axis → Bool) → ℕ → ℂ := fun f a s d =>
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
  have group : ∀ (f : Fin l → ℂ) a s d, T f a s d =
      ∑ o ∈ Finset.univ.image rep, (if lab o = a ∧ wd o = s then θ o ^ d else 0) *
        ∑ x, if RowsProportional B x o then rowPhase B x ^ d * f x else 0 := by
    intro f a s d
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
  have liftSide : ∀ a s d, labelMoment G.leftCore G.leftWord G.leftPhase a s d =
      T (fun x => ((c * rowLevel B x : ℝ) : ℂ) ^ k) a s d := by
    intro a s d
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
  have origSide : ∀ a s d, classMoment lab wd (fun x => θ x * u x) a s d =
      T (fun x => u x ^ d) a s d := by
    intro a s d
    unfold classMoment
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> first | rfl | rw [mul_pow]
  intro a s d
  change classMoment lab wd (fun x => θ x * u x) a s d = _
  rw [origSide, liftSide, group, group, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [ratio d o]
  ring

/-- **The local factor `r(d)`** (Lemma 20.4): with multiplicities
`(c l_x)^k` and a level-dependent weight `u`, the moments over the colours of
the purified edge, with phases `θ_{ι x} u_x` read on one copy `ι x` of each
colour, are `r(d)` times the moments of the lift on every class. -/
theorem exists_momentRatio (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ))
    (law : RowProfileLaw B) (k : ℕ)
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) (c : ℝ) (hc : 0 < c)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((c * rowLevel B x : ℝ) : ℂ) ^ k)
    (u : Fin l → ℂ) (hu : ∀ x x', rowLevel B x = rowLevel B x' → u x = u x') :
    ∃ R : ℕ → ℂ, ∀ a s d,
      classMoment (fun x => G.leftCore (Function.surjInv onto x))
          (fun x => G.leftWord (Function.surjInv onto x))
          (fun x => G.leftPhase (Function.surjInv onto x) * u x) a s d =
        R d * labelMoment G.leftCore G.leftWord G.leftPhase a s d := by
  classical
  have ratio : ∀ d, ∃ ρ : ℂ, ∀ o,
      (∑ x, if RowsProportional B x o then rowPhase B x ^ d * u x ^ d else 0) =
        ρ * ∑ x, if RowsProportional B x o then
          rowPhase B x ^ d * ((c * rowLevel B x : ℝ) : ℂ) ^ k else 0 := by
    intro d
    obtain ⟨ρ, hρ⟩ := exists_classRatio B law k power c hc
      (fun L => levelFunction B u L ^ d) d
    refine ⟨ρ, fun o => ?_⟩
    have hA := classSum_eq_levelSum B o d (fun L => levelFunction B u L ^ d)
    have hD := classSum_eq_levelSum B o d (fun L => ((c * L : ℝ) : ℂ) ^ k)
    simp only [levelFunction_eq B u hu] at hA
    rw [hA, hD]
    exact hρ o
  choose R hR using ratio
  exact ⟨R, momentRatio_of_classRatio B E E' w w' G hr hn live onto onto' t ht hw k c mult u R hR⟩

end Lift

end SymPlGH.Paper.Formula

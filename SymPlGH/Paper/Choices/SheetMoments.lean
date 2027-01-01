module

public import SymPlGH.Paper.Choices.TransportModes

/-!
# The moments of the two lifts at a label are proportional

Section 47. At a label `(a, s)` of a
presentation of a lift `D = copyTable B E E' t t'` with multiplicities
`M(l_x)`, the moment is `θ_o^d ∑_{x' ~ o} ξ_{x'}^d M(l_{x'})` for any colour `o` whose
copy carries the label (`labelMoment_eq_classSum`); for the multiplicities `(c l_x)^k` this
is `θ_o^d c^k F_{o,d}(k)` (`labelMoment_eq_profileValue`). Hence it vanishes
exactly when the residue `d` is inactive at the class of `o`, by the choice
of `k`. Since a residue is active for the second purification exactly when
it is active for the first (`TransportInput.rowActive_iff`), the moments of
the transported presentation at the word `s` are a **nonzero** multiple of
the moments of the given presentation, one multiple for all core labels
(`TransportInput.leftMoment_proportional`).

Also: the proportional classes of a lift have one size on each shore
(`LiftData.rowClassSize_eq`), as the rigidity of presentations requires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators

variable {l r m n : ℕ}

section Lift

variable (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
  (w : Fin l → ℂ) (w' : Fin r → ℂ) (G : GridPresentation (copyTable B E E' w w'))

open Classical in
/-- The moment of a presentation of a lift with multiplicities `M(l_x)` at the label of a copy
of `x`: `θ_o^d ∑_{x' ~ x} ξ_{x'}^d M(l_{x'})` for the representative `o` of the class. -/
theorem labelMoment_eq_classSum (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ)) (M : ℝ → ℂ)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) = M (rowLevel B x)) (d : ℕ)
    (x : Fin l) :
    labelMoment G.leftCore G.leftWord G.leftPhase (G.leftCore (Function.surjInv onto x))
        (G.leftWord (Function.surjInv onto x)) d =
      G.leftPhase (Function.surjInv onto (rowRep B x)) ^ d *
        ∑ x', if RowsProportional B x' x then rowPhase B x' ^ d * M (rowLevel B x') else 0 := by
  have hι : ∀ z, E (Function.surjInv onto z) = z := Function.surjInv_eq onto
  have h := weightedMoment_eqWith B E E' w w' G hr hn live onto onto' t ht hw M mult
    M d 1 (fun o => by rw [one_mul])
    (G.leftCore (Function.surjInv onto x)) (G.leftWord (Function.surjInv onto x))
  rw [one_mul] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hw0 : ∀ z, w z ≠ 0 := fun z => by rw [hw]; exact_mod_cast (ht z).ne'
  have hw0' : ∀ y, w' y ≠ 0 := by
    intro y
    obtain ⟨j, rfl⟩ := onto' y
    intro h0
    have := G.entry (Function.surjInv onto x) j
    simp only [copyTable, h0, mul_zero] at this
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero G.scale_ne_zero
      ((G.leftPhase_torsion _).isUnit.ne_zero))
      ((G.rightPhase_torsion _).isUnit.ne_zero)) (G.core_ne_zero _ _))
      (wordFactor_ne_zero G.axis_ne_zero _ _)) this.symm
  have iff := labels_iff_proportional G onto' hw0 hw0' (Function.surjInv onto z)
    (Function.surjInv onto x)
  rw [hι, hι] at iff
  by_cases hp : RowsProportional B z x
  · have twin := twin_labels B E E' w w' G hr live onto' t ht hw (i := Function.surjInv onto z)
      (i' := Function.surjInv onto (rowRep B z)) (by rw [hι, hι])
    rw [hι] at twin
    simp only [iff.mpr hp, hp, and_self, ↓reduceIte]
    rw [twin.2.2, rowRep_eq_of_proportional hp]
    ring
  · have hq : ¬ (G.leftCore (Function.surjInv onto z) = G.leftCore (Function.surjInv onto x) ∧
        G.leftWord (Function.surjInv onto z) = G.leftWord (Function.surjInv onto x)) :=
      fun h => hp (iff.mp h)
    simp only [hq, hp, ↓reduceIte, mul_zero]

/-- The moment of a presentation of a lift at the label of a copy of `x`. -/
theorem labelMoment_eq_profileValue (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ)) (k : ℕ) (c : ℝ)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((c * rowLevel B x : ℝ) : ℂ) ^ k) (d : ℕ) (x : Fin l) :
    labelMoment G.leftCore G.leftWord G.leftPhase (G.leftCore (Function.surjInv onto x))
        (G.leftWord (Function.surjInv onto x)) d =
      G.leftPhase (Function.surjInv onto (rowRep B x)) ^ d * (c : ℂ) ^ k *
        rowProfileValue B x d k := by
  classical
  rw [labelMoment_eq_classSum B E E' w w' G hr hn live onto onto' t ht hw
    (fun L => ((c * L : ℝ) : ℂ) ^ k) mult d x, classSum_power, mul_assoc]

end Lift

/-- A residue with nonzero profile value is active. -/
theorem rowActive_of_profileValue {A : Fin l → Fin r → ℂ} {x : Fin l} {d k : ℕ}
    (h : rowProfileValue A x d k ≠ 0) : RowActive A x d := by
  intro h0
  apply h
  rw [rowProfileValue_eq_levelSum, h0]
  simp

open Classical in
/-- The proportional classes of a lift have one size on each shore: the size
of the class of a copy is the class sum of the multiplicities `(c l)^k`. -/
theorem LiftData.rowClassSize_eq {B : Fin l → Fin r → ℂ} (L : LiftData B)
    (law : RowProfileLaw B) (i i' : Fin L.m) :
    rowClassSize L.table i = rowClassSize L.table i' := by
  have hw : ∀ x, (L.t x : ℂ) ≠ 0 := fun x => by exact_mod_cast (L.t_pos x).ne'
  have hw' : ∀ y, (L.t' y : ℂ) ≠ 0 := fun y => by exact_mod_cast (L.t'_pos y).ne'
  have size : ∀ i, (rowClassSize L.table i : ℂ) =
      ∑ x, if RowsProportional B x (L.E i) then ((L.c * rowLevel B x : ℝ) : ℂ) ^ L.k else 0 := by
    intro i
    unfold LiftData.table
    rw [rowClassSize_copyTable B L.E L.E' _ _ L.onto' hw hw' i]
    rw [Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := L.E) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∀ j ∈ Finset.univ.filter (fun j => L.E j = x),
        ((if RowsProportional B (L.E j) (L.E i) then 1 else 0 : ℕ) : ℂ) =
          if RowsProportional B x (L.E i) then 1 else 0 := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, L.mult x]
    split_ifs <;> simp
  have e := classSum_level_eq law (fun v => ((L.c * v : ℝ) : ℂ) ^ L.k) (L.E i) (L.E i')
  exact_mod_cast (size i).trans (e.trans (size i').symm)

namespace TransportInput

variable {B B' : Fin l → Fin r → ℂ} (I : TransportInput B B')

/-- Section 47: at every word and degree the row moments of the transported
presentation are one nonzero multiple of the row moments of the given one. -/
theorem leftMoment_proportional (s : I.G₀.Axis → Bool) (d : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, labelMoment I.presentation.leftCore I.presentation.leftWord
      I.presentation.leftPhase a s d = c * labelMoment I.G₀.leftCore I.G₀.leftWord
        I.G₀.leftPhase a s d := by
  by_cases hρ : I.rowFactor d = 0
  · refine ⟨1, one_ne_zero, fun a => ?_⟩
    have hP : labelMoment I.presentation.leftCore I.presentation.leftWord
        I.presentation.leftPhase a s d = 0 := by
      rw [show labelMoment I.presentation.leftCore I.presentation.leftWord
        I.presentation.leftPhase a s d = _ from I.leftMoment_eq a s d, hρ, zero_mul]
    rw [hP, one_mul]
    by_contra hne
    obtain ⟨i₀, h1, h2⟩ := I.G₀.left_onto a s
    set x := I.L.E i₀
    have hx : I.G₀.leftCore (I.ι x) = I.G₀.leftCore i₀ ∧ I.G₀.leftWord (I.ι x) = I.G₀.leftWord i₀ :=
      I.copy_core i₀
    have e := labelMoment_eq_profileValue B I.L.E I.L.E' I.w I.w' I.G₀ I.hr I.hn I.live
      I.L.onto I.L.onto' (fun x => I.L.t x / I.L.t I.x₀) I.w_pos (fun _ => rfl) I.L.k I.L.c
      I.L.mult d x
    rw [hx.1, hx.2, h1, h2] at e
    rw [e] at hne
    have hv : rowProfileValue B x d I.L.k ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have act' := (I.rowActive_iff x d).mpr (rowActive_of_profileValue hv)
    have hv' := I.L'.power.2.1 x d act'
    have e' := labelMoment_eq_profileValue B' I.L'.E I.L'.E' _ _ I.presentation I.hr
      (by obtain ⟨j, -⟩ := I.L'.onto' I.y₀; exact Fin.pos j) I.T.ne_zero I.L'.onto I.L'.onto'
      I.L'.t I.L'.t_pos (fun _ => rfl) I.L'.k I.L'.c I.L'.mult d x
    have lab : I.presentation.leftCore (Function.surjInv I.L'.onto x) = a ∧
        I.presentation.leftWord (Function.surjInv I.L'.onto x) = s := by
      change I.G₀.leftCore (I.ι (I.L'.E (Function.surjInv I.L'.onto x))) = a ∧
        I.G₀.leftWord (I.ι (I.L'.E (Function.surjInv I.L'.onto x))) = s
      rw [Function.surjInv_eq I.L'.onto x, hx.1, hx.2]
      exact ⟨h1, h2⟩
    rw [lab.1, lab.2, hP] at e'
    have hc : ((I.L'.c : ℝ) : ℂ) ^ I.L'.k ≠ 0 := pow_ne_zero _ (by exact_mod_cast I.L'.c_pos.ne')
    have hθ := (I.presentation.leftPhase_torsion (I.κι (rowRep B' x))).isUnit.ne_zero
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hθ) hc) hv') e'.symm
  · exact ⟨I.rowFactor d, hρ, fun a => I.leftMoment_eq a s d⟩

end TransportInput

end SymPlGH.Paper.Choices

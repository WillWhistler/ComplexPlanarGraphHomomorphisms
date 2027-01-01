module

public import SymPlGH.Paper.Choices.Rigidity
public import SymPlGH.Paper.Choices.Cube

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cube adjacency is read from the table

Section 47 and Section 40. Fix two rows `x, x'` of a
zero-free table `D` and let `U = (D D^* D)/D`. As the column `y` varies, the
pair of ratios `(D(x, y)/D(x', y), U(x, y)/U(x', y))` is considered modulo
roots of unity (`SameRatioClass`). In a reduced presentation of a table with
uniform classes this pair takes exactly two values exactly when the words of
the two rows are adjacent in the cube, that is at Hamming distance one
(`adjacentRows_iff`): at equal words it takes one value, at words differing
in the bit `j` alone it is determined by the bit `j` of the column word, and
at words differing in two bits `j₁ ≠ j₂` three columns give three values.
Adjacency is therefore the same for every reduced presentation.

Two reduced presentations thus induce a bijection of word cubes preserving
adjacency, which is an axis permutation followed by a translation on each
shore (`exists_perm_translation_of_adj`). The permutation is the same on both
shores: for rows differing in the bit `j` and columns differing in the bit
`k`, the pair of ratios changes between the two columns exactly when
`j = k`, again a property of the table alone
(`exists_perm_translation`).
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ}

/-- The columns `y, y'` give the same pair of ratios of the rows `x, x'` in
`D` and in `U = (D D^* D)/D`, modulo roots of unity. -/
def SameRatioClass (A : Fin l → Fin r → ℂ) (x x' : Fin l) (y y' : Fin r) : Prop :=
  IsOfFinOrder (A x y / A x' y / (A x y' / A x' y')) ∧
    IsOfFinOrder (pathRatio A x y / pathRatio A x' y / (pathRatio A x y' / pathRatio A x' y'))

/-- Adjacency read from the table: as the column varies, the pair of ratios of
the rows `x, x'` in `D` and in `U` takes exactly two values modulo roots of
unity. -/
def AdjacentRows (A : Fin l → Fin r → ℂ) (x x' : Fin l) : Prop :=
  ∃ y₁ y₂, ¬ SameRatioClass A x x' y₁ y₂ ∧
    ∀ y, SameRatioClass A x x' y y₁ ∨ SameRatioClass A x x' y y₂

theorem torsion_div_symm {p : Fin r → ℂ} {y y' : Fin r} (h : IsOfFinOrder (p y / p y')) :
    IsOfFinOrder (p y' / p y) := by
  rw [← inv_div]
  exact tors_inv h

theorem torsion_div_trans {p : Fin r → ℂ} (hp : ∀ y, p y ≠ 0) {y y' y'' : Fin r}
    (h1 : IsOfFinOrder (p y / p y')) (h2 : IsOfFinOrder (p y' / p y'')) :
    IsOfFinOrder (p y / p y'') := by
  have e : p y / p y' * (p y' / p y'') = p y / p y'' := by
    rw [div_mul_div_comm, mul_comm (p y) (p y'), mul_div_mul_left _ _ (hp y')]
  rw [← e]
  exact h1.mul h2

/-- If `p a / p c = p b / p d` and both `p a / p d` and `p b / p c` are roots
of unity, so is `p a / p c`. -/
theorem torsion_div_of_square {p : Fin r → ℂ} {a b c d : Fin r} (e : p a / p c = p b / p d)
    (h1 : IsOfFinOrder (p a / p d)) (h2 : IsOfFinOrder (p b / p c)) :
    IsOfFinOrder (p a / p c) := by
  have sq : (p a / p c) ^ 2 = p a / p d * (p b / p c) := by
    rw [pow_two]
    nth_rewrite 2 [e]
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm (p c) (p d)]
  exact IsOfFinOrder.of_pow (by rw [sq]; exact h1.mul h2) two_ne_zero

theorem isOfFinOrder_tors_mul_iff {τ z : ℂ} (hτ : IsOfFinOrder τ) :
    IsOfFinOrder (τ * z) ↔ IsOfFinOrder z := by
  refine ⟨fun h => ?_, hτ.mul⟩
  have e : τ⁻¹ * (τ * z) = z := by
    rw [← mul_assoc, inv_mul_cancel₀ (hτ.isUnit.ne_zero), one_mul]
  rw [← e]
  exact (tors_inv hτ).mul h

theorem sameRatioClass_symm {A : Fin l → Fin r → ℂ} {x x' : Fin l} {y y' : Fin r}
    (h : SameRatioClass A x x' y y') : SameRatioClass A x x' y' y :=
  ⟨torsion_div_symm (p := fun z => A x z / A x' z) h.1,
    torsion_div_symm (p := fun z => pathRatio A x z / pathRatio A x' z) h.2⟩

end SymPlGH.Paper.Choices

namespace SymPlGH.Structure.GridPresentation

open SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)

include G in
theorem pathRatio_ne_zero (hU : UniformClasses A) (x : Fin l) (y : Fin r) :
    pathRatio A x y ≠ 0 := by
  obtain ⟨lf, rf⟩ := G.fibres_of_uniform hU x y
  rw [G.pathRatio_eq lf rf x y]
  exact mul_ne_zero (G.pathScalar_ne_zero lf rf x y) (G.pathWord_ne_zero _ _)

include G in
theorem sameRatioClass_trans (hU : UniformClasses A) {x x' : Fin l} {y y' y'' : Fin r}
    (h1 : SameRatioClass A x x' y y') (h2 : SameRatioClass A x x' y' y'') :
    SameRatioClass A x x' y y'' :=
  ⟨torsion_div_trans (p := fun z => A x z / A x' z)
      (fun z => div_ne_zero (G.table_ne_zero x z) (G.table_ne_zero x' z)) h1.1 h2.1,
    torsion_div_trans (p := fun z => pathRatio A x z / pathRatio A x' z)
      (fun z => div_ne_zero (G.pathRatio_ne_zero hU x z) (G.pathRatio_ne_zero hU x' z)) h1.2 h2.2⟩

/-- Rows of one word give one class of ratio pairs. -/
theorem sameRatioClass_of_word_eq (red : G.Reduced) (hU : UniformClasses A) {x x' : Fin l}
    (hw : G.leftWord x = G.leftWord x') (y y' : Fin r) : SameRatioClass A x x' y y' :=
  have h := (G.sameWordRows_iff red hU x x').mpr hw
  ⟨tors_div (h y).1 (h y').1, tors_div (h y).2 (h y').2⟩

/-- Rows differing in the bit `j`, at two columns of one core label whose
words differ in the bit `j` alone, give different classes of ratio pairs. -/
theorem not_sameRatioClass_of_flip (red : G.Reduced) (hU : UniformClasses A) {x x' : Fin l}
    {y y' : Fin r} {j : G.Axis} (hj : G.leftWord x' j = !G.leftWord x j)
    (hc : G.rightCore y = G.rightCore y')
    (hu : G.rightWord y' = Function.update (G.rightWord y) j (!G.rightWord y j)) :
    ¬ SameRatioClass A x x' y y' := fun h =>
  have e := G.flip_column_torsion hU hj hc hu
  axis_visible (G.axis_ne_one j) (G.axis_ne_neg_one j) (red j).1 (red j).2 two_ne_zero
    ⟨e.1.mp h.1, e.2.mp h.2⟩

/-- For rows whose words differ in the bit `j` alone, two columns give the
same class of ratio pairs exactly when their words agree in the bit `j`. -/
theorem sameRatioClass_iff_of_flip (red : G.Reduced) (hU : UniformClasses A) {x x' : Fin l}
    {j : G.Axis} (hw : G.leftWord x' = Function.update (G.leftWord x) j (!G.leftWord x j))
    (y y' : Fin r) :
    SameRatioClass A x x' y y' ↔ G.rightWord y j = G.rightWord y' j := by
  have hS := fun j => symBit_one_ne_zero (G.axis_ne_zero j)
  have hC := fun j => cubicFactor_ne_zero (G.axis j)
  have hD : ∀ z, A x z / A x' z =
      G.leftPhase x * G.core (G.leftCore x) (G.rightCore z) /
          (G.leftPhase x' * G.core (G.leftCore x') (G.rightCore z)) *
        (symBit 1 (G.axis j) (G.leftWord x j) (G.rightWord z j) /
          symBit 1 (G.axis j) (!G.leftWord x j) (G.rightWord z j)) := by
    intro z
    rw [G.row_div, hw, wordFactor_eq_prodTable, wordFactor_eq_prodTable,
      prodTable_div_update_left hS]
  have hP : ∀ z, pathRatio A x z / pathRatio A x' z =
      cubicFactor (G.axis j) (G.leftWord x j) (G.rightWord z j) /
        cubicFactor (G.axis j) (!G.leftWord x j) (G.rightWord z j) := by
    intro z
    rw [G.pathRatio_div hU, hw]
    exact prodTable_div_update_left hC _ _ _
  have key : ∀ b b' : Bool,
      (IsOfFinOrder (symBit 1 (G.axis j) (G.leftWord x j) b /
          symBit 1 (G.axis j) (!G.leftWord x j) b /
          (symBit 1 (G.axis j) (G.leftWord x j) b' / symBit 1 (G.axis j) (!G.leftWord x j) b')) ∧
        IsOfFinOrder (cubicFactor (G.axis j) (G.leftWord x j) b /
          cubicFactor (G.axis j) (!G.leftWord x j) b /
          (cubicFactor (G.axis j) (G.leftWord x j) b' /
            cubicFactor (G.axis j) (!G.leftWord x j) b'))) ↔ b = b' := by
    intro b b'
    by_cases hb : b = b'
    · subst hb
      rw [div_self (div_ne_zero (hS j _ _) (hS j _ _)),
        div_self (div_ne_zero (hC j _ _) (hC j _ _))]
      exact ⟨fun _ => rfl, fun _ => ⟨IsOfFinOrder.one, IsOfFinOrder.one⟩⟩
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      rw [div_div_div_eq, div_div_div_eq]
      change IsOfFinOrder (bitCross (symBit 1 (G.axis j)) (G.leftWord x j) b) ∧
        IsOfFinOrder (bitCross (cubicFactor (G.axis j)) (G.leftWord x j) b) ↔ _
      rw [(bitCross_torsion_iff (G.axis j) _ _).1, (bitCross_torsion_iff (G.axis j) _ _).2]
      simp only [hb, iff_false]
      exact axis_visible (G.axis_ne_one j) (G.axis_ne_neg_one j) (red j).1 (red j).2 two_ne_zero
  unfold SameRatioClass
  rw [hD y, hD y', hP y, hP y', mul_div_mul_comm,
    isOfFinOrder_tors_mul_iff (tors_div (G.row_div_torsion x x' y) (G.row_div_torsion x x' y'))]
  exact key _ _

/-- **Adjacency is read from the table** (Section 47). In a reduced
presentation of a table with uniform classes, the pair of ratios of two rows
in `D` and in `U = (D D^* D)/D` takes exactly two values modulo roots of unity
exactly when the words of the rows are at Hamming distance one. -/
theorem adjacentRows_iff (red : G.Reduced) (hU : UniformClasses A) (x x' : Fin l) :
    AdjacentRows A x x' ↔ hammingDist (G.leftWord x) (G.leftWord x') = 1 := by
  constructor
  · rintro ⟨y₁, y₂, hne, hall⟩
    have three : ∀ p q t : Fin r, ¬ SameRatioClass A x x' p q → ¬ SameRatioClass A x x' p t →
        ¬ SameRatioClass A x x' q t → False := by
      intro p q t hpq hpt hqt
      rcases hall p with hp | hp <;> rcases hall q with hq | hq <;> rcases hall t with ht | ht
      · exact hpq (G.sameRatioClass_trans hU hp (sameRatioClass_symm hq))
      · exact hpq (G.sameRatioClass_trans hU hp (sameRatioClass_symm hq))
      · exact hpt (G.sameRatioClass_trans hU hp (sameRatioClass_symm ht))
      · exact hqt (G.sameRatioClass_trans hU hq (sameRatioClass_symm ht))
      · exact hqt (G.sameRatioClass_trans hU hq (sameRatioClass_symm ht))
      · exact hpt (G.sameRatioClass_trans hU hp (sameRatioClass_symm ht))
      · exact hpq (G.sameRatioClass_trans hU hp (sameRatioClass_symm hq))
      · exact hpq (G.sameRatioClass_trans hU hp (sameRatioClass_symm hq))
    by_contra hd
    rcases Nat.lt_or_gt_of_ne hd with h0 | h2
    · have hw : G.leftWord x = G.leftWord x' := hammingDist_eq_zero.mp (by omega)
      exact hne (G.sameRatioClass_of_word_eq red hU hw y₁ y₂)
    · unfold hammingDist at h2
      obtain ⟨j₁, hj₁, j₂, hj₂, hj⟩ := Finset.one_lt_card.mp h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have f₁ : G.leftWord x' j₁ = !G.leftWord x j₁ := by
        cases h1 : G.leftWord x j₁ <;> cases h2 : G.leftWord x' j₁ <;> simp_all
      have f₂ : G.leftWord x' j₂ = !G.leftWord x j₂ := by
        cases h1 : G.leftWord x j₂ <;> cases h2 : G.leftWord x' j₂ <;> simp_all
      set s' := G.leftWord x'
      set ub := Function.update s' j₁ (!s' j₁)
      obtain ⟨ya, ca, ua⟩ := G.right_onto (G.leftCore x) s'
      obtain ⟨yb, cb, ub'⟩ := G.right_onto (G.leftCore x) ub
      obtain ⟨yc, cc, uc⟩ := G.right_onto (G.leftCore x) (Function.update s' j₂ (!s' j₂))
      obtain ⟨yd, cd, ud⟩ := G.right_onto (G.leftCore x) (Function.update ub j₂ (!ub j₂))
      have nab := G.not_sameRatioClass_of_flip red hU f₁ (ca.trans cb.symm)
        (by rw [ua, ub'])
      have nac := G.not_sameRatioClass_of_flip red hU f₂ (ca.trans cc.symm)
        (by rw [ua, uc])
      have nbd := G.not_sameRatioClass_of_flip red hU f₂ (cb.trans cd.symm)
        (by rw [ub', ud])
      by_cases hbc : SameRatioClass A x x' yb yc
      · refine three ya yb yd nab (fun had => nac ?_) nbd
        obtain ⟨eac1, eac2⟩ := G.flip_column_eq hU f₂ (ca.trans cc.symm) (by rw [ua, uc])
        obtain ⟨ebd1, ebd2⟩ := G.flip_column_eq hU f₂ (cb.trans cd.symm) (by rw [ub', ud])
        have same : G.rightWord yb j₂ = G.rightWord ya j₂ := by
          rw [ua, ub']
          exact Function.update_of_ne hj.symm _ _
        rw [same] at ebd1 ebd2
        exact ⟨torsion_div_of_square (p := fun z => A x z / A x' z) (eac1.trans ebd1.symm)
            had.1 hbc.1,
          torsion_div_of_square (p := fun z => pathRatio A x z / pathRatio A x' z)
            (eac2.trans ebd2.symm) had.2 hbc.2⟩
      · exact three ya yb yc nab nac hbc
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_flipBit (w := G.leftWord x') (v := G.leftWord x)
      (by rw [hammingDist_comm]; exact h)
    obtain ⟨y₁, -, hy₁⟩ := G.right_onto (G.leftCore x) (fun _ => false)
    obtain ⟨y₂, -, hy₂⟩ := G.right_onto (G.leftCore x) (fun _ => true)
    have iff := G.sameRatioClass_iff_of_flip red hU hj
    refine ⟨y₁, y₂, ?_, fun y => ?_⟩
    · rw [iff, hy₁, hy₂]
      simp
    · rw [iff, iff, hy₁, hy₂]
      cases G.rightWord y j <;> simp

end SymPlGH.Structure.GridPresentation

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- **Section 47.** Two reduced presentations of a table with uniform
classes have the same cube adjacency on the rows. -/
theorem hammingDist_eq_one_iff (G G' : GridPresentation A) (red : G.Reduced) (red' : G'.Reduced)
    (hU : UniformClasses A) (x x' : Fin l) :
    hammingDist (G.leftWord x) (G.leftWord x') = 1 ↔
      hammingDist (G'.leftWord x) (G'.leftWord x') = 1 :=
  (G.adjacentRows_iff red hU x x').symm.trans (G'.adjacentRows_iff red' hU x x')

/-- The bijection of row word cubes induced by two reduced presentations. -/
def leftWordEquiv (G G' : GridPresentation A) (red : G.Reduced) (red' : G'.Reduced)
    (hU : UniformClasses A) (x₀ : Fin l) : (G.Axis → Bool) ≃ (G'.Axis → Bool) :=
  equivOfSamePartition G.leftWord G'.leftWord (G.leftWord_surjective x₀)
    (G'.leftWord_surjective x₀) (leftWord_eq_iff G G' red red' hU)

/-- The bijection of column word cubes induced by two reduced presentations. -/
def rightWordEquiv (G G' : GridPresentation A) (red : G.Reduced) (red' : G'.Reduced)
    (hU : UniformClasses A) (x₀ : Fin l) : (G.Axis → Bool) ≃ (G'.Axis → Bool) :=
  equivOfSamePartition G.rightWord G'.rightWord (G.rightWord_surjective x₀)
    (G'.rightWord_surjective x₀) (rightWord_eq_iff G G' red red' hU)

/-- **Section 47 and Section 40.** Two reduced presentations of a
nonempty table with uniform classes have the same words up to one permutation
of the axes, common to both shores, and a translation on each shore. -/
theorem exists_perm_translation (G G' : GridPresentation A) (red : G.Reduced)
    (red' : G'.Reduced) (hU : UniformClasses A) (x₀ : Fin l) :
    ∃ (π : G.Axis ≃ G'.Axis) (tL tR : G'.Axis → Bool),
      (∀ x, G'.leftWord x = fun j' => xor (G.leftWord x (π.symm j')) (tL j')) ∧
        ∀ y, G'.rightWord y = fun j' => xor (G.rightWord y (π.symm j')) (tR j') := by
  have hφL : ∀ x, leftWordEquiv G G' red red' hU x₀ (G.leftWord x) = G'.leftWord x :=
    equivOfSamePartition_apply _ _ _ _ _
  have hφR : ∀ y, rightWordEquiv G G' red red' hU x₀ (G.rightWord y) = G'.rightWord y :=
    equivOfSamePartition_apply _ _ _ _ _
  have adjL : ∀ s s', hammingDist (leftWordEquiv G G' red red' hU x₀ s)
      (leftWordEquiv G G' red red' hU x₀ s') = 1 ↔ hammingDist s s' = 1 := by
    intro s s'
    obtain ⟨x, rfl⟩ := G.leftWord_surjective x₀ s
    obtain ⟨x', rfl⟩ := G.leftWord_surjective x₀ s'
    rw [hφL, hφL]
    exact (hammingDist_eq_one_iff G G' red red' hU x x').symm
  have adjR : ∀ u u', hammingDist (rightWordEquiv G G' red red' hU x₀ u)
      (rightWordEquiv G G' red red' hU x₀ u') = 1 ↔ hammingDist u u' = 1 := by
    intro u u'
    obtain ⟨y, rfl⟩ := G.rightWord_surjective x₀ u
    obtain ⟨y', rfl⟩ := G.rightWord_surjective x₀ u'
    rw [hφR, hφR]
    exact (hammingDist_eq_one_iff G.transpose G'.transpose red red' hU.transpose y y').symm
  obtain ⟨πL, tL, hL⟩ := exists_perm_translation_of_adj _ adjL
  obtain ⟨πR, tR, hR⟩ := exists_perm_translation_of_adj _ adjR
  have wordL : ∀ x, G'.leftWord x = fun j' => xor (G.leftWord x (πL.symm j')) (tL j') :=
    fun x => by rw [← hφL, hL]
  have wordR : ∀ y, G'.rightWord y = fun j' => xor (G.rightWord y (πR.symm j')) (tR j') :=
    fun y => by rw [← hφR, hR]
  have same : πL = πR := by
    refine Equiv.ext fun j => ?_
    set o : G.Axis → Bool := fun _ => false
    obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x₀) o
    obtain ⟨x', -, hx'⟩ := G.left_onto (G.leftCore x₀) (flipBit o j)
    obtain ⟨y, -, hy⟩ := G.right_onto (G.leftCore x₀) o
    obtain ⟨y', -, hy'⟩ := G.right_onto (G.leftCore x₀) (flipBit o j)
    have flipG : G.leftWord x' = Function.update (G.leftWord x) j (!G.leftWord x j) := by
      rw [hx, hx']
      rfl
    have notSame : ¬ SameRatioClass A x x' y y' := by
      rw [G.sameRatioClass_iff_of_flip red hU flipG, hy, hy', flipBit_self]
      simp [o]
    have flipG' : G'.leftWord x' =
        Function.update (G'.leftWord x) (πL j) (!G'.leftWord x (πL j)) := by
      rw [wordL, wordL, hx', translate_flipBit, hx]
      rfl
    by_contra hne
    apply notSame
    rw [G'.sameRatioClass_iff_of_flip red' hU flipG', wordR, wordR, hy, hy']
    have : πR.symm (πL j) ≠ j := fun e => hne ((Equiv.symm_apply_eq πR).mp e)
    simp only [flipBit_of_ne o this]
  subst same
  exact ⟨πL, tL, tR, wordL, wordR⟩

/-- **Section 47**, pointwise form: the bit `σ j` of a word of `G'` is the
bit `j` of the word of `G` plus a constant of the shore. -/
theorem exists_affine (G G' : GridPresentation A) (hG : G.Reduced) (hG' : G'.Reduced)
    (rows : ∀ x x', rowClassSize A x = rowClassSize A x')
    (cols : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (x₀ : Fin l) :
    ∃ (σ : G.Axis ≃ G'.Axis) (b b' : G'.Axis → Bool),
      (∀ x j, G'.leftWord x (σ j) = xor (G.leftWord x j) (b (σ j))) ∧
        ∀ y j, G'.rightWord y (σ j) = xor (G.rightWord y j) (b' (σ j)) := by
  obtain ⟨σ, b, b', hL, hR⟩ := exists_perm_translation G G' hG hG' ⟨rows, cols⟩ x₀
  refine ⟨σ, b, b', fun x j => ?_, fun y j => ?_⟩
  · rw [hL x]
    simp
  · rw [hR y]
    simp

end SymPlGH.Paper.Choices

end

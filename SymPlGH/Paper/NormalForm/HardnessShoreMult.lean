module

public import SymPlGH.Paper.NormalForm.HardnessRun

/-!
# The lift multiplicities on one side of a passing run

For one side of a passing run (`ShoreRun`) numbered as one side of a normal form
(`ShoreForm`), the number of copies in the lift of a colour depends only on its
twin number (`shoreMult`): the multiplicity `M(l_x)` depends on the level,
and the level on the magnitude. These multiplicities are positive and depend
on the magnitude only. The moment of the presentation at the label `(a, 0)` is
the weighted power sum `∑_k n_k θ_{(0,a,k)}^d` (`sum_shoreMult`), and also
`θ_o^d ∑_{x' ~ o} ξ_{x'}^d M(l_{x'})` for a colour `o` of the class
(`labelMoment_class_shore`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r : ℕ} {B A : Fin l → Fin r → ℂ} (S : ShoreRun B A)
  (SF : ShoreForm S.word S.index S.μ S.θ)

namespace ShoreRun

/-- The first index. -/
def firstIndex : Fin S.mC :=
  ⟨0, Fintype.card_pos_iff.mpr ⟨S.G.leftCore (S.ι ⟨0, S.hl⟩)⟩⟩

/-- The number of copies in the lift of the colour of twin number `k`. -/
def shoreMult (k : Fin SF.twins) : ℕ :=
  (Finset.univ.filter fun i => S.E i = SF.colour.symm (0, S.firstIndex, k)).card

theorem card_copies_eq_shoreMult (x : Fin l) :
    (Finset.univ.filter fun i => S.E i = x).card = S.shoreMult SF (SF.colour x).2.2 := by
  set y := SF.colour.symm (0, S.firstIndex, (SF.colour x).2.2)
  have hμ : S.μ x = S.μ y := by
    rw [← SF.magnitude_colour x, ← SF.magnitude_colour y]
    simp [y]
  have hlev := (S.μ_eq_iff x y).mp hμ
  apply Nat.cast_injective (R := ℂ)
  unfold shoreMult
  rw [S.mult, S.mult]
  rw [show rowLevel B x = rowLevel B y from hlev]

theorem shoreMult_pos (k : Fin SF.twins) : 0 < S.shoreMult SF k := by
  obtain ⟨i, hi⟩ := S.onto (SF.colour.symm (0, S.firstIndex, k))
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

theorem shoreMult_eq {k k' : Fin SF.twins} (h : SF.magnitude k = SF.magnitude k') :
    S.shoreMult SF k = S.shoreMult SF k' := by
  set y := SF.colour.symm (0, S.firstIndex, k)
  set y' := SF.colour.symm (0, S.firstIndex, k')
  have hμ : S.μ y = S.μ y' := by
    rw [← SF.magnitude_colour y, ← SF.magnitude_colour y']
    simpa [y, y'] using h
  have hlev := (S.μ_eq_iff y y').mp hμ
  apply Nat.cast_injective (R := ℂ)
  unfold shoreMult
  rw [S.mult, S.mult]
  rw [show rowLevel B y = rowLevel B y' from hlev]

theorem labels_zero_iff (a : Fin S.mC) (x : Fin l) :
    (S.word x = 0 ∧ S.index x = a) ↔
      (S.G.leftCore (Function.surjInv S.onto x) = S.eC.symm a ∧
        S.G.leftWord (Function.surjInv S.onto x) = fun _ => false) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, S.wordBits_injective (by rw [S.wordBits_false]; exact h1)⟩
    rw [← h2]
    exact (S.eC.symm_apply_apply _).symm
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change S.wordBits (S.G.leftWord (S.ι x)) = 0
      rw [show S.ι x = Function.surjInv S.onto x from rfl, h2, S.wordBits_false]
    · change S.eC (S.G.leftCore (S.ι x)) = a
      rw [show S.ι x = Function.surjInv S.onto x from rfl, h1, Equiv.apply_symm_apply]

/-- The weighted power sums of the twins with the lift multiplicities are the
moments of the presentation. -/
theorem sum_shoreMult (a : Fin S.mC) (d : ℕ) :
    ∑ k, (S.shoreMult SF k : ℂ) * SF.phase 0 a k ^ d =
      labelMoment S.G.leftCore S.G.leftWord S.G.leftPhase (S.eC.symm a) (fun _ => false) d := by
  classical
  have hw := weightedMoment_eqWith B S.E S.E' S.w S.w' S.G S.hr S.hn S.live S.onto S.onto' S.t
    S.t_pos S.w_eq S.M S.mult S.M d 1 (fun o => (one_mul _).symm) (S.eC.symm a) (fun _ => false)
  rw [one_mul] at hw
  rw [← hw, SF.sum_twins]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : S.word x = 0 ∧ S.index x = a
  · rw [ite_eq_left h, ite_eq_left ((S.labels_zero_iff a x).mp h)]
    have hc : ((Finset.univ.filter fun i => S.E i = x).card : ℂ) =
      (S.shoreMult SF (SF.colour x).2.2 : ℂ) :=
      by exact_mod_cast S.card_copies_eq_shoreMult SF x
    rw [← hc, S.mult x]
    simp only [ShoreRun.θ, ShoreRun.ι]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((S.labels_zero_iff a x).mpr h'))]

open Classical in
/-- The moment at the label `(a, 0)` is `θ_o^d ∑_{x' ~ o} ξ_{x'}^d M(l_{x'})` for a colour `o`
of the class `(0, a)`. -/
theorem labelMoment_class_shore (o : Fin l) (a : Fin S.mC) (h1 : S.word o = 0)
    (h2 : S.index o = a) (d : ℕ) :
    labelMoment S.G.leftCore S.G.leftWord S.G.leftPhase (S.eC.symm a) (fun _ => false) d =
      S.G.leftPhase (Function.surjInv S.onto (rowRep B o)) ^ d *
        ∑ x', if RowsProportional B x' o then rowPhase B x' ^ d * S.M (rowLevel B x') else 0 := by
  have mom := labelMoment_eq_classSum B S.E S.E' S.w S.w' S.G S.hr S.hn S.live S.onto
    S.onto' S.t S.t_pos S.w_eq S.M S.mult d o
  have h := (S.labels_zero_iff a o).mp ⟨h1, h2⟩
  rw [h.1, h.2] at mom
  exact mom

/-- At a class whose profile does not vanish, the weighted power sum with the
lift multiplicities is not zero. -/
theorem sum_shoreMult_ne_zero (a : Fin S.mC) (d : ℕ)
    (hprof : phaseProfile SF.phase SF.magnitude 0 a d ≠ 0) :
    ∑ k, (S.shoreMult SF k : ℂ) * SF.phase 0 a k ^ d ≠ 0 := by
  obtain ⟨o, h1, h2⟩ := S.onto_labels 0 a
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hprof
  rw [phaseProfile_eq_classProfile SF.colour SF.colour_word SF.colour_index SF.magnitude SF.phase
    SF.magnitude_colour SF.phase_colour, ← h1, ← h2, S.classProfile_eq] at hv
  have hprof' : S.profileAt o d ≠ 0 := by
    intro h0
    apply hv
    rw [h0, Pi.zero_apply, mul_zero]
  have hact : RowActive B o d := fun h0 => hprof' (S.profileAt_zero h0)
  have hval := S.admissible o d hact
  rw [S.sum_shoreMult SF a d, S.labelMoment_class_shore o a h1 h2 d]
  have hθ : S.G.leftPhase (Function.surjInv S.onto (rowRep B o)) ^ d ≠ 0 :=
    pow_ne_zero _ (ne_zero_of_finOrder (S.G.leftPhase_torsion _))
  exact mul_ne_zero hθ hval

end ShoreRun

end SymPlGH.Paper

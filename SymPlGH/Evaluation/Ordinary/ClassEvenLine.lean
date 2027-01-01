module

public import SymPlGH.Evaluation.Ordinary.ClassFieldState

/-!
# The even line state in the class library

See Section 17. For an even residue `r ≥ 1` the unary state
`W(r)` of the even strand is the value of a plane net with one mark: a weight leaf of `r` twin paths
and `r / 2` loops give the mark the degree `h r` (`evenLineState_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The even line state lies in the class library**: `W_C(r)` on one mark, for even `r ≥ 1`. -/
theorem evenLineState_mem (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r) :
    (fun y : Fin 1 → Fin L.order => liftMoment L (y 0) r) ∈ (classLibrary L).values 1 := by
  have s0 : ClassNet ι L [0, 1] (fun _ => 0) (fun v => L.core (v 0) (v 1) ^ 0) :=
    ClassNet.base (by decide) 0 rfl rfl
  have hnd : (freshNames 10 r ++ 3 :: 0 :: [1]).Nodup := by
    rw [List.nodup_append]
    refine ⟨freshNames_nodup _ _, by decide, ?_⟩
    intro a ha b hb
    have := (mem_freshNames ha).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> omega
  have hr0 : freshNames 10 r ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [freshNames_length] at this
    simp at this; omega
  have s1 := s0.weight_leaf (l := 3) rfl hnd (fun _ _ => rfl) hr0
  have s2 := ClassNet.loops hdiag (x := 0) (y := 5) (rest := [1]) (by decide) (r / 2) s1 (by
    rw [twinDeg_other (L := L) _ 0 3 (fun h => by have := (mem_freshNames h).1; omega)
      (by decide) (by decide)])
  have s3 : ClassNet ι L [1, 0] _ _ := s2.rotate
  have s4 := s3.hide (by
    show L.period ∣ (if (1 : ℕ) = 0 then _ else _)
    simp only [show (1 : ℕ) ≠ 0 from by decide, ite_false]
    rw [twinDeg_other (L := L) _ 0 3 (fun h => by have := (mem_freshNames h).1; omega)
      (by decide) (by decide)]
    exact dvd_zero _)
  have h := ClassNet.mem_classLibrary L s4 (by
    intro i
    fin_cases i
    show L.period ∣ (if (0 : ℕ) = 0 then _ else _)
    simp only [ite_true]
    rw [twinDeg_mark (L := L) _ (by decide) (fun h => by have := (mem_freshNames h).1; omega),
      freshNames_length]
    obtain ⟨t, rfl⟩ := hr
    obtain ⟨m, hm⟩ : ∃ m, L.period = m + 1 := ⟨L.period - 1, by have := L.toPeriodicLift.two_le_period; omega⟩
    rw [hm, Nat.add_sub_cancel]
    exact ⟨t + t, by rw [show (t + t) / 2 = t from by omega]; ring⟩)
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have e : (fun y : Fin 1 → Fin L.order => liftMoment L (y 0) r) =
      ((L.order : ℂ) * (L.order : ℂ) ^ r)⁻¹ • fun y => ∑ a,
        (fun v : ℕ → Fin L.order => L.core (v 0) (v 1) ^ 0 * ((L.order : ℂ) ^ (freshNames 10 r).length *
          liftMoment L (v 0) (freshNames 10 r).length)) (Function.update (namesOf L [0] y) 1 a) := by
    funext y
    have n0 : namesOf L [0] y 0 = y 0 := by simp [namesOf]
    simp only [Pi.smul_apply, smul_eq_mul, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), n0,
      pow_zero, one_mul, freshNames_length, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [e]
  exact classLibrary_smul L h (inv_ne_zero (mul_ne_zero hn (pow_ne_zero _ hn)))

end SymPlGH.Evaluation.Ordinary

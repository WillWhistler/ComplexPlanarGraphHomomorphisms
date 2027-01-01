module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsLegs
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCellsSplit

/-!
# The sector vector of the legs of `A` read off the sectors of the letters

Lemma 17.27 (Clifford summands: the corner twists of the `A` legs), Lemma 17.26.

When the sectors `secA` vanish off the letter `A`, the sector vector of the `A` legs of a pair of tuples
(`epsOfA secA`) read at the legs of the words is the sector of the letter at every position, at the output and at the
input (`hsecA_epsOfA`, the hypothesis `hsecA` of the bit split at the sectors).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace LabelProp

variable {n : ℕ} {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2)

/-- **The sector at a position of the keys of a tuple is its sector there.** -/
theorem keysW_getD_posSec : ∀ (w : List (Fin n)) (m : ℕ) (j : WordIdx dim₀ w),
    (keysW sec w j).getD m 0 = posSec sec w m j
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: w, m + 1, j => keysW_getD_posSec w m j.2

end LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {dim₀ : Fin T.letters → ℕ} (secA : ∀ x, Fin (dim₀ x) → Fin 2)
  (hA0 : ∀ x t, x ≠ ρ.letter .even → secA x t = 0)

include hA0 in
/-- **The sector vector of the `A` legs read at the legs of the words is the sector of every letter** (the
hypothesis `hsecA` of `qSplitEpsAt` at `εOf := epsOfA secA`). -/
theorem hsecA_epsOfA (a : RefAtom (withReaders T.signature))
    (j : WordIdx dim₀ ((withReaders T.signature).output a.1)) (i : WordIdx dim₀ ((withReaders T.signature).input a.1)) :
    (∀ m, posSec secA ((withReaders T.signature).output a.1) m j =
      tOε ρ a (epsOfA secA (ρ.letter .even) j i) m) ∧
    ∀ m, posSec secA ((withReaders T.signature).input a.1) m i = tIε ρ a (epsOfA secA (ρ.letter .even) j i) m := by
  revert j i
  set wo := (withReaders T.signature).output a.1
  set wi := (withReaders T.signature).input a.1
  intro j i
  have hoff : ∀ (w : List (Fin T.letters)) (m : ℕ) (k : WordIdx dim₀ w), w[m]? ≠ some (ρ.letter .even) →
      posSec secA w m k = 0 := by
    intro w m k hm
    by_cases hl : m < w.length
    · obtain ⟨t, ht⟩ := posSec_lt secA w m hl k
      rw [ht]
      exact hA0 _ t fun h => hm (by rw [List.getElem?_eq_getElem hl, h])
    · exact posSec_of_ge secA w m (not_lt.mp hl) k
  constructor
  · intro m
    unfold tOε legOut
    split_ifs with hm
    · have hl : m < wo.length := by
        by_contra h
        rw [List.getElem?_eq_none (not_lt.mp h)] at hm
        exact absurd hm (by simp)
      have he : wo[m] = ρ.letter .even := by
        rw [List.getElem?_eq_getElem hl] at hm
        exact Option.some.inj hm
      have hk : (wo.take m).count (ρ.letter .even) < (wo ++ wi).count (ρ.letter .even) := by
        have := count_take_lt (ρ.letter .even) wo m hl he
        rw [List.count_append]
        omega
      unfold epsRaw
      rw [dite_eq_left_of_eq_true (eq_true hk), epsOfA_out secA (ρ.letter .even) j i m hl he hk, keysW_getD_posSec]
    · exact hoff wo m j hm
  · intro m
    unfold tIε legIn
    split_ifs with hm
    · have hl : m < wi.length := by
        by_contra h
        rw [List.getElem?_eq_none (not_lt.mp h)] at hm
        exact absurd hm (by simp)
      have he : wi[m] = ρ.letter .even := by
        rw [List.getElem?_eq_getElem hl] at hm
        exact Option.some.inj hm
      have hp : wo.length + m < (wo ++ wi).length := by simp only [List.length_append]; omega
      have hp' : (wo ++ wi)[wo.length + m] = ρ.letter .even := by
        rw [List.getElem_append_right (by omega)]
        simpa using he
      have hc : ((wo ++ wi).take (wo.length + m)).count (ρ.letter .even) =
          wo.count (ρ.letter .even) + (wi.take m).count (ρ.letter .even) := by
        rw [List.take_append, List.take_of_length_le (by omega), List.count_append, Nat.add_sub_cancel_left]
      have hk := count_take_lt (ρ.letter .even) (wo ++ wi) (wo.length + m) hp hp'
      unfold epsRaw
      rw [dite_eq_left_of_eq_true (eq_true (hc ▸ hk))]
      have e := epsOfA_count_take secA (ρ.letter .even) j i (wo.length + m) hp hp'
      have e2 : (⟨wo.count (ρ.letter .even) + (wi.take m).count (ρ.letter .even), hc ▸ hk⟩ :
          Fin ((wo ++ wi).count (ρ.letter .even))) = ⟨((wo ++ wi).take (wo.length + m)).count (ρ.letter .even), hk⟩ :=
        Fin.ext hc.symm
      rw [e2, e, List.getD_append_right _ _ _ _ (by rw [length_keysW]; exact Nat.le_add_right _ _), length_keysW,
        Nat.add_sub_cancel_left, keysW_getD_posSec]
    · exact hoff wi m i hm

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

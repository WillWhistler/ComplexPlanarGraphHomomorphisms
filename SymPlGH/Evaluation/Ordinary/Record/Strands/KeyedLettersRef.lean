module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters

/-!
# Letters read off by a set of keys at a chosen reference

Section 17 (the two implementing
matrices), Lemma 17.27. The letters read off by a set of keys
(`keySetLetters`) need a reference: positions of one nonzero entry at every key. `keyRefOf` takes the positions of a
chosen nonzero entry, and the origin when the block vanishes. With this reference the letters are read off from the
block under the hypotheses of `keySetLetters_readOff` without a separate reference hypothesis
(`keySetLetters_ref_readOff`); a vanishing block has vanishing letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

section KeyRef

variable {S O I : Type} {n m : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)

open Classical in
/-- **The reference positions of a block**: the positions of a chosen nonzero entry, the origin when there is none. -/
def keyRefOf [NeZero n] (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S) (sI : I → S) :
    Fin m → Fin n × Fin n :=
  if h : ∃ o i, B o i ≠ 0 then fun j => pos j (sO h.choose) (sI h.choose_spec.choose) else fun _ => (0, 0)

variable {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n} {key : Fin m → Prop} {c : Fin m}
  {B : O → I → ℂ} {sO : O → S} {sI : I → S}

/-- The reference positions of a block with a nonzero entry are the positions of a nonzero entry. -/
theorem keyRefOf_spec [NeZero n] (h : ∃ o i, B o i ≠ 0) :
    ∃ o i, B o i ≠ 0 ∧ ∀ j, pos j (sO o) (sI i) = keyRefOf pos B sO sI j := by
  classical
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, fun j => ?_⟩
  unfold keyRefOf
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- **The letters read off by a set of keys at the reference of the block are read off from it** (Lemma 17.19): under
the hypotheses of `keySetLetters_readOff` other than the reference. -/
theorem keySetLetters_ref_readOff [NeZero n]
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedBy key pos B sO sI)
    (hsep : KeysSep key c pos B sO sI) (hc : key c) (hincl : ∀ o i, ∃ c', κ c' = B o i) :
    ReadOff κ cond pos (keySetLetters κ key c (keyRefOf pos B sO sI) pos B sO sI) B sO sI := by
  by_cases h : ∃ o i, B o i ≠ 0
  · obtain ⟨o, i, hne, hr⟩ := keyRefOf_spec (pos := pos) (sO := sO) (sI := sI) h
    exact keySetLetters_readOff κ hdet hpat hkey hsep hc (fun j _ => ⟨o, i, hne, hr j⟩) hincl
  · have h0 : ∀ o i, B o i = 0 := fun o i => by
      by_contra hne
      exact h ⟨o, i, hne⟩
    refine ⟨fun ys xs hv => ?_, fun o i hne _ => absurd (h0 o i) hne⟩
    obtain ⟨-, hj⟩ := posVal_ne_zero_iff.1 hv
    obtain ⟨o, i, hne, -⟩ := exists_of_keySetLetters_ne κ (hj c)
    exact absurd (h0 o i) hne

end KeyRef

end SymPlGH.Evaluation.Ordinary.TypedRecord

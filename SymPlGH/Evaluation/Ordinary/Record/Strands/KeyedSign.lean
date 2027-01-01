module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters

/-!
# Keyed blocks times a factor of the key positions

Lemma 17.20 (the signs of the index curves at a source). A block
keyed at some letters (`KeyedBy`) stays keyed there when every entry is multiplied by a nonzero product over the keys
of numbers of the positions at the keys (`KeyedBy.mul_keyFactor`), and so does the rank one of its dependence on a key
besides the carrier (`KeysSep.mul_keyFactor`): the signs of a source that are products of signs of the positions of
its index and multiplicity strands do not change the keyed form of its block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators

section KeyFactor

variable {S O I : Type} {n m : ℕ}

/-- **A product over the keys of numbers of the positions at the keys.** -/
def keyFactor (key : Fin m → Prop) [DecidablePred key] (φ : Fin m → Fin n × Fin n → ℂ) (P : Fin m → Fin n × Fin n) :
    ℂ :=
  ∏ j, if key j then φ j (P j) else 1

variable {key : Fin m → Prop} [DecidablePred key] {φ : Fin m → Fin n × Fin n → ℂ}

/-- The key factor of nonzero factors is nonzero. -/
theorem keyFactor_ne_zero (hφ : ∀ j x, φ j x ≠ 0) (P : Fin m → Fin n × Fin n) : keyFactor key φ P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => by
    split_ifs
    · exact hφ j _
    · exact one_ne_zero

/-- The key factor depends only on the keyed positions. -/
theorem keyFactor_congr {P P' : Fin m → Fin n × Fin n} (h : ∀ j, key j → P j = P' j) :
    keyFactor key φ P = keyFactor key φ P' :=
  Finset.prod_congr rfl fun j _ => by
    split_ifs with hj
    · rw [h j hj]
    · rfl

variable {pos : Fin m → S → S → Fin n × Fin n} {B : O → I → ℂ} {sO : O → S} {sI : I → S}

/-- **A keyed block times a nonzero factor of the key positions is keyed at the same letters.** -/
theorem KeyedBy.mul_keyFactor (h : KeyedBy key pos B sO sI) (hφ : ∀ j x, φ j x ≠ 0) :
    KeyedBy key pos (fun o i => keyFactor key φ (fun j => pos j (sO o) (sI i)) * B o i) sO sI where
  supp P hP := by
    obtain ⟨o, i, hne, hp⟩ := h.supp P fun j => by
      obtain ⟨o, i, hne, hp⟩ := hP j
      exact ⟨o, i, right_ne_zero_of_mul hne, hp⟩
    exact ⟨o, i, mul_ne_zero (keyFactor_ne_zero hφ _) hne, hp⟩
  keep o i o' i' h₁ h₂ hk := by
    obtain ⟨o'', i'', he, hp⟩ := h.keep o i o' i' (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂) hk
    refine ⟨o'', i'', ?_, hp⟩
    rw [he, keyFactor_congr (P := fun j => pos j (sO o'') (sI i'')) (P' := fun j => pos j (sO o) (sI i))
      fun j hj => (hp j).trans (hk j hj).symm]

/-- **The rank one of a keyed block at a key besides the carrier survives a nonzero factor of the key positions.** -/
theorem KeysSep.mul_keyFactor {c : Fin m} (h : KeysSep key c pos B sO sI) :
    KeysSep key c pos (fun o i => keyFactor key φ (fun j => pos j (sO o) (sI i)) * B o i) sO sI := by
  intro j hj hjc o₁ i₁ o₂ i₂ o₃ i₃ o₄ i₄ h₁ h₂ h₃ h₄ hk h13 h24
  have e := h j hj hjc o₁ i₁ o₂ i₂ o₃ i₃ o₄ i₄ (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)
    (right_ne_zero_of_mul h₃) (right_ne_zero_of_mul h₄) hk h13 h24
  have hf : keyFactor key φ (fun k => pos k (sO o₁) (sI i₁)) * keyFactor key φ (fun k => pos k (sO o₄) (sI i₄)) =
      keyFactor key φ (fun k => pos k (sO o₂) (sI i₂)) * keyFactor key φ (fun k => pos k (sO o₃) (sI i₃)) := by
    unfold keyFactor
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs with hk'
    · simp only
      by_cases hkj : k = j
      · subst hkj
        rw [h13, h24, mul_comm]
      · rw [(hk k hk' hkj).1, (hk k hk' hkj).2]
    · rfl
  calc keyFactor key φ (fun k => pos k (sO o₁) (sI i₁)) * B o₁ i₁ *
        (keyFactor key φ (fun k => pos k (sO o₄) (sI i₄)) * B o₄ i₄) =
      (keyFactor key φ (fun k => pos k (sO o₁) (sI i₁)) * keyFactor key φ (fun k => pos k (sO o₄) (sI i₄))) *
        (B o₁ i₁ * B o₄ i₄) := by ring
    _ = (keyFactor key φ (fun k => pos k (sO o₂) (sI i₂)) * keyFactor key φ (fun k => pos k (sO o₃) (sI i₃))) *
        (B o₂ i₂ * B o₃ i₃) := by rw [hf, e]
    _ = _ := by ring

end KeyFactor

end SymPlGH.Evaluation.Ordinary.TypedRecord

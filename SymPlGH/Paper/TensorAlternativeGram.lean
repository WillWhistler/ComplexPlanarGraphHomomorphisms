module

public import SymPlGH.FiniteType.Pump

/-!
# The alternative for a set of tensors, with the hypothesis on the Gram matrix only

Theorem 26.5 of the paper, in the form its proof gives: the hypothesis that the norm matrix
`N_h` is a complex multiple of a matrix over the number field is not used. Only the Gram
matrix `G_h` (the second reading `readD` at each cap) is assumed to be realized over the field;
Lemma 26.4 asks it of `G_h` alone.

* `GramReadingsIn P m X`: the second reading of every nonzero cap of the chain has the
  property `P`.
* `flatReadings_or_pump_of_gram`: along one comparison, either both readings are flat over the
  roots of unity of the field at every cap, or some nonzero cap has a pump.
* `finite_rays_or_pump_of_gram`: **Theorem 26.5**: the members of `S` lie on at most
  `(1 + (2^(q^2) (1 + u)^(q^2))^w)^(q^(2w))` lines, or some comparison has a cap with a pump in
  `B Bᵗ` or `D ∘ D̄`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AlternativeGram

open SymPlGH SymPlGH.FiniteType
open scoped ComplexConjugate BigOperators Matrix

variable {C : Type} [Fintype C]

/-- The second reading (the Gram matrix `G_h`) of every nonzero cap of the chain has the
property `P`. -/
def GramReadingsIn (P : Matrix C C ℂ → Prop) : (m : ℕ) → Disk C m → Prop
  | 0, _ => True
  | m + 1, X => (diskNorm X ≠ 0 → P (readD X)) ∧ GramReadingsIn P m (capLast X)

/-- **Flat readings or a pump along one comparison**, with only the Gram readings realized over
the field. -/
theorem flatReadings_or_pump_of_gram {K : Type} [Field K] (ι : K →+* ℂ)
    (Ex : Set (Matrix C C K)) :
    ∀ (m : ℕ) (Y : Disk C m), GramReadingsIn (RealizedBy ι Ex) m Y →
      AtCaps (fun _ Z => S46Unaries Z) m Y →
      FlatReadings (complexRoots ι) m Y ∨ SomeCap PumpAt m Y
  | 0, _, _, _ => Or.inl trivial
  | m + 1, Y, ⟨hR, hRrest⟩, ⟨hU, hUrest⟩ => by
    classical
    rcases flatReadings_or_pump_of_gram ι Ex m (capLast Y) hRrest hUrest with hflat | hpump
    · by_cases hcur : diskNorm Y ≠ 0 ∧ PumpAt m Y
      · exact Or.inr (Or.inl hcur)
      · refine Or.inl ⟨fun hY => ?_, hflat⟩
        have hnp : ¬ (IsPump (gramB Y) ∨ IsPump (schurD Y)) := by
          intro h
          apply hcur
          refine ⟨hY, ?_⟩
          unfold PumpAt
          convert h
        push Not at hnp
        exact ratiosIn_of_noPump ι Ex Y (hU hY) (hR hY) hnp.1 hnp.2
    · exact Or.inr (Or.inr hpump)

/-- **Theorem 26.5 (the alternative, for a set of tensors).** Let `q` be the number of colours,
`w` the length of the words, `K` a number field with `u` roots of unity and `S` a set of
functions of `w` colours. Suppose that at every cap of every comparison of two members of `S`
the vectors of Lemma 26.4 are torsion and the Gram matrix `G_h` is a complex multiple of a
matrix with entries in `K`. Then the members of `S` lie on at most
`(1 + (2^(q^2) (1 + u)^(q^2))^w)^(q^(2w))` lines, or some comparison has a cap at which `B Bᵗ`
or `D ∘ D̄` is a pump. No hypothesis is made on the norm matrix `N_h`. -/
theorem finite_rays_or_pump_of_gram {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (Ex : Set (Matrix C C K)) {w : ℕ} (S : Set ((Fin w → C) → ℂ))
    (readings : ∀ F ∈ S, ∀ G ∈ S, GramReadingsIn (RealizedBy ι Ex) w (pairDisk F G))
    (unaries : ∀ F ∈ S, ∀ G ∈ S, AtCaps (fun _ Z => S46Unaries Z) w (pairDisk F G)) :
    ((projectiveRay ℂ '' S).Finite ∧
      (projectiveRay ℂ '' S).ncard ≤
        (1 + (2 ^ (Fintype.card C ^ 2) * (1 + (complexRoots ι).ncard) ^ (Fintype.card C ^ 2)) ^
          w) ^ ((Fintype.card C ^ w) ^ 2)) ∨
      ∃ F ∈ S, ∃ G ∈ S, SomeCap PumpAt w (pairDisk F G) := by
  by_cases hp : ∃ F ∈ S, ∃ G ∈ S, SomeCap PumpAt w (pairDisk F G)
  · exact Or.inr hp
  · push Not at hp
    left
    have hU : (complexRoots ι).Finite :=
      (SymPlGH.Problem.finite_roots_of_unity_in_number_field K).image ι
    apply finite_rays_of_flatReadings S (complexRoots ι) hU (complexRoots_isOfFinOrder ι)
    intro F hF G hG
    rcases flatReadings_or_pump_of_gram ι Ex w _ (readings F hF G hG) (unaries F hF G hG) with
      h | h
    · exact h
    · exact absurd h (hp F hF G hG)

end SymPlGH.Paper.AlternativeGram

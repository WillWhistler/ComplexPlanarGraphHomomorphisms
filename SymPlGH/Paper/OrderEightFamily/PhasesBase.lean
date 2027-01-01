module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.FamilyClasses
public import SymPlGH.Paper.OrderEightFamily.CasesAll
public import SymPlGH.Paper.OrderEightFamily.GroupTypeInvariance

/-!
# From the phases over a core to the statement

A recorded witness carries `D K D` to a representative of a rejected orbit, which has infinite
type, or of a class of the family, which is equivalent to a matrix of the family. So the check
over a core gives: every `D K D` of finite type is of group type or equivalent to a matrix of the
family.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The representatives of the five classes of the family. -/
def familyWords : List (List (ZMod 4)) :=
  [familyClass1Word, familyClass2Word, familyClass3Word, familyClass4Word, familyClass5Word]

theorem familyWords_equivalentHere :
    ∀ wd ∈ familyWords, ∃ e j k l, EquivalentHere (wordMatrix 8 wd) (family e j k l) := by
  simp only [familyWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨_, _, _, _, familyClass1_equivalentHere⟩, ⟨_, _, _, _, familyClass2_equivalentHere⟩,
    ⟨_, _, _, _, familyClass3_equivalentHere⟩, ⟨_, _, _, _, familyClass4_equivalentHere⟩,
    ⟨_, _, _, _, familyClass5_equivalentHere⟩⟩

/-- Each recorded representative is a rejected orbit or a class of the family. -/
def WordsKnown {n : ℕ} (W : List (Witness n)) : Prop :=
  ∀ w ∈ W, (n, w.word) ∈ rejectedOrbits ∨ (n = 8 ∧ w.word ∈ familyWords)

instance {n : ℕ} (W : List (Witness n)) : Decidable (WordsKnown W) := by
  unfold WordsKnown; infer_instance

theorem phases_of_diag {n : ℕ} [NeZero n] {Kx Kc : Fin n → Fin n → ZMod 4} (hK : Kc = Kx)
    {W : List (Witness n)}
    (hdiag : ∀ δ : Fin n → ZMod 4, δ 0 = 0 → FiniteType (ofExponents (dkdExponent Kx δ)) →
      IsOfGroupType (ofExponents (dkdExponent Kx δ)) ∨
        ∃ w ∈ W, EquivalentHere (ofExponents (dkdExponent Kx δ)) (wordMatrix n w.word))
    (hW : WordsKnown W) (δ : Fin n → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent Kc δ))) :
    IsOfGroupType (ofExponents (dkdExponent Kc δ)) ∨
      ∃ e j k l, EquivalentHere (ofExponents (dkdExponent Kc δ)) (family e j k l) := by
  subst hK
  rcases hdiag δ h0 hM with h | ⟨w, hw, heq⟩
  · exact Or.inl h
  · rcases hW w hw with hr | ⟨rfl, hf⟩
    · exact absurd ((heq.finiteType_iff).mp hM) (rejectedOrbits_not_finiteType _ hr)
    · obtain ⟨e, j, k, l, hfam⟩ := familyWords_equivalentHere _ hf
      exact Or.inr ⟨e, j, k, l, heq.trans hfam⟩

end SymPlGH.Paper.OrderEightFamily

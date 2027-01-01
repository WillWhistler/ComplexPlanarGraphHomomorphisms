module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuExactRightRosterTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57EncodedOdd
public import SymPlGH.Core.CaiFuMinimalParityFace

/-!
# Assemble the Cai–Fu hard direction on an arbitrary fixed language

The exact right roster retains all indexed tables. Select either a
mixed parity row or the common per-row fixed parity condition,
then transport the paid hard source to the original presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu

/-- If a table has no mixed support, one parity contains all its
nonzero entries, including the zero table and arity zero. -/
theorem caiFuFixedParity_of_not_mixedParitySupport
    {K : Type} [Zero K] {arity : ℕ} (table : (Fin arity → Fin 2) → K)
    (notMixed : ¬ MixedParitySupport table) :
    ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val → table word = 0 := by
  by_cases hasEntry : ∃ word, table word ≠ 0
  · obtain ⟨anchor, live⟩ := hasEntry
    let parity : Fin 2 := ⟨booleanHammingWeight anchor % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨parity, fun word wrong => ?_⟩
    by_contra present
    apply notMixed
    exact (mixedParitySupport_iff_weight_parities table).mpr ⟨word, anchor, present, live, wrong⟩
  · exact ⟨0, fun word _ => not_ne_iff.mp (fun live => hasEntry ⟨word, live⟩)⟩

/-- The exact-roster fixed-parity hardness theorem completes the
original-field hard direction given the mixed-parity branch. -/
theorem caiFuLiteralComplexFullEncodedHardDirection_of_mixed
    (P : Presentation 2)
    (mixedHard : ∀ (Q : Presentation 2),
      (∃ label : Fin (caiFuHadamardRightOnlyPresentation Q).palette.right.length,
        MixedParitySupport ((caiFuHadamardRightOnlyPresentation Q).palette.right.get label).table) →
      ¬ FixedLanguageProductType Q (languageOfList Q.palette.right) →
      ¬ Nonempty (FixedLanguageCaiFuComplexAffineData Q (languageOfList Q.palette.right)) →
      FixedLanguageRawPlanarIncidenceCSPTuringHard Q (languageOfList Q.palette.right)) :
    CaiFuLiteralComplexFullEncodedHardDirection P := by
  intro language outside
  let Q := caiFuExactRightRosterPresentation P language
  have roster : languageOfList Q.palette.right = language := caiFuExactRightRoster_language_eq P language
  have noClass : ¬ FixedLanguageCaiFuLiteralComplexCheckedEasyClass Q (languageOfList Q.palette.right) := by
    rw [roster]
    exact fun inside => outside ((caiFuExactRightRoster_literalComplexEasyClass_iff P language).mp inside)
  have noProduct : ¬ FixedLanguageProductType Q (languageOfList Q.palette.right) :=
    fun yes => noClass (Or.inl yes)
  have noAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData Q (languageOfList Q.palette.right)) :=
    fun yes => noClass (Or.inr (Or.inl yes))
  have noMatchgate : ¬ FixedLanguageCaiFuH2MChartClass Q (languageOfList Q.palette.right) :=
    fun yes => noClass (Or.inr (Or.inr yes))
  let H := caiFuHadamardRightOnlyPresentation Q
  have hard : FixedLanguageRawPlanarIncidenceCSPTuringHard Q (languageOfList Q.palette.right) := by
    by_cases hasMixed : ∃ label : Fin H.palette.right.length,
        MixedParitySupport (H.palette.right.get label).table
    · exact mixedHard Q hasMixed noProduct noAffine
    · have fixedParity (label : Fin H.palette.right.length) :
          ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val →
            (H.palette.right.get label).table word = 0 :=
        caiFuFixedParity_of_not_mixedParitySupport _ (fun bad => hasMixed ⟨label, bad⟩)
      exact caiFuTheorem57_namedParity_rawIncidenceHard Q fixedParity noMatchgate noAffine
  rw [roster] at hard
  exact caiFuExactRightRoster_hard_to_original P language hard

end SymPlGH.Bridge

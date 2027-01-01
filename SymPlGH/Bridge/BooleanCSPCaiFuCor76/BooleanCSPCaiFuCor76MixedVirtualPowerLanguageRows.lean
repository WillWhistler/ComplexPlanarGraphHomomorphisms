module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerRecovery
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedSourceQuery

/-!
# Literal source and target tables for the mixed power printer

The temporary virtual language has the old right list followed by
the five Corollary 7.6 signatures. Its first appended row is the
temporary ternary; the four remaining rows are normalized unaries.
The output list has the old right language followed by the ternary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

/-- The appended temporary signature list has exactly five labels,
regardless of the original language size. -/
theorem caiFuCor76MixedVirtual_rightLength
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) :
    (caiFuCor76MixedVirtualPresentation P table ω).palette.right.length =
      P.palette.right.length + 5 := by
  simp [caiFuCor76MixedVirtualPresentation,
    Presentation.extend, Palette.extend,
    weightedLanguageSignatureList,
    caiFuCor76TargetLanguage]

/-- Exhaustive fixed-language label split: original F, appended f,
or one of the four projective unary menu rows. -/
theorem caiFuCor76MixedVirtual_label_cases
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (label : Fin
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right.length) :
    (∃ old : Fin P.palette.right.length, label.val = old.val) ∨
      label.val = P.palette.right.length ∨
      ∃ choice : Fin 4,
        label.val = P.palette.right.length + choice.val + 1 := by
  have hlt : label.val < P.palette.right.length + 5 := by
    simpa only [caiFuCor76MixedVirtual_rightLength] using label.isLt
  by_cases hold : label.val < P.palette.right.length
  · exact Or.inl ⟨⟨label.val, hold⟩, rfl⟩
  by_cases hf : label.val = P.palette.right.length
  · exact Or.inr (Or.inl hf)
  · have hchoice : label.val - P.palette.right.length - 1 < 4 := by
      omega
    refine Or.inr (Or.inr
      ⟨⟨label.val - P.palette.right.length - 1, hchoice⟩, ?_⟩)
    change label.val = P.palette.right.length +
      (label.val - P.palette.right.length - 1) + 1
    omega

/-- A virtual menu label has the literal shifted numeric index. -/
@[simp] theorem caiFuCor76MixedVirtualEmbedding_label_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (index : Fin (caiFuCor76TargetLanguage table ω).signatureCount) :
    ((caiFuCor76MixedVirtualEmbedding P table ω).label index).val =
      P.palette.right.length + index.val := rfl

/-- The same original `F` rows remain literal in the final mixed
language, before the single temporary ternary label. -/
theorem caiFuCor76MixedPowerTarget_original_get
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (index : Fin P.palette.right.length) :
    (P.palette.right ++ [caiFuActualTernarySignature table]).get
      ⟨index.val, by simp⟩ =
        P.palette.right.get index := by
  simp [List.get_eq_getElem,
    List.getElem_append_left index.isLt]

/-- Each of the four virtual unary menu labels has arity one. -/
theorem caiFuCor76MixedVirtual_unary_arity
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (choice : Fin 4) :
    (languageOfList
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right).arity
        ((caiFuCor76MixedVirtualEmbedding P table ω).label
          choice.succ) = 1 := by
  exact (caiFuCor76MixedVirtualEmbedding P table ω).arity_eq
    choice.succ

/-- The original named unary has arity one in the output mixed
language, at its unchanged original numeric label. -/
theorem caiFuCor76MixedPowerTarget_namedUnary_arity
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    (caiFuCor76MixedLanguage P table).arity
      ⟨right.label.val, by
        simp [caiFuCor76MixedLanguage,
          caiFuCor710NamedAmbientLanguage, languageOfList]
        ⟩ = 1 := by
  change ((P.palette.right ++
    [caiFuActualTernarySignature table]).get
      ⟨right.label.val, _⟩).arity = 1
  rw [caiFuCor76MixedPowerTarget_original_get P table right.label]
  exact right.arityEq

/-- A temporary source unary label is exactly one of the four
appended menu rows and therefore has ordered arity one. -/
theorem caiFuCor76MixedVirtual_arity_one_of_gt
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (label : Fin
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right.length)
    (hgt : P.palette.right.length < label.val) :
    (languageOfList
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right).arity
        label = 1 := by
  rcases caiFuCor76MixedVirtual_label_cases P table ω label with
    ⟨old, hold⟩ | hf | ⟨choice, hchoice⟩
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · have hval :
        ((caiFuCor76MixedVirtualEmbedding P table ω).label
          choice.succ).val =
        P.palette.right.length + choice.val + 1 := by
      have h := caiFuCor76MixedVirtualEmbedding_label_val
        P table ω choice.succ
      simp only [Fin.val_succ] at h
      omega
    have hidx : label =
        (caiFuCor76MixedVirtualEmbedding P table ω).label
          choice.succ := Fin.ext (hchoice.trans hval.symm)
    exact (congrArg
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right).arity
      hidx).trans
        (caiFuCor76MixedVirtual_unary_arity P table ω choice)

/-- Every source label at or before the temporary ternary denotes
the same literal signature in the output mixed language. -/
theorem caiFuCor76MixedVirtual_get_target_of_le
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (label : Fin
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right.length)
    (hle : label.val ≤ P.palette.right.length) :
    (caiFuCor76MixedVirtualPresentation P table ω).palette.right.get
        label =
      (P.palette.right ++ [caiFuActualTernarySignature table]).get
        ⟨label.val, by
          simp
          omega⟩ := by
  by_cases hold : label.val < P.palette.right.length
  · change (P.palette.right ++
      weightedLanguageSignatureList
        (caiFuCor76TargetLanguage table ω)).get
          ⟨label.val, _⟩ =
      (P.palette.right ++ [caiFuActualTernarySignature table]).get
        ⟨label.val, _⟩
    simp [List.get_eq_getElem,
      List.getElem_append_left hold]
  · have heq : label.val = P.palette.right.length := by omega
    change (P.palette.right ++
      weightedLanguageSignatureList
        (caiFuCor76TargetLanguage table ω)).get
          ⟨label.val, _⟩ =
      (P.palette.right ++ [caiFuActualTernarySignature table]).get
        ⟨label.val, _⟩
    simp [heq, List.get_eq_getElem,
      List.getElem_append_right,
      weightedLanguageSignatureList,
      caiFuCor76TargetLanguage,
      caiFuActualTernarySignature]
    rfl

/-- In particular, old original rows and temporary ternary rows
retain their exact ordered arities. -/
theorem caiFuCor76MixedVirtual_arity_target_of_le
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (label : Fin
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right.length)
    (hle : label.val ≤ P.palette.right.length) :
    (languageOfList
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right).arity
        label =
      (caiFuCor76MixedLanguage P table).arity
        ⟨label.val, by
          simp [caiFuCor76MixedLanguage,
            caiFuCor710NamedAmbientLanguage, languageOfList]
          omega⟩ := by
  exact congrArg Statement.Signature.arity
    (caiFuCor76MixedVirtual_get_target_of_le
      P table ω label hle)

end SymPlGH.Bridge

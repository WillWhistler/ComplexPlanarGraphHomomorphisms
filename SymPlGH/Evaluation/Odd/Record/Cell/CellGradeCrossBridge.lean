module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realization of the word of the total-zero lifts and the realization of the grade word (Section 15)

Lemma 15.16 (the realization of the words of the lifts), Lemma 15.17 (the
codes of the cell live on the word of the total-zero lifts).

* `appendInv_nil`, `appendInv_eqToHom_right`, `appendInv_eqToHom`: the comparisons of words with the empty word and
  along equal lists;
* `powIncl_two_eq`, `tensor_rincl_eq`: the realization of the square of a probe through its power, and of products;
* `codeLiftIncl_rincl`, `gradeLiftIncl_rincl`: **the inclusion of the word of the two total-zero lifts into the
  squares of the probes followed by the realization of the word of the squares in the alphabet of the cell is the
  realization of the lift word in the alphabet of the lifts**, up to the coherence of the realization words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}


/-! ### The comparisons of the words with the empty word -/

section Append

variable {act : ActualClass dg} (D : ChainData dg act)

/-- **The comparison of a word with the empty word is the right unitor**, followed by the coherence of the word with
its concatenation with the empty word. -/
theorem appendInv_nil : ∀ T : List Bool,
    D.appendInv T [] = (ρ_ (D.wordObj T)).hom ≫ eqToHom (congrArg D.wordObj (List.append_nil T).symm)
  | [] => by
    change (λ_ (𝟙_ 𝒞)).hom = (ρ_ (𝟙_ 𝒞)).hom ≫ eqToHom rfl
    rw [eqToHom_refl, Category.comp_id, MonoidalCategory.unitors_equal]
  | b :: T => by
    change (α_ (D.letter b) (D.wordObj T) (𝟙_ 𝒞)).hom ≫ (D.letter b ◁ D.appendInv T []) = _
    rw [appendInv_nil T, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
      ← Category.assoc, ← MonoidalCategory.rightUnitor_tensor_hom]
    rfl

/-- The comparison of a word with a word equal to a list, carried along the equality. -/
theorem appendInv_eqToHom_right (T : List Bool) {T₁ T₂ : List Bool} (h : T₁ = T₂) :
    (D.wordObj T ◁ eqToHom (congrArg D.wordObj h)) ≫ D.appendInv T T₂ =
      D.appendInv T T₁ ≫ eqToHom (congrArg (fun t => D.wordObj (T ++ t)) h) := by
  subst h
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The comparison of two words equal to lists, carried along the equalities. -/
theorem appendInv_eqToHom {T₁ T₂ T₁' T₂' : List Bool} (h : T₁ = T₂) (h' : T₁' = T₂') :
    (eqToHom (congrArg D.wordObj h) ⊗ₘ eqToHom (congrArg D.wordObj h')) ≫ D.appendInv T₂ T₂' =
      D.appendInv T₁ T₁' ≫ eqToHom (congrArg₂ (fun t t' => D.wordObj (t ++ t')) h h') := by
  subst h
  subst h'
  simp only [eqToHom_refl, MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- **The realization of the square of a probe through its total-zero lift** (the coherence of the power of the
probe with the square): the inclusion of the lift followed by the right unitor and the realization of the square is
the inclusion of the lift followed by the realization of the power, up to the coherence of the words. -/
theorem powIncl_two_eq {P R : 𝒞} {T : List Bool} (ι : P ⟶ D.wordObj T) (i : R ⟶ P ⊗ (P ⊗ 𝟙_ 𝒞)) :
    (i ≫ (P ◁ (ρ_ P).hom)) ≫ ((ι ⊗ₘ ι) ≫ D.appendInv T T) =
      (i ≫ ((ι ⊗ₘ ((ι ⊗ₘ 𝟙 (𝟙_ 𝒞)) ≫ D.appendInv T [])) ≫ D.appendInv T (T ++ []))) ≫
        eqToHom (congrArg D.wordObj (congrArg (fun t => T ++ t) (List.append_nil T))) := by
  have e := appendInv_eqToHom_right D T (List.append_nil T).symm
  have t : ι ⊗ₘ ((ρ_ P).hom ≫ ι ≫ eqToHom (congrArg D.wordObj (List.append_nil T).symm)) =
      (P ◁ (ρ_ P).hom) ≫ (ι ⊗ₘ ι) ≫ (D.wordObj T ◁ eqToHom (congrArg D.wordObj (List.append_nil T).symm)) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id]
  rw [appendInv_nil, MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality_assoc, t]
  simp only [Category.assoc, reassoc_of% e, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **The realization of a product of two words through realizations up to coherence** is the realization of the
product, up to the coherence of the concatenated words. -/
theorem tensor_rincl_eq {A₁ A₂ B₁ B₂ : 𝒞} {T₁ T₂ T₁' T₂' : List Bool} (f₁ : A₁ ⟶ B₁) (g₁ : B₁ ⟶ D.wordObj T₁)
    (r₁ : A₁ ⟶ D.wordObj T₁') (h₁ : T₁' = T₁) (e₁ : f₁ ≫ g₁ = r₁ ≫ eqToHom (congrArg D.wordObj h₁))
    (f₂ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ D.wordObj T₂) (r₂ : A₂ ⟶ D.wordObj T₂') (h₂ : T₂' = T₂)
    (e₂ : f₂ ≫ g₂ = r₂ ≫ eqToHom (congrArg D.wordObj h₂)) :
    (f₁ ⊗ₘ f₂) ≫ ((g₁ ⊗ₘ g₂) ≫ D.appendInv T₁ T₂) =
      ((r₁ ⊗ₘ r₂) ≫ D.appendInv T₁' T₂') ≫ eqToHom (congrArg₂ (fun t t' => D.wordObj (t ++ t')) h₁ h₂) := by
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, e₁, e₂, ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, appendInv_eqToHom D h₁ h₂]
  simp only [Category.assoc]

end Append

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.AlphY Notation.UReal

/-! ### The word of the total-zero lifts and its realization -/

/-- **The word of the total-zero lifts of the two probes** over the alphabet of the lifts. -/
abbrev gradeLiftWord : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ (Bool ⊕ Bool))) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inr (Sum.inr true))) ⊗
    FreeMonoidalCategory.of (Sum.inr (Sum.inr (Sum.inr false)))

/-- The realization list of the square of a probe is its realization list concatenated with itself. -/
theorem pw_two (T : List Bool) : Detectors.Alpha.pw T 2 = T ++ T :=
  congrArg (fun t => T ++ t) (List.append_nil T)

/-- **The realization of the total-zero lift of a probe is its inclusion into the square of the probe followed by the
realization of the square** in the alphabet of the cell, up to the coherence of the realization words. -/
theorem codeLiftIncl_rincl (k : Bool) :
    Y.codeLiftIncl k ≫ (AlphY).rincl (FreeMonoidalCategory.of (Sum.inr (Sum.inl k)) ⊗
        FreeMonoidalCategory.of (Sum.inr (Sum.inl k))) =
      (Y.cellCodeAlphabet).rincl (FreeMonoidalCategory.of (Sum.inr (Sum.inr (Sum.inr k)))) ≫
        eqToHom (congrArg (ExtCY).wordObj (pw_two ((UReal) k).toReal.word)) :=
  powIncl_two_eq (ExtCY) ((UReal) k).toReal.incl (Y.codeLifts (.inr k)).incl

/-- **The inclusion of the lift word into the squares of the probes followed by the realization of the word of the
squares is the realization of the lift word** (Section 15), up to the coherence of the realization words. -/
theorem gradeLiftIncl_rincl :
    Y.gradeLiftIncl ≫ (AlphY).rincl Y.gradeWord =
      (Y.cellCodeAlphabet).rincl gradeLiftWord ≫
        eqToHom (congrArg₂ (fun t t' => (ExtCY).wordObj (t ++ t')) (pw_two ((UReal) true).toReal.word)
          (pw_two ((UReal) false).toReal.word)) :=
  tensor_rincl_eq (ExtCY) _ _ _ (pw_two ((UReal) true).toReal.word) (Y.codeLiftIncl_rincl true) _ _ _
    (pw_two ((UReal) false).toReal.word) (Y.codeLiftIncl_rincl false)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

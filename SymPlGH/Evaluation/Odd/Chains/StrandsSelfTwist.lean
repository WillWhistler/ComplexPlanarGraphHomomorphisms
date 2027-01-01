module

public import SymPlGH.Evaluation.Odd.Fine.CutCornerBraided

/-!
# The self-passage of the twisted host followed by the twist (Lemmas 15.16 and 15.17 and Section 15)

Lemma 15.16 (the double passages of the lifts are trivial), Section 15
(the twisted host), Section 15 (the passage of the host is the cable of the strands), Lemma 15.17.

For two strands `a`, `b` with passages through each other and themselves, the passage of the host `a ⊗ b` through
itself followed by the twist (the passage of `b` through `a` in the middle) is the twist followed by the self-passages
of `a` and of `b`, when the passage of `a` through `b` followed by that of `b` through `a` is the identity
(`selfCable_twist`). So the braided-opposite product of the twisted host is the twist followed by the braided-opposite
products of the two strands (`StrandPassages.hostPass_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine

universe v u

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a b : C}

/-- **The self-passage of a pair followed by the twist is the twist followed by the self-passages of the factors**:
for passages `caa`, `cab`, `cba`, `cbb` of `a` and `b` through `a` and `b` with `cab ≫ cba = 1`, the cable of the
passages of `a ⊗ b` through `a ⊗ b` (`b` first) followed by the twist by `cba` is the twist by `cba` followed by
`caa ⊗ cbb`. -/
theorem selfCable_twist (caa : a ⊗ a ⟶ a ⊗ a) (cab : a ⊗ b ⟶ b ⊗ a) (cba : b ⊗ a ⟶ a ⊗ b) (cbb : b ⊗ b ⟶ b ⊗ b)
    (hsym : cab ≫ cba = 𝟙 _) :
    ((α_ _ _ _).hom ≫ a ◁ ((α_ _ _ _).inv ≫ cba ▷ b ≫ (α_ _ _ _).hom ≫ a ◁ cbb ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv ≫ ((α_ _ _ _).inv ≫ caa ▷ b ≫ (α_ _ _ _).hom ≫ a ◁ cab ≫ (α_ _ _ _).inv) ▷ b ≫
        (α_ _ _ _).hom) ≫ SymPlGH.Evaluation.Odd.Fine.twist a b cba =
      SymPlGH.Evaluation.Odd.Fine.twist a b cba ≫ (caa ⊗ₘ cbb) := by
  have hx : (a ⊗ a) ◁ cbb ≫ caa ▷ (b ⊗ b) = caa ⊗ₘ cbb := (MonoidalCategory.tensorHom_def' caa cbb).symm
  unfold SymPlGH.Evaluation.Odd.Fine.twist
  calc _ = (α_ _ _ _).hom ≫ a ◁ (α_ _ _ _).inv ≫ a ◁ (cba ▷ b) ≫ a ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (((a ⊗ a) ◁ cbb ≫ caa ▷ (b ⊗ b)) ≫ (α_ _ _ _).hom ≫ a ◁ (α_ _ _ _).inv ≫
          a ◁ ((cab ≫ cba) ▷ b) ≫ a ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) := by
        simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = _ := by
        rw [hx, hsym]
        simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
        monoidal

end Generic

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {A : Bool → FrobeniusAlgebra d} (S : StrandPassages A)

/-- **The passage of the pair of strands through itself followed by the native twist is the native twist followed
by the self-passages of the two strands** (Lemmas 15.16 and 15.17 and Section 15), when the passage of the strand
`true` through the strand `false` followed by the passage back is the identity. -/
theorem StrandPassages.hostPass_twist (hs : S.pass true (A false).obj ≫ S.pass false (A true).obj = 𝟙 _) :
    (DetectorPassage.cable (S.X true) (S.X false)).pass ((A true).obj ⊗ (A false).obj) ≫
        SymPlGH.Evaluation.Odd.Fine.twist (A true).obj (A false).obj S.nativeTwist =
      SymPlGH.Evaluation.Odd.Fine.twist (A true).obj (A false).obj S.nativeTwist ≫
        (S.pass true (A true).obj ⊗ₘ S.pass false (A false).obj) := by
  have h := selfCable_twist (S.pass true (A true).obj) (S.pass true (A false).obj) (S.pass false (A true).obj)
    (S.pass false (A false).obj) hs
  have ht := S.tensor true (A true).obj (A false).obj
  have hf := S.tensor false (A true).obj (A false).obj
  change ((α_ _ _ _).hom ≫ (A true).obj ◁ S.pass false ((A true).obj ⊗ (A false).obj) ≫ (α_ _ _ _).inv ≫
      S.pass true ((A true).obj ⊗ (A false).obj) ▷ (A false).obj ≫ (α_ _ _ _).hom) ≫ _ = _
  rw [ht, hf]
  exact h

end Strands

end SymPlGH.Evaluation.Odd.Chains

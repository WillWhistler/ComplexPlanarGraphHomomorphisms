module

public import SymPlGH.Evaluation.Odd.Chains.WordsCableTransport
public import SymPlGH.Evaluation.Odd.Chains.BimTwistWords

/-!
# Twisted unitaries of words carried along equal readings (Section 15)

Lemma 13.27 (the twisted unitaries of the words in `W`, `Wᵛ`), Section 15 (the words of
`W`, `Wᵛ` read as bimodules).

For two chain data whose letters have equal readings and agreeing twisted unitaries, the twisted unitaries of every
word agree (`BimCat.wordTwist_heq`). Two maps carried into each other by the twisted unitaries of their sources and
targets stay carried along equal readings of the objects (`BimCat.carried_iff_of_homTr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

/-- Twisted unitaries agreeing along equal objects have agreeing tensor products. -/
theorem TwistIso.tensor_heq {X₁ X₂ Y₁ Y₂ : BimCat F} (hX : X₁ = X₂) (hY : Y₁ = Y₂) {u₁ : TwistIso a X₁ X₁}
    {u₂ : TwistIso a X₂ X₂} {v₁ : TwistIso a Y₁ Y₁} {v₂ : TwistIso a Y₂ Y₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) :
    HEq (u₁.tensor v₁) (u₂.tensor v₂) := by
  subst hX hY
  cases hu
  cases hv
  rfl

/-- **Maps carried by twisted unitaries stay carried along equal objects**: for maps agreeing along equalities of
their sources and targets and twisted unitaries agreeing along the same equalities, `v f = f' u` on one side if and
only if on the other. -/
theorem carried_iff_of_homTr {X₁ X₂ Y₁ Y₂ : BimCat F} (hX : X₁ = X₂) (hY : Y₁ = Y₂) {u₁ : TwistIso a X₁ X₁}
    {u₂ : TwistIso a X₂ X₂} {v₁ : TwistIso a Y₁ Y₁} {v₂ : TwistIso a Y₂ Y₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
    {f₁ f₁' : X₁ ⟶ Y₁} {f₂ f₂' : X₂ ⟶ Y₂} (h : HomTr hX hY f₁ f₂) (h' : HomTr hX hY f₁' f₂') :
    v₁.U * mat f₁ = mat f₁' * u₁.U ↔ v₂.U * mat f₂ = mat f₂' * u₂.U := by
  subst hX hY
  cases hu
  cases hv
  rw [HomTr.eq h, HomTr.eq h']

variable {L₁ L₂ : Type} {read₁ : L₁ → BimCat F} {read₂ : L₂ → BimCat F}
  {act₁ : ActualClass (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F)))}
  {act₂ : ActualClass (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F)))}
  (D₁ : ChainData (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F))) act₁)
  (D₂ : ChainData (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))) act₂)
  (hL : ∀ b, SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b) =
    SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b))
  (uL₁ : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b))
    (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b)))
  (uL₂ : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b))
    (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b)))

include hL in
/-- **The twisted unitaries of the words of two chain data agree** when those of their letters do. -/
theorem wordTwist_heq (hu : ∀ b, HEq (uL₁ b) (uL₂ b)) :
    ∀ T : List Bool, HEq (wordTwist D₁ D₁ uL₁ T) (wordTwist D₂ D₂ uL₂ T)
  | [] => HEq.rfl
  | b :: T => TwistIso.tensor_heq (hL b) (wordReal_eq D₁ D₂ hL T) (hu b) (wordTwist_heq hu T)

end BimCat

end SymPlGH.Evaluation.Odd.Chains

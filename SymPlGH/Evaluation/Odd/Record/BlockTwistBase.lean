module

public import SymPlGH.Evaluation.Odd.Record.HostOPairing
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twisted mirror of the projection of two blocks at the base (Lemmas 15.16 and 15.17)

Lemma 15.16 (the twisted vacuum `C_0 = D_0 ⊗_τ A_0`), Lemma 15.17.

For a host of two blocks `[d, dᵛ, d, dᵛ]` with projections `E_t` and `E_f` that are their own mates for the nested
pairing of a block, the nested pairing of the host turns the projection `E_t ⊗ E_f` into `E_f ⊗ E_t`. So for a map `θ`
of the host with `θ (E_f ⊗ E_t) = θ = (E_t ⊗ E_f) θ`, the adjoint of the bend of `E_t ⊗ E_f` followed by `θ` is `θ`
followed by `E_t ⊗ E_f` (`RecordDatum.OPairing.hbase_of_blocks`): the identity at the base of the twisted mirror of the
projection (`RecordVacua.mateAdjoint_rE_twist_of_base`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace OPairing

variable {d : Fin R.letters}

/-- **A projection whose cap form is symmetric is its own mirror**: `(e ▷ X) ≫ ε = (X ◁ e) ≫ ε` and `e† = e` give
`mateAdjoint e = e`. -/
theorem mateAdjoint_self_of_capForm {X : WordCat laws} (pX : ExactPairing X X) (e : X ⟶ X)
    (hea : (wordDagger laws).adjoint e = e) (h : e ▷ X ≫ pX.evaluation' = X ◁ e ≫ pX.evaluation') :
    mateAdjoint (wordDagger laws) pX pX e = e := by
  unfold mateAdjoint
  rw [← (@eq_rightAdjointMate_of_evaluation_hom (WordCat laws) _ _ X X (@HasRightDual.mk _ _ _ X X pX)
    (@HasRightDual.mk _ _ _ X X pX) e e h), hea]

open scoped Notation.n

/-- **The nested pairing of a host of four pairs is the nested pairing of its two blocks.** -/
theorem eight_eq_blocks (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) :
    ((P₁ ⊠ P₂) ⊠ ((P₁ ⊠ P₂) ⊠ ((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂))) :) =
      (((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂)) ⊠ ((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂)) :) := by
  refine exactPairing_ext_of_coevaluation ?_
  refine (?_ : _ = (((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂)) ⊠ ((P₁ ⊠ P₂) ⊠ (P₁ ⊠ P₂))).coevaluation' ⊗≫ 𝟙 _).trans ?_
  · simp only [tensor_coevaluation_eq]
    monoidal
  · word_glue
    exact Category.comp_id _

/-- **The twisted mirror of the projection of two blocks at the base** (Lemmas 15.16 and 15.17). -/
theorem hbase_of_blocks (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d])
    {Et Ef : R.OMap [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d]} (hEt : R.OBimod laws Et)
    (hEf : R.OBimod laws Ef) (hat : oadj laws Et = Et) (haf : oadj laws Ef = Ef)
    (hct : ocomp laws (block O₁ O₂).cap (otensor laws Et (oid laws _)) =
      ocomp laws (block O₁ O₂).cap (otensor laws (oid laws _) Et))
    (hcf : ocomp laws (block O₁ O₂).cap (otensor laws Ef (oid laws _)) =
      ocomp laws (block O₁ O₂).cap (otensor laws (oid laws _) Ef))
    {θ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])} (hθ : R.OBimod laws θ₀)
    (h1 : ocomp laws θ₀ (otensor laws Ef Et) = θ₀) (h2 : ocomp laws (otensor laws Et Ef) θ₀ = θ₀) :
    ocomp laws θ₀ (oadj laws (obend (host O₁ O₂ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) rfl)
      (host O₁ O₂ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) rfl) (otensor laws Et Ef))) =
      ocomp laws (otensor laws Et Ef) θ₀ := by
  have hT := obimod_otensor hEt hEf
  have hM := obimod_oadj laws (obimod_obend (host O₁ O₂ _ rfl) (host O₁ O₂ _ rfl) hT)
  have mb : ∀ {e : R.OMap [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d]}, R.OBimod laws e →
      oadj laws e = e → ocomp laws (block O₁ O₂).cap (otensor laws e (oid laws _)) =
        ocomp laws (block O₁ O₂).cap (otensor laws (oid laws _) e) →
      mateAdjoint (wordDagger laws) (block O₁ O₂).P (block O₁ O₂).P (wordRd laws e) = wordRd laws e := by
    intro e he hea hc
    refine mateAdjoint_self_of_capForm _ _ (by rw [← wordRd_oadj laws he, hea]) ?_
    have k := congrArg (wordRd laws) hc
    rw [wordRd_ocomp laws (obimod_otensor he (obimod_oid laws _)) (block O₁ O₂).obimod_cap,
      wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) he) (block O₁ O₂).obimod_cap,
      wordRd_otensor laws he (obimod_oid laws _), wordRd_otensor laws (obimod_oid laws _) he, wordRd_oid,
      ← (block O₁ O₂).hcap, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at k
    exact k
  have hmate : wordRd laws (oadj laws (obend (host O₁ O₂ _ rfl) (host O₁ O₂ _ rfl) (otensor laws Et Ef))) =
      wordRd laws (otensor laws Ef Et) := by
    rw [← mateAdjoint_wordRd _ _ hT]
    have hP : (host O₁ O₂ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) rfl).P =
        @ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ (block O₁ O₂).P (block O₁ O₂).P :=
      (exactPairingCongr_eqToIso_self _ _ _).trans (eight_eq_blocks O₁.P O₂.P)
    rw [hP, wordRd_otensor laws hEt hEf, mateAdjoint_tensorHom, mb hEf haf hcf, mb hEt hat hct,
      wordRd_otensor laws hEf hEt]
  refine wordRd_injective laws (obimod_ocomp hθ hM) (obimod_ocomp hT hθ) ?_
  rw [wordRd_ocomp laws hM hθ, hmate, ← wordRd_ocomp laws (obimod_otensor hEf hEt) hθ, h1,
    wordRd_ocomp laws hθ hT, ← wordRd_ocomp laws hθ hT, h2]

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedActMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceLetterMirror
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The mirror of the whole turned actions on the letters from the mirror of the turned block actions
(Lemmas 15.17 and 15.18)

Lemmas 15.17 and 15.18.

The whole turned right action on `dᵛ` is `ξ ((dᵛ ◁ E) ≫ T^∨)`, with `E` the projection of the vacuum and `T^∨` the
turned right action of the second block after that of the first beside the second block; the whole turned left
action on `d` is `ξ ((E ▷ d) ≫ T)`, with `T` the turned left action of the first block after that of the second. The
nested pairing of the host pairs the first block with the second one, so the adjoint of the mate reverses the blocks:
when the adjoint of the mate of the turned right action of each block is the turned left action of the other block
(`RecordVacua.TurnBlockMirror`), the projection of the vacuum is its own mirror and `ξ` is real, the whole turned
actions are mirrors of each other (`RecordVacua.wholeLetterMirror_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_comp)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Mirror

variable {d : Fin R.letters}
  {P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩} {P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩}

open scoped Notation.𝔻_𝔼 Notation.𝔹 Notation.n

set_option hygiene false in
local notation "pZ" => (P₁ ⊠ P₂)

set_option hygiene false in
local notation "pB" => (pZ ⊠ pZ)

set_option hygiene false in
local notation "pW" => (pZ ⊠ (pZ ⊠ (pZ ⊠ pZ)))

/-- **The mirror of two turned actions beside a block**: the adjoint of the mate of `(T^∨_1 ▷ B) ≫ T^∨_2` is
`(B ◁ T_1) ≫ T_2` when the adjoints of the mates of `T^∨_1`, `T^∨_2` are `T_1`, `T_2`. -/
theorem turnedPair_mirror (T1 T2 : 𝔼 ⊗ 𝔹 ⟶ 𝔼) (S1 S2 : 𝔹 ⊗ 𝔻 ⟶ 𝔻)
    (m1 : mateAdjoint (wordDagger laws) (P₂ ⊠ pB) P₂ T1 = S1)
    (m2 : mateAdjoint (wordDagger laws) (P₂ ⊠ pB) P₂ T2 = S2) :
    mateAdjoint (wordDagger laws) ((P₂ ⊠ pB) ⊠ pB) P₂ ((T1 ⊗ₘ 𝟙 𝔹) ≫ T2) = (𝟙 𝔹 ⊗ₘ S1) ≫ S2 := by
  rw [mateAdjoint_comp (wordDagger laws) ((P₂ ⊠ pB) ⊠ pB) (P₂ ⊠ pB) P₂,
    mateAdjoint_tensorHom (wordDagger laws) (P₂ ⊠ pB) pB P₂ pB]
  erw [mateAdjoint_id (wordDagger laws) pB]
  rw [m1, m2]
  rfl

/-- **The mirror of two turned actions beside a block, read on the host word of two blocks.** -/
theorem turnedSide_mirror_concrete {Ft Ff : R.OMap ([R.dual d] ++ [d, R.dual d, d, R.dual d]) [R.dual d]}
    {Gt Gf : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) [d]} (hFt : R.OBimod laws Ft) (hFf : R.OBimod laws Ff)
    (hGt : R.OBimod laws Gt) (hGf : R.OBimod laws Gf)
    (mt : mateAdjoint (wordDagger laws) (P₂ ⊠ pB) P₂ (wordRd laws Ft : 𝔼 ⊗ 𝔹 ⟶ 𝔼) = (wordRd laws Gf : 𝔹 ⊗ 𝔻 ⟶ 𝔻))
    (mf : mateAdjoint (wordDagger laws) (P₂ ⊠ pB) P₂ (wordRd laws Ff : 𝔼 ⊗ 𝔹 ⟶ 𝔼) = (wordRd laws Gt : 𝔹 ⊗ 𝔻 ⟶ 𝔻)) :
    mateAdjoint (wordDagger laws) (P₂ ⊠ pW) P₂
      (wordRd laws (ocomp laws Ff (otensor laws Ft (oid laws [d, R.dual d, d, R.dual d])) :
        R.OMap (([R.dual d] ++ [d, R.dual d, d, R.dual d]) ++ [d, R.dual d, d, R.dual d]) [R.dual d])) =
      wordRd laws (ocomp laws Gt (otensor laws (oid laws [d, R.dual d, d, R.dual d]) Gf) :
        R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d]) := by
  have hW : (pW :) = (pB ⊠ pB :) := by
    refine exactPairing_ext_of_coevaluation ?_
    refine (?_ : _ = (pB ⊠ pB).coevaluation' ⊗≫ 𝟙 _).trans ?_
    · simp only [tensor_coevaluation_eq]
      monoidal
    · word_glue
      exact Category.comp_id _
  have hA : (P₂ ⊠ (pB ⊠ pB) :) = ((P₂ ⊠ pB) ⊠ pB :) := by
    refine exactPairing_ext_of_coevaluation ?_
    refine (?_ : _ = ((P₂ ⊠ pB) ⊠ pB).coevaluation' ⊗≫ 𝟙 _).trans ?_
    · simp only [tensor_coevaluation_eq]
      monoidal
    · word_glue
      exact Category.comp_id _
  have eL : (wordRd laws (ocomp laws Ff (otensor laws Ft (oid laws [d, R.dual d, d, R.dual d]))) :
      (𝔼 ⊗ 𝔹) ⊗ 𝔹 ⟶ 𝔼) = ((wordRd laws Ft : 𝔼 ⊗ 𝔹 ⟶ 𝔼) ⊗ₘ 𝟙 𝔹) ≫ (wordRd laws Ff : 𝔼 ⊗ 𝔹 ⟶ 𝔼) := by
    rw [wordRd_ocomp laws (obimod_otensor hFt (obimod_oid laws _)) hFf,
      wordRd_otensor laws hFt (obimod_oid laws _), wordRd_oid]
  have eR : (wordRd laws (ocomp laws Gt (otensor laws (oid laws [d, R.dual d, d, R.dual d]) Gf)) :
      𝔹 ⊗ (𝔹 ⊗ 𝔻) ⟶ 𝔻) = (𝟙 𝔹 ⊗ₘ (wordRd laws Gf : 𝔹 ⊗ 𝔻 ⟶ 𝔻)) ≫ (wordRd laws Gt : 𝔹 ⊗ 𝔻 ⟶ 𝔻) := by
    rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hGf) hGt,
      wordRd_otensor laws (obimod_oid laws _) hGf, wordRd_oid]
  have core := turnedPair_mirror (wordRd laws Ft) (wordRd laws Ff) (wordRd laws Gf) (wordRd laws Gt) mt mf
  rw [← eL, ← eR, ← hA, ← hW] at core
  exact core

/-- **The mirror of two turned actions beside a block, read on a word equal to the host word of two blocks.** -/
theorem turnedSide_mirror_aux (f : R.OMap (([R.dual d] ++ [d, R.dual d, d, R.dual d]) ++ [d, R.dual d, d, R.dual d])
      [R.dual d]) (g : R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d])
    (hfg : mateAdjoint (wordDagger laws) (P₂ ⊠ pW) P₂ (wordRd laws f) = wordRd laws g)
    (h : List (Fin R.letters)) (hH : h = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ 𝔼 ⟨h⟩ 𝔻 ⟨h⟩ P₂
        (@exactPairingCongr (WordCat laws) _ _ ⟨h⟩ _ ⟨h⟩ _ pW (eqToIso (congrArg WordCat.mk hH))
          (eqToIso (congrArg WordCat.mk hH)))) P₂
      (wordRd laws (ocast R (by rw [hH]; rfl) rfl f) : 𝔼 ⊗ ⟨h⟩ ⟶ 𝔼) =
      (wordRd laws (ocast R (by rw [hH]; rfl) rfl g) : ⟨h⟩ ⊗ 𝔻 ⟶ 𝔻) := by
  subst hH
  erw [exactPairingCongr_eqToIso_self]
  exact hfg

end Mirror

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} (B : X.BlockLetterActs d) (ξ : L.K)

variable {B ξ}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

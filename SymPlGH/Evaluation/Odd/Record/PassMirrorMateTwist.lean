module

public import SymPlGH.Evaluation.Odd.Record.HostOPairing
public import SymPlGH.Evaluation.Odd.Record.TwistPairingMirror
public import SymPlGH.Evaluation.Odd.Structure.PassMirror

/-!
# The mirror of the passages of the blocks through the letters, read from opened maps and twisted
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

When the bends of the passages `c : B ⊗ T ⟶ T ⊗ B` and `c' : B ⊗ T' ⟶ T' ⊗ B` through the caps of the letters and of
the block agree, the adjoint of the mate of the adjoint of `c'` for the tensor pairings is `c`
(`Structure.passMirror_of_eval`). For passages of a block `[d, dᵛ, d, dᵛ]` through `d` and `dᵛ` read from opened
bimodule maps and pairings of the letters read from opened maps, this is an identity of opened maps
(`RecordDatum.OPairing.passMirror_obend`); for pairings fixed by a slot twist it holds for the slot twists of the
passages (`RecordDatum.OPairing.passMirror_otwist`), so the mirror of the passages holds at every vacuum whose
passages are slot twists of base passages (`RecordDatum.RecordVacua.passMirror_vacua`): the input `hpass` of
`RecordDatum.RecordVacua.turnBlockMirrorSame_of_parts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

/-- **The mirror of a passage from the agreement of its bends** (Lemmas 15.16 and 15.17): when the bends of `cT`
and `cT'` through the cap of the letters and the cap of the block agree, the adjoint of the mate of the adjoint of
`cT'` for the tensor pairings of `T' B` and `B T'` is `cT`. -/
theorem passMirror_of_eval {B T T' : C} (pB : ExactPairing B B) (Q : ExactPairing T' T) (cT : B ⊗ T ⟶ T ⊗ B)
    (cT' : B ⊗ T' ⟶ T' ⊗ B)
    (G : (d.adjoint cT ▷ (T' ⊗ B)) ≫ (𝟙 _ ⊗≫ B ◁ (Q.evaluation' ▷ B) ⊗≫ pB.evaluation') =
      ((T ⊗ B) ◁ d.adjoint cT') ≫ (𝟙 _ ⊗≫ T ◁ (pB.evaluation' ▷ T') ⊗≫ Q.evaluation')) :
    mateAdjoint d (@ExactPairing.tensor C _ _ T' B T B Q pB) (@ExactPairing.tensor C _ _ B T' B T pB Q)
      (d.adjoint cT') = cT := by
  have hm := @passMirror_mate C _ _ (T' ⊗ B) (B ⊗ T')
    (@HasRightDual.mk C _ _ _ _ (@ExactPairing.tensor C _ _ T' B T B Q pB))
    (@HasRightDual.mk C _ _ _ _ (@ExactPairing.tensor C _ _ B T' B T pB Q)) (d.adjoint cT') (d.adjoint cT) G
  unfold mateAdjoint
  rw [← hm, d.adjoint_adjoint]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint passMirror_of_eval)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace OPairing

variable {d : Fin R.letters}

/-- **The mirror of the passages of a block through `d` and `dᵛ` as an identity of opened maps**
(Lemmas 15.16 and 15.17): when the bends of the readings of the passages through the cap of `d dᵛ`
and the nested cap of the block
agree, the adjoint of the bend of the adjoint of the passage through `dᵛ` is the passage through `d`. -/
theorem passMirror_obend (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d])
    {cD : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {cDv : R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    (hD : R.OBimod laws cD) (hDv : R.OBimod laws cDv)
    (G : ((wordDagger laws).adjoint (show (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d]⟩ ⟶
          (⟨[d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ from wordRd laws cD) ▷
          ((⟨[R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩)) ≫
        (𝟙 _ ⊗≫ (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ◁
          (O₂.P.evaluation' ▷ (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)) ⊗≫ (block O₁ O₂).P.evaluation') =
      (((⟨[d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩) ◁
          (wordDagger laws).adjoint (show (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗
            ⟨[R.dual d]⟩ ⟶ (⟨[R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ from wordRd laws cDv)) ≫
        (𝟙 _ ⊗≫ (⟨[d]⟩ : WordCat laws) ◁ ((block O₁ O₂).P.evaluation' ▷ (⟨[R.dual d]⟩ : WordCat laws)) ⊗≫
          O₂.P.evaluation')) :
    oadj laws (obend (O₂.tensor (block O₁ O₂)) ((block O₁ O₂).tensor O₂) (oadj laws cDv)) = cD := by
  have m := passMirror_of_eval (wordDagger laws) (block O₁ O₂).P O₂.P _ _ G
  have k := mateAdjoint_wordRd (O₂.tensor (block O₁ O₂)) ((block O₁ O₂).tensor O₂) (obimod_oadj laws hDv)
  rw [wordRd_oadj laws hDv] at k
  refine wordRd_injective laws (obimod_oadj laws (obimod_obend _ _ (obimod_oadj laws hDv))) hD ?_
  exact k.symm.trans m

/-- **The mirror of the slot twists of the passages of a block** (Lemmas 15.16 and 15.17): for pairings of
the letters fixed by the slot twist `g`, the adjoint of the mate of the adjoint of the reading of the twisted passage
through `dᵛ` is the reading of the twisted passage through `d`. -/
theorem passMirror_otwist (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) (g : R.Perms)
    (h₁ : O₁.Fixed g) (h₂ : O₂.Fixed g)
    {cD : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d])}
    {cDv : R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d])}
    (hDv : R.OBimod laws cDv)
    (hbase : oadj laws (obend (O₂.tensor (block O₁ O₂)) ((block O₁ O₂).tensor O₂) (oadj laws cDv)) = cD) :
    mateAdjoint (wordDagger laws) (O₂.tensor (block O₁ O₂)).P ((block O₁ O₂).tensor O₂).P
      ((wordDagger laws).adjoint (wordRd laws (otwist laws g cDv))) = wordRd laws (otwist laws g cD) := by
  have hB := fixed_block O₁ O₂ g h₁ h₂
  have k := mateAdjoint_wordRd_otwist (O₂.tensor (block O₁ O₂)) ((block O₁ O₂).tensor O₂) g
    (fixed_tensor _ _ g h₂ hB) (fixed_tensor _ _ g hB h₂) (obimod_oadj laws hDv)
  rw [← wordRd_oadj laws (obimod_otwist laws g hDv), ← otwist_oadj, k, hbase]

end OPairing

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters}

/-- **The mirror of the passages of the blocks at every vacuum** (Lemmas 15.16 and 15.17): when the
passages of the blocks of each vacuum `v` are the slot twists by `sh v` of base passages whose bends agree, and the
pairings of the letters are fixed by the slot twists, the adjoint of the mate of the adjoint of the passage through
`dᵛ` is the passage through `d` (the input `hpass` of `RecordVacua.turnBlockMirrorSame_of_parts`). -/
theorem passMirror_vacua (B : X.BlockLetterActs d) (O₁ : OPairing laws [d] [R.dual d])
    (O₂ : OPairing laws [R.dual d] [d]) (sh : X.V → R.Perms) (h₁ : ∀ v, O₁.Fixed (sh v))
    (h₂ : ∀ v, O₂.Fixed (sh v))
    (cD : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d]))
    (cDv : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d]))
    (hDv : ∀ b, R.OBimod laws (cDv b))
    (hbase : ∀ b, oadj laws (OPairing.obend (O₂.tensor (OPairing.block O₁ O₂)) ((OPairing.block O₁ O₂).tensor O₂)
      (oadj laws (cDv b))) = cD b)
    (hpD : ∀ v b, B.passD v b = otwist laws (sh v) (cD b))
    (hpDv : ∀ v b, B.passDv v b = otwist laws (sh v) (cDv b)) (v : X.V) (b : Bool) :
    mateAdjoint (wordDagger laws)
      (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ O₂.P
        (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ O₁.P O₂.P)
          (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ O₁.P O₂.P)))
      (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _
        (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ O₁.P O₂.P)
          (@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ O₁.P O₂.P)) O₂.P)
      ((wordDagger laws).adjoint (show (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩ ⟶
        (⟨[R.dual d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩ from wordRd laws (B.passDv v b))) =
      (wordRd laws (B.passD v b) : (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⊗ ⟨[d]⟩ ⟶
        (⟨[d]⟩ : WordCat laws) ⊗ ⟨[d, R.dual d, d, R.dual d]⟩) := by
  rw [hpD, hpDv]
  exact OPairing.passMirror_otwist O₁ O₂ (sh v) (h₁ v) (h₂ v) (hDv b) (hbase b)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

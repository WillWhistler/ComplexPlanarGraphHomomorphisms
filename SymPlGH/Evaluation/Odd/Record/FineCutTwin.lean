module

public import SymPlGH.Evaluation.Odd.Record.FineCutRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host cable through the twist of two host letters on the carriers of a fine cut (Lemmas 15.16 and 15.17)

Lemma 15.16 (`V := (I ⊗ R_0)(R_R ⊗ I)`, in `m_C` the strand `S` first crossing `τ`; every pure and mixed braid
relation of the family), Lemma 15.17 (the passage of a pair through the third letter).

* `FineCut.cPairLetter`, `FineCut.cPairCable`, `FineCut.cTwin`: the passage of the pair of a strand through one
  letter and through the host, and the passage of the two pairs through the host;
* `FineCut.cPair_letter`: **the total-zero pair of a strand passes the passage of the pair through every letter**;
* `FineCut.cHostCable3_twist`: **the twist of two host letters carries the host cable to the passage of the two
  pairs** (the braid relations of the family);
* `FineCut.cTotalZero_cable3_twin`: the host cable compressed to the total-zero range on both sides is the
  passage of the two pairs compressed by the total-zero pairs, conjugated by the twist.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The passage of the pair of the strand `p` through the letter `l`, cabled from the exchange. -/
def cPairLetter (p l : Bool) :
    c.cw (.tensor (.letter p) (.letter p)) ⊗ c.cw (.letter l) ⟶
      c.cw (.letter l) ⊗ c.cw (.tensor (.letter p) (.letter p)) :=
  (α_ (c.cw (.letter p)) (c.cw (.letter p)) (c.cw (.letter l))).hom ≫ (c.cw (.letter p) ◁ c.cExch p l) ≫
    (α_ (c.cw (.letter p)) (c.cw (.letter l)) (c.cw (.letter p))).inv ≫ (c.cExch p l ▷ c.cw (.letter p)) ≫
    (α_ (c.cw (.letter l)) (c.cw (.letter p)) (c.cw (.letter p))).hom

/-- The passage of the pair of the strand `p` through the host. -/
def cPairCable (p : Bool) :
    c.cw (.tensor (.letter p) (.letter p)) ⊗ c.cHost ⟶ c.cHost ⊗ c.cw (.tensor (.letter p) (.letter p)) :=
  (α_ (c.cw (.letter p)) (c.cw (.letter p)) c.cHost).hom ≫ (c.cw (.letter p) ◁ c.cPass p hw) ≫
    (α_ (c.cw (.letter p)) c.cHost (c.cw (.letter p))).inv ≫ (c.cPass p hw ▷ c.cw (.letter p)) ≫
    (α_ c.cHost (c.cw (.letter p)) (c.cw (.letter p))).hom

/-- The passage of the two pairs `D_R D_R` and `D_L D_L` through the host. -/
def cTwin : (c.cw (.tensor (.letter true) (.letter true)) ⊗ c.cw (.tensor (.letter false) (.letter false))) ⊗ c.cHost ⟶
    c.cHost ⊗ (c.cw (.tensor (.letter true) (.letter true)) ⊗ c.cw (.tensor (.letter false) (.letter false))) :=
  (α_ (c.cw (.tensor (.letter true) (.letter true))) (c.cw (.tensor (.letter false) (.letter false))) c.cHost).hom ≫
    (c.cw (.tensor (.letter true) (.letter true)) ◁ c.cPairCable false) ≫
    (α_ (c.cw (.tensor (.letter true) (.letter true))) c.cHost (c.cw (.tensor (.letter false) (.letter false)))).inv ≫
    (c.cPairCable true ▷ c.cw (.tensor (.letter false) (.letter false))) ≫
    (α_ c.cHost (c.cw (.tensor (.letter true) (.letter true))) (c.cw (.tensor (.letter false) (.letter false)))).hom

/-- The cable of two right crossings through the letter `l` opens to the carrier map `cPairLetter true l`. -/
theorem opens_pairLetter_true (l : Bool) :
    c.Op (DetectorPassage.cablePass (c.crossings.Xs true) (c.crossings.Xs true) ⟨.letter l⟩)
      (c.cPairLetter true l) := by
  unfold DetectorPassage.cablePass FineCut.cPairLetter
  have hh := (Opens.associator _ _ _).comp (((c.opens_pass true (.letter l)).whiskerLeft _).comp
    ((Opens.associator_inv _ _ _).comp (((c.opens_pass true (.letter l)).whiskerRight _).comp
      (Opens.associator _ _ _))))
  exact hh

/-- The cable of two left crossings through the letter `l` opens to the carrier map `cPairLetter false l`. -/
theorem opens_pairLetter_false (l : Bool) :
    c.Op (DetectorPassage.cablePass (c.crossings.Xs false) (c.crossings.Xs false) ⟨.letter l⟩)
      (c.cPairLetter false l) := by
  unfold DetectorPassage.cablePass FineCut.cPairLetter
  have hh := (Opens.associator _ _ _).comp (((c.opens_pass false (.letter l)).whiskerLeft _).comp
    ((Opens.associator_inv _ _ _).comp (((c.opens_pass false (.letter l)).whiskerRight _).comp
      (Opens.associator _ _ _))))
  exact hh

/-- The cable of two right crossings through the host opens to the carrier map `cPairCable true`. -/
theorem opens_pairCable_true :
    c.Op (DetectorPassage.cablePass (c.crossings.Xs true) (c.crossings.Xs true) c.strands.hostObj)
      (c.cPairCable true) := by
  unfold DetectorPassage.cablePass FineCut.cPairCable
  have hh := (Opens.associator _ _ _).comp (((c.opens_pass true hw).whiskerLeft _).comp
    ((Opens.associator_inv _ _ _).comp (((c.opens_pass true hw).whiskerRight _).comp (Opens.associator _ _ _))))
  exact hh

/-- The cable of two left crossings through the host opens to the carrier map `cPairCable false`. -/
theorem opens_pairCable_false :
    c.Op (DetectorPassage.cablePass (c.crossings.Xs false) (c.crossings.Xs false) c.strands.hostObj)
      (c.cPairCable false) := by
  unfold DetectorPassage.cablePass FineCut.cPairCable
  have hh := (Opens.associator _ _ _).comp (((c.opens_pass false hw).whiskerLeft _).comp
    ((Opens.associator_inv _ _ _).comp (((c.opens_pass false hw).whiskerRight _).comp (Opens.associator _ _ _))))
  exact hh

/-- The cable of the right pair cable and the left pair cable through the host opens to the carrier map `cTwin`. -/
theorem opens_twin :
    c.Op (DetectorPassage.cablePass (DetectorPassage.cable (c.crossings.Xs true) (c.crossings.Xs true))
      (DetectorPassage.cable (c.crossings.Xs false) (c.crossings.Xs false)) c.strands.hostObj) c.cTwin := by
  unfold DetectorPassage.cablePass FineCut.cTwin
  have hh := (Opens.associator _ _ _).comp ((c.opens_pairCable_false.whiskerLeft _).comp
    ((Opens.associator_inv _ _ _).comp ((c.opens_pairCable_true.whiskerRight _).comp (Opens.associator _ _ _))))
  exact hh

/-- **The total-zero pair of a strand passes the passage of the pair through every letter** on the carriers
(Lemma 13.3, `FineCut.pairsPass`). -/
theorem cPair_letter (p l : Bool) :
    (c.cPair p ▷ c.cw (.letter l)) ≫ c.cPairLetter p l = c.cPairLetter p l ≫ (c.cw (.letter l) ◁ c.cPair p) := by
  cases p
  · exact Opens.eq c.r_pos ((c.opens_strandPairL.whiskerRight _).comp (c.opens_pairLetter_false l))
      ((c.opens_pairLetter_false l).comp (c.opens_strandPairL.whiskerLeft _)) (c.pairsPass false ⟨.letter l⟩)
  · exact Opens.eq c.r_pos ((c.opens_strandPairR.whiskerRight _).comp (c.opens_pairLetter_true l))
      ((c.opens_pairLetter_true l).comp (c.opens_strandPairR.whiskerLeft _)) (c.pairsPass true ⟨.letter l⟩)

/-- **The twist of two host letters carries the host cable to the passage of the two pairs through the host** (the
braid relations of the family, `CutCrossingsCore.twist_flipsCable`). -/
theorem cHostCable3_twist : (c.cTwist ▷ c.cHost) ≫ c.cTwin = c.cHostCable3 ≫ (c.cHost ◁ c.cTwist) := by
  have ht : c.Op (Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj c.strands.τ) c.cTwist := by
    have hh := Opens.twist (A := ⟨.letter true⟩) (B := ⟨.letter false⟩) c.opens_tau
    exact hh
  exact Opens.eq c.r_pos ((ht.whiskerRight _).comp c.opens_twin) (c.opens_hostCable3.comp (ht.whiskerLeft _))
    (c.crossings.twist_flipsCable c.strands.hostObj)

/-- The twist of two host letters is unitary on the carriers. -/
theorem cTwist_unitary : c.cTwist ≫ PassedCarrier.adj c.cTwist = 𝟙 _ ∧ PassedCarrier.adj c.cTwist ≫ c.cTwist = 𝟙 _ := by
  have ht : c.Op (Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj c.strands.τ) c.cTwist := by
    have hh := Opens.twist (A := ⟨.letter true⟩) (B := ⟨.letter false⟩) c.opens_tau
    exact hh
  have u := c.crossings.twist_unitary
  exact ⟨Opens.eq c.r_pos (ht.comp ht.adjoint) (Opens.id _) u.1,
    Opens.eq c.r_pos (ht.adjoint.comp ht) (Opens.id _) u.2⟩

/-- **The compressed host cable is the passage of the two pairs compressed by the total-zero pairs, conjugated by the
twist.** -/
theorem cTotalZero_cable3_twin :
    (c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero) =
      (c.cTwist ▷ c.cHost) ≫ ((c.cPair true ⊗ₘ c.cPair false) ▷ c.cHost) ≫ c.cTwin ≫
        (c.cHost ◁ (c.cPair true ⊗ₘ c.cPair false)) ≫ (c.cHost ◁ PassedCarrier.adj c.cTwist) := by
  have u := c.cTwist_unitary
  have h3 : c.cHostCable3 = (c.cTwist ▷ c.cHost) ≫ c.cTwin ≫ (c.cHost ◁ PassedCarrier.adj c.cTwist) := by
    rw [← Category.assoc, c.cHostCable3_twist, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, u.1,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [h3, FineCut.cTotalZero]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc (PassedCarrier.adj c.cTwist) c.cTwist, u.2,
    MonoidalCategory.id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc c.cHost
      (PassedCarrier.adj c.cTwist) c.cTwist, u.2, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end FineCut

end SymPlGH.Evaluation.Odd.Fine

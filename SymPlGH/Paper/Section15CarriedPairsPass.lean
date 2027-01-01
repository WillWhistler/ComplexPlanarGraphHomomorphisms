module

public import SymPlGH.Paper.Section15CellRefinedTransfer
public import SymPlGH.Evaluation.Odd.Fine.CarriedCutCrossings
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCross

/-!
# The total-zero pairs of the strands pass every word at a carried cut

At a cut, the total-zero pair `Σ_a Π_a ⊗ Π_(-a)` of a strand passes every object in the passing slot of the cable of
its passages (`CutCrossingsCore.PairsPass`), the input of the closure of the range of the comparison code under its
product and of the split of its Gram. Along a realization of words (`WordBridge`) this is carried:

* `carried_strandPair_true`, `carried_strandPair_false`: the total-zero pair of a strand of the carried cut is the realization of the old one;
* `flips_map`: a map passing the cable of a strand through a word is carried to one passing the cable of
  the realized strand through the word;
* `carriedCrossings_pairsPass`: **the total-zero pairs of the carried cut pass every word** when those of
  the old cut do.

Paper: Lemma 15.17(b), Section 15.12, step (5a) (the pairs of loops of opposite grades form an object of grade zero,
the grade condition being kept by the passages), with the numbering adjoined.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition SymPlGH.TwoSorted Matrix

attribute [local instance] StrandComponent.positionGroup

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R')

section Flips

variable (Z : BalObj A) (lp : ∀ l, Z ⊗ letterObj A l ⟶ letterObj A l ⊗ Z) (hlp : ∀ l, B.Nat (lp l))
  (hu : ∀ l, (BalObj.monoidalDagger A).adjoint (lp l) ≫ lp l = 𝟙 _)
  (hu' : ∀ l, lp l ≫ (BalObj.monoidalDagger A).adjoint (lp l) = 𝟙 _)

/-- **A map passing the cable of a strand through a word is carried**: if `e` on `Z ⊗ Z` passes the cable of the
passage of `Z` with itself through `T`, its realization passes the cable of the realized passage through `T`. -/
theorem flips_map {e : Z ⊗ Z ⟶ Z ⊗ Z} (he : B.Nat e) (T : BalObj A)
    (h : DetectorPassage.Flips (DetectorPassage.cable (wordDetector Z lp hu hu') (wordDetector Z lp hu hu'))
      (DetectorPassage.cable (wordDetector Z lp hu hu') (wordDetector Z lp hu hu')) e T) :
    DetectorPassage.Flips (DetectorPassage.cable (B.mapDetector Z lp hlp hu hu') (B.mapDetector Z lp hlp hu hu'))
      (DetectorPassage.cable (B.mapDetector Z lp hlp hu hu') (B.mapDetector Z lp hlp hu hu'))
      (B.map e he) (wcast A' T) := by
  unfold DetectorPassage.Flips DetectorPassage.cable DetectorPassage.cablePass at h ⊢
  dsimp only [WordBridge.mapDetector, wordDetector] at h ⊢
  rw [B.map_wordPass, B.fold_whiskerLeft, B.fold_whiskerRight, B.fold_whiskerRight, B.fold_whiskerLeft,
    B.fold_assoc, B.fold_assoc_inv, B.fold_assoc]
  repeat rw [B.fold_comp]
  exact B.map_eq _ _ h

end Flips

section Cut

variable (K : CutStrands R)
  (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit) (hpR : ∀ a, B.Nat (K.KR.proj a))
  (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit) (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ)

include hpR hpL in
theorem nat_strandPair (p : Bool) : B.Nat (K.strandPair p) := by
  cases p
  · exact B.nat_sum _ _ fun a => B.nat_tensorHom (hpL a) (hpL (-a))
  · exact B.nat_sum _ _ fun a => B.nat_tensorHom (hpR a) (hpR (-a))

include hmR huR hmL huL hτ in
/-- **The total-zero pair of the strand `D_R` of the carried cut is the realization of the old one.** -/
theorem carried_strandPair_true :
    (B.cutStrands K hmR huR hpR hmL huL hpL hτ).strandPair true =
      B.map (K.strandPair true) (nat_strandPair B K hpR hpL true) := by
  have hR := strand_positionGroup B K.KR hmR huR hpR
  have hneg : ∀ a : K.KR.ι, @Neg.neg (B.strand K.KR hmR huR hpR).ι _ a = @Neg.neg K.KR.ι _ a := fun a => by
    have e := congrArg (fun G : AddCommGroup K.KR.ι => @Neg.neg K.KR.ι (@NegZeroClass.toNeg _
      (@SubNegZeroMonoid.toNegZeroClass _ (@SubtractionMonoid.toSubNegZeroMonoid _
        (@SubtractionCommMonoid.toSubtractionMonoid _ (@AddCommGroup.toDivisionAddCommMonoid _ G))))) a) hR
    exact e
  unfold CutStrands.strandPair
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (B.map_sum Finset.univ _
    (fun a => B.nat_tensorHom (hpR a) (hpR (-a))) _).symm
  change B.map (K.KR.proj a) (hpR a) ⊗ₘ (B.strand K.KR hmR huR hpR).proj (-a) = _
  exact (congrArg (B.map (K.KR.proj a) (hpR a) ⊗ₘ ·)
    ((congrArg (B.strand K.KR hmR huR hpR).proj (hneg a)).trans rfl)).trans (B.fold_tensorHom _ _)

include hmR huR hmL huL hτ in
/-- **The total-zero pair of the strand `D_L` of the carried cut is the realization of the old one.** -/
theorem carried_strandPair_false :
    (B.cutStrands K hmR huR hpR hmL huL hpL hτ).strandPair false =
      B.map (K.strandPair false) (nat_strandPair B K hpR hpL false) := by
  have hL := strand_positionGroup B K.KL hmL huL hpL
  have hneg : ∀ a : K.KL.ι, @Neg.neg (B.strand K.KL hmL huL hpL).ι _ a = @Neg.neg K.KL.ι _ a := fun a => by
    have e := congrArg (fun G : AddCommGroup K.KL.ι => @Neg.neg K.KL.ι (@NegZeroClass.toNeg _
      (@SubNegZeroMonoid.toNegZeroClass _ (@SubtractionMonoid.toSubNegZeroMonoid _
        (@SubtractionCommMonoid.toSubtractionMonoid _ (@AddCommGroup.toDivisionAddCommMonoid _ G))))) a) hL
    exact e
  unfold CutStrands.strandPair
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (B.map_sum Finset.univ _
    (fun a => B.nat_tensorHom (hpL a) (hpL (-a))) _).symm
  change B.map (K.KL.proj a) (hpL a) ⊗ₘ (B.strand K.KL hmL huL hpL).proj (-a) = _
  exact (congrArg (B.map (K.KL.proj a) (hpL a) ⊗ₘ ·)
    ((congrArg (B.strand K.KL hmL huL hpL).proj (hneg a)).trans rfl)).trans (B.fold_tensorHom _ _)

variable (Cr : CutCrossings K) (hlp : ∀ p l, B.Nat (Cr.pass p (letterObj A l)))

include hmR huR hmL huL hτ in
/-- **The total-zero pairs of the strands of a carried cut pass every word** when those of the old cut do. -/
theorem carriedCrossings_pairsPass (hP : Cr.toCutCrossingsCore.PairsPass)
    (hscalar : ∀ z : 𝟙_ (BalObj A') ⟶ 𝟙_ (BalObj A'),
      (∀ p, ((B.letterPassages K hmR huR hpR hmL huL hpL hτ Cr.letterPassages hlp).detector p).Natural z) →
        ∃ a : ℂ, z = a • 𝟙 _) :
    (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).toCutCrossingsCore.PairsPass := by
  intro p T'
  obtain ⟨w⟩ := T'
  have hd := hP p ⟨w⟩
  have hpass : ∀ q, (Cr.letterPassages.detector q).pass ⟨w⟩ = Cr.pass q ⟨w⟩ :=
    fun q => Cr.letterPassages_pass q ⟨w⟩
  have hd' : DetectorPassage.Flips (DetectorPassage.cable (Cr.letterPassages.detector p)
      (Cr.letterPassages.detector p)) (DetectorPassage.cable (Cr.letterPassages.detector p)
      (Cr.letterPassages.detector p)) (K.strandPair p) ⟨w⟩ := by
    unfold DetectorPassage.Flips DetectorPassage.cable DetectorPassage.cablePass at hd ⊢
    dsimp only at hd ⊢
    rw [hpass p]
    exact hd
  cases p
  · rw [carried_strandPair_false B K hmR huR hpR hmL huL hpL hτ]
    exact flips_map B K.KL.A.obj (Cr.letterPassages.lp false) (hlp false) (Cr.letterPassages.unitary false)
      (Cr.letterPassages.unitary' false) (nat_strandPair B K hpR hpL false) ⟨w⟩ hd'
  · rw [carried_strandPair_true B K hmR huR hpR hmL huL hpL hτ]
    exact flips_map B K.KR.A.obj (Cr.letterPassages.lp true) (hlp true) (Cr.letterPassages.unitary true)
      (Cr.letterPassages.unitary' true) (nat_strandPair B K hpR hpL true) ⟨w⟩ hd'

end Cut

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}

/-- **At a fine cut carried to a refined corner the total-zero pairs of the strands pass every word.** -/
theorem FineCut.carriedCrossings_pairsPass {c : FineCut d} {B : c.Bridge Dl hk'} (hB : c.Realizable B)
    (hmin : ∀ z, PassingProj m η laws (fun j => (Dl j).c) z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0) :
    (FineCut.carriedCrossings hB hmin).toCutCrossingsCore.PairsPass :=
  Section15.carriedCrossings_pairsPass B c.strands hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau c.crossings
    hB.pass c.pairsPass (FineCut.carried_scalar hB hmin)

end SymPlGH.Paper.Section15

module

public import SymPlGH.Paper.Section15StepsGradeLabelsJoined
public import SymPlGH.Paper.Section15StepsJoinedSelf

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.28(iv), (v) with the numbering of the joined family adjoined

The numbering adjoined in Lemma 15.28 is that of the family of the coarse classes joined by the label wires of
`𝒜_L` and `𝒜_R` (`joinedFamily`). Its label wires pass every string of fine wires, letter by letter
(`FineObj.jcarrier`). The passages of the fine classes are those of the shores (the self-passages `R_L`, `R_R` and the
mixed exchange of Lemma 15.16, `ShoreSelfPassages`), which the coarse classes pass (`finePass_coarseHom`); the
product `μ` of a fine wire and its unit pass them by the copy laws of the fine wires.

* `FreeBuilt.jhom`: the maps of strings built from `μ`, `μ^*` and the passages are natural for the joined family.
* `BuiltMapJ`: the maps of `𝒩 ⊗ (string)` built from them and the numbered parts `Π_γ` of the letters.
* `builtJ_commutes`, `builtJ_carried`: they commute with both actions of `𝒩`, and every fine wire is carried across
  them.
* `builtJ_closures`: **Lemma 15.28(v)**: the components of the unit, and on each of them the closure of a built map
  of `𝒩 ⊗ F_p` is a scalar.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

local notation "Ty" => FineObj.Ty pair.rightSupport pair.leftSupport

/-- **The passages of the fine classes are those of the shores**: the self-passages `R_L`, `R_R` of the fine
classes are those of the fine family of the shores (Lemma 15.16). -/
def ShoreSelfPassages : Prop := ∀ c : Bool, (d.F.exchange c c).exchange = (M.family.exchange c c).exchange

/-- **The coarse classes pass the passages of the fine classes.** -/
theorem finePass_coarseHom (h : ShoreSelfPassages M d) : ∀ i j : Bool,
    Carrier.Hom ((coarseStrand M i).tensor (coarseStrand M j)) ((coarseStrand M j).tensor (coarseStrand M i))
      (finePass d i j) := by
  have tw : finePass d false true = (M.family.exchange false true).exchange := by
    change (d.F.exchange false true).exchange = _
    rw [d.twist, M.family_twist]
  intro i j
  cases i <;> cases j
  · rw [show finePass d false false = (M.family.exchange false false).exchange from h false]
    exact M.RL_hom
  · rw [tw]
    exact M.mixed_hom
  · have bk : finePass d true false = (M.family.exchange false true).exchangeᴴ := by
      change (d.F.exchange true false).exchange = _
      rw [d.back]
      exact congrArg Matrix.conjTranspose tw
    rw [bk]
    exact M.mixed_hom.adjoint
  · rw [show finePass d true true = (M.family.exchange true true).exchange from h true]
    exact M.RR_hom_plain

/-- The passages of the joined family through a fine wire have the copy law. -/
theorem joinedStrand_magic (b : Bool) : ∀ t, CarrierMagic ((joinedStrand M d b).pass t)
  | Sum.inl s => coarseStrand_magic M b s
  | Sum.inr t => d.strandCarrier_magic b t

/-- The passages of the joined family through a fine wire have unit row sums. -/
theorem joinedStrand_rowUnit (b : Bool) : ∀ t, CarrierRowUnit ((joinedStrand M d b).pass t)
  | Sum.inl s => coarseStrand_rowUnit M b s
  | Sum.inr t => d.strandCarrier_rowUnit b t

/-- **A string of fine wires is a carrier of the joined family**, letter by letter. -/
def FineObj.jcarrier : (O : FineObj) → (joinedFamily M d).Carrier (Ty O)
  | .letter b => joinedStrand M d b
  | .tensor O O' => (FineObj.jcarrier O).tensor (FineObj.jcarrier O')

theorem jcarrier_pass_inr (t : Bool) : ∀ O : FineObj, (O.jcarrier M d).pass (Sum.inr t) = (O.carrier d).pass t
  | .letter _ => rfl
  | .tensor O O' => by
      change successiveCarrierPassage ((O.jcarrier M d).pass (Sum.inr t)) ((O'.jcarrier M d).pass (Sum.inr t)) =
        successiveCarrierPassage ((O.carrier d).pass t) ((O'.carrier d).pass t)
      rw [jcarrier_pass_inr t O, jcarrier_pass_inr t O']
      rfl

/-- **The maps of strings built from `μ`, `μ^*` and the passages of the fine classes are natural for the joined
family.** -/
theorem FreeBuilt.jhom (h : ShoreSelfPassages M d) {O₁ O₂ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ}
    (hg : FreeBuilt d O₁ O₂ g) : Carrier.Hom (O₁.jcarrier M d) (O₂.jcarrier M d) g := by
  induction hg with
  | mul b => exact Carrier.hom_copy_of_carrierMagic _ (joinedStrand_magic M d b)
  | comul b =>
      have e := (Carrier.hom_copy_of_carrierMagic (joinedStrand M d b) (joinedStrand_magic M d b)).adjoint
      rwa [Matrix.conjTranspose_conjTranspose] at e
  | pass i j =>
      intro x
      cases x with
      | inl s => exact finePass_coarseHom M d h i j s
      | inr t => exact d.exch_hom i j t
  | passInv i j =>
      have e : Carrier.Hom ((FineObj.letter i).jcarrier M d |>.tensor ((FineObj.letter j).jcarrier M d))
          (((FineObj.letter j).jcarrier M d).tensor ((FineObj.letter i).jcarrier M d)) (finePass d i j) := by
        intro x
        cases x with
        | inl s => exact finePass_coarseHom M d h i j s
        | inr t => exact d.exch_hom i j t
      exact e.adjoint
  | assoc O₁ O₂ O₃ => exact Carrier.Hom.assoc _ _ _
  | assocInv O₁ O₂ O₃ => exact (Carrier.Hom.assoc _ _ _).adjoint
  | id O => exact Carrier.Hom.id _
  | comp _ _ h₁ h₂ => exact h₁.comp h₂
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ h => exact h.smul a
  | kron _ _ h₁ h₂ => exact h₁.kron h₂

/-- The decomposition of a string `F_b ⊗ O` on its first letter is natural for the joined family. -/
theorem firstTheta_joinedHom (b : Bool) (O : FineObj) :
    Carrier.Hom (((joinedFamily M d).lineCarrier (Sum.inr b)).tensor ((FineObj.tensor (.letter b) O).jcarrier M d))
      ((FineObj.tensor (.letter b) O).jcarrier M d) (firstTheta d b O) :=
  (Carrier.Hom.assoc _ _ _).comp ((readerTheta_joinedHom M d b).kron (Carrier.Hom.id _))

/-! ### The maps built with the numbered parts, for the joined numbering -/

variable {n : ℕ} {sort : Fin (n + 2) → Bool ⊕ Bool} {k : ℕ} (R : (joinedFamily M d).SlotResolution sort k)
  (full : ∀ s, (joinedFamily M d).slotCount sort s = Fintype.card ((joinedFamily M d).X s))

/-- **The maps of `𝒩 ⊗ (string)` built from `μ`, `μ^*`, the numbered parts `Π_γ` of every letter and the passages
of the fine classes**, the numbering of the joined family adjoined. -/
inductive BuiltMapJ : (O₁ O₂ : FineObj) → Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ → Prop
  | free {O₁ O₂ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ} :
      FreeBuilt d O₁ O₂ g → BuiltMapJ O₁ O₂ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g)
  | part (b : Bool) (j : Fin ((joinedFamily M d).slotCount sort (Sum.inr b))) :
      BuiltMapJ (.letter b) (.letter b) ((famWires R full).Theta (i := Sum.inr b) (readerTheta d b) j)
  | partFirst (b : Bool) (j : Fin ((joinedFamily M d).slotCount sort (Sum.inr b))) (O : FineObj) :
      BuiltMapJ (.tensor (.letter b) O) (.tensor (.letter b) O)
        ((famWires R full).Theta (i := Sum.inr b) (firstTheta d b O) j)
  | partAt (Ol : FineObj) (b : Bool) (j : Fin ((joinedFamily M d).slotCount sort (Sum.inr b))) :
      BuiltMapJ (.tensor Ol (.letter b)) (.tensor Ol (.letter b))
        ((famWires R full).Theta (i := Sum.inr b) (leftTheta (Ol.jcarrier M d) (Sum.inr b) (readerTheta d b)) j)
  | partAtFirst (Ol : FineObj) (b : Bool) (j : Fin ((joinedFamily M d).slotCount sort (Sum.inr b))) (O : FineObj) :
      BuiltMapJ (.tensor Ol (.tensor (.letter b) O)) (.tensor Ol (.tensor (.letter b) O))
        ((famWires R full).Theta (i := Sum.inr b) (leftTheta (Ol.jcarrier M d) (Sum.inr b) (firstTheta d b O)) j)
  | comp {O₁ O₂ O₃ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
      {U : Matrix (Fin k × Ty O₃) (Fin k × Ty O₂) ℂ} :
      BuiltMapJ O₁ O₂ T → BuiltMapJ O₂ O₃ U → BuiltMapJ O₁ O₃ (U * T)
  | add {O₁ O₂ : FineObj} {T T' : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ} :
      BuiltMapJ O₁ O₂ T → BuiltMapJ O₁ O₂ T' → BuiltMapJ O₁ O₂ (T + T')
  | smul {O₁ O₂ : FineObj} (a : ℂ) {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ} :
      BuiltMapJ O₁ O₂ T → BuiltMapJ O₁ O₂ (a • T)

/-- **Every such map commutes with both actions of the joined numbering.** -/
theorem builtJ_commutes (h : ShoreSelfPassages M d) {O₁ O₂ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
    (hT : BuiltMapJ M d R full O₁ O₂ T) :
    (famAlg R).Commutes ((joinedFamily M d).compPass (O₁.jcarrier M d) sort R.ι)
      ((joinedFamily M d).compPass (O₂.jcarrier M d) sort R.ι) T := by
  induction hT with
  | free hg =>
      refine ⟨⟨?_, ?_⟩, fun w _ => fam_carrierMap R _ _ _ (hg.jhom M d h) w⟩
      · rw [show (famAlg R).O = 1 from rfl, Matrix.one_kronecker_one, Matrix.one_mul]
      · rw [show (famAlg R).O = 1 from rfl, Matrix.one_kronecker_one, Matrix.mul_one]
  | part b j => exact fam_Theta_commutes R full (Sum.inr b) _ _ (readerTheta_joinedHom M d b) j
  | partFirst b j O => exact fam_Theta_commutes R full (Sum.inr b) _ _ (firstTheta_joinedHom M d b O) j
  | partAt Ol b j =>
      exact fam_Theta_commutes R full (Sum.inr b) _ _
        (leftTheta_hom (Ol.jcarrier M d) (Sum.inr b) (readerTheta_joinedHom M d b)) j
  | partAtFirst Ol b j O =>
      exact fam_Theta_commutes R full (Sum.inr b) _ _
        (leftTheta_hom (Ol.jcarrier M d) (Sum.inr b) (firstTheta_joinedHom M d b O)) j
  | comp _ _ h₁ h₂ => exact commutes_comp h₂ h₁
  | add _ _ h₁ h₂ => exact commutes_add h₁ h₂
  | smul a _ h => exact commutes_smul a h

/-- The label read through a left string is kept by the passage through a fine wire, for the joined carriers. -/
theorem leftTheta_keepsJ (b w : Bool) (Ol Y : FineObj) (θ : Matrix (Ty Y) (d.codeFamily.X b × Ty Y) ℂ)
    (hY : ∀ a, Y.pass d w * (NumWires.decQ θ a ⊗ₖ (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport w)
        (FineProbeLabel pair.rightSupport pair.leftSupport w) ℂ)) =
      (∑ y : d.codeFamily.X b, (passageBlock (d.pass b w) y a)ᴴ ⊗ₖ NumWires.decQ θ y) * Y.pass d w)
    (a : d.codeFamily.X b) :
    successiveCablePassage (Ol.pass d w) (Y.pass d w) *
        (NumWires.decQ (leftTheta (Ol.jcarrier M d) (Sum.inr b) θ) a ⊗ₖ
          (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport w)
            (FineProbeLabel pair.rightSupport pair.leftSupport w) ℂ)) =
      (∑ y : d.codeFamily.X b, (passageBlock (d.pass b w) y a)ᴴ ⊗ₖ
          NumWires.decQ (leftTheta (Ol.jcarrier M d) (Sum.inr b) θ) y) *
        successiveCablePassage (Ol.pass d w) (Y.pass d w) := by
  have e : leftTheta (Ol.jcarrier M d) (Sum.inr b) θ = leftTheta (Ol.carrier d) b θ := by
    unfold leftTheta
    rw [jcarrier_pass_inr M d b Ol]
    rfl
  rw [e]
  exact leftTheta_keeps d b w Ol Y θ hY a

/-- **Every fine wire is carried across such a map**, by the list passages of the joined numbering. -/
theorem builtJ_carried {O₁ O₂ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
    (hT : BuiltMapJ M d R full O₁ O₂ T) (w : Bool) :
    Carried (famPass R full (joinedStrand M d w)).Pn (O₁.pass d w) (O₂.pass d w) T := by
  induction hT with
  | free hg => exact carried_idTensor _ _ _ _ (hg.natural d w)
  | part b j =>
      exact carried_Theta (famPass R full (joinedStrand M d w)) (Sum.inr b) _ j _
        ((joinedStrand M d w).magic (Sum.inr b)) (readerTheta_keeps d b w)
  | partFirst b j O =>
      exact carried_Theta (famPass R full (joinedStrand M d w)) (Sum.inr b) _ j _
        ((joinedStrand M d w).magic (Sum.inr b)) (firstTheta_keeps d b w O)
  | partAt Ol b j =>
      exact carried_Theta (famPass R full (joinedStrand M d w)) (Sum.inr b) _ j _
        ((joinedStrand M d w).magic (Sum.inr b))
        (leftTheta_keepsJ M d b w Ol (.letter b) _ (readerTheta_keeps d b w))
  | partAtFirst Ol b j O =>
      exact carried_Theta (famPass R full (joinedStrand M d w)) (Sum.inr b) _ j _
        ((joinedStrand M d w).magic (Sum.inr b))
        (leftTheta_keepsJ M d b w Ol (.tensor (.letter b) O) _ (firstTheta_keeps d b w O))
  | comp _ _ h₁ h₂ => exact carried_comp _ _ _ _ h₂ h₁
  | add _ _ h₁ h₂ => exact carried_add _ _ _ h₁ h₂
  | smul a _ h => exact carried_smul _ _ _ a h

/-! ### The cup of a fine wire, for the joined numbering -/

/-- The passage of the list wire of the joined numbering through the unit carrier is the identity. -/
theorem passageBlock_compPass_unitJ (l' l : Fin k) :
    passageBlock ((joinedFamily M d).compPass (CodeFamily.Carrier.unitC (joinedFamily M d)) sort R.ι) l' l =
      if l' = l then 1 else 0 := by
  rw [CodeFamily.passageBlock_compPass]
  have hb : ∀ A C : (joinedFamily M d).Tup sort,
      passageBlock ((joinedFamily M d).framePassage (CodeFamily.Carrier.unitC (joinedFamily M d)) sort) A C =
        if A = C then 1 else 0 := by
    intro A C
    rw [Evaluation.Odd.Opened.passageBlock_cablePass, Evaluation.Odd.Opened.cableBlocks]
    simp only [CodeFamily.Carrier.unitC_block]
    exact ofFn_prod_ite A C
  have e : ∑ x, star (R.ι x l') * R.ι x l = if l' = l then 1 else 0 := by
    have := congrFun (congrFun R.iso l') l
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] using this
  simp only [hb, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, e]
  split_ifs <;> simp

/-- **The passage of the joined numbering through `F_p ⊗ F_p` carries the cup of `F_p` and its adjoint across.** -/
theorem strand_cupPassesNumJ (p : Bool) :
    CupPassesNum (famAlg R) (famPass R full (joinedStrand M d p)).Pn := by
  set Pc := joinedStrand M d p
  set Ω : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport p ×
      FineProbeLabel pair.rightSupport pair.leftSupport p) Unit ℂ :=
    coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport p) *
      onesCol (FineProbeLabel pair.rightSupport pair.leftSupport p) with hΩ
  have hcopy : CodeFamily.Carrier.Hom Pc (Pc.tensor Pc)
      (coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport p)) := by
    have h := (Carrier.hom_copy_of_carrierMagic Pc (joinedStrand_magic M d p)).adjoint
    rwa [Matrix.conjTranspose_conjTranspose] at h
  have hunit : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC (joinedFamily M d)) Pc
      (onesCol (FineProbeLabel pair.rightSupport pair.leftSupport p)) := by
    have h := (CodeFamily.Carrier.hom_counit Pc (joinedStrand_rowUnit M d p)).adjoint
    have e : (CodeFamily.Carrier.onesRow (FineProbeLabel pair.rightSupport pair.leftSupport p))ᴴ =
        onesCol (FineProbeLabel pair.rightSupport pair.leftSupport p) := by
      ext i j
      simp [CodeFamily.Carrier.onesRow, onesCol]
    rwa [e] at h
  have hom : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC (joinedFamily M d)) (Pc.tensor Pc) Ω :=
    hunit.comp hcopy
  have Ωapp : ∀ y y', Ω (y, y') () = if y = y' then 1 else 0 := by
    intro y y'
    simp only [hΩ, Matrix.mul_apply, coordinateCopy, onesCol, Matrix.of_apply, mul_one, Prod.mk.injEq]
    by_cases h : y = y'
    · subst h; simp
    · simp [h, Ne.symm h]
  have blk : ∀ l' l, passageBlock ((joinedFamily M d).compPass (Pc.tensor Pc) sort R.ι) l' l =
      ∑ h, passageBlock ((joinedFamily M d).compPass Pc sort R.ι) h l ⊗ₖ
        passageBlock ((joinedFamily M d).compPass Pc sort R.ι) l' h := by
    intro l' l
    rw [CodeFamily.compPass_tensor R, passageBlock_successiveCarrierPassage]
  set Pn := (joinedFamily M d).compPass Pc sort R.ι with hPn
  have E1 : ∀ l' l y₁ y₂, ∑ y, ∑ h, Pn (y₁, h) (l, y) * Pn (y₂, l') (h, y) =
      if l' = l ∧ y₁ = y₂ then 1 else 0 := by
    intro l' l y₁ y₂
    have e := congrFun (congrFun (CodeFamily.Carrier.Hom.compPass R hom l' l) (y₁, y₂)) ()
    rw [blk, passageBlock_compPass_unitJ M d R] at e
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kroneckerMap_apply, Ωapp,
      passageBlock, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
    rw [e]
    by_cases h : l' = l
    · subst h; by_cases h' : y₁ = y₂ <;> simp [h']
    · simp [h]
  have E2 : ∀ l' l y₁ y₂, ∑ y, ∑ h, Pn (y, h) (l, y₁) * Pn (y, l') (h, y₂) =
      if l' = l ∧ y₁ = y₂ then 1 else 0 := by
    intro l' l y₁ y₂
    have e := congrFun (congrFun (CodeFamily.Carrier.Hom.compPass R hom.adjoint l' l) ()) (y₁, y₂)
    rw [blk, passageBlock_compPass_unitJ M d R] at e
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.conjTranspose_apply, Ωapp, passageBlock, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
    rw [← e]
    by_cases h : l' = l
    · subst h; by_cases h' : y₁ = y₂ <;> simp [h']
    · simp [h]
  have O1 : (famAlg R).O = 1 := rfl
  refine ⟨fun t b y₁ y₂ => ?_, fun t b y₁ y₂ => ?_⟩
  · change ∑ y, ∑ h, Pnᴴ (t, y₁) (y, h) * Pnᴴ (h, y₂) (y, b) = _
    simp only [Matrix.conjTranspose_apply, O1, Matrix.one_apply]
    rw [show (∑ y, ∑ h, star (Pn (y, h) (t, y₁)) * star (Pn (y, b) (h, y₂))) =
      star (∑ y, ∑ h, Pn (y, h) (t, y₁) * Pn (y, b) (h, y₂)) by simp only [star_sum, star_mul'], E2]
    by_cases h : b = t
    · subst h; by_cases h' : y₁ = y₂ <;> simp [h']
    · simp [h, Ne.symm h]
  · change ∑ y, ∑ h, Pnᴴ (t, y) (y₁, h) * Pnᴴ (h, y) (y₂, b) = _
    simp only [Matrix.conjTranspose_apply, O1, Matrix.one_apply]
    rw [show (∑ y, ∑ h, star (Pn (y₁, h) (t, y)) * star (Pn (y₂, b) (h, y))) =
      star (∑ y, ∑ h, Pn (y₁, h) (t, y) * Pn (y₂, b) (h, y)) by simp only [star_sum, star_mul'], E1]
    by_cases h : b = t
    · subst h; by_cases h' : y₁ = y₂ <;> simp [h']
    · simp [h, Ne.symm h]

/-! ### Lemma 15.28(v) for the joined numbering -/

/-- The list passages of the joined numbering through the two fine wires, which define the components of the
unit. -/
abbrev joinedListPass (w : Bool) := famPass R full (joinedStrand M d w)

/-- **Lemma 15.28(v)**, a built map: on each component `o` of the unit of the joined numbering, the closure of a map
`T` of `𝒩 ⊗ F_p` built from `μ`, `μ^*`, the numbered parts `Π_γ` and the passages of the fine classes is a scalar
`a`: `cl(T) o = a o`, and `tr(T l(o)) = a τ(o)`. -/
theorem builtJ_closure_scalar (h : ShoreSelfPassages M d) (p : Bool)
    {T : Matrix (Fin k × Ty (.letter p)) (Fin k × Ty (.letter p)) ℂ}
    (hT : BuiltMapJ M d R full (.letter p) (.letter p) T) (Sm : Summands (famAlg R)) {o : Fin k → ℂ}
    (ho : IsComponent (famAlg R) (joinedListPass M d R full) Sm o) :
    ∃ a : ℂ, (famAlg R).mul (clo T *ᵥ (famAlg R).u) o = a • o ∧
      (T * (famAlg R).lact o).trace = a * (leftMulM (famAlg R).m o).trace :=
  closure_scalar (famAlg R) (joinedListPass M d R full) Sm (famPass R full (joinedStrand M d p))
    (strand_cupPassesNumJ M d R full p) T (builtJ_commutes M d R full h hT) (fun w => finePass d p w)
    (fun w => dualPass (finePass d p w)) (fun w => builtJ_carried M d R full hT w)
    (fun w => cupCarried_of_checkerboard (finePass_checkerboard d p w) ((fine_passages d).1 p w).2.2.1) ho

/-- **Lemma 15.28(v)**, with the numbering of the joined family adjoined: the components of the unit are central
projections with the sum `1`, the minimal ones among the central elements `z` with `l(z) = r(z)` on `𝒩 ⊗ F_L` and
`𝒩 ⊗ F_R`; and on each component the closure of every map of `𝒩 ⊗ F_p` built from `μ`, `μ^*`, the numbered parts
`Π_γ` and the passages of the fine classes is a scalar. -/
theorem builtJ_closures (h : ShoreSelfPassages M d) (p : Bool) :
    ∃ Sm : Summands (famAlg R),
      ((∀ o, IsComponent (famAlg R) (joinedListPass M d R full) Sm o → IsCentralProjNum (famAlg R) o ∧ o ≠ 0) ∧
        (∀ o o', IsComponent (famAlg R) (joinedListPass M d R full) Sm o →
          IsComponent (famAlg R) (joinedListPass M d R full) Sm o' → o ≠ o' → (famAlg R).mul o o' = 0) ∧
        ∑ o ∈ Finset.univ.image (componentUnit (famAlg R) (joinedListPass M d R full) Sm), o = numOne (famAlg R) ∧
        (∀ o, IsComponent (famAlg R) (joinedListPass M d R full) Sm o ↔
          IsMinimalBalanced (famAlg R) (joinedListPass M d R full) o)) ∧
      ∀ T : Matrix (Fin k × Ty (.letter p)) (Fin k × Ty (.letter p)) ℂ,
        BuiltMapJ M d R full (.letter p) (.letter p) T →
        ∀ o, IsComponent (famAlg R) (joinedListPass M d R full) Sm o →
          ∃ a : ℂ, (famAlg R).mul (clo T *ᵥ (famAlg R).u) o = a • o ∧
            (T * (famAlg R).lact o).trace = a * (leftMulM (famAlg R).m o).trace := by
  obtain ⟨Sm⟩ := exists_summands (famAlg R) (famAlg_frobenius R)
  obtain ⟨h1, h2, h3, h4, -⟩ := components (famAlg R) (joinedListPass M d R full) Sm
  exact ⟨Sm, ⟨h1, h2, h3, h4⟩, fun T hT o ho => builtJ_closure_scalar M d R full h p hT Sm ho⟩

end SymPlGH.Paper.Section15Steps

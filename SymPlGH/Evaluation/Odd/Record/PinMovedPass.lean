module

public import SymPlGH.Evaluation.Odd.Record.PinMovedRead

/-!
# The reading with the pin moved past the first letter, for the passages of one code (Lemmas 15.17 and 13.19)

Lemma 15.17 (the passages of a new code through the opened words), Lemma 13.19 (maps of carriers natural for the
codes).

A map `M` is natural for the passages `P`, `Q` of one code through its source and its target when it intertwines their
blocks (`OnePassHom`). Such maps compose, tensor along successive passages, include the associators and the left unitor
for the literal passage through the unit, and the counit of a passage with the carrier row sums; cutting the input of
the code keeps them (`OnePassHom.cut`). So the reading with the pin moved past the first letter (`pinMovedRead`) is
natural for the passages of one code as soon as the pinned map is, the inverse passage of the pins through the first
letter intertwines the passages of the code through the letter and the pins in the two orders, and the passage of the
code through the pins has the carrier row sums (`pinMovedRead_onePassHom`), also for passages cut at the input
(`pinMovedRead_onePassHom_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section One

variable {U X Y Z W : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **A map natural for the passages of one code** through its source and its target: it intertwines their
blocks. -/
def OnePassHom (P : Matrix (X × U) (U × X) ℂ) (Q : Matrix (Y × U) (U × Y) ℂ) (M : Matrix Y X ℂ) : Prop :=
  ∀ a b, passageBlock Q a b * M = M * passageBlock P a b

namespace OnePassHom

variable {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ} {R : Matrix (Z × U) (U × Z) ℂ}

/-- The identity is a one-pass homomorphism from a passage to itself. -/
theorem id (P : Matrix (X × U) (U × X) ℂ) : OnePassHom P P 1 := fun _ _ => by rw [Matrix.mul_one, Matrix.one_mul]

/-- One-pass homomorphisms compose. -/
theorem comp {M : Matrix Y X ℂ} {N : Matrix Z Y ℂ} (h₁ : OnePassHom P Q M) (h₂ : OnePassHom Q R N) :
    OnePassHom P R (N * M) := fun a b => by
  rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

/-- The Kronecker product of one-pass homomorphisms is a one-pass homomorphism of the successive
passages. -/
theorem kron {P' : Matrix (Z × U) (U × Z) ℂ} {Q' : Matrix (W × U) (U × W) ℂ} {M : Matrix Z X ℂ} {N : Matrix W Y ℂ}
    (h₁ : OnePassHom P P' M) (h₂ : OnePassHom Q Q' N) :
    OnePassHom (successiveCarrierPassage P Q) (successiveCarrierPassage P' Q') (M ⊗ₖ N) := fun a b => by
  simp only [passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₂]

/-- The associator is a one-pass homomorphism between the two bracketings of three successive
passages. -/
theorem assoc (P : Matrix (X × U) (U × X) ℂ) (Q : Matrix (Y × U) (U × Y) ℂ) (R : Matrix (Z × U) (U × Z) ℂ) :
    OnePassHom (successiveCarrierPassage P (successiveCarrierPassage Q R))
      (successiveCarrierPassage (successiveCarrierPassage P Q) R) (CodeFamily.Carrier.assocMat X Y Z) :=
  fun a b => by
  ext ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  rw [CodeFamily.Carrier.mul_assocMat_apply, CodeFamily.Carrier.assocMat_mul_apply]
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- A natural map with a two-sided inverse has a natural inverse. -/
theorem inverse {M : Matrix Y X ℂ} (h : OnePassHom P Q M) (M' : Matrix X Y ℂ) (left : M' * M = 1)
    (right : M * M' = 1) : OnePassHom Q P M' := fun a b => by
  calc passageBlock P a b * M' = M' * M * passageBlock P a b * M' := by rw [left, Matrix.one_mul]
    _ = M' * (passageBlock Q a b * M) * M' := by rw [h a b, Matrix.mul_assoc M']
    _ = M' * passageBlock Q a b := by rw [Matrix.mul_assoc, Matrix.mul_assoc, right, Matrix.mul_one]

/-- The associator is a coisometry. -/
alias assocMat_mul_adj := SymPlGH.Evaluation.Odd.Fine.assocMat_mul_conjTranspose

/-- The associator is an isometry. -/
theorem assocMat_adj_mul :
    (CodeFamily.Carrier.assocMat X Y Z)ᴴ * CodeFamily.Carrier.assocMat X Y Z = 1 :=
  SymPlGH.Evaluation.Odd.Fine.assocMat_conjTranspose_mul ..

/-- The adjoint associator is a one-pass homomorphism between the two bracketings of three
successive passages. -/
theorem assoc_adj (P : Matrix (X × U) (U × X) ℂ) (Q : Matrix (Y × U) (U × Y) ℂ) (R : Matrix (Z × U) (U × Z) ℂ) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage P Q) R)
      (successiveCarrierPassage P (successiveCarrierPassage Q R)) (CodeFamily.Carrier.assocMat X Y Z)ᴴ :=
  (assoc P Q R).inverse _ assocMat_adj_mul assocMat_mul_adj

/-- **The counit of a passage with the carrier row sums is natural** for the literal passage through the unit. -/
theorem counit (hU : CarrierRowUnit P) :
    OnePassHom P (coordinateCodeExchange (D := U) (X := Unit)) (CodeFamily.Carrier.onesRow X) := by
  intro a b
  ext u y
  rw [coordinateCodeExchange_block]
  have h := hU b a y
  simp only [Matrix.mul_apply, CodeFamily.Carrier.onesRow, of_apply, one_mul, mul_one]
  rw [h]
  by_cases e : a = b
  · subst e; simp
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    simp

/-- **The left unitor is natural** for the literal passage through the unit. -/
theorem unitor (P : Matrix (X × U) (U × X) ℂ) :
    OnePassHom (successiveCarrierPassage (coordinateCodeExchange (D := U) (X := Unit)) P) P
      (CodeFamily.Carrier.leftUnitorMat X) := by
  intro a b
  rw [passageBlock_successiveCarrierPassage, Finset.sum_eq_single b]
  · ext y ⟨u, y'⟩
    rw [coordinateCodeExchange_block, ite_eq_left rfl]
    simp only [Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, of_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    simp
  · intro h _ hh
    rw [coordinateCodeExchange_block, ite_eq_right hh, zero_kronecker]
  · simp

/-- **Cutting the input of the code keeps natural maps.** -/
theorem cut {M : Matrix Y X ℂ} (h : OnePassHom P Q M) (E : Matrix U U ℂ) :
    OnePassHom (P * (E ⊗ₖ (1 : Matrix X X ℂ))) (Q * (E ⊗ₖ (1 : Matrix Y Y ℂ))) M := fun a b => by
  have hb : ∀ {T : Type} [Fintype T] [DecidableEq T] (C : Matrix (T × U) (U × T) ℂ),
      passageBlock (C * (E ⊗ₖ (1 : Matrix T T ℂ))) a b = ∑ c, E c b • passageBlock C a c := by
    intro T _ _ C
    ext x y
    simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [hb, hb, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, h a c]

end OnePassHom

end One

section Moved

variable {U A Y₁ V Y₂ : Type} [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype V] [DecidableEq V] [Fintype Y₂] [DecidableEq Y₂]

/-- **The reading with the pin moved past the first letter is natural for the passages of one code**
(Lemma 15.17): for a pinned map `M` natural for the code passing the pins and the words, the inverse
passage `Bᴴ` of the pins through `Y₁` natural for the code passing `Y₁` and the pins in the two orders, and the passage
of the code through the pins with the carrier row sums. -/
theorem pinMovedRead_onePassHom {Pn : Matrix (A × U) (U × A) ℂ} {C₁ : Matrix (Y₁ × U) (U × Y₁) ℂ}
    {Ck : Matrix (V × U) (U × V) ℂ} {C₂ : Matrix (Y₂ × U) (U × Y₂) ℂ}
    {M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ}
    (hM : OnePassHom (successiveCarrierPassage Pn (successiveCarrierPassage (successiveCarrierPassage C₁ Ck) C₂))
      (successiveCarrierPassage Pn (successiveCarrierPassage C₁ C₂)) M)
    {B : Matrix (Y₁ × A) (A × Y₁) ℂ}
    (hB : OnePassHom (successiveCarrierPassage C₁ Pn) (successiveCarrierPassage Pn C₁) Bᴴ)
    (hU : CarrierRowUnit Pn) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage C₁ (successiveCarrierPassage Pn Ck)) C₂)
      (successiveCarrierPassage C₁ C₂) (pinMovedRead M B) := by
  rw [pinMovedRead_eq]
  simp only [Matrix.mul_assoc]
  have h₁ := (OnePassHom.assoc C₁ Pn Ck).kron (OnePassHom.id C₂)
  have h₂ := (hB.kron (OnePassHom.id Ck)).kron (OnePassHom.id C₂)
  have h₃ := (OnePassHom.assoc_adj Pn C₁ Ck).kron (OnePassHom.id C₂)
  have h₄ := OnePassHom.assoc_adj Pn (successiveCarrierPassage C₁ Ck) C₂
  have h₆ := (OnePassHom.counit hU).kron (OnePassHom.id (successiveCarrierPassage C₁ C₂))
  have h₇ := OnePassHom.unitor (successiveCarrierPassage C₁ C₂)
  exact ((((((h₁.comp h₂).comp h₃).comp h₄).comp hM).comp h₆).comp h₇)


/-- **The reading with the pin moved past the first letter is natural for the passages of one code cut at their
input**: as `pinMovedRead_onePassHom`, the pinned map natural only for the passages cut by `E` at the input of the
code. -/
theorem pinMovedRead_onePassHom_cut {Pn : Matrix (A × U) (U × A) ℂ} {C₁ : Matrix (Y₁ × U) (U × Y₁) ℂ}
    {Ck : Matrix (V × U) (U × V) ℂ} {C₂ : Matrix (Y₂ × U) (U × Y₂) ℂ}
    {M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ} (E : Matrix U U ℂ)
    (hM : OnePassHom (successiveCarrierPassage Pn (successiveCarrierPassage (successiveCarrierPassage C₁ Ck) C₂) *
        (E ⊗ₖ (1 : Matrix (A × ((Y₁ × V) × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ)))
      (successiveCarrierPassage Pn (successiveCarrierPassage C₁ C₂) *
        (E ⊗ₖ (1 : Matrix (A × (Y₁ × Y₂)) (A × (Y₁ × Y₂)) ℂ))) M)
    {B : Matrix (Y₁ × A) (A × Y₁) ℂ}
    (hB : OnePassHom (successiveCarrierPassage C₁ Pn) (successiveCarrierPassage Pn C₁) Bᴴ)
    (hU : CarrierRowUnit Pn) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage C₁ (successiveCarrierPassage Pn Ck)) C₂ *
        (E ⊗ₖ (1 : Matrix ((Y₁ × (A × V)) × Y₂) ((Y₁ × (A × V)) × Y₂) ℂ)))
      (successiveCarrierPassage C₁ C₂ * (E ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ))) (pinMovedRead M B) := by
  rw [pinMovedRead_eq]
  simp only [Matrix.mul_assoc]
  have h₁ := ((OnePassHom.assoc C₁ Pn Ck).kron (OnePassHom.id C₂)).cut E
  have h₂ := ((hB.kron (OnePassHom.id Ck)).kron (OnePassHom.id C₂)).cut E
  have h₃ := ((OnePassHom.assoc_adj Pn C₁ Ck).kron (OnePassHom.id C₂)).cut E
  have h₄ := (OnePassHom.assoc_adj Pn (successiveCarrierPassage C₁ Ck) C₂).cut E
  have h₆ := ((OnePassHom.counit hU).kron (OnePassHom.id (successiveCarrierPassage C₁ C₂))).cut E
  have h₇ := (OnePassHom.unitor (successiveCarrierPassage C₁ C₂)).cut E
  exact ((((((h₁.comp h₂).comp h₃).comp h₄).comp hM).comp h₆).comp h₇)

end Moved

end SymPlGH.Evaluation.Odd.Record

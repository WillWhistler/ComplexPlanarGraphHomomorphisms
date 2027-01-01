module

public import SymPlGH.Evaluation.Odd.Fine.BankCompression
public import SymPlGH.Evaluation.Odd.Fine.TensorPassing
public import SymPlGH.Evaluation.Odd.Fine.OpenedCoherence
public import SymPlGH.Evaluation.Odd.Fine.CopiesLetter

/-!
# Transport of an opened bank along unitary bimodule matrices of the letters (Section 15)

Lemma 15.16 (the opened code is identified with copies of the reference by
the merges, a K-bimodule isomorphism), Lemma 13.25 (the tensor rule), Lemma 15.16.

Two families of carriers `P`, `P'` on the same letters, opened at one component, and for each letter
a unitary bimodule matrix `U_a : K ⊗ Y_a → K ⊗ Y'_a`. On the words the matrices are extended by the
tensor rule, `U_(u w) = (U_u ⊗ 1)(U_w carried past Y_u)` (`wordU`); they are unitary bimodule
matrices (`wordU_bim`, `wordU_unitary`), natural for the multiplication maps (`wordU_jt`) and
therefore coherent with the reassociations and unit maps (`wordU_assoc`, `wordU_leftUnitor`,
`wordU_rightUnitor`, from the associativity of the multiplication maps by cancelling a coisometry).
Bimodule matrices satisfy the interchange law of the two tensor rules at the regular range
(`rtensor_ltensor_interchange`), so the conjugates `U_vᴴ g U_u` of the members of an opened bank on
the words in `P'` form an opened bank on the words in `P` (`OpenedBank.transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Mats

variable {X Z Y Y' Y'' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Y''] [DecidableEq Y'']

/-- The passage matrix of a coisometric crossing is a coisometry. -/
theorem passInMat_mul_adj (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1) :
    passInMat c Y * (passInMat c Y)ᴴ = 1 := by
  ext ⟨z, x, y⟩ ⟨z', x', y'⟩
  have h := congrFun (congrFun hc (z, x)) (z', x')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, passInMat, of_apply, star_mul', Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq] at h ⊢
  by_cases hy : y = y'
  · subst hy
    simp only [and_true]
    rw [← h]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y₂ _ hne; simp [hne, Ne.symm hne]
    · simp
  · simp only [hy, and_false, ite_false]
    refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun z₂ _ =>
      Finset.sum_eq_zero fun y₂ _ => ?_
    by_cases h1 : y = y₂
    · subst h1; simp [hy, Ne.symm hy]
    · simp [h1]

/-- The left tensor through a coisometric crossing is multiplicative. -/
theorem ltensorMat_mul (c : Matrix (Z × X) (X × Z) ℂ) (hc : c * cᴴ = 1)
    (g : Matrix (X × Y') (X × Y) ℂ) (h : Matrix (X × Y'') (X × Y') ℂ) :
    ltensorMat c (h * g) = ltensorMat c h * ltensorMat c g := by
  unfold ltensorMat
  rw [← Matrix.one_mul (1 : Matrix Z Z ℂ), mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (passInMat c Y') (passInMat c Y')ᴴ, passInMat_mul_adj c hc, Matrix.one_mul]

/-- The left tensor of the identity through an isometric crossing is the identity. -/
theorem ltensorMat_one (c : Matrix (Z × X) (X × Z) ℂ) (hc : cᴴ * c = 1) :
    ltensorMat c (1 : Matrix (X × Y) (X × Y) ℂ) = 1 := by
  unfold ltensorMat
  rw [one_kronecker_one, Matrix.mul_one, passInMat_adj_mul c hc]

/-- The left tensor commutes with adjoints. -/
theorem ltensorMat_adjoint (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) :
    (ltensorMat c g)ᴴ = ltensorMat c gᴴ := by
  unfold ltensorMat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, Matrix.mul_assoc]

/-- The right tensor of the identity is the identity. -/
theorem rtensorMat_one : rtensorMat (1 : Matrix (X × Y) (X × Y) ℂ) Z = 1 := by
  ext ⟨i, y, z⟩ ⟨j, y', z'⟩
  simp only [rtensorMat, of_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The right tensor commutes with adjoints. -/
theorem rtensorMat_adjoint (g : Matrix (X × Y') (X × Y) ℂ) :
    (rtensorMat g Z)ᴴ = rtensorMat gᴴ Z := by
  ext ⟨i, y, z⟩ ⟨j, y', z'⟩
  simp only [rtensorMat, conjTranspose_apply, of_apply, Matrix.one_apply, star_mul']
  split_ifs <;> simp_all

end Mats

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

/-- **The interchange law of the two tensor rules** for bimodule matrices at the regular range:
`(g ⊗ 1)(h carried past Y_a) = (h carried past Y_b)(g ⊗ 1)`. -/
theorem rtensor_ltensor_interchange (Da Db Dc Dd : OpenedCarrierData laws std hV hp)
    {g : Matrix (X × Db.Y) (X × Da.Y) ℂ} (hg : IsBimMat Da Db g)
    {h : Matrix (X × Dd.Y) (X × Dc.Y) ℂ} (hh : IsBimMat Dc Dd h) :
    rtensorMat g Dd.Y * ltensorMat Da.c h = ltensorMat Db.c h * rtensorMat g Dc.Y := by
  apply cancel_jMat Da Dc
  have l₁ : ltensorMat Da.c h * jMat Da Dc = jMat Da Dd * ((1 : Matrix (X × Da.Y) (X × Da.Y) ℂ) ⊗ₖ h) :=
    jt_ltensor (refRegAlgebra laws) Da.recPass Da.cu h (leftMul_comm_of hh.1)
  have l₂ : ltensorMat Db.c h * jMat Db Dc = jMat Db Dd * ((1 : Matrix (X × Db.Y) (X × Db.Y) ℂ) ⊗ₖ h) :=
    jt_ltensor (refRegAlgebra laws) Db.recPass Db.cu h (leftMul_comm_of hh.1)
  have r₁ : rtensorMat g Dd.Y * jMat Da Dd = jMat Db Dd * (g ⊗ₖ (1 : Matrix (X × Dd.Y) (X × Dd.Y) ℂ)) :=
    jt_rtensor (refRegAlgebra laws) Da.recPass Db.recPass g (passRight_comm_of hg.2)
  have r₂ : rtensorMat g Dc.Y * jMat Da Dc = jMat Db Dc * (g ⊗ₖ (1 : Matrix (X × Dc.Y) (X × Dc.Y) ℂ)) :=
    jt_rtensor (refRegAlgebra laws) Da.recPass Db.recPass g (passRight_comm_of hg.2)
  have k : (g ⊗ₖ (1 : Matrix (X × Dd.Y) (X × Dd.Y) ℂ)) * ((1 : Matrix (X × Da.Y) (X × Da.Y) ℂ) ⊗ₖ h) =
      ((1 : Matrix (X × Db.Y) (X × Db.Y) ℂ) ⊗ₖ h) * (g ⊗ₖ (1 : Matrix (X × Dc.Y) (X × Dc.Y) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc, l₁, ← Matrix.mul_assoc, r₁, Matrix.mul_assoc, k, Matrix.mul_assoc _ _ (jMat Da Dc),
    r₂, ← Matrix.mul_assoc, ← l₂, Matrix.mul_assoc]

end OpenedCarrierData

section Coherence

open OrderedCoordinateMatrix

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A B C A' B' C' : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype A'] [DecidableEq A']
  [Fintype B'] [DecidableEq B'] [Fintype C'] [DecidableEq C']

/-- The reassociation permutation intertwines rectangular triple Kronecker products. -/
theorem kron_assoc_ofEquiv_rect {X X' Y₁ Y₁' Z Z' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₁'] [DecidableEq Y₁'] [Fintype Z] [DecidableEq Z]
    [Fintype Z'] [DecidableEq Z'] (a : Matrix X' X ℂ) (b : Matrix Y₁' Y₁ ℂ) (c : Matrix Z' Z ℂ) :
    (a ⊗ₖ (b ⊗ₖ c)) * ofEquiv (Equiv.prodAssoc X Y₁ Z) = ofEquiv (Equiv.prodAssoc X' Y₁' Z') * ((a ⊗ₖ b) ⊗ₖ c) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [kroneckerMap_apply, mul_assoc]

/-- **The coherence of the tensor rule with the reassociation**, from the naturality of the
multiplication maps and their associativity (`jt_assoc_mat'`), cancelling the coisometry
`J_(AB,C) (J_(A,B) ⊗ 1)`. -/
theorem coherent_assoc (Al : Record.RegAlgebra Λ ℂ) (hA : Al.Assoc)
    (PA : Record.RefPassage Λ A ℂ) (PB : Record.RefPassage Λ B ℂ) (PAB : Record.RefPassage Λ (A × B) ℂ)
    (hPB : PB.PassLeft Al) (hAB : PAB = PA.cable PB)
    (PA' : Record.RefPassage Λ A' ℂ) (PB' : Record.RefPassage Λ B' ℂ) (PAB' : Record.RefPassage Λ (A' × B') ℂ)
    (hPB' : PB'.PassLeft Al) (hAB' : PAB' = PA'.cable PB')
    (iAB : Record.jt Al PA B * (Record.jt Al PA B)ᴴ = 1) (iABC : Record.jt Al PAB C * (Record.jt Al PAB C)ᴴ = 1)
    (Ua : Matrix (Λ × A') (Λ × A) ℂ) (Ub : Matrix (Λ × B') (Λ × B) ℂ) (Uc : Matrix (Λ × C') (Λ × C) ℂ)
    (Uab : Matrix (Λ × (A' × B')) (Λ × (A × B)) ℂ) (Ubc : Matrix (Λ × (B' × C')) (Λ × (B × C)) ℂ)
    (Uabc : Matrix (Λ × ((A' × B') × C')) (Λ × ((A × B) × C)) ℂ)
    (Uabc' : Matrix (Λ × (A' × (B' × C'))) (Λ × (A × (B × C))) ℂ)
    (nab : Uab * Record.jt Al PA B = Record.jt Al PA' B' * (Ua ⊗ₖ Ub))
    (nbc : Ubc * Record.jt Al PB C = Record.jt Al PB' C' * (Ub ⊗ₖ Uc))
    (nabc : Uabc * Record.jt Al PAB C = Record.jt Al PAB' C' * (Uab ⊗ₖ Uc))
    (nabc' : Uabc' * Record.jt Al PA (B × C) = Record.jt Al PA' (B' × C') * (Ua ⊗ₖ Ubc)) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A' B' C')ᴴ) * Uabc =
      Uabc' * ((1 : Matrix Λ Λ ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A B C)ᴴ) := by
  set Q := Record.jt Al PAB C * (Record.jt Al PA B ⊗ₖ (1 : Matrix (Λ × C) (Λ × C) ℂ))
  have hQ : Q * Qᴴ = 1 := by
    simp only [Q, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Record.jt Al PA B ⊗ₖ _), ← mul_kronecker_mul, iAB,
      Matrix.one_mul, one_kronecker_one, Matrix.one_mul, iABC]
  have cancel : ∀ {Z : Type} {M N : Matrix Z (Λ × ((A × B) × C)) ℂ}, M * Q = N * Q → M = N := by
    intro Z M N h
    have e := congrArg (· * Qᴴ) h
    simpa only [Matrix.mul_assoc, hQ, Matrix.mul_one] using e
  have assocU := jt_assoc_mat' (Y₃ := C) Al hA PA PB hPB PAB hAB
  have assoc_p := jt_assoc_mat' (Y₃ := C') Al hA PA' PB' hPB' PAB' hAB'
  have s1 : Uabc * Q = Record.jt Al PAB' C' * (Record.jt Al PA' B' ⊗ₖ (1 : Matrix (Λ × C') (Λ × C') ℂ)) *
      ((Ua ⊗ₖ Ub) ⊗ₖ Uc) := by
    simp only [Q]
    rw [← Matrix.mul_assoc, nabc, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, nab]
  have s2 : Uabc' * (Record.jt Al PA (B × C) * ((1 : Matrix (Λ × A) (Λ × A) ℂ) ⊗ₖ Record.jt Al PB C)) =
      Record.jt Al PA' (B' × C') * ((1 : Matrix (Λ × A') (Λ × A') ℂ) ⊗ₖ Record.jt Al PB' C') *
        (Ua ⊗ₖ (Ub ⊗ₖ Uc)) := by
    rw [← Matrix.mul_assoc, nabc', Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, nbc]
  apply cancel
  calc ((1 : Matrix Λ Λ ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A' B' C')ᴴ) * Uabc * Q
      = (((1 : Matrix Λ Λ ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A' B' C')ᴴ) * Record.jt Al PAB' C' *
          (Record.jt Al PA' B' ⊗ₖ (1 : Matrix (Λ × C') (Λ × C') ℂ))) * ((Ua ⊗ₖ Ub) ⊗ₖ Uc) := by
        rw [Matrix.mul_assoc, s1]; simp only [Matrix.mul_assoc]
    _ = Record.jt Al PA' (B' × C') * ((1 : Matrix (Λ × A') (Λ × A') ℂ) ⊗ₖ Record.jt Al PB' C') *
          ((Ua ⊗ₖ (Ub ⊗ₖ Uc)) * ofEquiv (Equiv.prodAssoc (Λ × A) (Λ × B) (Λ × C))) := by
        rw [assoc_p, kron_assoc_ofEquiv_rect]; simp only [Matrix.mul_assoc]
    _ = Uabc' * (Record.jt Al PA (B × C) * ((1 : Matrix (Λ × A) (Λ × A) ℂ) ⊗ₖ Record.jt Al PB C)) *
          ofEquiv (Equiv.prodAssoc (Λ × A) (Λ × B) (Λ × C)) := by
        rw [s2]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.mul_assoc Uabc', ← assocU]; simp only [Q, Matrix.mul_assoc]

/-- Transport along letter unitaries is coherent with the right unitor. -/
theorem coherent_rightUnitor (c : Matrix (A × Λ) (Λ × A) ℂ) (hc : cᴴ * c = 1)
    (Ua : Matrix (Λ × A') (Λ × A) ℂ) (E : Matrix (Λ × Unit) (Λ × Unit) ℂ) (hE : E = 1) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat A') * (rtensorMat Ua Unit * ltensorMat c E) =
      Ua * ((1 : Matrix Λ Λ ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat A) := by
  subst hE
  rw [ltensorMat_one c hc, Matrix.mul_one]
  ext ⟨i, y⟩ ⟨j, y', ⟨⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.rightUnitorMat, rtensorMat, of_apply]
  simp

/-- Transport along letter unitaries is coherent with the left unitor. -/
theorem coherent_leftUnitor (Ua : Matrix (Λ × A') (Λ × A) ℂ) (E : Matrix (Λ × Unit) (Λ × Unit) ℂ)
    (hE : E = 1) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat A') *
        (rtensorMat E A' * ltensorMat (coordinateCodeExchange (D := Λ) (X := Unit)) Ua) =
      Ua * ((1 : Matrix Λ Λ ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat A) := by
  subst hE
  rw [rtensorMat_one, Matrix.one_mul]
  ext ⟨i, y⟩ ⟨j, ⟨⟩, y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.leftUnitorMat, ltensorMat, passInMat, coordinateCodeExchange, of_apply,
    conjTranspose_apply, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id]
  simp
  all_goals
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp

end Coherence

section WordMaps

variable {L : Type}

/-- The opened reassociation of three words. -/
abbrev wordAssocW (Y : L → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (k : ℕ) (u v w : Word L) :
    Matrix (Fin k × wordTy Y (.tensor u (.tensor v w))) (Fin k × wordTy Y (.tensor (.tensor u v) w)) ℂ :=
  (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ

/-- The opened left unit map of a word. -/
abbrev wordLeftUnitW (Y : L → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (k : ℕ) (u : Word L) :
    Matrix (Fin k × wordTy Y u) (Fin k × wordTy Y (.tensor .empty u)) ℂ :=
  (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat (wordTy Y u)

/-- The opened right unit map of a word. -/
abbrev wordRightUnitW (Y : L → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (k : ℕ) (u : Word L) :
    Matrix (Fin k × wordTy Y u) (Fin k × wordTy Y (.tensor u .empty)) ℂ :=
  (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (wordTy Y u)

end WordMaps

section Words

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))
  {Y' : L → Type} [∀ a, Fintype (Y' a)] [∀ a, DecidableEq (Y' a)] (P' : ∀ a, F.Carrier (Y' a))
  (pass' : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P' w) sort R.ι) (V * Vᴴ))
  (U : ∀ a, Matrix (Fin k × Y' a) (Fin k × Y a) ℂ)

/-- **The unitary of a word**, extended from the letters by the tensor rule. -/
def wordU : ∀ w : Word L, Matrix (Fin k × wordTy Y' w) (Fin k × wordTy Y w) ℂ
  | .empty => (1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ)
  | .letter a => U a
  | .tensor u w => rtensorMat (wordU u) (wordTy Y' w) *
      ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU w)

/-- **The unitaries of the words are bimodule matrices.** -/
theorem wordU_bim
    (hU : ∀ a, OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.letter a))
      (wordData R hV hp P' pass' (.letter a)) (U a)) :
    ∀ w, OpenedCarrierData.IsBimMat (wordData R hV hp P pass w) (wordData R hV hp P' pass' w)
      (wordU R P U w)
  | .empty => by exact OpenedCarrierData.isBimMat_one (wordData R hV hp P pass .empty)
  | .letter a => hU a
  | .tensor u w =>
    (OpenedCarrierData.isBimMat_ltensor (wordData R hV hp P pass u) (wordData R hV hp P pass w)
        (wordData R hV hp P' pass' w) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
        (pass (.tensor u w)) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
        (passesCarrier_tensor R hV hp _ _ (pass u) (pass' w)) (wordU_bim hU w)).comp
      (OpenedCarrierData.isBimMat_rtensor (wordData R hV hp P pass u) (wordData R hV hp P' pass' u)
        (wordData R hV hp P' pass' w) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
        (passesCarrier_tensor R hV hp _ _ (pass u) (pass' w)) _ (CodeFamily.compPass_tensor R _ _)
        (R.compPass_mul' _) (pass' (.tensor u w)) (wordU_bim hU u))

/-- **The unitaries of the words are unitary.** -/
theorem wordU_unitary (uU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1) :
    ∀ w, (wordU R P U w)ᴴ * wordU R P U w = 1 ∧ wordU R P U w * (wordU R P U w)ᴴ = 1
  | .empty => by
    constructor
    · ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
      show ∑ q : Fin k × Unit, star ((1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ) q (i, ())) *
          (1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ) q (j, ()) =
        (1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ) (i, ()) (j, ())
      simp [Matrix.one_apply, eq_comm]
    · ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
      show ∑ q : Fin k × Unit, (1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ) (i, ()) q *
          star ((1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ) (j, ()) q) =
        (1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ) (i, ()) (j, ())
      simp [Matrix.one_apply]
  | .letter a => uU a
  | .tensor u w => by
    obtain ⟨a₁, a₂⟩ := wordU_unitary uU u
    obtain ⟨b₁, b₂⟩ := wordU_unitary uU w
    have cu := (R.compPass_unitary' (wordCar P u)).1
    have cu' := (R.compPass_unitary' (wordCar P u)).2
    change (rtensorMat (wordU R P U u) (wordTy Y' w) *
        ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w))ᴴ *
        (rtensorMat (wordU R P U u) (wordTy Y' w) *
          ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w)) = 1 ∧
      (rtensorMat (wordU R P U u) (wordTy Y' w) *
          ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w)) *
        (rtensorMat (wordU R P U u) (wordTy Y' w) *
          ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w))ᴴ = 1
    rw [conjTranspose_mul, rtensorMat_adjoint, ltensorMat_adjoint]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rtensorMat _ _), ← rtensorMat_mul, a₁, rtensorMat_one,
        Matrix.one_mul, ← ltensorMat_mul _ cu', b₁, ltensorMat_one _ cu]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ltensorMat _ _), ← ltensorMat_mul _ cu', b₂,
        ltensorMat_one _ cu, Matrix.one_mul, ← rtensorMat_mul, a₂, rtensorMat_one]

/-- The record passage of the reference through a word carrier. -/
abbrev wordRecPass {Z : L → Type} [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] (Q : ∀ a, F.Carrier (Z a))
    (u : Word L) : Record.RefPassage (Fin k) (wordTy Z u) ℂ :=
  refPassageOf (F.compPass (wordCar Q u) sort R.ι) (R.compPass_unitary' _).1 (R.compPass_unitary' _).2

/-- The multiplication map of two words. -/
abbrev wordJ {Z : L → Type} [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] (Q : ∀ a, F.Carrier (Z a))
    (u : Word L) (W : Type) [Fintype W] [DecidableEq W] :
    Matrix (Fin k × (wordTy Z u × W)) ((Fin k × wordTy Z u) × (Fin k × W)) ℂ :=
  Record.jt (refRegAlgebra R.specialDaggerFrobenius) (wordRecPass R Q u) W

/-- **The word unitaries are natural for the multiplication maps**:
`U_(u w) J_(u,w) = J'_(u,w) (U_u ⊗ U_w)`. -/
theorem wordU_jt
    (hU : ∀ a, OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.letter a))
      (wordData R hV hp P' pass' (.letter a)) (U a)) (u w : Word L) :
    rtensorMat (wordU R P U u) (wordTy Y' w) * ltensorMat (F.compPass (wordCar P u) sort R.ι)
        (wordU R P U w) * wordJ R P u (wordTy Y w) =
      wordJ R P' u (wordTy Y' w) * (wordU R P U u ⊗ₖ wordU R P U w) := by
  have hl : ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w) * wordJ R P u (wordTy Y w) =
      wordJ R P u (wordTy Y' w) * ((1 : Matrix (Fin k × wordTy Y u) (Fin k × wordTy Y u) ℂ) ⊗ₖ wordU R P U w) :=
    jt_ltensor (refRegAlgebra R.specialDaggerFrobenius) (wordRecPass R P u)
      (R.compPass_unitary' _).1 (wordU R P U w)
      (OpenedCarrierData.leftMul_comm_of (wordU_bim R hV hp P pass P' pass' U hU w).1)
  have hr : rtensorMat (wordU R P U u) (wordTy Y' w) * wordJ R P u (wordTy Y' w) =
      wordJ R P' u (wordTy Y' w) * (wordU R P U u ⊗ₖ (1 : Matrix (Fin k × wordTy Y' w) (Fin k × wordTy Y' w) ℂ)) :=
    jt_rtensor (refRegAlgebra R.specialDaggerFrobenius) (wordRecPass R P u) (wordRecPass R P' u)
      (wordU R P U u)
      (OpenedCarrierData.passRight_comm_of (D₁ := wordData R hV hp P pass u)
        (D₂ := wordData R hV hp P' pass' u) (wordU_bim R hV hp P pass P' pass' U hU u).2)
  rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, hr, Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- **The word unitaries are coherent with the reassociations.** -/
theorem wordU_assoc
    (hU : ∀ a, OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.letter a))
      (wordData R hV hp P' pass' (.letter a)) (U a)) (u v w : Word L) :
    wordAssocW Y' k u v w * wordU R P U (.tensor (.tensor u v) w) =
      wordU R P U (.tensor u (.tensor v w)) * wordAssocW Y k u v w :=
  coherent_assoc (refRegAlgebra R.specialDaggerFrobenius) (refRegAlgebra_assoc _)
    (wordRecPass R P u) (wordRecPass R P v) (wordRecPass R P (.tensor u v))
    (wordData R hV hp P pass v).recPass_passLeft
    (OpenedCarrierData.recPass_tensor (wordData R hV hp P pass u) (wordData R hV hp P pass v) _
      (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor u v)))
    (wordRecPass R P' u) (wordRecPass R P' v) (wordRecPass R P' (.tensor u v))
    (wordData R hV hp P' pass' v).recPass_passLeft
    (OpenedCarrierData.recPass_tensor (wordData R hV hp P' pass' u) (wordData R hV hp P' pass' v) _
      (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass' (.tensor u v)))
    (OpenedCarrierData.jMat_coisometry (wordData R hV hp P pass u) (wordData R hV hp P pass v))
    (OpenedCarrierData.jMat_coisometry (wordData R hV hp P pass (.tensor u v)) (wordData R hV hp P pass w))
    (wordU R P U u) (wordU R P U v) (wordU R P U w) (wordU R P U (.tensor u v)) (wordU R P U (.tensor v w))
    (wordU R P U (.tensor (.tensor u v) w)) (wordU R P U (.tensor u (.tensor v w)))
    (wordU_jt R hV hp P pass P' pass' U hU u v) (wordU_jt R hV hp P pass P' pass' U hU v w)
    (wordU_jt R hV hp P pass P' pass' U hU (.tensor u v) w)
    (wordU_jt R hV hp P pass P' pass' U hU u (.tensor v w))

/-- **The word unitaries are coherent with the right unit maps.** -/
theorem wordU_rightUnitor (u : Word L) :
    wordRightUnitW Y' k u * wordU R P U (.tensor u .empty) = wordU R P U u * wordRightUnitW Y k u :=
  coherent_rightUnitor (F.compPass (wordCar P u) sort R.ι) (R.compPass_unitary' _).1 (wordU R P U u)
    (wordU R P U .empty) rfl

/-- **The word unitaries are coherent with the left unit maps.** -/
theorem wordU_leftUnitor (u : Word L) :
    wordLeftUnitW Y' k u * wordU R P U (.tensor .empty u) = wordU R P U u * wordLeftUnitW Y k u := by
  have hc : F.compPass (wordCar P .empty) sort R.ι = coordinateCodeExchange (D := Fin k) (X := Unit) :=
    CodeFamily.compPass_copiesCarrier (F := F) (Y := Unit) sort R.ι R.iso
  have h := coherent_leftUnitor (wordU R P U u) (wordU R P U .empty) rfl
  rw [← hc] at h
  exact h

end Words

section Transport

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}
  {Y' : L → Type} [∀ a, Fintype (Y' a)] [∀ a, DecidableEq (Y' a)] {P' : ∀ a, F.Carrier (Y' a)}
  {pass' : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P' w) sort R.ι) (V * Vᴴ)}
  {U : ∀ a, Matrix (Fin k × Y' a) (Fin k × Y a) ℂ}

/-- **An opened bank transported along unitary bimodule matrices of the letters** (Lemma 15.16). -/
def OpenedBank.transport (B' : OpenedBank R hV hp P' pass')
    (hU : ∀ a, OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.letter a))
      (wordData R hV hp P' pass' (.letter a)) (U a))
    (uU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1) :
    OpenedBank R hV hp P pass where
  mem u v := {g | ∃ g' ∈ B'.mem u v, g = (wordU R P U v)ᴴ * g' * wordU R P U u}
  bim := by
    rintro u v _ ⟨g', hg', rfl⟩
    have h := ((wordU_bim R hV hp P pass P' pass' U hU u).comp (B'.bim hg')).comp
      (wordU_bim R hV hp P pass P' pass' U hU v).adjoint
    rw [Matrix.mul_assoc]
    exact h
  id_mem u := ⟨1, B'.id_mem u, by rw [Matrix.mul_one, (wordU_unitary R P U uU u).1]⟩
  comp_mem := by
    rintro u v w _ _ ⟨g', hg', rfl⟩ ⟨h', hh', rfl⟩
    refine ⟨h' * g', B'.comp_mem hg' hh', ?_⟩
    have e := (wordU_unitary R P U uU v).2
    calc (wordU R P U w)ᴴ * h' * wordU R P U v * ((wordU R P U v)ᴴ * g' * wordU R P U u)
        = (wordU R P U w)ᴴ * h' * (wordU R P U v * (wordU R P U v)ᴴ) * g' * wordU R P U u := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  adjoint_mem := by
    rintro u v _ ⟨g', hg', rfl⟩
    exact ⟨g'ᴴ, B'.adjoint_mem hg', by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]⟩
  rtensor_mem := by
    rintro u v w _ ⟨g', hg', rfl⟩
    refine ⟨_, B'.rtensor_mem w hg', ?_⟩
    have hg : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v)
        ((wordU R P U v)ᴴ * g' * wordU R P U u) := by
      have h := ((wordU_bim R hV hp P pass P' pass' U hU u).comp (B'.bim hg')).comp
        (wordU_bim R hV hp P pass P' pass' U hU v).adjoint
      rw [Matrix.mul_assoc]
      exact h
    have ic : rtensorMat ((wordU R P U v)ᴴ * g' * wordU R P U u) (wordTy Y' w) *
        ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w) =
        ltensorMat (F.compPass (wordCar P v) sort R.ι) (wordU R P U w) *
          rtensorMat ((wordU R P U v)ᴴ * g' * wordU R P U u) (wordTy Y w) :=
      OpenedCarrierData.rtensor_ltensor_interchange (wordData R hV hp P pass u)
        (wordData R hV hp P pass v) (wordData R hV hp P pass w) (wordData R hV hp P' pass' w) hg
        (wordU_bim R hV hp P pass P' pass' U hU w)
    have cu := (R.compPass_unitary' (wordCar P v)).1
    have cu' := (R.compPass_unitary' (wordCar P v)).2
    obtain ⟨b₁, -⟩ := wordU_unitary R P U uU w
    change rtensorMat ((wordU R P U v)ᴴ * g' * wordU R P U u) (wordTy Y w) =
      (rtensorMat (wordU R P U v) (wordTy Y' w) *
        ltensorMat (F.compPass (wordCar P v) sort R.ι) (wordU R P U w))ᴴ * rtensorMat g' (wordTy Y' w) *
      (rtensorMat (wordU R P U u) (wordTy Y' w) *
        ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w))
    rw [conjTranspose_mul, rtensorMat_adjoint, ltensorMat_adjoint]
    calc rtensorMat ((wordU R P U v)ᴴ * g' * wordU R P U u) (wordTy Y w)
        = ltensorMat (F.compPass (wordCar P v) sort R.ι) ((wordU R P U w)ᴴ * wordU R P U w) *
            rtensorMat ((wordU R P U v)ᴴ * g' * wordU R P U u) (wordTy Y w) := by
          rw [b₁, ltensorMat_one _ cu, Matrix.one_mul]
      _ = ltensorMat (F.compPass (wordCar P v) sort R.ι) (wordU R P U w)ᴴ *
            (rtensorMat ((wordU R P U v)ᴴ * g' * wordU R P U u) (wordTy Y' w) *
              ltensorMat (F.compPass (wordCar P u) sort R.ι) (wordU R P U w)) := by
          rw [ltensorMat_mul _ cu', Matrix.mul_assoc]
          exact congrArg _ ic.symm
      _ = _ := by
          rw [rtensorMat_mul, rtensorMat_mul]
          simp only [Matrix.mul_assoc]
  ltensor_mem := by
    rintro u v w _ ⟨g', hg', rfl⟩
    refine ⟨_, B'.ltensor_mem w hg', ?_⟩
    have ic : rtensorMat (wordU R P U w) (wordTy Y' v) * ltensorMat (F.compPass (wordCar P w) sort R.ι) g' =
        ltensorMat (F.compPass (wordCar P' w) sort R.ι) g' * rtensorMat (wordU R P U w) (wordTy Y' u) :=
      OpenedCarrierData.rtensor_ltensor_interchange (wordData R hV hp P pass w)
        (wordData R hV hp P' pass' w) (wordData R hV hp P' pass' u) (wordData R hV hp P' pass' v)
        (wordU_bim R hV hp P pass P' pass' U hU w) (B'.bim hg')
    have cu := (R.compPass_unitary' (wordCar P w)).1
    have cu' := (R.compPass_unitary' (wordCar P w)).2
    obtain ⟨b₁, -⟩ := wordU_unitary R P U uU w
    change ltensorMat (F.compPass (wordCar P w) sort R.ι) ((wordU R P U v)ᴴ * g' * wordU R P U u) =
      (rtensorMat (wordU R P U w) (wordTy Y' v) *
        ltensorMat (F.compPass (wordCar P w) sort R.ι) (wordU R P U v))ᴴ *
        ltensorMat (F.compPass (wordCar P' w) sort R.ι) g' *
      (rtensorMat (wordU R P U w) (wordTy Y' u) *
        ltensorMat (F.compPass (wordCar P w) sort R.ι) (wordU R P U u))
    rw [conjTranspose_mul, rtensorMat_adjoint, ltensorMat_adjoint]
    have ic' : ltensorMat (F.compPass (wordCar P' w) sort R.ι) g' * rtensorMat (wordU R P U w) (wordTy Y' u) =
        rtensorMat (wordU R P U w) (wordTy Y' v) * ltensorMat (F.compPass (wordCar P w) sort R.ι) g' :=
      ic.symm
    calc ltensorMat (F.compPass (wordCar P w) sort R.ι) ((wordU R P U v)ᴴ * g' * wordU R P U u)
        = ltensorMat (F.compPass (wordCar P w) sort R.ι) (wordU R P U v)ᴴ *
            (rtensorMat ((wordU R P U w)ᴴ * wordU R P U w) (wordTy Y' v) *
              ltensorMat (F.compPass (wordCar P w) sort R.ι) g') *
            ltensorMat (F.compPass (wordCar P w) sort R.ι) (wordU R P U u) := by
          rw [b₁, rtensorMat_one, Matrix.one_mul, ← ltensorMat_mul _ cu', ← ltensorMat_mul _ cu']
      _ = _ := by
          rw [rtensorMat_mul, Matrix.mul_assoc (rtensorMat _ _), ← ic']
          simp only [Matrix.mul_assoc]
  assoc_mem u v w := ⟨_, B'.assoc_mem u v w, by
    rw [Matrix.mul_assoc, wordU_assoc R hV hp P pass P' pass' U hU u v w, ← Matrix.mul_assoc, (wordU_unitary R P U uU _).1,
      Matrix.one_mul]⟩
  leftUnitor_mem u := ⟨_, B'.leftUnitor_mem u, by
    show wordLeftUnitW Y k u = (wordU R P U u)ᴴ * wordLeftUnitW Y' k u * wordU R P U (.tensor .empty u)
    rw [Matrix.mul_assoc, wordU_leftUnitor R P U u, ← Matrix.mul_assoc, (wordU_unitary R P U uU _).1,
      Matrix.one_mul]⟩
  rightUnitor_mem u := ⟨_, B'.rightUnitor_mem u, by
    show wordRightUnitW Y k u = (wordU R P U u)ᴴ * wordRightUnitW Y' k u * wordU R P U (.tensor u .empty)
    rw [Matrix.mul_assoc, wordU_rightUnitor R P U u, ← Matrix.mul_assoc, (wordU_unitary R P U uU _).1,
      Matrix.one_mul]⟩
  finite u v := by
    let κ : Matrix (Fin k × wordTy Y' v) (Fin k × wordTy Y' u) ℂ →ₗ[ℂ]
        Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ :=
      { toFun := fun g' => (wordU R P U v)ᴴ * g' * wordU R P U u
        map_add' := fun g h => by simp only [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c g => by simp only [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    refine ((B'.finite u v).image (fun l => l.map κ)).subset ?_
    rintro _ ⟨g, ⟨g', hg', rfl⟩, hne, rfl⟩
    refine ⟨ℂ ∙ g', ⟨g', hg', ?_, rfl⟩, ?_⟩
    · rintro rfl; apply hne; simp
    · change Submodule.map κ (ℂ ∙ g') = ℂ ∙ ((wordU R P U v)ᴴ * g' * wordU R P U u)
      rw [Submodule.map_span, Set.image_singleton]
      rfl

end Transport

end SymPlGH.Evaluation.Odd.Fine

module

public import SymPlGH.Evaluation.Odd.Record.TwistSupportData
public import SymPlGH.Evaluation.Odd.Record.DoubledTests
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

@[expose] public section

attribute [local simp] Function.swap

/-!
# Composites of terms with lifts are twisted and right linear, and their squares are central

Lemma 13.27 (every term is twisted by its top list), Lemma 15.17 and Theorem 15.20 (the scalar
assertion at the root), Lemma 12.7 (the port tests), read in the labelled frame of
Section 14: a node of twist `t` reads its resolution through the twist `A_t`, so the value at the
unit of a term with lifts is twisted by the stored list `α_g A_t` of its top node.

* `RecordDatum.mulVec_star_of_unitary`, `RecordDatum.TwistedBy.adj`: a unitary automorphism of the frame product
  commutes with the involution, so the adjoint of a map twisted by it is twisted by its adjoint.
* `RecordDatum.rightLin_adj_of_unitary`: right linearity passes to the adjoint through unitary passages.
* `LiftedLetters.wordPassageAt_cinv_eq_adj`: the passages of the untyped words at their lifts are unitary; the
  product and unit laws of the passages of the letters at their lifts are `LiftedLetters.passLeft_passage` and
  `LiftedLetters.passUnit_passage`.
* `adj_storedList`, `storedList_mulHom`, `storedList_adj_mul`: the stored lists are unitary automorphisms, closed under
  adjoints.
* `twX_twistedBy`: the value at the unit of a term with lifts is twisted by the stored list of its top node.
* `TwRootTerm`, `TwRootTerm.twisted`, `TwRootTerm.rightLin`: the composites of terms with lifts at one right lift and
  their adjoints; each is twisted by a stored list and right linear through the passages of its words.
* `twGramValue`, `twAdj_mul_eq_leftMul_gramValue`, `TwRootTerm.isCentral_gramValue`: the square of such a map from the
  unit word is the left multiplication by its value at the unit, and that value is central.
* `TwRootScalarAt`: **the scalar assertion at the root for these composites** (Section 15).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen

/-! ## Unitary automorphisms of the frame product and the involution -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **A unitary automorphism of the frame product commutes with the involution**: `φ m = m (φ ⊗ φ)` and `φ^* φ = 1`
give `φ x^♯ = (φ x)^♯`. -/
theorem mulVec_star_of_unitary {φ : Matrix R.Reg R.Reg L.K} (hm : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (hu : R.adj φ * φ = 1) (x : R.Reg → L.K) : φ *ᵥ R.star x = R.star (φ *ᵥ x) := by
  have hu' : φ * R.adj φ = 1 := mul_eq_one_comm.mp hu
  have hconj : ∀ y, R.leftMul (φ *ᵥ y) = φ * R.leftMul y * R.adj φ := fun y => by
    have h := R.leftMul_of_mul_eq laws hm y
    rw [R.leftMulR_eq laws, R.leftMulR_eq laws] at h
    rw [h, Matrix.mul_assoc, hu', Matrix.mul_one]
  apply leftMul_injective laws
  rw [hconj, ← adj_leftMul' laws, ← adj_leftMul' laws, hconj, R.adj_mul, R.adj_mul, R.adj_adj laws,
    Matrix.mul_assoc]

/-- **The adjoint of a map twisted by a unitary automorphism `φ` of the frame product is twisted by `φ^*`.** -/
theorem TwistedBy.adj {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    {φ : Matrix R.Reg R.Reg L.K} (hm : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (hu : R.adj φ * φ = 1)
    {X : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hX : R.TwistedBy laws φ X) :
    R.TwistedBy laws (R.adj φ) (R.adj X) := by
  intro y
  set x := R.adj φ *ᵥ R.star y with hxdef
  have hx : φ *ᵥ x = R.star y := by
    rw [hxdef, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hu, Matrix.one_mulVec]
  have hφs : φ *ᵥ R.star x = y := by
    rw [mulVec_star_of_unitary laws hm hu, hx, star_star laws]
  have hxs : R.star x = R.adj φ *ᵥ y := by
    calc R.star x = (R.adj φ * φ) *ᵥ R.star x := by rw [hu, Matrix.one_mulVec]
      _ = R.adj φ *ᵥ y := by rw [← Matrix.mulVec_mulVec, hφs]
  have h1 := congrArg R.adj (hX x)
  rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_kronecker, R.adj_one, R.adj_one, R.adj_leftMul laws,
    R.adj_leftMul laws, hx, star_star laws, hxs] at h1
  exact h1.symm

include laws in
/-- The adjoint of the right action through a unitary passage is the right action of the adjoint element. -/
theorem adj_passRightAct_of_unitary {W : Type} [Fintype W] [DecidableEq W] {P : RefPassage R.Reg W L.K}
    (hP : P.cinv = R.adj P.c) {z w : R.Reg → L.K} (hzw : R.adj (R.rightMul z) = R.rightMul w) :
    R.adj (passRightAct (R.regAlgebra laws) P z) = passRightAct (R.regAlgebra laws) P w := by
  unfold passRightAct
  rw [R.adj_mul, R.adj_mul, hP, R.adj_adj laws, R.adj_kronecker, R.adj_one, ← hP, Matrix.mul_assoc]
  congr 2
  rw [rightMul_eq_rightMulR, hzw]
  rfl

/-- **Right linearity passes to the adjoint through unitary passages.** -/
theorem rightLin_adj_of_unitary {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    {PY : RefPassage R.Reg Y L.K} {PV : RefPassage R.Reg V L.K} (hY : PY.cinv = R.adj PY.c)
    (hV : PV.cinv = R.adj PV.c) {X : Matrix (R.Reg × V) (R.Reg × Y) L.K}
    (hX : RightLin (R.regAlgebra laws) PY PV X) : RightLin (R.regAlgebra laws) PV PY (R.adj X) := by
  intro w
  obtain ⟨z, hz⟩ := exists_adj_rightMul laws w
  have hzw : R.adj (R.rightMul z) = R.rightMul w := by rw [← hz, R.adj_adj laws]
  rw [← adj_passRightAct_of_unitary laws hY hzw, ← adj_passRightAct_of_unitary laws hV hzw, ← R.adj_mul,
    ← R.adj_mul, hX z]

end RecordDatum

/-! ## The passages of the untyped words at their lifts -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (laws : R.Laws)

/-- **The passages of the untyped words at their lifts are unitary**: the inverse passage is the adjoint. -/
theorem wordPassageAt_cinv_eq_adj (w : List (Fin n)) (l : H) :
    (wordPassageAt T.σ (T.passage laws) w l).cinv = R.adj (wordPassageAt T.σ (T.passage laws) w l).c := by
  rw [T.wordPassageAt_eq_reindex laws w l]
  simp only [RefPassage.reindex]
  rw [RecordDatum.wordPassage_cinv_eq_adj laws, RecordDatum.adj_submatrix]

end LiftedLetters

/-! ## The stored lists -/

section Stored

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {H : Type} [Group H]
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

include laws in
/-- **The adjoint of a stored list is a stored list**: `(α_g A_t)^* = α_(t⁻¹ g⁻¹) A_(t⁻¹)`. -/
theorem adj_storedList (hA : TwistLaws R A act) (g : R.Perms) (t : H) :
    R.adj (storedList R A g t) = storedList R A (act t⁻¹ g⁻¹) t⁻¹ := by
  unfold storedList
  rw [R.adj_mul, hA.adj_eq, R.adj_slotAction laws, hA.slotAction]

include laws in
/-- **The stored lists are automorphisms of the frame product.** -/
theorem storedList_mulHom (hA : TwistLaws R A act) (g : R.Perms) (t : H) :
    storedList R A g t * R.mul = R.mul * (storedList R A g t ⊗ₖ storedList R A g t) :=
  R.mulHom_mul (R.slotAction_mul_eq laws g) (hA.mul_hom t)

include laws in
/-- **The stored lists are unitary.** -/
theorem storedList_adj_mul (hA : TwistLaws R A act) (g : R.Perms) (t : H) :
    R.adj (storedList R A g t) * storedList R A g t = 1 := by
  unfold storedList
  rw [R.adj_mul, R.adj_slotAction laws, Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction g⁻¹),
    ← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one, Matrix.one_mul, hA.adj_mul]

end Stored

/-! ## Composites of terms with lifts -/

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)

/-- The list of the top node is the label at the root. -/
theorem twTopLabel_eq_top {G : Type} {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    twTopLabel readers e ℓ = Expr.top e ℓ := by
  cases e <;> rfl

/-- **The value at the unit of a term with lifts is twisted by the stored list of its top node** (Section 14):
by `α_g A_t`, `g` the label at its root and `t` the twist of its node. -/
theorem twX_twistedBy {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    R.TwistedBy laws (storedList R A (Expr.top e ℓ) (nodeTwist T.σ u v ρ)) (twX R laws T mat A readers Θ ρ e ℓ) :=
  R.liftTerm_twistedBy laws T.dim T.σ (T.passage laws) mat A hA.mul_hom readers Θ ρ e ℓ

/-- **Composites of terms with lifts and their adjoints at one right lift** (the lifted record terms of Lemma 15.24,
in the labelled frame): the values at the unit of the terms with lifts at the right lift `ρ`, their products and their
adjoints. -/
inductive TwRootTerm (ρ : H) : ∀ {u v : List (Fin n)},
    Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K → Prop
  | term {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
      TwRootTerm ρ (twX R laws T mat A readers Θ ρ e ℓ)
  | mul {u v w : List (Fin n)} {X : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim v) L.K}
      {Y : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K} :
      TwRootTerm ρ X → TwRootTerm ρ Y → TwRootTerm ρ (X * Y)
  | adj {u v : List (Fin n)} {X : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K} :
      TwRootTerm ρ X → TwRootTerm ρ (R.adj X)

variable {R laws T mat A readers Θ}

/-- **Every composite of terms with lifts and adjoints is twisted by a stored list** (Lemma 13.27, Section 14). -/
theorem TwRootTerm.twisted {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act) {ρ : H} {u v : List (Fin n)}
    {X : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K}
    (h : TwRootTerm R laws T mat A readers Θ ρ X) : ∃ g t, R.TwistedBy laws (storedList R A g t) X := by
  induction h with
  | term e ℓ => exact ⟨_, _, twX_twistedBy R laws T mat A readers Θ hA ρ e ℓ⟩
  | mul _ _ ihX ihY =>
    obtain ⟨g, t, hg⟩ := ihX
    obtain ⟨g', t', hg'⟩ := ihY
    exact ⟨_, _, storedList_mul laws hA g g' t t' ▸ hg.mul hg'⟩
  | adj _ ih =>
    obtain ⟨g, t, hg⟩ := ih
    exact ⟨_, _, adj_storedList laws hA g t ▸
      hg.adj laws (storedList_mulHom laws hA g t) (storedList_adj_mul laws hA g t)⟩

/-- **Every composite of terms with lifts and adjoints is right linear**
(Lemmas 13.19, 13.25, 13.27 and 15.24): through the
passages of its input and output words at their left lifts, when the readers are right linear. -/
theorem TwRootTerm.rightLin {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    {ρ : H} {u v : List (Fin n)} {X : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K}
    (h : TwRootTerm R laws T mat A readers Θ ρ X) :
    RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) X := by
  induction h with
  | term e ℓ =>
    exact R.liftTerm_rightLin laws T.dim T.σ (T.passage laws) (T.passLeft_passage laws) (T.passUnit_passage laws)
      mat A hA.mul_hom hA.mul_adj readers Θ hΘ ρ e ℓ
  | mul _ _ ihX ihY => exact ihX.mul ihY
  | adj _ ih =>
    exact RecordDatum.rightLin_adj_of_unitary laws (T.wordPassageAt_cinv_eq_adj laws _ _)
      (T.wordPassageAt_cinv_eq_adj laws _ _) ih

variable (T) in
/-- The value at the unit of the square of a map from the unit word (the lifted `gramValue`). -/
def twGramValue {w : List (Fin n)} (W : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim []) L.K) :
    R.Reg → L.K :=
  fun i => ∑ b, (R.adj W * W) (i, ()) (b, ()) * R.unit b

variable (laws) in
/-- **The square of a right linear map from the unit word is the left multiplication by its value at the unit.** -/
theorem twAdj_mul_eq_leftMul_gramValue {ρ : H} {w : List (Fin n)}
    {W : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim []) L.K}
    (hW : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ))
      (wordPassageAt T.σ (T.passage laws) w (leftLift T.σ w ρ)) W) (i b : R.Reg) :
    (R.adj W * W) (i, ()) (b, ()) = R.leftMul (twGramValue T W) i b := by
  have hG : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (R.adj W * W) :=
    (RecordDatum.rightLin_adj_of_unitary laws (T.wordPassageAt_cinv_eq_adj laws _ _)
      (T.wordPassageAt_cinv_eq_adj laws _ _) hW).mul hW
  rw [R.closed_eq_leftMul laws hG i b, RecordDatum.leftMul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  unfold twGramValue
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- **The square of a composite from the unit word has a central value at the unit**: it is twisted by `1` and right
linear. -/
theorem TwRootTerm.isCentral_gramValue {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    {ρ : H} {w : List (Fin n)} {W : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim []) L.K}
    (hW : TwRootTerm R laws T mat A readers Θ ρ W) : R.IsCentral (twGramValue T W) := by
  obtain ⟨g, t, hg⟩ := hW.twisted hA
  have hT : R.TwistedBy laws 1 (R.adj W * W) := by
    have := (hg.adj laws (storedList_mulHom laws hA g t) (storedList_adj_mul laws hA g t)).mul hg
    rwa [storedList_adj_mul laws hA g t] at this
  have hM : R.adj W * W = Matrix.of fun p q => R.leftMul (twGramValue T W) p.1 q.1 := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact twAdj_mul_eq_leftMul_gramValue laws (hW.rightLin hA hΘ) i b
  apply R.isCentral_of_ev
  intro y
  have hX := hT (R.ev y)
  rw [Matrix.one_mulVec, hM] at hX
  have key : R.leftMul (R.prod (twGramValue T W) (R.ev y)) = R.leftMul (R.prod (R.ev y) (twGramValue T W)) := by
    rw [← RecordDatum.leftMul_mul_leftMul laws, ← RecordDatum.leftMul_mul_leftMul laws]
    ext i b
    have h := congrFun (congrFun hX (i, ())) (b, ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.of_apply] at h ⊢
    exact h
  have h2 := congrArg (· *ᵥ R.unit) key
  simp only [RecordDatum.leftMul_mulVec_unit laws] at h2
  exact h2.symm

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreUnitImpl
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeDeadClasses
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImplsKeys

@[expose] public section

attribute [local simp] Function.swap

/-!
# The local super anti-isomorphism of a source on matrix units

See Lemma 17.20.

On a finite space let `F` and `G` be unital systems of `B × B` matrix units over the blocks with the same range
projection `P` (`UnitSys`), homogeneous of the degrees `π_p + π_q` for a grading `Γ`, and let `E` be even with
`E* E = E E* = κ P`, `κ ≠ 0` real. Suppose the source carries each unit of either system into the span of the
other, after the grading: `E F_{ipq} = (Σ K G) Γ^{π_p + π_q} E` and `E G_{ipq} = (Σ K' F) Γ^{π_p + π_q} E`
(`(6.6)`, with the parity of the input to the power of the degree of the coefficient).

* The twisted conjugates `T_{ipq} = (-1)^{π_p (π_p + π_q)} κ⁻¹ E F_{ipq} E* Γ^{π_p + π_q}` are again a unital system of
  matrix units (`edgeConj_unitSys`): the sign is that of the supertranspose.
* A unit system spans `(#blocks acting) · B²` dimensions (`finrank_unitSpan`); the conjugation is injective, so the
  two inclusions force the spans of `T` and `G` to agree, and the blocks killed by `F` and by `G` to be equally many
  (`edgeConj_span_eq`, `card_dead_eq`).
* The coefficients of `T` in `G`, cut to the blocks on which `G` acts, extended by a bijection of the blocks on which
  `F` and `G` vanish, are an even star automorphism of the blocks (`edgeAut`); its implementer is homogeneous
  (`blockAutImpl_homog`), and the source carries the units of `F` to the conjugates of the units of `G`
  (`exists_edgeImpl`):
  `E F_{ipq} = (-1)^{π_p (π_p + π_q)} (W G W⁻¹)_{ipq} Γ^{π_p + π_q} E`.
* The transposed inverse of an implementer (`UnitImpl.swapT`) conjugates a family as the implementer conjugates the
  transposed family at transposed indices (`UnitImpl.swapT_conj`), and keeps homogeneity (`UnitImpl.swapT_homog`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators ComplexOrder

section EdgeSource

variable {n : Type} [Fintype n] [DecidableEq n] {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-! ## Unital systems of matrix units on a range -/

/-- **A unital system of matrix units on the range of `P`**, closed under the adjoint. -/
structure UnitSys (P : Matrix n n ℂ) (F : Blk → Fin B → Fin B → Matrix n n ℂ) : Prop where
  mul : ∀ i p q i' p' q', F i p q * F i' p' q' = if i = i' ∧ q = p' then F i p q' else 0
  sum : ∑ i, ∑ p, F i p p = P
  adj : ∀ i p q, (F i p q)ᴴ = F i q p

/-- **The representation of the blocks by a family of operators**: `X ↦ Σ X_{ipq} F_{ipq}`. -/
def repU (F : Blk → Fin B → Fin B → Matrix n n ℂ) : BlockAlg Blk B →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ i, ∑ p, ∑ q, X i p q • F i p q
  map_add' X Y := by
    simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The representation of a block algebra element is the combination of the matrix units. -/
theorem repU_apply (F : Blk → Fin B → Fin B → Matrix n n ℂ) (X : BlockAlg Blk B) :
    repU F X = ∑ i, ∑ p, ∑ q, X i p q • F i p q := rfl

/-- The representation of a matrix unit is the corresponding unit matrix. -/
theorem repU_single (F : Blk → Fin B → Fin B → Matrix n n ℂ) (i : Blk) (p q : Fin B) :
    repU F (Pi.single i (Matrix.single p q 1)) = F i p q := by
  rw [repU_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  rw [Finset.sum_eq_single p (fun p' _ hp => by simp [Ne.symm hp]) (by simp)]
  rw [Finset.sum_eq_single q (fun q' _ hq => by simp [Ne.symm hq]) (by simp)]
  simp

/-- The representation intertwines conjugation by an implementer. -/
theorem repU_conj (F : Blk → Fin B → Fin B → Matrix n n ℂ) (I : UnitImpl Blk B) (i : Blk) (p q : Fin B) :
    repU F (I.conj (fun j r s => (Pi.single j (Matrix.single r s 1) : BlockAlg Blk B)) i p q) = I.conj F i p q := by
  simp only [UnitImpl.conj, map_sum, _root_.map_smul, repU_single]

/-- The span of a family of operators over the blocks and the matrix indices. -/
abbrev unitSpan (F : Blk → Fin B → Fin B → Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => F t.1 t.2.1 t.2.2)

/-- The representation lands in the span of the unit matrices. -/
theorem repU_mem_unitSpan (F : Blk → Fin B → Fin B → Matrix n n ℂ) (X : BlockAlg Blk B) :
    repU F X ∈ unitSpan F := by
  rw [repU_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, p, q), rfl⟩)

variable {P : Matrix n n ℂ} {F : Blk → Fin B → Fin B → Matrix n n ℂ}

namespace UnitSys

variable (hF : UnitSys P F)
include hF

/-- The support projection is absorbed on the left of each matrix unit. -/
theorem P_mul (i : Blk) (p q : Fin B) : P * F i p q = F i p q := by
  rw [← hF.sum]
  simp only [Finset.sum_mul, hF.mul, ite_and]
  simp

/-- The support projection is absorbed on the right of each matrix unit. -/
theorem mul_P (i : Blk) (p q : Fin B) : F i p q * P = F i p q := by
  rw [← hF.sum]
  simp only [Finset.mul_sum, hF.mul, ite_and]
  simp

/-- The support projection is absorbed on the right of the representation. -/
theorem repU_mul_P (X : BlockAlg Blk B) : repU F X * P = repU F X := by
  simp only [repU_apply, Finset.sum_mul, Matrix.smul_mul, hF.mul_P]

/-- A unit matrix times a represented element. -/
theorem unit_mul_repU (i : Blk) (p r : Fin B) (Y : BlockAlg Blk B) :
    F i p r * repU F Y = ∑ q, Y i r q • F i p q := by
  simp only [repU_apply, Finset.mul_sum, Matrix.mul_smul, hF.mul, smul_ite, smul_zero, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The representation is multiplicative. -/
theorem repU_mul (X Y : BlockAlg Blk B) : repU F (X * Y) = repU F X * repU F Y := by
  conv_rhs => rw [repU_apply]
  simp only [Finset.sum_mul, Matrix.smul_mul, hF.unit_mul_repU, Finset.smul_sum, smul_smul]
  rw [repU_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.mul_apply, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- The representation sends `1` to the support projection. -/
theorem repU_one : repU F (1 : BlockAlg Blk B) = P := by
  rw [repU_apply, ← hF.sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  simp [Matrix.one_apply]

/-- The representation sends the star to the adjoint. -/
theorem repU_star (X : BlockAlg Blk B) : repU F (star X) = (repU F X)ᴴ := by
  rw [repU_apply, repU_apply, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [conjTranspose_smul, hF.adj]
  rfl

/-- The support projection is idempotent. -/
theorem P_idem : P * P = P := by
  rw [← hF.repU_one, ← hF.repU_mul, mul_one]

/-- The support projection is self-adjoint. -/
theorem P_adj : Pᴴ = P := by
  rw [← hF.repU_one, ← hF.repU_star, star_one]

/-- A unit of a block is the corner unit of the block sandwiched by two units of the block. -/
theorem eq_sandwich (hB : 0 < B) (i : Blk) (p q : Fin B) :
    F i p q = F i p ⟨0, hB⟩ * F i ⟨0, hB⟩ ⟨0, hB⟩ * F i ⟨0, hB⟩ q := by
  rw [hF.mul, ite_eq_left ⟨rfl, rfl⟩, hF.mul, ite_eq_left ⟨rfl, rfl⟩]

/-- The matrix units of a dead block vanish. -/
theorem eq_zero_of_dead (hB : 0 < B) {i : Blk} (h : F i ⟨0, hB⟩ ⟨0, hB⟩ = 0) (p q : Fin B) : F i p q = 0 := by
  rw [hF.eq_sandwich hB, h, Matrix.mul_zero, Matrix.zero_mul]

/-- The corner of the representation of `X` at a live block reads the entry `X_{ipq}`. -/
theorem corner_repU (hB : 0 < B) (X : BlockAlg Blk B) (i : Blk) (p q : Fin B) :
    F i ⟨0, hB⟩ p * repU F X * F i q ⟨0, hB⟩ = X i p q • F i ⟨0, hB⟩ ⟨0, hB⟩ := by
  rw [hF.unit_mul_repU, Finset.sum_mul]
  simp only [Matrix.smul_mul, hF.mul, smul_ite, smul_zero]
  simp

/-- **The representation vanishes exactly on the blocks on which the units vanish.** -/
theorem repU_eq_zero_iff (hB : 0 < B) (X : BlockAlg Blk B) :
    repU F X = 0 ↔ ∀ i, F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 → X i = 0 := by
  constructor
  · intro h i hi
    ext p q
    have e := hF.corner_repU hB X i p q
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    exact (smul_eq_zero.mp e.symm).resolve_right hi
  · intro h
    rw [repU_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : F i ⟨0, hB⟩ ⟨0, hB⟩ = 0
    · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
        rw [hF.eq_zero_of_dead hB hi, smul_zero]
    · simp [h i hi]

end UnitSys


/-! ## The dimension of the span of a unit system -/

/-- **The span of a unit system has dimension `B²` per block on which it acts** (`B > 0`). -/
theorem UnitSys.finrank_unitSpan (hF : UnitSys P F) (hB : 0 < B) :
    Module.finrank ℂ (unitSpan F) = Fintype.card {i // F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} * (B * B) := by
  classical
  let f : {i // F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} × Fin B × Fin B → Matrix n n ℂ := fun t => F t.1.1 t.2.1 t.2.2
  have hspan : unitSpan F = Submodule.span ℂ (Set.range f) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, p, q⟩, rfl⟩
      by_cases hi : F i ⟨0, hB⟩ ⟨0, hB⟩ = 0
      · change F i p q ∈ _
        rw [hF.eq_zero_of_dead hB hi]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨(⟨i, hi⟩, p, q), rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨i, _⟩, p, q⟩, rfl⟩
      exact Submodule.subset_span ⟨(i, p, q), rfl⟩
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    obtain ⟨⟨i, hi⟩, p, q⟩ := t
    have e : F i ⟨0, hB⟩ p * (∑ t, g t • f t) * F i q ⟨0, hB⟩ = g (⟨i, hi⟩, p, q) • F i ⟨0, hB⟩ ⟨0, hB⟩ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single (⟨i, hi⟩, p, q)]
      · simp [f, Matrix.mul_smul, Matrix.smul_mul, hF.mul]
      · rintro ⟨⟨j, hj⟩, p', q'⟩ _ hne
        simp only [f, Matrix.mul_smul, Matrix.smul_mul]
        rw [hF.mul]
        by_cases h1 : i = j ∧ p = p'
        · obtain ⟨rfl, rfl⟩ := h1
          rw [ite_eq_left ⟨rfl, rfl⟩, hF.mul, ite_eq_right, smul_zero]
          rintro ⟨-, rfl⟩
          exact hne rfl
        · rw [ite_eq_right h1, Matrix.zero_mul, smul_zero]
      · simp
    rw [hg, Matrix.mul_zero, Matrix.zero_mul] at e
    exact (smul_eq_zero.mp e.symm).resolve_right hi
  rw [hspan, finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]

/-! ## Powers of the grading -/

/-- **The power `Γ^s` of the grading.** -/
def gpow (Γ : Matrix n n ℂ) (s : ZMod 2) : Matrix n n ℂ := if s = 0 then 1 else Γ

/-- The grading power at `0` is the identity. -/
theorem gpow_zero (Γ : Matrix n n ℂ) : gpow Γ 0 = 1 := by
  unfold gpow; exact ite_eq_left rfl

/-- The grading power at `1` is the grading. -/
theorem gpow_one (Γ : Matrix n n ℂ) : gpow Γ 1 = Γ := by
  unfold gpow; exact ite_eq_right (by decide)

variable {Γ : Matrix n n ℂ}

/-- A grading power is the identity or the grading. -/
theorem gpow_cases (s : ZMod 2) : gpow Γ s = 1 ∨ gpow Γ s = Γ := by
  rcases zmod2_cases s with rfl | rfl
  · exact Or.inl (gpow_zero Γ)
  · exact Or.inr (gpow_one Γ)

/-- For an involutive grading, grading powers multiply by adding exponents. -/
theorem gpow_add (hΓ : Γ * Γ = 1) (s t : ZMod 2) : gpow Γ (s + t) = gpow Γ s * gpow Γ t := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
  · simp [gpow_zero]
  · simp [gpow_zero]
  · simp [gpow_zero]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, gpow_zero, gpow_one, hΓ]

/-- For an involutive grading, each grading power squares to the identity. -/
theorem gpow_mul_self (hΓ : Γ * Γ = 1) (s : ZMod 2) : gpow Γ s * gpow Γ s = 1 := by
  rw [← gpow_add hΓ, show s + s = 0 by rcases zmod2_cases s with rfl | rfl <;> decide, gpow_zero]

/-- Grading powers commute with maps commuting with the grading. -/
theorem gpow_comm {X : Matrix n n ℂ} (h : Γ * X = X * Γ) (s : ZMod 2) : gpow Γ s * X = X * gpow Γ s := by
  rcases gpow_cases (Γ := Γ) s with e | e <;> rw [e]
  · rw [Matrix.one_mul, Matrix.mul_one]
  · exact h

/-- For a self-adjoint grading, grading powers are self-adjoint. -/
theorem gpow_adj (hΓa : Γᴴ = Γ) (s : ZMod 2) : (gpow Γ s)ᴴ = gpow Γ s := by
  rcases gpow_cases (Γ := Γ) s with e | e <;> rw [e]
  · exact conjTranspose_one
  · exact hΓa

/-- A homogeneous operator of degree `d` passes `Γ^s` with the sign `(-1)^(s d)`. -/
theorem gpow_mul_of_graded (hΓ : Γ * Γ = 1) {X : Matrix n n ℂ} {d : ZMod 2} (h : Γ * X * Γ = sgn d • X)
    (s : ZMod 2) : gpow Γ s * X = sgn (s * d) • (X * gpow Γ s) := by
  rcases zmod2_cases s with rfl | rfl
  · rw [gpow_zero, zero_mul, sgn_zero, one_smul, Matrix.one_mul, Matrix.mul_one]
  · rw [gpow_one, one_mul]
    calc Γ * X = Γ * X * Γ * Γ := by rw [Matrix.mul_assoc _ Γ Γ, hΓ, Matrix.mul_one]
      _ = _ := by rw [h, Matrix.smul_mul]

/-- **A family homogeneous of the degrees `π_p + π_q`.** -/
def GradedFam (Γ : Matrix n n ℂ) (upar : Blk → Fin B → ZMod 2) (F : Blk → Fin B → Fin B → Matrix n n ℂ) : Prop :=
  ∀ i p q, Γ * F i p q * Γ = sgn (upar i p + upar i q) • F i p q

/-! ## The twisted conjugates of a unit system by the source -/

variable {E : Matrix n n ℂ} {κ : ℂ}

/-- **The data of a source on a range**: `Γ` a self-adjoint involution commuting with `P` and `E`, and
`E* E = E E* = κ P` with `κ` real and nonzero. -/
structure SourceData (P Γ E : Matrix n n ℂ) (κ : ℂ) : Prop where
  sq : Γ * Γ = 1
  adj : Γᴴ = Γ
  comm_P : Γ * P = P * Γ
  comm_E : Γ * E = E * Γ
  left : Eᴴ * E = κ • P
  right : E * Eᴴ = κ • P
  ne : κ ≠ 0
  real : star κ = κ

namespace SourceData

variable (hS : SourceData P Γ E κ)
include hS

/-- The grading commutes with the adjoint edge. -/
theorem comm_Eadj : Γ * Eᴴ = Eᴴ * Γ := by
  have h := congrArg conjTranspose hS.comm_E
  rw [conjTranspose_mul, conjTranspose_mul, hS.adj] at h
  exact h.symm

/-- The edge absorbs the support projection on the right. -/
theorem E_mul_P (hP : P * P = P) : E * P = E := by
  have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have h : (E * (1 - P))ᴴ * (E * (1 - P)) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hS.left, Matrix.smul_mul, hP1, smul_zero,
      Matrix.mul_zero]
  have h0 := (trace_conjTranspose_mul_self_eq_zero_iff (A := E * (1 - P))).mp (by rw [h, trace_zero])
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
  exact h0.symm

/-- **The product of two conjugates by the source** is the conjugate of the product, after the grading. -/
theorem conj_mul {X Y : Matrix n n ℂ} (hX : X * P = X) {t : ZMod 2} (hY : Γ * Y * Γ = sgn t • Y) (s : ZMod 2) :
    (E * X * Eᴴ * gpow Γ s) * (E * Y * Eᴴ * gpow Γ t) =
      (κ * sgn (s * t)) • (E * (X * Y) * Eᴴ * gpow Γ (s + t)) := by
  have h1 : gpow Γ s * E = E * gpow Γ s := gpow_comm hS.comm_E s
  have h2 : gpow Γ s * Eᴴ = Eᴴ * gpow Γ s := gpow_comm hS.comm_Eadj s
  have h3 := gpow_mul_of_graded hS.sq hY s
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gpow Γ s) E, h1, Matrix.mul_assoc E, ← Matrix.mul_assoc Eᴴ E, hS.left,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc X P, hX, ← Matrix.mul_assoc (gpow Γ s) Y,
    h3, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc Y, ← Matrix.mul_assoc (gpow Γ s),
    h2, Matrix.mul_assoc Eᴴ, ← gpow_add hS.sq]

/-- **The adjoint of a conjugate by the source** is the conjugate of the adjoint, after the grading. -/
theorem conj_adj {X : Matrix n n ℂ} {d : ZMod 2} (hX : Γ * Xᴴ * Γ = sgn d • Xᴴ) (s : ZMod 2) :
    (E * X * Eᴴ * gpow Γ s)ᴴ = sgn (s * d) • (E * Xᴴ * Eᴴ * gpow Γ s) := by
  have h1 : gpow Γ s * E = E * gpow Γ s := gpow_comm hS.comm_E s
  have h2 : gpow Γ s * Eᴴ = Eᴴ * gpow Γ s := gpow_comm hS.comm_Eadj s
  have h3 := gpow_mul_of_graded hS.sq hX s
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gpow_adj hS.adj]
  calc gpow Γ s * (E * (Xᴴ * Eᴴ)) = E * ((gpow Γ s * Xᴴ) * Eᴴ) := by
        rw [← Matrix.mul_assoc, h1]; simp only [Matrix.mul_assoc]
    _ = sgn (s * d) • (E * (Xᴴ * (gpow Γ s * Eᴴ))) := by
        rw [h3, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]

end SourceData

/-- The sign identity of the supertranspose on products of matrix units. -/
theorem sgn_super_mul (a b c : ZMod 2) :
    sgn (a * (a + b)) * sgn (b * (b + c)) * sgn ((a + b) * (b + c)) = sgn (a * (a + c)) := by
  rw [← sgn_add, ← sgn_add]
  congr 1
  revert a b c
  decide

/-- The sign identity of the supertranspose on adjoints of matrix units. -/
theorem sgn_super_adj (a b : ZMod 2) : sgn (a * (a + b)) * sgn ((a + b) * (a + b)) = sgn (b * (a + b)) := by
  rw [← sgn_add]
  congr 1
  revert a b
  decide

variable (Γ E κ) (upar : Blk → Fin B → ZMod 2) (F)

/-- **The twisted conjugates of a unit system by the source**:
`T_{ipq} = (-1)^{π_p (π_p + π_q)} κ⁻¹ E F_{ipq} E* Γ^{π_p + π_q}`. -/
def edgeConj (i : Blk) (p q : Fin B) : Matrix n n ℂ :=
  (sgn (upar i p * (upar i p + upar i q)) * κ⁻¹) • (E * F i p q * Eᴴ * gpow Γ (upar i p + upar i q))

variable {Γ E κ upar F}

/-- **The twisted conjugates of a homogeneous unit system are a unit system** (the supertranspose sign). -/
theorem edgeConj_unitSys (hS : SourceData P Γ E κ) (hF : UnitSys P F) (hFg : GradedFam Γ upar F) :
    UnitSys P (edgeConj F Γ E κ upar) where
  mul i p q i' p' q' := by
    unfold edgeConj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hS.conj_mul (hF.mul_P i p q) (hFg i' p' q'), smul_smul,
      hF.mul]
    by_cases h : i = i' ∧ q = p'
    · obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
        show upar i p + upar i q + (upar i q + upar i q') = upar i p + upar i q' by
          generalize upar i p = a; generalize upar i q = b; generalize upar i q' = c; revert a b c; decide]
      congr 1
      have hk : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hS.ne
      calc sgn (upar i p * (upar i p + upar i q)) * κ⁻¹ * (sgn (upar i q * (upar i q + upar i q')) * κ⁻¹) *
            (κ * sgn ((upar i p + upar i q) * (upar i q + upar i q')))
          = sgn (upar i p * (upar i p + upar i q)) * sgn (upar i q * (upar i q + upar i q')) *
              sgn ((upar i p + upar i q) * (upar i q + upar i q')) * κ⁻¹ * (κ⁻¹ * κ) := by ring
        _ = _ := by rw [sgn_super_mul, hk, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  sum := by
    have hE : E * P = E := hS.E_mul_P hF.P_idem
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    have e : ∀ i p, edgeConj F Γ E κ upar i p p = κ⁻¹ • (E * F i p p * Eᴴ) := fun i p => by
      unfold edgeConj
      rw [h2, mul_zero, sgn_zero, one_mul, gpow_zero, Matrix.mul_one]
    simp only [e, ← Finset.smul_sum]
    have e2 : ∑ i, ∑ p, E * F i p p * Eᴴ = E * P * Eᴴ := by
      rw [← hF.sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [e2, hE, hS.right, smul_smul, inv_mul_cancel₀ hS.ne, one_smul]
  adj i p q := by
    unfold edgeConj
    rw [conjTranspose_smul, hS.conj_adj (hF.adj i p q ▸ hFg i q p), hF.adj, smul_smul, add_comm (upar i q) (upar i p)]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [star_mul', star_sgn, star_inv₀, hS.real]
    calc sgn (upar i p * (upar i p + upar i q)) * κ⁻¹ * sgn ((upar i p + upar i q) * (upar i p + upar i q))
        = sgn (upar i p * (upar i p + upar i q)) * sgn ((upar i p + upar i q) * (upar i p + upar i q)) * κ⁻¹ := by ring
      _ = _ := by rw [sgn_super_adj]


/-! ## The spans of the conjugates and of the target system -/

/-- The grading of the blocks by the degrees `π_r + π_s` of the matrix entries. -/
def blockGr (upar : Blk → Fin B → ZMod 2) (X : BlockAlg Blk B) : BlockAlg Blk B :=
  fun j => Matrix.of fun r s => sgn (upar j r + upar j s) * X j r s

/-- The block grading of a matrix unit. -/
theorem blockGr_single (upar : Blk → Fin B → ZMod 2) (i : Blk) (p q : Fin B) :
    blockGr upar (Pi.single i (Matrix.single p q 1) : BlockAlg Blk B) =
      sgn (upar i p + upar i q) • (Pi.single i (Matrix.single p q 1) : BlockAlg Blk B) := by
  ext j r s
  simp only [blockGr, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj
    simp only [Pi.single_eq_same, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      ring
    · simp
  · simp [hj]

/-- The representation intertwines the block grading with the grading. -/
theorem GradedFam.repU_blockGr {upar : Blk → Fin B → ZMod 2} (hFg : GradedFam Γ upar F) (X : BlockAlg Blk B) :
    repU F (blockGr upar X) = Γ * repU F X * Γ := by
  simp only [repU_apply, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hFg, smul_smul]
  simp [blockGr, mul_comm]

/-- **An implementer of a star automorphism of the blocks is homogeneous at a block** where the automorphism commutes
with the grading on the matrix units. -/
theorem blockAutImpl_homog_at (Φ : BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B) (hB : 0 < B)
    (hstar : ∀ x, Φ (star x) = star (Φ x)) (upar : Blk → Fin B → ZMod 2) (i : Blk)
    (hgr : ∀ p q, Φ (blockGr upar (Pi.single i (Matrix.single p q 1))) =
      blockGr upar (Φ (Pi.single i (Matrix.single p q 1)))) (r p q s : Fin B)
    (hne : (blockAutImpl Φ hB hstar).W i r p * (blockAutImpl Φ hB hstar).Wi i q s ≠ 0) :
    upar ((blockAutImpl Φ hB hstar).blk i) r + upar i p = upar ((blockAutImpl Φ hB hstar).blk i) s + upar i q := by
  have hentry := congrFun (congrFun (congrFun (blockAutImpl_spec Φ hB hstar i p q)
    ((blockAutImpl Φ hB hstar).blk i)) r) s
  rw [UnitImpl.conj_single_apply, ite_eq_left rfl] at hentry
  have h := congrFun (congrFun (congrFun (hgr p q) ((blockAutImpl Φ hB hstar).blk i)) r) s
  rw [blockGr_single, _root_.map_smul] at h
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, blockGr, Matrix.of_apply, hentry] at h
  have h' := RegularFibre.sgn_injective_zmod2 (mul_right_cancel₀ hne h)
  exact RegularFibre.zmod2_pair_swap' h'.symm

/-- **An even star automorphism of the blocks has a homogeneous implementer.** -/
theorem blockAutImpl_homog (Φ : BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B) (hB : 0 < B)
    (hstar : ∀ x, Φ (star x) = star (Φ x)) (upar : Blk → Fin B → ZMod 2)
    (hgr : ∀ X, Φ (blockGr upar X) = blockGr upar (Φ X)) (i : Blk) (r p q s : Fin B)
    (hne : (blockAutImpl Φ hB hstar).W i r p * (blockAutImpl Φ hB hstar).Wi i q s ≠ 0) :
    upar ((blockAutImpl Φ hB hstar).blk i) r + upar i p = upar ((blockAutImpl Φ hB hstar).blk i) s + upar i q :=
  blockAutImpl_homog_at Φ hB hstar upar i (fun _ _ => hgr _) r p q s hne

/-- An operator commuting with two operators passes them inside a conjugation. -/
theorem conj_comm_mid {A C X : Matrix n n ℂ} (hA : Γ * A = A * Γ) (hC : C * Γ = Γ * C) :
    Γ * (A * X * C) * Γ = A * (Γ * X * Γ) * C := by
  calc Γ * (A * X * C) * Γ = (Γ * A) * X * (C * Γ) := by simp only [Matrix.mul_assoc]
    _ = (A * Γ) * X * (Γ * C) := by rw [hA, hC]
    _ = A * (Γ * X * Γ) * C := by simp only [Matrix.mul_assoc]

variable {G : Blk → Fin B → Fin B → Matrix n n ℂ}

section Spans

variable {upar : Blk → Fin B → ZMod 2} (hS : SourceData P Γ E κ)
include hS

/-- **The conjugates of a homogeneous family are homogeneous.** -/
theorem edgeConj_graded (hFg : GradedFam Γ upar F) : GradedFam Γ upar (edgeConj F Γ E κ upar) := by
  intro i p q
  unfold edgeConj
  have hC : (Eᴴ * gpow Γ (upar i p + upar i q)) * Γ = Γ * (Eᴴ * gpow Γ (upar i p + upar i q)) := by
    rw [Matrix.mul_assoc, gpow_comm (rfl : Γ * Γ = Γ * Γ), ← Matrix.mul_assoc, ← hS.comm_Eadj, Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, Matrix.mul_assoc (E * F i p q), conj_comm_mid hS.comm_E hC, hFg,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **The conjugate of a unit by the source lies in the span of the target system** when the source carries the unit
into it. -/
theorem edgeConj_eq_repU (hG : UnitSys P G)
    (hsrc : ∀ i p q, ∃ K, E * F i p q = repU G K * gpow Γ (upar i p + upar i q) * E)
    (i : Blk) (p q : Fin B) : ∃ K, edgeConj F Γ E κ upar i p q = repU G K := by
  obtain ⟨K, hK⟩ := hsrc i p q
  refine ⟨(sgn (upar i p * (upar i p + upar i q))) • K, ?_⟩
  have hgP : gpow Γ (upar i p + upar i q) * P = P * gpow Γ (upar i p + upar i q) := gpow_comm hS.comm_P _
  have e1 : E * F i p q * Eᴴ * gpow Γ (upar i p + upar i q) = κ • repU G K := by
    rw [hK]
    calc repU G K * gpow Γ (upar i p + upar i q) * E * Eᴴ * gpow Γ (upar i p + upar i q)
        = repU G K * gpow Γ (upar i p + upar i q) * (E * Eᴴ) * gpow Γ (upar i p + upar i q) := by
          simp only [Matrix.mul_assoc]
      _ = κ • (repU G K * (gpow Γ (upar i p + upar i q) * P * gpow Γ (upar i p + upar i q))) := by
          rw [hS.right]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = κ • repU G K := by
          rw [hgP, Matrix.mul_assoc, gpow_mul_self hS.sq, Matrix.mul_one, hG.repU_mul_P]
  unfold edgeConj
  rw [e1, smul_smul, _root_.map_smul, mul_assoc, inv_mul_cancel₀ hS.ne, mul_one]

/-- **A conjugate vanishes exactly when the unit vanishes.** -/
theorem edgeConj_eq_zero_iff (hF : UnitSys P F) (i : Blk) (p : Fin B) :
    edgeConj F Γ E κ upar i p p = 0 ↔ F i p p = 0 := by
  have h2 : upar i p + upar i p = 0 := by generalize upar i p = a; revert a; decide
  have e : edgeConj F Γ E κ upar i p p = κ⁻¹ • (E * F i p p * Eᴴ) := by
    unfold edgeConj
    rw [h2, mul_zero, sgn_zero, one_mul, gpow_zero, Matrix.mul_one]
  rw [e]
  constructor
  · intro h
    have h' : E * F i p p * Eᴴ = 0 := (smul_eq_zero.mp h).resolve_left (inv_ne_zero hS.ne)
    have hk : Eᴴ * (E * F i p p * Eᴴ) * E = (κ * κ) • F i p p := by
      calc Eᴴ * (E * F i p p * Eᴴ) * E = (Eᴴ * E) * F i p p * (Eᴴ * E) := by simp only [Matrix.mul_assoc]
        _ = (κ * κ) • (P * F i p p * P) := by
          rw [hS.left]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = _ := by rw [hF.P_mul, hF.mul_P]
    rw [h', Matrix.mul_zero, Matrix.zero_mul] at hk
    exact (smul_eq_zero.mp hk.symm).resolve_left (mul_ne_zero hS.ne hS.ne)
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- **The live blocks of the source system are at most those of the target system.** -/
theorem card_live_le (hB : 0 < B) (hF : UnitSys P F) (hFg : GradedFam Γ upar F) (hG : UnitSys P G)
    (hsrc : ∀ i p q, ∃ K, E * F i p q = repU G K * gpow Γ (upar i p + upar i q) * E) :
    Fintype.card {i // F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} ≤ Fintype.card {i // G i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} := by
  have hT := edgeConj_unitSys hS hF hFg
  have hle : unitSpan (edgeConj F Γ E κ upar) ≤ unitSpan G := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, p, q⟩, rfl⟩
    obtain ⟨K, hK⟩ := edgeConj_eq_repU hS hG hsrc i p q
    change edgeConj F Γ E κ upar i p q ∈ _
    rw [hK]
    exact repU_mem_unitSpan G K
  have h := Submodule.finrank_mono hle
  rw [hT.finrank_unitSpan hB, hG.finrank_unitSpan hB] at h
  have hc : Fintype.card {i // edgeConj F Γ E κ upar i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} =
      Fintype.card {i // F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_congr (edgeConj_eq_zero_iff hS hF i _))
  rw [hc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos hB hB)

/-- **The conjugates span the target system** when the source carries each system into the other. -/
theorem edgeConj_span_eq (hB : 0 < B) (hF : UnitSys P F) (hFg : GradedFam Γ upar F) (hG : UnitSys P G)
    (hGg : GradedFam Γ upar G)
    (hsrcF : ∀ i p q, ∃ K, E * F i p q = repU G K * gpow Γ (upar i p + upar i q) * E)
    (hsrcG : ∀ i p q, ∃ K, E * G i p q = repU F K * gpow Γ (upar i p + upar i q) * E) :
    unitSpan (edgeConj F Γ E κ upar) = unitSpan G ∧
      Fintype.card {i // F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} = Fintype.card {i // G i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} := by
  have hT := edgeConj_unitSys hS hF hFg
  have h1 := card_live_le hS hB hF hFg hG hsrcF
  have h2 := card_live_le hS hB hG hGg hF hsrcG
  have hcard := le_antisymm h1 h2
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ ?_, hcard⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, p, q⟩, rfl⟩
    obtain ⟨K, hK⟩ := edgeConj_eq_repU hS hG hsrcF i p q
    change edgeConj F Γ E κ upar i p q ∈ _
    rw [hK]
    exact repU_mem_unitSpan G K
  · rw [hT.finrank_unitSpan hB, hG.finrank_unitSpan hB, ← hcard]
    congr 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_congr (edgeConj_eq_zero_iff hS hF i _))

end Spans



/-! ## The automorphism of the blocks of a source -/

section Aut

variable (G) (hB : 0 < B)

/-- **The unit of the blocks on which `G` acts.** -/
def liveUnit : BlockAlg Blk B := fun j => if G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 then 0 else 1

/-- **Supported on the blocks on which `G` acts.** -/
def UnitLiveSupp (X : BlockAlg Blk B) : Prop := ∀ j, G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 → X j = 0

variable {G hB}

/-- Live support is preserved by left multiplication. -/
theorem liveSupp_mul_left (X : BlockAlg Blk B) {Y : BlockAlg Blk B} (hY : UnitLiveSupp G hB Y) :
    UnitLiveSupp G hB (X * Y) := fun j hj => by rw [Pi.mul_apply, hY j hj, Matrix.mul_zero]

/-- Live support is preserved by right multiplication. -/
theorem liveSupp_mul_right {X : BlockAlg Blk B} (hX : UnitLiveSupp G hB X) (Y : BlockAlg Blk B) :
    UnitLiveSupp G hB (X * Y) := fun j hj => by rw [Pi.mul_apply, hX j hj, Matrix.zero_mul]

/-- The live unit has live support. -/
theorem liveSupp_liveUnit : UnitLiveSupp G hB (liveUnit G hB) := fun j hj => by simp [liveUnit, hj]

/-- Live support is preserved by the star. -/
theorem liveSupp_star {X : BlockAlg Blk B} (hX : UnitLiveSupp G hB X) : UnitLiveSupp G hB (star X) := fun j hj => by
  rw [Pi.star_apply, hX j hj, star_zero]

/-- Live support is preserved by the block grading. -/
theorem liveSupp_blockGr (upar : Blk → Fin B → ZMod 2) {X : BlockAlg Blk B} (hX : UnitLiveSupp G hB X) :
    UnitLiveSupp G hB (blockGr upar X) := fun j hj => by
  ext r s
  simp [blockGr, hX j hj]

variable (hG : UnitSys P G)
include hG

/-- The representation of the live unit is the support projection. -/
theorem repU_liveUnit : repU G (liveUnit G hB) = P := by
  rw [repU_apply, ← hG.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0
  · simp only [liveUnit, hj, ite_true, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
    exact (Finset.sum_eq_zero fun p _ => (hG.eq_zero_of_dead hB hj p p)).symm
  · simp only [liveUnit, hj, ite_false]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [Matrix.one_apply, Ne.symm hq]) (by simp)]
    simp

/-- Elements with live support and equal representations are equal. -/
theorem eq_of_liveSupp {X Y : BlockAlg Blk B} (hX : UnitLiveSupp G hB X) (hY : UnitLiveSupp G hB Y)
    (h : repU G X = repU G Y) : X = Y := by
  have h0 : repU G (X - Y) = 0 := by rw [map_sub, h, sub_self]
  rw [hG.repU_eq_zero_iff hB] at h0
  funext j
  by_cases hj : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0
  · rw [hX j hj, hY j hj]
  · exact sub_eq_zero.mp (h0 j hj)

/-- An element supported on dead blocks is represented by zero. -/
theorem repU_eq_zero_of_dead {X : BlockAlg Blk B} (hX : ∀ j, G j ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 → X j = 0) :
    repU G X = 0 :=
  (hG.repU_eq_zero_iff hB X).mpr hX

end Aut

section EdgeAut

variable {upar : Blk → Fin B → ZMod 2} (hS : SourceData P Γ E κ) (hB : 0 < B)
  (hF : UnitSys P F) (hFg : GradedFam Γ upar F) (hG : UnitSys P G) (hGg : GradedFam Γ upar G)
  (hT : ∀ i p q, ∃ K, edgeConj F Γ E κ upar i p q = repU G K)

/-- **The coefficients of the conjugates in the target system**, cut to the blocks on which it acts. -/
def edgeConjCoef (i : Blk) (p q : Fin B) : BlockAlg Blk B := liveUnit G hB * Classical.choose (hT i p q)

/-- The coefficient system of the conjugates. -/
abbrev edgeConjCoefC : Blk → Fin B → Fin B → Blk → Fin B → Fin B → ℂ :=
  fun i p q j r s => edgeConjCoef hB hT i p q j r s

/-- The coefficient image of the edge conjugation. -/
theorem coeffImg_edgeConjCoef (i : Blk) (p q : Fin B) :
    coeffImg (edgeConjCoefC hB hT) i p q = edgeConjCoef hB hT i p q := by
  ext j r s
  rfl

/-- The coefficient map of the edge has live support. -/
theorem liveSupp_coeffMap (X : BlockAlg Blk B) : UnitLiveSupp G hB (coeffMap (edgeConjCoefC hB hT) X) := by
  intro j hj
  ext r s
  rw [coeffMap_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  have h0 : edgeConjCoef hB hT i p q j = 0 := liveSupp_mul_right liveSupp_liveUnit _ j hj
  simp only [edgeConjCoefC, h0, Matrix.zero_apply, mul_zero]

include hS hF hFg hG in
/-- The representation of the coefficient map is the conjugate by the edge. -/
theorem repU_coeffMap (X : BlockAlg Blk B) :
    repU G (coeffMap (edgeConjCoefC hB hT) X) = repU (edgeConj F Γ E κ upar) X := by
  have hTs := edgeConj_unitSys hS hF hFg
  change repU G (∑ i, ∑ p, ∑ q, X i p q • coeffImg (edgeConjCoefC hB hT) i p q) = _
  simp only [map_sum, _root_.map_smul, coeffImg_edgeConjCoef]
  rw [repU_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [edgeConjCoef, hG.repU_mul, repU_liveUnit hG, ← Classical.choose_spec (hT i p q), hTs.P_mul]

include hS hF hFg hG in
/-- The edge coefficient map is multiplicative. -/
theorem coeffMap_edge_mul (X Y : BlockAlg Blk B) :
    coeffMap (edgeConjCoefC hB hT) (X * Y) = coeffMap (edgeConjCoefC hB hT) X * coeffMap (edgeConjCoefC hB hT) Y := by
  have hTs := edgeConj_unitSys hS hF hFg
  refine eq_of_liveSupp hG (liveSupp_coeffMap hB hT _) (liveSupp_mul_left _ (liveSupp_coeffMap hB hT _)) ?_
  rw [hG.repU_mul, repU_coeffMap hS hB hF hFg hG hT, repU_coeffMap hS hB hF hFg hG hT, repU_coeffMap hS hB hF hFg hG hT,
    hTs.repU_mul]

include hS hF hFg hG in
/-- The edge coefficient map sends `1` to the live unit. -/
theorem coeffMap_edge_one : coeffMap (edgeConjCoefC hB hT) 1 = liveUnit G hB := by
  have hTs := edgeConj_unitSys hS hF hFg
  refine eq_of_liveSupp hG (liveSupp_coeffMap hB hT _) liveSupp_liveUnit ?_
  rw [repU_coeffMap hS hB hF hFg hG hT, hTs.repU_one, repU_liveUnit hG]

include hS hF hFg hG in
/-- The edge coefficient map preserves the star. -/
theorem coeffMap_edge_star (X : BlockAlg Blk B) :
    coeffMap (edgeConjCoefC hB hT) (star X) = star (coeffMap (edgeConjCoefC hB hT) X) := by
  have hTs := edgeConj_unitSys hS hF hFg
  refine eq_of_liveSupp hG (liveSupp_coeffMap hB hT _) (liveSupp_star (liveSupp_coeffMap hB hT _)) ?_
  rw [hG.repU_star, repU_coeffMap hS hB hF hFg hG hT, repU_coeffMap hS hB hF hFg hG hT, hTs.repU_star]

include hS hF hFg hG hGg in
/-- The edge coefficient map intertwines the block gradings. -/
theorem coeffMap_edge_blockGr (X : BlockAlg Blk B) :
    coeffMap (edgeConjCoefC hB hT) (blockGr upar X) = blockGr upar (coeffMap (edgeConjCoefC hB hT) X) := by
  refine eq_of_liveSupp hG (liveSupp_coeffMap hB hT _) (liveSupp_blockGr upar (liveSupp_coeffMap hB hT _)) ?_
  rw [hGg.repU_blockGr, repU_coeffMap hS hB hF hFg hG hT, repU_coeffMap hS hB hF hFg hG hT,
    (edgeConj_graded hS hFg).repU_blockGr]

variable (σ : {i // F i ⟨0, hB⟩ ⟨0, hB⟩ = 0} ≃ {j // G j ⟨0, hB⟩ ⟨0, hB⟩ = 0}) (π : Blk → Equiv.Perm (Fin B))

/-- **The bijection of the blocks on which both systems vanish**, reindexed inside each block. -/
def deadMap : BlockAlg Blk B →ₗ[ℂ] BlockAlg Blk B where
  toFun X j := if h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 then (X (σ.symm ⟨j, h⟩).1).submatrix (π j) (π j) else 0
  map_add' X Y := by
    funext j
    by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 <;> simp [h, Matrix.submatrix_add]
  map_smul' c X := by
    funext j
    by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 <;> simp [h, Matrix.submatrix_smul]

/-- The dead-block map acts blockwise on the dead blocks. -/
theorem deadMap_apply (X : BlockAlg Blk B) (j : Blk) :
    deadMap hB σ π X j =
      if h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 then (X (σ.symm ⟨j, h⟩).1).submatrix (π j) (π j) else 0 := rfl

/-- **The automorphism of the blocks of the source**: the coefficients of the conjugates on the blocks on which `G`
acts, the bijection of the blocks on which both vanish elsewhere. -/
def edgeAutL : BlockAlg Blk B →ₗ[ℂ] BlockAlg Blk B := coeffMap (edgeConjCoefC hB hT) + deadMap hB σ π

/-- The coefficient map times the dead map vanishes. -/
theorem coeffMap_mul_deadMap (X Y : BlockAlg Blk B) : coeffMap (edgeConjCoefC hB hT) X * deadMap hB σ π Y = 0 := by
  funext j
  rw [Pi.mul_apply, Pi.zero_apply, deadMap_apply]
  by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0
  · rw [liveSupp_coeffMap hB hT X j h, Matrix.zero_mul]
  · rw [dite_eq_right h, Matrix.mul_zero]

/-- The dead map times the coefficient map vanishes. -/
theorem deadMap_mul_coeffMap (X Y : BlockAlg Blk B) : deadMap hB σ π X * coeffMap (edgeConjCoefC hB hT) Y = 0 := by
  funext j
  rw [Pi.mul_apply, Pi.zero_apply, deadMap_apply]
  by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0
  · rw [liveSupp_coeffMap hB hT Y j h, Matrix.mul_zero]
  · rw [dite_eq_right h, Matrix.zero_mul]

/-- The dead map is multiplicative. -/
theorem deadMap_mul (X Y : BlockAlg Blk B) : deadMap hB σ π (X * Y) = deadMap hB σ π X * deadMap hB σ π Y := by
  funext j
  rw [Pi.mul_apply, deadMap_apply, deadMap_apply, deadMap_apply]
  by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0
  · simp only [h, dite_true, Pi.mul_apply]
    exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  · simp only [h, dite_false, Matrix.mul_zero]

include hS hF hFg hG in
/-- The local edge automorphism is multiplicative. -/
theorem edgeAutL_mul (X Y : BlockAlg Blk B) :
    edgeAutL hB hT σ π (X * Y) = edgeAutL hB hT σ π X * edgeAutL hB hT σ π Y := by
  simp only [edgeAutL, LinearMap.add_apply, add_mul, mul_add, coeffMap_mul_deadMap, deadMap_mul_coeffMap,
    coeffMap_edge_mul hS hB hF hFg hG, deadMap_mul, add_zero, zero_add]

include hS hF hFg hG in
/-- The local edge automorphism preserves `1`. -/
theorem edgeAutL_one : edgeAutL hB hT σ π 1 = 1 := by
  funext j
  simp only [edgeAutL, LinearMap.add_apply, coeffMap_edge_one hS hB hF hFg hG, Pi.add_apply, deadMap_apply,
    liveUnit, Pi.one_apply]
  by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 <;> simp [h, Matrix.submatrix_one_equiv]

include hS hF hFg hG in
/-- The local edge automorphism preserves the star. -/
theorem edgeAutL_star (X : BlockAlg Blk B) : edgeAutL hB hT σ π (star X) = star (edgeAutL hB hT σ π X) := by
  simp only [edgeAutL, LinearMap.add_apply, coeffMap_edge_star hS hB hF hFg hG, star_add]
  congr 1
  funext j
  rw [Pi.star_apply, deadMap_apply, deadMap_apply]
  by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 <;> simp [h, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]

include hS hF hFg hG hGg in
/-- When the dead-block relabelling shifts the unit parities by a constant `δ j` on each block, the
    local edge automorphism commutes with the block grading. -/
theorem edgeAutL_blockGr (δ : Blk → ZMod 2)
    (hσπ : ∀ j (h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0) r, upar (σ.symm ⟨j, h⟩).1 (π j r) = upar j r + δ j)
    (X : BlockAlg Blk B) :
    edgeAutL hB hT σ π (blockGr upar X) = blockGr upar (edgeAutL hB hT σ π X) := by
  simp only [edgeAutL, LinearMap.add_apply, coeffMap_edge_blockGr hS hB hF hFg hG hGg]
  have e : ∀ Y Z : BlockAlg Blk B, blockGr upar (Y + Z) = blockGr upar Y + blockGr upar Z := fun Y Z => by
    ext j r s; simp [blockGr, mul_add]
  rw [e]
  congr 1
  funext j
  ext r s
  by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0
  · simp only [deadMap_apply, h, dite_true, blockGr, Matrix.of_apply, Matrix.submatrix_apply, hσπ j h]
    congr 2
    generalize upar j r = a
    generalize upar j s = b
    generalize δ j = c
    revert a b c
    decide
  · simp [deadMap_apply, h, blockGr]

include hS hF hFg hG in
/-- The local edge automorphism is injective. -/
theorem edgeAutL_injective : Function.Injective (edgeAutL hB hT σ π) := by
  have hTs := edgeConj_unitSys hS hF hFg
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  have hj : ∀ j, coeffMap (edgeConjCoefC hB hT) X j + deadMap hB σ π X j = 0 := fun j => congrFun hX j
  have hα : coeffMap (edgeConjCoefC hB hT) X = 0 := by
    funext j
    by_cases h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0
    · exact liveSupp_coeffMap hB hT X j h
    · have := hj j
      rwa [deadMap_apply, dite_eq_right h, add_zero] at this
  have hrep : repU (edgeConj F Γ E κ upar) X = 0 := by
    rw [← repU_coeffMap hS hB hF hFg hG hT, hα, map_zero]
  rw [hTs.repU_eq_zero_iff hB] at hrep
  funext i
  by_cases hi : F i ⟨0, hB⟩ ⟨0, hB⟩ = 0
  · have h0 := hj (σ ⟨i, hi⟩).1
    rw [liveSupp_coeffMap hB hT X _ (σ ⟨i, hi⟩).2, zero_add, deadMap_apply, dite_eq_left (σ ⟨i, hi⟩).2] at h0
    have h1 := congrArg (fun M => M.submatrix (π (σ ⟨i, hi⟩).1).symm (π (σ ⟨i, hi⟩).1).symm) h0
    simpa [Matrix.submatrix_submatrix] using h1
  · exact hrep i fun h => hi ((edgeConj_eq_zero_iff hS hF i _).mp h)

/-- **The automorphism of the blocks of the source.** -/
def edgeAut (hS : SourceData P Γ E κ) (hF : UnitSys P F) (hFg : GradedFam Γ upar F) (hG : UnitSys P G) :
    BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B :=
  AlgEquiv.ofBijective (AlgHom.ofLinearMap (edgeAutL hB hT σ π) (edgeAutL_one hS hB hF hFg hG hT σ π)
    (edgeAutL_mul hS hB hF hFg hG hT σ π))
    ⟨edgeAutL_injective hS hB hF hFg hG hT σ π,
      LinearMap.injective_iff_surjective.mp (edgeAutL_injective hS hB hF hFg hG hT σ π)⟩

/-- The edge automorphism acts as the local edge automorphism. -/
theorem edgeAut_apply (X : BlockAlg Blk B) : edgeAut hB hT σ π hS hF hFg hG X = edgeAutL hB hT σ π X := rfl

include hS hF hFg hG in
/-- The edge automorphism preserves the star. -/
theorem edgeAut_star (X : BlockAlg Blk B) :
    edgeAut hB hT σ π hS hF hFg hG (star X) = star (edgeAut hB hT σ π hS hF hFg hG X) := by
  rw [edgeAut_apply, edgeAut_apply]
  exact edgeAutL_star hS hB hF hFg hG hT σ π X

include hS hF hFg hG hGg in
/-- When the dead-block relabelling shifts the unit parities by a constant `δ j` on each block, the
    edge automorphism commutes with the block grading. -/
theorem edgeAut_blockGr (δ : Blk → ZMod 2)
    (hσπ : ∀ j (h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0) r, upar (σ.symm ⟨j, h⟩).1 (π j r) = upar j r + δ j)
    (X : BlockAlg Blk B) :
    edgeAut hB hT σ π hS hF hFg hG (blockGr upar X) = blockGr upar (edgeAut hB hT σ π hS hF hFg hG X) := by
  rw [edgeAut_apply, edgeAut_apply]
  exact edgeAutL_blockGr hS hB hF hFg hG hGg hT σ π δ hσπ X

/-- The bijection of the dead blocks vanishes on a block on which `F` acts. -/
theorem deadMap_single_live (i : Blk) (hi : F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0) (M : Matrix (Fin B) (Fin B) ℂ) :
    deadMap hB σ π (Pi.single i M : BlockAlg Blk B) = 0 := by
  funext j
  rw [deadMap_apply]
  split_ifs with h
  · have hne : (σ.symm ⟨j, h⟩).1 ≠ i := fun e => hi (e ▸ (σ.symm ⟨j, h⟩).2)
    rw [Pi.single_eq_of_ne hne, Matrix.submatrix_zero]
    rfl
  · rfl

include hS hF hFg hG hGg in
/-- **On a block on which `F` acts the automorphism commutes with the grading on the matrix units.** -/
theorem edgeAut_blockGr_live (i : Blk) (hi : F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0) (p q : Fin B) :
    edgeAut hB hT σ π hS hF hFg hG (blockGr upar (Pi.single i (Matrix.single p q 1))) =
      blockGr upar (edgeAut hB hT σ π hS hF hFg hG (Pi.single i (Matrix.single p q 1))) := by
  rw [edgeAut_apply, edgeAut_apply]
  simp only [edgeAutL, LinearMap.add_apply]
  have h1 : deadMap hB σ π (blockGr upar (Pi.single i (Matrix.single p q 1) : BlockAlg Blk B)) = 0 := by
    rw [blockGr_single, _root_.map_smul, deadMap_single_live hB σ π i hi, smul_zero]
  rw [coeffMap_edge_blockGr hS hB hF hFg hG hGg, h1, deadMap_single_live hB σ π i hi, add_zero, add_zero]

include hS hF hFg hG in
/-- **A block on which `F` acts goes to a block on which `G` acts.** -/
theorem edgeAut_blk_live (i : Blk) (hi : F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0) :
    G ((blockAutImpl (edgeAut hB hT σ π hS hF hFg hG) hB (edgeAut_star hS hB hF hFg hG hT σ π)).blk i)
      ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 := by
  set I := blockAutImpl (edgeAut hB hT σ π hS hF hFg hG) hB (edgeAut_star hS hB hF hFg hG hT σ π)
  intro hG0
  obtain ⟨p, hp⟩ : ∃ p, I.W i ⟨0, hB⟩ p * I.Wi i p ⟨0, hB⟩ ≠ 0 := by
    by_contra hc
    push Not at hc
    have e := congrFun (congrFun (I.mul_inv i) ⟨0, hB⟩) ⟨0, hB⟩
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun p _ => hc p, Matrix.one_apply_eq] at e
    exact zero_ne_one e
  have hentry := congrFun (congrFun (congrFun (blockAutImpl_spec (edgeAut hB hT σ π hS hF hFg hG) hB
    (edgeAut_star hS hB hF hFg hG hT σ π) i p p) (I.blk i)) ⟨0, hB⟩) ⟨0, hB⟩
  rw [UnitImpl.conj_single_apply, ite_eq_left rfl, edgeAut_apply] at hentry
  simp only [edgeAutL, LinearMap.add_apply, Pi.add_apply, deadMap_single_live hB σ π i hi, Pi.zero_apply,
    add_zero, liveSupp_coeffMap hB hT _ _ hG0, Matrix.zero_apply] at hentry
  exact hp hentry.symm

include hS hF hFg hG in
/-- **The conjugates are the target units conjugated by the implementer of the automorphism.** -/
theorem edgeConj_eq_conj (i : Blk) (p q : Fin B) :
    edgeConj F Γ E κ upar i p q =
      (blockAutImpl (edgeAut hB hT σ π hS hF hFg hG) hB (edgeAut_star hS hB hF hFg hG hT σ π)).conj G i p q := by
  rw [← repU_conj, ← blockAutImpl_spec (edgeAut hB hT σ π hS hF hFg hG) hB (edgeAut_star hS hB hF hFg hG hT σ π),
    edgeAut_apply]
  simp only [edgeAutL, LinearMap.add_apply, map_add, repU_coeffMap hS hB hF hFg hG hT, repU_single]
  rw [repU_eq_zero_of_dead hG (fun j hj => by rw [deadMap_apply, dite_eq_right hj]), add_zero]

end EdgeAut

/-! ## The source on the units -/

/-- **The source carries the units of `F` to the conjugates of the units of `G` by a homogeneous implementer**
(Lemma 17.20): `E F_{ipq} = (-1)^{π_p (π_p + π_q)} (W G W⁻¹)_{ipq} Γ^{π_p + π_q} E`, when the
source carries each system into the span of the other after the grading. -/
theorem exists_edgeImpl {upar : Blk → Fin B → ZMod 2} (hS : SourceData P Γ E κ) (hB : 0 < B)
    (hF : UnitSys P F) (hFg : GradedFam Γ upar F) (hG : UnitSys P G) (hGg : GradedFam Γ upar G)
    (hsrcF : ∀ i p q, ∃ K, E * F i p q = repU G K * gpow Γ (upar i p + upar i q) * E)
    (hsrcG : ∀ i p q, ∃ K, E * G i p q = repU F K * gpow Γ (upar i p + upar i q) * E) :
    ∃ I : UnitImpl Blk B, (∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 →
      upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q) ∧
      ∀ i p q, E * F i p q =
        sgn (upar i p * (upar i p + upar i q)) • (I.conj G i p q * gpow Γ (upar i p + upar i q) * E) := by
  classical
  have hT : ∀ i p q, ∃ K, edgeConj F Γ E κ upar i p q = repU G K := edgeConj_eq_repU hS hG hsrcF
  have hcard := (edgeConj_span_eq hS hB hF hFg hG hGg hsrcF hsrcG).2
  have hdead : Fintype.card {i // F i ⟨0, hB⟩ ⟨0, hB⟩ = 0} = Fintype.card {j // G j ⟨0, hB⟩ ⟨0, hB⟩ = 0} := by
    have e1 := Fintype.card_subtype_compl (fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    have e2 := Fintype.card_subtype_compl (fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    have h1 := Fintype.card_subtype_le (fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    have h2 := Fintype.card_subtype_le (fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    change Fintype.card {i // F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} = _ at e1
    change Fintype.card {j // G j ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} = _ at e2
    omega
  -- a first automorphism, with any bijection of the dead blocks
  let σ₀ := Fintype.equivOfCardEq hdead
  let π₀ : Blk → Equiv.Perm (Fin B) := fun _ => Equiv.refl _
  set I₀ := blockAutImpl (edgeAut hB hT σ₀ π₀ hS hF hFg hG) hB (edgeAut_star hS hB hF hFg hG hT σ₀ π₀) with hI₀
  -- on the live blocks its implementer is homogeneous, so it keeps the class of the pattern
  have hcls : ∀ i, F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 → patternCls (upar (I₀.blk i)) = patternCls (upar i) := fun i hi => by
    obtain ⟨δ, hδ⟩ := UnitImpl.deg_of_homog I₀ (upar (I₀.blk i)) (upar i) hB i
      (blockAutImpl_homog_at _ hB _ upar i (edgeAut_blockGr_live hS hB hF hFg hG hGg hT σ₀ π₀ i hi))
    exact patternCls_eq_of_homog (I₀.W i) (I₀.Wi i) (I₀.mul_inv i) _ _ δ fun r p h => (hδ r p).1 h
  have hlive : ∀ i, F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 → G (I₀.blk i) ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 := fun i hi =>
    edgeAut_blk_live hS hB hF hFg hG hT σ₀ π₀ i hi
  -- the live blocks of the two systems correspond, class by class
  set LF := Finset.univ.filter fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 with hLF
  set LG := Finset.univ.filter fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 with hLG
  have hcardL : LF.card = LG.card := by
    rw [hLF, hLG, ← Fintype.card_subtype, ← Fintype.card_subtype]
    have e1 := Fintype.card_subtype_compl (fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    have e2 := Fintype.card_subtype_compl (fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    change Fintype.card {i // F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} = _ at e1
    change Fintype.card {j // G j ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0} = _ at e2
    rw [e1, e2, hdead]
  have himg : LF.image I₀.blk = LG := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlive i (Finset.mem_filter.mp hi).2⟩
    · rw [Finset.card_image_of_injective _ I₀.blk.injective, hcardL]
  have hLc : ∀ c, (LF.filter fun i => patternCls (upar i) = c).card =
      (LG.filter fun j => patternCls (upar j) = c).card := fun c => by
      rw [← himg, Finset.filter_image, Finset.card_image_of_injective _ I₀.blk.injective]
      congr 1
      exact Finset.filter_congr fun i hi => by rw [hcls i (Finset.mem_filter.mp hi).2]
  -- so are the dead blocks
  have hcnt : ∀ c, (Finset.univ.filter fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ = 0 ∧ patternCls (upar i) = c).card =
      (Finset.univ.filter fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 ∧ patternCls (upar j) = c).card := fun c => by
    have eF := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => patternCls (upar i) = c)
      (fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    have eG := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun j => patternCls (upar j) = c)
      (fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    have h1 := hLc c
    simp only [Finset.filter_filter, hLF, hLG] at eF eG h1
    have k1 : (Finset.univ.filter fun i => patternCls (upar i) = c ∧ ¬ F i ⟨0, hB⟩ ⟨0, hB⟩ = 0) =
        Finset.univ.filter fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 ∧ patternCls (upar i) = c :=
      Finset.filter_congr fun i _ => And.comm
    have k2 : (Finset.univ.filter fun j => patternCls (upar j) = c ∧ ¬ G j ⟨0, hB⟩ ⟨0, hB⟩ = 0) =
        Finset.univ.filter fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ ≠ 0 ∧ patternCls (upar j) = c :=
      Finset.filter_congr fun j _ => And.comm
    have k3 : (Finset.univ.filter fun i => patternCls (upar i) = c ∧ F i ⟨0, hB⟩ ⟨0, hB⟩ = 0) =
        Finset.univ.filter fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ = 0 ∧ patternCls (upar i) = c :=
      Finset.filter_congr fun i _ => And.comm
    have k4 : (Finset.univ.filter fun j => patternCls (upar j) = c ∧ G j ⟨0, hB⟩ ⟨0, hB⟩ = 0) =
        Finset.univ.filter fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 ∧ patternCls (upar j) = c :=
      Finset.filter_congr fun j _ => And.comm
    rw [k1, k3] at eF
    rw [k2, k4] at eG
    omega
  -- a bijection of the dead blocks keeping the class, and a reindexing inside each dead block
  obtain ⟨σ, hσ⟩ := exists_clsEquiv (fun i => patternCls (upar i)) (fun i => F i ⟨0, hB⟩ ⟨0, hB⟩ = 0)
    (fun j => G j ⟨0, hB⟩ ⟨0, hB⟩ = 0) hcnt
  have hπ : ∀ j (h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0), ∃ (π' : Equiv.Perm (Fin B)) (δ : ZMod 2),
      ∀ r, upar (σ.symm ⟨j, h⟩).1 (π' r) = upar j r + δ := fun j h =>
    exists_perm_of_patternCls _ _ ((hσ (σ.symm ⟨j, h⟩)).symm.trans (by rw [Equiv.apply_symm_apply]))
  let π : Blk → Equiv.Perm (Fin B) := fun j => if h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 then (hπ j h).choose else 1
  let δ : Blk → ZMod 2 := fun j => if h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0 then (hπ j h).choose_spec.choose else 0
  have hσπ : ∀ j (h : G j ⟨0, hB⟩ ⟨0, hB⟩ = 0) r, upar (σ.symm ⟨j, h⟩).1 (π j r) = upar j r + δ j := fun j h r => by
    simp only [π, δ, h, dite_true]
    exact (hπ j h).choose_spec.choose_spec r
  refine ⟨blockAutImpl (edgeAut hB hT σ π hS hF hFg hG) hB (edgeAut_star hS hB hF hFg hG hT σ π),
    blockAutImpl_homog _ hB _ upar (edgeAut_blockGr hS hB hF hFg hG hGg hT σ π δ hσπ), fun i p q => ?_⟩
  rw [← edgeConj_eq_conj hS hB hF hFg hG hT σ π]
  unfold edgeConj
  have hE : E * P = E := hS.E_mul_P hF.P_idem
  rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← mul_assoc, sgn_mul_self, one_mul,
    Matrix.mul_assoc (E * F i p q * Eᴴ), gpow_mul_self hS.sq, Matrix.mul_one, Matrix.mul_assoc (E * F i p q),
    hS.left, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hS.ne, one_smul, Matrix.mul_assoc, hF.mul_P]

end EdgeSource

/-! ## Transposed implementers -/

/-- **The transposed implementer**: `W ↦ (W⁻¹)ᵀ`, `W⁻¹ ↦ Wᵀ`. -/
def UnitImpl.swapT {Blk : Type} {B : ℕ} (I : UnitImpl Blk B) : UnitImpl Blk B where
  blk := I.blk
  W i := (I.Wi i)ᵀ
  Wi i := (I.W i)ᵀ
  mul_inv i := by rw [← Matrix.transpose_mul, I.mul_inv, Matrix.transpose_one]
  inv_mul i := by rw [← Matrix.transpose_mul, I.inv_mul, Matrix.transpose_one]

/-- Conjugation by the swapped implementer is conjugation by the implementer with the indices of
    the family and of the result transposed. -/
theorem UnitImpl.swapT_conj {Blk : Type} [Fintype Blk] {B : ℕ} (I : UnitImpl Blk B) {M : Type} [AddCommMonoid M]
    [Module ℂ M] (f : Blk → Fin B → Fin B → M) (i : Blk) (p q : Fin B) :
    I.swapT.conj f i p q = I.conj (fun j r s => f j s r) i q p := by
  simp only [UnitImpl.conj, UnitImpl.swapT, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [mul_comm]

/-- Swapping a homogeneous implementer keeps it homogeneous. -/
theorem UnitImpl.swapT_homog {Blk : Type} {B : ℕ} (I : UnitImpl Blk B) (upar : Blk → Fin B → ZMod 2)
    (h : ∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 →
      upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q) (i : Blk) (r p q s : Fin B)
    (hne : I.swapT.W i r p * I.swapT.Wi i q s ≠ 0) :
    upar (I.swapT.blk i) r + upar i p = upar (I.swapT.blk i) s + upar i q := by
  simp only [UnitImpl.swapT, Matrix.transpose_apply] at hne
  exact (h i s q p r (by rwa [mul_comm])).symm

end SymPlGH.Evaluation.Ordinary.TypedRecord

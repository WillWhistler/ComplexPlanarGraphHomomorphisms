module

public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement
public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Paper.Section15StepsListBanks
public import SymPlGH.Evaluation.Odd.Record.PaletteRanges
public import SymPlGH.Evaluation.Odd.Record.FrobFramePlacement

/-!
# Section 15.11: the placement of codes paid at charts, on doubled words

Lemma 15.67 gives the bundles as wires with realisable products and units: at an isometric chart `A` of a word `W`
indexed by the space `H` of a code with `P = 1`, the unit and the product are members up to nonzero multiples,
`U = a • η` and `B = b • m` with `b` real (`FrobNewCodes.PaidCodes`). Such codes are placed by ranges on the doubled
words `W ⊗ W` at the charts `A ⊗ A`, by the isometry `m^*` (`m m^* = 1`): every paid composite is a multiple of the
corresponding map at the doubled word by `b²`, `a b` or `b⁴`, each a value of the coefficient field, compared with the
identity of `A` (`PaidCodes.exists_scales`), and so a member (`PaidCodes.toCodeRanges`, `PaidCodes.placement`). The
entries of the product are algebraic since `b² = (B B^*)_{xx}` is (`PaidCodes.m_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **New codes paid at charts** (Lemma 15.67): for every code, with `P = 1`, a word with an isometric chart indexed by
the space of the code, vanishing off the typed tuples, with algebraic entries and its identity a member; the unit a
member up to a nonzero multiple, the product a member up to a nonzero real multiple; the crossings, the half-passages
through the letters of charge `±1` and the passages of the outer codes members at these charts. -/
structure FrobNewCodes.PaidCodes (N : FrobNewCodes S) where
  word : N.τ → Word (Letter (FramedCyclicPresentation.localPalette D period))
  A : ∀ t, Matrix (Fin (len (word t)) → Fin q ⊕ Fin q) (N.G.code t).H ℂ
  iso : ∀ t, (A t)ᴴ * A t = 1
  typed : ∀ t z, ¬ (∀ j, shoreSide (z j) = shores (word t) j) → ∀ x, A t z x = 0
  algebraic : ∀ t z x, IsAlgebraic ℚ (A t z x)
  wire : ∀ t, (1 : Matrix (N.G.code t).H (N.G.code t).H ℂ) ∈ (Lp).currentCodeMapBank (shores (word t))
    (shores (word t)) (currents (word t)) (currents (word t)) (A t) (A t)
  P_one : ∀ t, (N.G.code t).P = 1
  unitPaid : ∀ t, ∃ a : ℂ, a ≠ 0 ∧ a • (N.G.code t).η ∈ (Lp).currentCodeMapBank
    (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (word t))
    (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (currents (word t))
    (emptyChart q) (A t)
  mulPaid : ∀ t, ∃ b : ℂ, b ≠ 0 ∧ star b = b ∧ b • (N.G.code t).m ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (word t)) (shores (word t))) (shores (word t))
    (Fin.append (currents (word t)) (currents (word t))) (currents (word t))
    (orderedProductChart (A t) (A t)) (A t)
  crossMem : ∀ s t, N.G.T s t ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (word s)) (shores (word t))) (Fin.append (shores (word t)) (shores (word s)))
    (Fin.append (currents (word s)) (currents (word t))) (Fin.append (currents (word t)) (currents (word s)))
    (orderedProductChart (A s) (A t)) (orderedProductChart (A t) (A s))
  passMem : ∀ (a : Fin (Charged.dLetters period)) (_ : Charged.IsKeptD period a) t,
    (chargedSel period N.passV' N.passW' (Charged.chargeOf period a)).pass t ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (word t)) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (word t)))
      (Fin.append (currents (word t)) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (word t)))
      (orderedProductChart (A t) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (A t))
  mixMem : ∀ s t, N.mixed.mix s t ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (outerCodeWord D period s)) (shores (word t)))
    (Fin.append (shores (word t)) (shores (outerCodeWord D period s)))
    (Fin.append (currents (outerCodeWord D period s)) (currents (word t)))
    (Fin.append (currents (word t)) (currents (outerCodeWord D period s)))
    (orderedProductChart (outerCodeChart S.charts s) (A t))
    (orderedProductChart (A t) (outerCodeChart S.charts s))

namespace FrobNewCodes.PaidCodes

/-- **The isometry of a code into its doubled word**: `m^*`. -/
abbrev emb {N : FrobNewCodes S} (_ : N.PaidCodes) (t : N.τ) : Matrix ((N.G.code t).H × (N.G.code t).H) (N.G.code t).H ℂ := ((N.G.code t).m)ᴴ

/-- A sandwich by isometries compresses back. -/
theorem sandwich_iso {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] [DecidableEq I]
    [DecidableEq J] {E : Matrix J' J ℂ} {E' : Matrix I' I ℂ} (hE : Eᴴ * E = 1) (hE' : E'ᴴ * E' = 1)
    (X : Matrix J I ℂ) : Eᴴ * (E * X * E'ᴴ) * E' = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_assoc, hE', Matrix.mul_one]

/-- A Kronecker product of isometries is an isometry. -/
theorem kron_iso {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] [DecidableEq I]
    [DecidableEq J] {E : Matrix I' I ℂ} {E' : Matrix J' J ℂ} (hE : Eᴴ * E = 1) (hE' : E'ᴴ * E' = 1) :
    (E ⊗ₖ E')ᴴ * (E ⊗ₖ E') = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hE, hE', Matrix.one_kronecker_one]

/-- A matrix with an empty row index is any other. -/
theorem eq_of_isEmpty {X Y : Type} [IsEmpty X] (M M' : Matrix X Y ℂ) : M = M' := by
  funext i
  exact isEmptyElim i

/-- A scaled member whose scale is a nonzero value of the field is a member. -/
theorem mem_of_scaled {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → (Lp).PortCurrent} {p' : Fin b → (Lp).PortCurrent} {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {X : Matrix J I ℂ} {c : ℂ} (hc : c ≠ 0)
    (hk : ∃ k : D.presentation.field.K, D.presentation.field.complexEmbedding k = c)
    (h : c • X ∈ (Lp).currentCodeMapBank u v p p' A B) : X ∈ (Lp).currentCodeMapBank u v p p' A B := by
  obtain ⟨k, hk⟩ := hk
  exact (Lp).mem_of_smul_mem_field hc h hk

variable {N : FrobNewCodes S} (Pc : N.PaidCodes) (C : FramedCyclicPresentation D period)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include Pc

/-- The product of a code with `P = 1` is a coisometry. -/
theorem m_coiso (t : N.τ) : (N.G.code t).m * ((N.G.code t).m)ᴴ = 1 := by
  rw [(N.G.code t).frob.special, Pc.P_one]

/-- The unit law on the right with `P = 1`. -/
theorem m_rightUnit (t : N.τ) : (N.G.code t).m * insertRightUnit (N.G.code t).η = 1 := by
  rw [(N.G.code t).frob.rightUnit, Pc.P_one]

/-- The identity of a nonempty code is live at its chart. -/
theorem live (t : N.τ) (h : Nonempty (N.G.code t).H) : Pc.A t * (1 : Matrix (N.G.code t).H (N.G.code t).H ℂ) * (Pc.A t)ᴴ ≠ 0 := by
  intro e
  rw [Matrix.mul_one] at e
  have k : (Pc.A t)ᴴ * (Pc.A t * (Pc.A t)ᴴ) * Pc.A t = 1 := by
    rw [← Matrix.mul_assoc, Pc.iso, Matrix.one_mul, Pc.iso]
  rw [e, Matrix.mul_zero, Matrix.zero_mul] at k
  obtain ⟨i⟩ := h
  have := congrFun (congrFun k i) i
  simp at this

include C conj keep in
/-- **The scales of a code are values of the field** (Lemma 15.67): there are a real nonzero `b` with `b • m` a member
and a nonzero `a` with `a • η` a member such that `b²` and `a b` are values of the coefficient field, from
`B B^* = b² • 1` and `B (1 ⊗ U) = a b • 1` compared with the identity at the chart. -/
theorem exists_scales (t : N.τ) : ∃ b : ℂ, b ≠ 0 ∧ star b = b ∧
    b • (N.G.code t).m ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Pc.word t)) (shores (Pc.word t))) (shores (Pc.word t))
      (Fin.append (currents (Pc.word t)) (currents (Pc.word t))) (currents (Pc.word t))
      (orderedProductChart (Pc.A t) (Pc.A t)) (Pc.A t) ∧
    (∃ k : D.presentation.field.K, D.presentation.field.complexEmbedding k = b * b) ∧
    ∃ a : ℂ, a ≠ 0 ∧ a • (N.G.code t).η ∈ (Lp).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (Pc.word t))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (currents (Pc.word t))
      (emptyChart q) (Pc.A t) ∧
    ∃ k : D.presentation.field.K, D.presentation.field.complexEmbedding k = a * b := by
  obtain ⟨b, hb, hbr, hB⟩ := Pc.mulPaid t
  obtain ⟨a, ha, hU⟩ := Pc.unitPaid t
  by_cases hH : Nonempty (N.G.code t).H
  · refine ⟨b, hb, hbr, hB, ?_, a, ha, hU, ?_⟩
    · have hBa := local_adjoint C conj keep hB
      have hs := (Lp).currentCodeMapBank_series
        (by convert orderedProductChart_isometry _ _ (Pc.iso t) (Pc.iso t)) hBa hB
      have e : b • (N.G.code t).m * (b • (N.G.code t).m)ᴴ = (b * b) • (1 : Matrix (N.G.code t).H (N.G.code t).H ℂ) := by
        rw [Matrix.conjTranspose_smul, hbr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Pc.m_coiso t]
      rw [e] at hs
      exact (Lp).exists_field_of_smul_mem (Pc.wire t) hs (Pc.live t hH)
    · have hp := (Lp).currentCodeMapBank_parallel (Pc.wire t) hU
      have hs := (Lp).currentCodeMapBank_series
        (by convert orderedProductChart_isometry _ _ (Pc.iso t) (Pc.iso t)) hp hB
      have hd := SymPlGH.Paper.Section15Steps.bank_dropEmptyRight _ _ hs
      have e : (b • (N.G.code t).m * ((1 : Matrix (N.G.code t).H (N.G.code t).H ℂ) ⊗ₖ (a • (N.G.code t).η))).submatrix
          id (Equiv.prodPUnit (N.G.code t).H).symm = (a * b) • ((N.G.code t).m * insertRightUnit (N.G.code t).η) := by
        rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm b a]
        rfl
      rw [e, Pc.m_rightUnit t] at hd
      exact (Lp).exists_field_of_smul_mem (Pc.wire t) hd (Pc.live t hH)
  · haveI : IsEmpty (N.G.code t).H := not_nonempty_iff.mp hH
    refine ⟨1, one_ne_zero, star_one ℂ, ?_, ⟨1, by simp⟩, 1, one_ne_zero, ?_, ⟨1, by simp⟩⟩
    · rwa [eq_of_isEmpty ((1 : ℂ) • (N.G.code t).m) (b • (N.G.code t).m)]
    · rwa [eq_of_isEmpty ((1 : ℂ) • (N.G.code t).η) (a • (N.G.code t).η)]

/-- The real scale of the product. -/
def mulScale (t : N.τ) : ℂ := (Pc.exists_scales C conj keep t).choose

/-- The scale of the unit. -/
def unitScale (t : N.τ) : ℂ := (Pc.exists_scales C conj keep t).choose_spec.2.2.2.2.choose

theorem mulScale_ne (t : N.τ) : Pc.mulScale C conj keep t ≠ 0 := (Pc.exists_scales C conj keep t).choose_spec.1

theorem mulScale_real (t : N.τ) : star (Pc.mulScale C conj keep t) = Pc.mulScale C conj keep t :=
  (Pc.exists_scales C conj keep t).choose_spec.2.1

theorem mulScale_mem (t : N.τ) : Pc.mulScale C conj keep t • (N.G.code t).m ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (Pc.word t)) (shores (Pc.word t))) (shores (Pc.word t))
    (Fin.append (currents (Pc.word t)) (currents (Pc.word t))) (currents (Pc.word t))
    (orderedProductChart (Pc.A t) (Pc.A t)) (Pc.A t) :=
  (Pc.exists_scales C conj keep t).choose_spec.2.2.1

theorem mulScale_sq (t : N.τ) : ∃ k : D.presentation.field.K,
    D.presentation.field.complexEmbedding k = Pc.mulScale C conj keep t * Pc.mulScale C conj keep t :=
  (Pc.exists_scales C conj keep t).choose_spec.2.2.2.1

theorem unitScale_ne (t : N.τ) : Pc.unitScale C conj keep t ≠ 0 :=
  (Pc.exists_scales C conj keep t).choose_spec.2.2.2.2.choose_spec.1

theorem unitScale_mem (t : N.τ) : Pc.unitScale C conj keep t • (N.G.code t).η ∈ (Lp).currentCodeMapBank
    (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (Pc.word t))
    (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (currents (Pc.word t))
    (emptyChart q) (Pc.A t) :=
  (Pc.exists_scales C conj keep t).choose_spec.2.2.2.2.choose_spec.2.1

theorem unitScale_mul (t : N.τ) : ∃ k : D.presentation.field.K,
    D.presentation.field.complexEmbedding k = Pc.unitScale C conj keep t * Pc.mulScale C conj keep t :=
  (Pc.exists_scales C conj keep t).choose_spec.2.2.2.2.choose_spec.2.2

/-- The adjoint of the paid product is `b • m^*`. -/
theorem mulScale_adj (t : N.τ) :
    (Pc.mulScale C conj keep t • (N.G.code t).m)ᴴ = Pc.mulScale C conj keep t • ((N.G.code t).m)ᴴ := by
  rw [Matrix.conjTranspose_smul, Pc.mulScale_real]

/-! ### The doubled words -/

theorem emb_iso (t : N.τ) : (Pc.emb t)ᴴ * Pc.emb t = 1 := by
  rw [Matrix.conjTranspose_conjTranspose, Pc.m_coiso]

/-- The doubled word of a code. -/
abbrev amb (t : N.τ) : Word (Letter (FramedCyclicPresentation.localPalette D period)) := .tensor (Pc.word t) (Pc.word t)

/-- The chart of the doubled word. -/
abbrev ambChart (t : N.τ) :
    Matrix (Fin (len (Pc.amb t)) → Fin q ⊕ Fin q) ((N.G.code t).H × (N.G.code t).H) ℂ :=
  orderedProductChart (Pc.A t) (Pc.A t)

theorem ambChart_iso (t : N.τ) : (Pc.ambChart t)ᴴ * Pc.ambChart t = 1 :=
  orderedProductChart_isometry _ _ (Pc.iso t) (Pc.iso t)

theorem ambWire (t : N.τ) :
    (1 : Matrix ((N.G.code t).H × (N.G.code t).H) ((N.G.code t).H × (N.G.code t).H) ℂ) ∈
      (Lp).currentCodeMapBank (shores (Pc.amb t)) (shores (Pc.amb t)) (currents (Pc.amb t)) (currents (Pc.amb t))
        (Pc.ambChart t) (Pc.ambChart t) := by
  have h := (Lp).currentCodeMapBank_parallel (Pc.wire t) (Pc.wire t)
  rw [Matrix.one_kronecker_one] at h
  rw [shores_tensor, currents_tensor]
  exact h

include C conj keep in
/-- **The range of a code at its doubled word is a member**: `B^* B = b² • m^* m`. -/
theorem proj_mem (t : N.τ) : Pc.emb t * (Pc.emb t)ᴴ ∈
    (Lp).currentCodeMapBank (shores (Pc.amb t)) (shores (Pc.amb t)) (currents (Pc.amb t)) (currents (Pc.amb t))
      (Pc.ambChart t) (Pc.ambChart t) := by
  have hB := Pc.mulScale_mem C conj keep t
  have hs := (Lp).currentCodeMapBank_series (by convert Pc.iso t) hB (local_adjoint C conj keep hB)
  rw [Pc.mulScale_adj, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hs
  rw [shores_tensor, currents_tensor, Matrix.conjTranspose_conjTranspose]
  exact mem_of_scaled (mul_ne_zero (Pc.mulScale_ne C conj keep t) (Pc.mulScale_ne C conj keep t))
    (Pc.mulScale_sq C conj keep t) hs

include C conj keep in
/-- **The unit of a code at its doubled word is a member**: `B^* U = a b • m^* η`. -/
theorem unit_mem (t : N.τ) : Pc.emb t * (N.G.code t).η ∈ (Lp).currentCodeMapBank
    (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (Pc.amb t))
    (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (currents (Pc.amb t))
    (emptyChart q) (Pc.ambChart t) := by
  have hs := (Lp).currentCodeMapBank_series (by convert Pc.iso t) (Pc.unitScale_mem C conj keep t)
    (local_adjoint C conj keep (Pc.mulScale_mem C conj keep t))
  rw [Pc.mulScale_adj, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hs
  rw [shores_tensor, currents_tensor]
  refine mem_of_scaled (mul_ne_zero (Pc.mulScale_ne C conj keep t) (Pc.unitScale_ne C conj keep t)) ?_ hs
  obtain ⟨k, hk⟩ := Pc.unitScale_mul C conj keep t
  exact ⟨k, by rw [hk, mul_comm]⟩

include C conj keep in
/-- **The product of a code at its doubled word is a member**: `B^* B (B ⊗ B) = b⁴ • m^* m (m ⊗ m)`. -/
theorem mul_mem (t : N.τ) : Pc.emb t * (N.G.code t).m * (Pc.emb t ⊗ₖ Pc.emb t)ᴴ ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (Pc.amb t)) (shores (Pc.amb t))) (shores (Pc.amb t))
    (Fin.append (currents (Pc.amb t)) (currents (Pc.amb t))) (currents (Pc.amb t))
    (orderedProductChart (Pc.ambChart t) (Pc.ambChart t)) (Pc.ambChart t) := by
  have hB := Pc.mulScale_mem C conj keep t
  have hBB := (Lp).currentCodeMapBank_parallel hB hB
  have hs := (Lp).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (Pc.iso t) (Pc.iso t)) hBB hB
  have hs2 := (Lp).currentCodeMapBank_series (by convert Pc.iso t) hs (local_adjoint C conj keep hB)
  set b := Pc.mulScale C conj keep t
  have e : (b • (N.G.code t).m)ᴴ * (b • (N.G.code t).m * ((b • (N.G.code t).m) ⊗ₖ (b • (N.G.code t).m))) =
      ((b * b) * (b * b)) • (Pc.emb t * (N.G.code t).m * (Pc.emb t ⊗ₖ Pc.emb t)ᴴ) := by
    rw [Matrix.conjTranspose_smul, show star b = b from Pc.mulScale_real C conj keep t, Matrix.kronecker_smul,
      Matrix.smul_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    ring_nf
  rw [e] at hs2
  rw [shores_tensor, currents_tensor]
  obtain ⟨k, hk⟩ := Pc.mulScale_sq C conj keep t
  exact mem_of_scaled (mul_ne_zero (mul_ne_zero (Pc.mulScale_ne C conj keep t) (Pc.mulScale_ne C conj keep t))
    (mul_ne_zero (Pc.mulScale_ne C conj keep t) (Pc.mulScale_ne C conj keep t))) ⟨k * k, by rw [map_mul, hk]⟩ hs2

include C conj keep in
/-- **The crossing of two codes at their doubled words is a member**:
`(B_t^* ⊗ B_s^*) T_{st} (B_s ⊗ B_t) = b_s² b_t² • (m_t^* ⊗ m_s^*) T_{st} (m_s ⊗ m_t)`. -/
theorem cross_mem (s t : N.τ) : (Pc.emb t ⊗ₖ Pc.emb s) * N.G.T s t * (Pc.emb s ⊗ₖ Pc.emb t)ᴴ ∈
    (Lp).currentCodeMapBank
      (Fin.append (shores (Pc.amb s)) (shores (Pc.amb t))) (Fin.append (shores (Pc.amb t)) (shores (Pc.amb s)))
      (Fin.append (currents (Pc.amb s)) (currents (Pc.amb t)))
      (Fin.append (currents (Pc.amb t)) (currents (Pc.amb s)))
      (orderedProductChart (Pc.ambChart s) (Pc.ambChart t)) (orderedProductChart (Pc.ambChart t) (Pc.ambChart s)) := by
  have hs := Pc.mulScale_mem C conj keep s
  have ht := Pc.mulScale_mem C conj keep t
  have h1 := (Lp).currentCodeMapBank_parallel hs ht
  have h2 := (Lp).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (Pc.iso s) (Pc.iso t)) h1 (Pc.crossMem s t)
  have h3 := (Lp).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (Pc.iso t) (Pc.iso s)) h2
    ((Lp).currentCodeMapBank_parallel (local_adjoint C conj keep ht) (local_adjoint C conj keep hs))
  set bs := Pc.mulScale C conj keep s
  set bt := Pc.mulScale C conj keep t
  have e : ((bt • (N.G.code t).m)ᴴ ⊗ₖ (bs • (N.G.code s).m)ᴴ) * (N.G.T s t *
      ((bs • (N.G.code s).m) ⊗ₖ (bt • (N.G.code t).m))) =
      ((bs * bs) * (bt * bt)) • ((Pc.emb t ⊗ₖ Pc.emb s) * N.G.T s t * (Pc.emb s ⊗ₖ Pc.emb t)ᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, show star bs = bs from Pc.mulScale_real C conj keep s,
      show star bt = bt from Pc.mulScale_real C conj keep t, Matrix.kronecker_smul, Matrix.smul_kronecker,
      Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    ring_nf
  rw [e] at h3
  rw [shores_tensor, shores_tensor, currents_tensor, currents_tensor]
  obtain ⟨ks, hks⟩ := Pc.mulScale_sq C conj keep s
  obtain ⟨kt, hkt⟩ := Pc.mulScale_sq C conj keep t
  exact mem_of_scaled (mul_ne_zero (mul_ne_zero (Pc.mulScale_ne C conj keep s) (Pc.mulScale_ne C conj keep s))
    (mul_ne_zero (Pc.mulScale_ne C conj keep t) (Pc.mulScale_ne C conj keep t)))
    ⟨ks * kt, by rw [map_mul, hks, hkt]⟩ h3

include C conj keep in
/-- **The half-passage of a code through a letter of charge `±1` at its doubled word is a member**:
`(1 ⊗ B^*) X (B ⊗ 1) = b² • (1 ⊗ m^*) X (m ⊗ 1)`. -/
theorem pass_mem (positive : 0 < q) (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) (t : N.τ) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Pc.emb t) *
        (chargedSel period N.passV' N.passW' (Charged.chargeOf period a)).pass t *
        (Pc.emb t ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Pc.amb t)) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (Pc.amb t)))
      (Fin.append (currents (Pc.amb t)) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (Pc.amb t)))
      (orderedProductChart (Pc.ambChart t) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (Pc.ambChart t)) := by
  have hB := Pc.mulScale_mem C conj keep t
  have hL := CodeRanges.letter_wire C positive a
  have h1 := (Lp).currentCodeMapBank_parallel hB hL
  have h2 := (Lp).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (Pc.iso t) (CodeRanges.letter_iso a)) h1 (Pc.passMem a ha t)
  have h3 := (Lp).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (CodeRanges.letter_iso a) (Pc.iso t)) h2
    ((Lp).currentCodeMapBank_parallel hL (local_adjoint C conj keep hB))
  set b := Pc.mulScale C conj keep t
  have e : ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (b • (N.G.code t).m)ᴴ) *
      ((chargedSel period N.passV' N.passW' (Charged.chargeOf period a)).pass t *
        ((b • (N.G.code t).m) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      (b * b) • (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Pc.emb t) *
        (chargedSel period N.passV' N.passW' (Charged.chargeOf period a)).pass t *
        (Pc.emb t ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ) := by
    rw [Matrix.conjTranspose_smul, show star b = b from Pc.mulScale_real C conj keep t, Matrix.kronecker_smul,
      Matrix.smul_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [e] at h3
  rw [shores_tensor, currents_tensor]
  obtain ⟨k, hk⟩ := Pc.mulScale_sq C conj keep t
  exact mem_of_scaled (mul_ne_zero (Pc.mulScale_ne C conj keep t) (Pc.mulScale_ne C conj keep t)) ⟨k, hk⟩ h3

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}

include C conj keep in
/-- **The passage of an outer code through a code at its doubled word is a member**:
`(B^* ⊗ 1) X (1 ⊗ B) = b² • (m^* ⊗ 1) X (1 ⊗ m)`. -/
theorem mix_mem (xfer : FineToLocal D period X hl hr) (s : Bool) (t : N.τ) :
    CodeRanges.besideEmb (Pc.emb t) (N.mixed.mix s t) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (shores (Pc.amb t)))
      (Fin.append (shores (Pc.amb t)) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (currents (Pc.amb t)))
      (Fin.append (currents (Pc.amb t)) (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (Pc.ambChart t))
      (orderedProductChart (Pc.ambChart t) (outerCodeChart S.charts s)) := by
  have hB := Pc.mulScale_mem C conj keep t
  have hO := outerCode_wire xfer S.charts s
  have h1 := (Lp).currentCodeMapBank_parallel hO hB
  have h2 := (Lp).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (outerCodeChart_iso S.charts s) (Pc.iso t)) h1 (Pc.mixMem s t)
  have h3 := (Lp).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (Pc.iso t) (outerCodeChart_iso S.charts s)) h2
    ((Lp).currentCodeMapBank_parallel (local_adjoint C conj keep hB) hO)
  set b := Pc.mulScale C conj keep t
  have e : ((b • (N.G.code t).m)ᴴ ⊗ₖ (1 : Matrix (S.outer.toFrob.code s).H (S.outer.toFrob.code s).H ℂ)) * (N.mixed.mix s t *
      ((1 : Matrix (S.outer.toFrob.code s).H (S.outer.toFrob.code s).H ℂ) ⊗ₖ (b • (N.G.code t).m))) =
      (b * b) • CodeRanges.besideEmb (Pc.emb t) (N.mixed.mix s t) := by
    unfold CodeRanges.besideEmb
    rw [Matrix.conjTranspose_smul, show star b = b from Pc.mulScale_real C conj keep t, Matrix.kronecker_smul,
      Matrix.smul_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [e] at h3
  rw [shores_tensor, currents_tensor]
  obtain ⟨k, hk⟩ := Pc.mulScale_sq C conj keep t
  exact mem_of_scaled (mul_ne_zero (Pc.mulScale_ne C conj keep t) (Pc.mulScale_ne C conj keep t)) ⟨k, hk⟩ h3

include C conj keep in
/-- **The product of a code has algebraic entries**: `b² = (B B^*)_{xx}` is algebraic, so are `b` (real) and
`m = b⁻¹ B`. -/
theorem m_algebraic (t : N.τ) : ∀ i j, IsAlgebraic ℚ ((N.G.code t).m i j) := by
  intro i j
  have hB := Pc.mulScale_mem C conj keep t
  have hAo := orderedProductChart_algebraic (Pc.algebraic t) (Pc.algebraic t)
  have hBalg := bank_entries_algebraic (Lp) (by convert orderedProductChart_isometry _ _ (Pc.iso t) (Pc.iso t))
    (Pc.iso t) hAo (Pc.algebraic t) hB
  have hs := (Lp).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (Pc.iso t) (Pc.iso t))
    (local_adjoint C conj keep hB) hB
  have hsalg := bank_entries_algebraic (Lp) (Pc.iso t) (Pc.iso t) (Pc.algebraic t) (Pc.algebraic t) hs
  set b := Pc.mulScale C conj keep t
  have e : b • (N.G.code t).m * (b • (N.G.code t).m)ᴴ = (b * b) • (1 : Matrix (N.G.code t).H (N.G.code t).H ℂ) := by
    rw [Matrix.conjTranspose_smul, show star b = b from Pc.mulScale_real C conj keep t, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Pc.m_coiso t]
  have hd := hsalg i i
  rw [e, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← pow_two] at hd
  have hb : IsAlgebraic ℚ b := IsAlgebraic.of_pow two_pos hd
  have hbm := hBalg i j
  rw [Matrix.smul_apply, smul_eq_mul] at hbm
  have hbinv : IsAlgebraic ℚ b⁻¹ := hb.inv
  have : (N.G.code t).m i j = b⁻¹ * (b * (N.G.code t).m i j) := by
    rw [← mul_assoc, inv_mul_cancel₀ (Pc.mulScale_ne C conj keep t), one_mul]
  rw [this]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr hbinv)
    (mem_algebraicClosure_iff.mpr hbm))

/-- **The codes placed by ranges at their doubled words** (Lemma 15.67, Lemma 13.19 placement): every code on the
doubled word `W ⊗ W` at `A ⊗ A` by the isometry `m^*`, with the range, the unit, the product, the crossings and the
half-passages members. -/
def toCodeRanges (positive : 0 < q) : CodeRanges D period N.G N.passV' N.passW' where
  amb := Pc.amb
  I t := (N.G.code t).H × (N.G.code t).H
  ambChart := Pc.ambChart
  ambIso := Pc.ambChart_iso
  ambTyped t := orderedProductChart_typed (Pc.word t) (Pc.word t) _ _ (Pc.typed t) (Pc.typed t)
  ambAlgebraic t := orderedProductChart_algebraic (Pc.algebraic t) (Pc.algebraic t)
  ambWire := Pc.ambWire
  emb := Pc.emb
  embIso := Pc.emb_iso
  embAlgebraic t i x := by
    show IsAlgebraic ℚ (star ((N.G.code t).m x i))
    exact SymPlGH.AlgEntries.star (Pc.m_algebraic C conj keep t x i)
  proj t := by
    rw [Pc.P_one, Matrix.mul_one]
    exact Pc.proj_mem C conj keep t
  unitW t := Pc.emb t * (N.G.code t).η
  unitMem := Pc.unit_mem C conj keep
  unitEq t := by rw [← Matrix.mul_assoc, Pc.emb_iso, Matrix.one_mul]
  mulW t := Pc.emb t * (N.G.code t).m * (Pc.emb t ⊗ₖ Pc.emb t)ᴴ
  mulMem := Pc.mul_mem C conj keep
  mulEq t := sandwich_iso (Pc.emb_iso t) (kron_iso (Pc.emb_iso t) (Pc.emb_iso t)) _
  crossW s t := (Pc.emb t ⊗ₖ Pc.emb s) * N.G.T s t * (Pc.emb s ⊗ₖ Pc.emb t)ᴴ
  crossMem := Pc.cross_mem C conj keep
  crossEq s t := sandwich_iso (kron_iso (Pc.emb_iso t) (Pc.emb_iso s)) (kron_iso (Pc.emb_iso s) (Pc.emb_iso t)) _
  passW a ha t := ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Pc.emb t) *
    (chargedSel period N.passV' N.passW' (Charged.chargeOf period a)).pass t *
    (Pc.emb t ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ
  passMem a ha t := Pc.pass_mem C conj keep positive a ha t
  passEq a ha t := sandwich_iso (kron_iso (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) (Pc.emb_iso t))
    (kron_iso (Pc.emb_iso t) (by rw [Matrix.conjTranspose_one, Matrix.one_mul])) _

/-- **The placement of the new codes paid at charts** (Lemma 15.67, for Lemma 15.17): the codes placed by ranges at
their doubled words, the identities of their ranges, the passages of the outer codes through them as compressions of
members, and the source identification. -/
def placement (positive : 0 < q) (xfer : FineToLocal D period X hl hr)
    (source : FrobCodeFamily.Carrier.Hom (N.passV' 1) (N.passW' 1) (core D.presentation)) : N.Placement :=
  FrobNewCodes.Placement.ofRanges (Pc.toCodeRanges C conj keep positive) (Pc.proj_mem C conj keep) xfer
    (fun s t => CodeRanges.besideEmb (Pc.emb t) (N.mixed.mix s t)) (fun s t => Pc.mix_mem C conj keep xfer s t)
    (fun s t => CodeRanges.besideEmb_compress (Pc.emb_iso t) _) source

end FrobNewCodes.PaidCodes

/-- **A map on the coordinates of a word in the codes realisable at a placement by ranges**: a nonzero multiple of it
is a member at the chart of the word. -/
def FullListRealisable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
    (Cr : CodeRanges D period F V W) (w : List τ) (E : Matrix (F.word w) (F.word w) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ c • E ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb w)) (shores (Cr.wordAmb w))
    (currents (Cr.wordAmb w)) (currents (Cr.wordAmb w)) (Cr.wordChart w) (Cr.wordChart w)

end SymPlGH.Evaluation.Odd.Record

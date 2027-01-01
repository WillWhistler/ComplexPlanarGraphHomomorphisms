module

public import SymPlGH.Even.Direct.KeyCodeReads
public import SymPlGH.Even.Direct.EntranceExchanges
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank
public import SymPlGH.Problem.Native.NativeAdjointCodeExchange

/-!
# The variants of the class code past the left strand

Lemma 14.24: the actual unitaries `v: D A → A D`, natural for the two COPY
structures with both unit flips, form a finite set, which contains the restriction `v_a` of the crossing `s_a` at
every source `a` (Lemma 14.24).

A variant of a code past another code is the exchange of a placed probe exchange (`exchangeVariants`): an actual
unitary, natural for the COPY of both codes, with both unit flips, placed by a gadget at the ordered charts of the
two codes (`exchange_mem`). The unit flips fix the scalar of an exchange (`exchange_eq_of_smul`), and the placed
exchanges are finitely many up to scalars at a boundary of finite raw type (`bank_rays_finite`), so the variants
are finitely many (`exchangeVariants_finite`).

* `classVariants`: the variants of the class code `D_R` past the host chart of `A_L`, a finite type
  (`ClassVariant`).
* `sourceVariant`: the variant `v_a`, the restriction of `s_a` to the fine classes, which is the passage
  `codeStrandL a .classCode` of the typed probes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

section Variants

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P) {A B : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] (u : Fin a → Bool) (v : Fin b → Bool)
  (J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ) (K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ)

/-- **The variants of a code past another code** (for Lemma 14.24): the exchanges of placed probe exchanges. -/
def exchangeVariants : Set (Matrix (B × A) (A × B) ℂ) :=
  {M | ∃ E : NativeProbeExchange R P.field.complexEmbedding u v J K, E.exchange = M}

variable {R u v J K}

/-- **A placed exchange is a member** at the ordered charts of the two codes. -/
theorem exchange_mem (E : NativeProbeExchange R P.field.complexEmbedding u v J K) :
    E.exchange ∈ R.currentCodeMapBank (Fin.append u v) (Fin.append v u) 0 0
      (orderedProductChart J K) (orderedProductChart K J) :=
  ⟨E.placement, E.scale, E.scaleLive, E.read⟩

/-- **The unit flips fix the scalar of an exchange**: two placed exchanges on one ray are equal. -/
theorem exchange_eq_of_smul [Nonempty A] [Nonempty B]
    (E E' : NativeProbeExchange R P.field.complexEmbedding u v J K) (c : ℂ)
    (h : c • E.exchange = E'.exchange) : E.exchange = E'.exchange := by
  obtain ⟨x⟩ := ‹Nonempty A›
  obtain ⟨y⟩ := ‹Nonempty B›
  have sum := E'.units.first y x y
  rw [← h] at sum
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, E.units.first y x y] at sum
  have hc : c = 1 := by simpa using sum
  rw [← h, hc, one_smul]

/-- **The variants are finitely many** (for Lemma 14.24) at a boundary of finite raw type. -/
theorem exchangeVariants_finite [Nonempty A] [Nonempty B] (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u v) (Fin.append v u))).Finite) :
    (exchangeVariants R u v J K).Finite := by
  have rays := bank_rays_finite (u := Fin.append u v) (v := Fin.append v u) (p := 0) (p' := 0)
    (A := orderedProductChart J K) (B := orderedProductChart K J)
    (by convert orderedProductChart_isometry J K hJ hK) (by convert orderedProductChart_isometry K J hK hJ) finite
  refine Set.Finite.of_finite_image (f := projectiveRay ℂ) (rays.subset ?_) ?_
  · rintro _ ⟨M, ⟨E, rfl⟩, rfl⟩
    exact ⟨E.exchange, exchange_mem E, rfl⟩
  · rintro M ⟨E, rfl⟩ N ⟨E', rfl⟩ hMN
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ _ _).mp hMN
    exact exchange_eq_of_smul E E' c hc

end Variants

section Class

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The variants of the class code past `A_L`** (for Lemma 14.24): the exchanges of the class code with the host
chart of the left strand. -/
abbrev classVariants : Set (Matrix (Fin q × EntranceCodeType D (L := L) (T := T) DR .classCode)
    (EntranceCodeType D (L := L) (T := T) DR .classCode × Fin q) ℂ) :=
  exchangeVariants D.residuePalette (entranceCodeWord .classCode) (fun _ : Fin 1 => false)
    (entranceCodeChart D DL DR C .classCode)
    (physicalPinChart (singleHostNumbering (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)))

/-- The type of the variants of the class code. -/
abbrev ClassVariant := ↥(classVariants D DL DR C)

/-- **The variant of a source is a variant** (for Lemma 14.24): the restriction of the crossing `s_a` to the fine
classes, read in the reversed order, is the exchange of the adjoint placed opposite exchange. -/
theorem codeStrandL_classCode_mem (a : NativeSourceUnit period phasePeriod) :
    codeStrandL D DL DR C a .classCode ∈ classVariants D DL DR C := by
  have finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))).Finite := by
    rw [show operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) = (fun _ : Fin 2 => true) from by
      funext i; fin_cases i <;> rfl]
    exact C.finiteR
  obtain ⟨X, hX, -, -⟩ := (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive
    C.hadamard C.fine C.fine).exists_paidOppositeNeutralFineExchange DL.control (C.source DL.control a) finite
  refine ⟨X.adjoint DL.control, ?_⟩
  rw [NativeProbeExchange.adjoint_exchange, hX]
  rfl

/-- **The variant of a source** (Lemma 14.24, `v_a`). -/
def sourceVariant (a : NativeSourceUnit period phasePeriod) : ClassVariant D DL DR C :=
  ⟨codeStrandL D DL DR C a .classCode, codeStrandL_classCode_mem D DL DR C a⟩

/-- The source variant of `a` is the left code strand of `a` at the class code. -/
theorem sourceVariant_val (a : NativeSourceUnit period phasePeriod) :
    (sourceVariant D DL DR C a).val = codeStrandL D DL DR C a .classCode :=
  rfl

/-- **The variants of the class code are finitely many** (Lemma 14.24). -/
theorem classVariants_finite
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    (classVariants D DL DR C).Finite := by
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) :=
    entranceCodeType_nonempty D DL DR .classCode
  exact exchangeVariants_finite (entranceCodeChart_isometry D DL DR C .classCode) (physicalPinChart_isometry _)
    (finite _ _)

end Class

end SymPlGH.Record.Direct

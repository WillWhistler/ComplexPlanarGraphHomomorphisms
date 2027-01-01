module

public import SymPlGH.Evaluation.Odd.Fine.ExchangeReflection
public import SymPlGH.Evaluation.Odd.Record.PaddedCopyMembers
public import SymPlGH.Evaluation.Odd.Record.PaddedBentFrame

/-!
# The full-frame witnesses of the padded passages at two positions of one sort (Section 15)

Lemma 15.16 for two lifts of shores of one sort: the probe `P` sits at a slot `a` of the cell,
the lift `Y` at a slot `b` of the same sort before the cell, and `S` is their slot exchange. The passages of `P` through
`Y` and the inverse of the passage of `Y` through `P` are read through the wire realizations `i : P → U` and
`j : Y → T`, with `U`, `T` words in the wire common to all shores; the second lift is the transport by `S` of the lift
`Y₀` at `a`. All matrices below are products of full members of maps at the cell and of `S ⊗ 1` beside whole words.

* `Fine.regularReading M = (Q ⊗ 1) M`, with `Fine.RegularCopyMember`, `Fine.RegularUnitMember`,
  `Fine.RegularRangeSupported` (the COPY square, the unit square and the support read regularly);
  `Fine.ExchangeRelated.eq_of_erased`: **an equation between related matrices holds when it holds with the exchange
  erased and in the regular reading**.
* `frameTensor A B = (A ⊗ 1)(1 ⊗ B)`: the frame tensor of two frame matrices, the second through the frame cable of the
  first word; `fullMember_tensorHom`: it is the full member of the tensor of two actual maps.
* `exchEY = S e₀ Sᴴ`, `exchBY = S B₀ Sᴴ`: the range projection of `Y` in `T` and the passage of `Y` through `U`, the
  slot conjugates of those of `Y₀`; `exchEP`, `exchBP`: the range projection of `P` in `U` and the passage of `P`
  through `T`, at the cell.
* `exchR₁ = (e_Y ⊗ e_P) B_P(T) (e_P ⊗ e_Y)`, `exchR₂ = (e_Y ⊗ e_P) B_Y(U)ᴴ (e_P ⊗ e_Y)`: the supported relative
  passages; `exchPadRange = e_M ⊗ e_Y ⊗ e_H` and `exchPadPass R'`: the range projection of `Z = M Y H` and the padded
  passage `D Z → Z D` of a relative passage `R'`, through the Morita factor of the shore of `P` and its mate.
* `exchR₁_related_cell`, `exchR₂_related_cell`: `exchR k` is related, in the sense of `Fine.ExchangeRelated`, to the
  full member at the cell of the coincident passage of `P` and `Y₀` (`exchPass₁`, `exchPass₂`), the supported passages
  restricting to the ranges (`supported_restrict`); `exchPadRange_related`, `exchPadPass_related`:
  `exchPadRange` is related to the range projection of `M Y₀ H` at the cell, and the padded passage of a relative
  passage related to the full member of a passage `F` at the cell is related to the padded passage of `F` at the cell
  (`exchPassCell`), the padding changes on the realization words restricting to the ranges (`padPass_supported`).
* `exchPadRange_mul_self`, `exchPadRange_conjTranspose`, `exchPadPass_gram`, `exchPadPass_cogram`, `exchPadPass_copy`,
  `exchPadPass_unit`, `exchPadPass_support`: **the Gram, product, unit and support identities of the witnesses on all
  tuples**, from their regular readings and the same identities of the padded passage at the cell.
* `exchPadRange_mem`, `exchPadPass_mem`, `exchR₁_mem`, `exchR₂_mem`: the witnesses are members of the bank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

variable (sort) in
/-- **The regular reading** `(Q ⊗ 1) M` of a frame matrix: its part on the range of the regular projection `Q`. -/
abbrev regularReading (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ :=
  (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M

/-- **An equation between related expressions holds when it holds with the exchange erased and in the regular
reading** (the reflection): `G = H` from `G₀ = H₀` and `(Q ⊗ 1) G = (Q ⊗ 1) H`. -/
theorem ExchangeRelated.eq_of_erased (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) {s₀ : σ} {i₀ i₁ : Fin (F.slotCount sort s₀)}
    (hi₀ : n ≤ (F.slotAt sort s₀ i₀ : ℕ)) (hi₁ : (F.slotAt sort s₀ i₁ : ℕ) < n)
    {G G₀ H H₀ : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    (hG : ExchangeRelated sort (slotTransposition sort s₀ i₀ i₁) G G₀)
    (hH : ExchangeRelated sort (slotTransposition sort s₀ i₀ i₁) H H₀) (e₀ : G₀ = H₀)
    (hQ : regularReading sort G = regularReading sort H) : G = H := by
  unfold regularReading at hQ
  have h := hG.sub hH
  rw [e₀, sub_self] at h
  exact sub_eq_zero.mp (h.eq_zero hcard hA hi₀ hi₁ (by rw [Matrix.mul_sub, hQ, sub_self]) (Matrix.mul_zero _))

/-- **The slot conjugate of a related matrix is related to the same erased matrix.** -/
theorem ExchangeRelated.slotConj {g : SlotPerm (F.slotCount sort)} {M M₀ : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    (h : ExchangeRelated sort g M M₀) : ExchangeRelated sort g (Fine.slotConj g M) M₀ := by
  have h' := ExchangeRelated.mul (ExchangeRelated.adjoint (ExchangeRelated.exch (sort := sort) (g := g) Ya))
    (ExchangeRelated.mul h (ExchangeRelated.exch (sort := sort) (g := g) Yb))
  rwa [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h'

/-- A matrix `1 ⊗ A` of the letters beside the identity of the frame is related to itself. -/
theorem ExchangeRelated.one_kron {g : SlotPerm (F.slotCount sort)} (A : Matrix Yb Ya ℂ) :
    ExchangeRelated sort g ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ A)
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ A) := by
  refine ExchangeRelated.cell (pairOpened_one_kron A sort) ?_
  unfold RegularMat
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

section Readings

variable {Yd Yz : Type} [Fintype Yd] [DecidableEq Yd] [Fintype Yz] [DecidableEq Yz]

variable (sort) in
/-- **The COPY square in the regular reading**: `(Q ⊗ 1)` times the two sides of `CopyMember`. -/
def RegularCopyMember (c : Matrix (Yd × F.Tup sort) (F.Tup sort × Yd) ℂ) (g : Matrix Yd (Yd × Yd) ℂ)
    (cZ : Matrix (Yz × F.Tup sort) (F.Tup sort × Yz) ℂ)
    (N : Matrix (F.Tup sort × (Yz × Yd)) (F.Tup sort × (Yd × Yz)) ℂ) : Prop :=
  regularReading sort (N * rtensorMat ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) Yz) =
    regularReading sort (ltensorMat cZ ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Yz Yd Yd)ᴴ) * rtensorMat N Yd *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ CodeFamily.Carrier.assocMat Yd Yz Yd) * ltensorMat c N *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Yd Yd Yz)ᴴ))

variable (sort) in
/-- **The unit square in the regular reading**: `(Q ⊗ 1)` times the two sides of `UnitMember`. -/
def RegularUnitMember (cZ : Matrix (Yz × F.Tup sort) (F.Tup sort × Yz) ℂ)
    (N : Matrix (F.Tup sort × (Yz × Yd)) (F.Tup sort × (Yd × Yz)) ℂ)
    (E : Matrix (F.Tup sort × Yz) (F.Tup sort × Yz) ℂ) : Prop :=
  regularReading sort (N * rtensorMat ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ onesCol Yd) Yz) =
    regularReading sort (ltensorMat cZ ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ onesCol Yd) *
      rtensorMat E Unit * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat Yz)ᴴ *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Yz))

variable (sort) in
/-- **The support in the range of `E` in the regular reading**: `(Q ⊗ 1)` times the two sides of
`RangeSupported`. -/
def RegularRangeSupported (E : Matrix (F.Tup sort × Yz) (F.Tup sort × Yz) ℂ)
    (N : Matrix (F.Tup sort × (Yz × Yd)) (F.Tup sort × (Yd × Yz)) ℂ) : Prop :=
  regularReading sort (rtensorMat E Yd * N) = regularReading sort N

end Readings

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

universe u v

section Supports

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The supported passage between two range projections is the supported restricted passage**: for isometries
`jX : X → X'`, `jY : Y → Y'` and a passage `c : X ⊗ Y' → Y' ⊗ X` of `X` through `Y'`, the passage of `X'` through `Y'`
supported on `jX`, cut down by the range projections `e_X`, `e_Y` on both sides, is the passage restricted to `Y`
supported on `jX ⊗ jY`. -/
theorem supported_restrict {X X' Y Y' : C} (jX : X ⟶ X') (jY : Y ⟶ Y') (hX : jX ≫ d.adjoint jX = 𝟙 X)
    (c : X ⊗ Y' ⟶ Y' ⊗ X) :
    ((d.adjoint jX ≫ jX) ⊗ₘ (d.adjoint jY ≫ jY)) ≫ (d.adjoint (jX ⊗ₘ 𝟙 Y') ≫ c ≫ (𝟙 Y' ⊗ₘ jX)) ≫
        ((d.adjoint jY ≫ jY) ⊗ₘ (d.adjoint jX ≫ jX)) =
      d.adjoint (jX ⊗ₘ jY) ≫ ((X ◁ jY) ≫ c ≫ (d.adjoint jY ▷ X)) ≫ (jY ⊗ₘ jX) := by
  rw [ReadWords.adjoint_tensorHom', ReadWords.adjoint_tensorHom', d.adjoint_id]
  have l : ((d.adjoint jX ≫ jX) ⊗ₘ (d.adjoint jY ≫ jY)) ≫ (d.adjoint jX ⊗ₘ 𝟙 Y') =
      d.adjoint jX ⊗ₘ (d.adjoint jY ≫ jY) := by
    rw [tensorHom_comp_tensorHom, Category.assoc, hX, Category.comp_id, Category.comp_id]
  have r : (𝟙 Y' ⊗ₘ jX) ≫ ((d.adjoint jY ≫ jY) ⊗ₘ (d.adjoint jX ≫ jX)) = (d.adjoint jY ≫ jY) ⊗ₘ jX := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, ← Category.assoc, hX, Category.id_comp]
  have l' : (d.adjoint jX ⊗ₘ d.adjoint jY) ≫ (X ◁ jY) = d.adjoint jX ⊗ₘ (d.adjoint jY ≫ jY) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have r' : (d.adjoint jY ▷ X) ≫ (jY ⊗ₘ jX) = (d.adjoint jY ≫ jY) ⊗ₘ jX := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  calc _ = (((d.adjoint jX ≫ jX) ⊗ₘ (d.adjoint jY ≫ jY)) ≫ (d.adjoint jX ⊗ₘ 𝟙 Y')) ≫ c ≫
        ((𝟙 Y' ⊗ₘ jX) ≫ ((d.adjoint jY ≫ jY) ⊗ₘ (d.adjoint jX ≫ jX))) := by simp only [Category.assoc]
    _ = ((d.adjoint jX ⊗ₘ d.adjoint jY) ≫ (X ◁ jY)) ≫ c ≫ ((d.adjoint jY ▷ X) ≫ (jY ⊗ₘ jX)) := by
        rw [l, r, l', r']
    _ = _ := by simp only [Category.assoc]

/-- **The adjoint form of `supported_restrict`**: the adjoint of a supported passage cut down by the two range
projections is the adjoint of the restricted passage, supported. -/
theorem supported_restrict_adjoint {X X' Y Y' : C} (jX : X ⟶ X') (jY : Y ⟶ Y') (hX : jX ≫ d.adjoint jX = 𝟙 X)
    (c : X ⊗ Y' ⟶ Y' ⊗ X) :
    ((d.adjoint jY ≫ jY) ⊗ₘ (d.adjoint jX ≫ jX)) ≫ d.adjoint (d.adjoint (jX ⊗ₘ 𝟙 Y') ≫ c ≫ (𝟙 Y' ⊗ₘ jX)) ≫
        ((d.adjoint jX ≫ jX) ⊗ₘ (d.adjoint jY ≫ jY)) =
      d.adjoint (jY ⊗ₘ jX) ≫ d.adjoint ((X ◁ jY) ≫ c ≫ (d.adjoint jY ▷ X)) ≫ (jX ⊗ₘ jY) := by
  have e := congrArg d.adjoint (supported_restrict d jX jY hX c)
  simp only [d.adjoint_comp, d.adjoint_adjoint, ReadWords.adjoint_tensorHom', d.adjoint_whiskerLeft,
    d.adjoint_whiskerRight, d.adjoint_id, Category.assoc] at e ⊢
  exact e

/-- **The tensor of two range projections is the range projection of the tensor.** -/
theorem tensor_rangeProj {X X' Y Y' : C} (jX : X ⟶ X') (jY : Y ⟶ Y') :
    (d.adjoint jX ≫ jX) ⊗ₘ (d.adjoint jY ≫ jY) = d.adjoint (jX ⊗ₘ jY) ≫ (jX ⊗ₘ jY) := by
  rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom]

/-- **The padded passage of a passage conjugated by a map of the carrier** is the padded passage conjugated by that
map beside the padding: the naturality of the two padding changes. -/
theorem padPass_conj {D M H X A A' : C} (χ : D ⊗ M ⟶ M ⊗ X) (χ' : H ⊗ D ⟶ X ⊗ H) (r : X ⊗ A ⟶ A ⊗ X)
    (f : A ⟶ A') :
    Chains.padPass d χ χ' ((X ◁ d.adjoint f) ≫ r ≫ (f ▷ X)) =
      (D ◁ ((M ◁ d.adjoint f) ▷ H)) ≫ Chains.padPass d χ χ' r ≫ (((M ◁ f) ▷ H) ▷ D) := by
  have hl : d.adjoint (padLeftMap d χ A' H) ≫ ((M ◁ (X ◁ d.adjoint f)) ▷ H) =
      (D ◁ ((M ◁ d.adjoint f) ▷ H)) ≫ d.adjoint (padLeftMap d χ A H) := by
    have e := congrArg d.adjoint (padLeftMap_natural d χ f H)
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] using e
  have hr := padRightMap_natural d χ' M f
  unfold Chains.padPass
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hl, hr]

/-- **The padding changes on the realization words compose to the padded passage at the ranges**: for isometries
`jM`, `jH`, `jX` (and any `j_d`, `j₀`), the left padding change on the word `T'`, the passage `F` of `X` through `T₀`
read through `jX ⊗ j₀` beside the pads, and the right padding change, each supported on the ranges, compose to the
padded passage of `F` supported on `j_d ⊗ ((jM ⊗ j₀) ⊗ jH)`. -/
theorem padPass_supported {D D' M M' H H' X X' T₀ T' : C} (χ : D ⊗ M ⟶ M ⊗ X) (χ' : H ⊗ D ⟶ X ⊗ H)
    (j_d : D ⟶ D') (jM : M ⟶ M') (jH : H ⟶ H') (jX : X ⟶ X') (j₀ : T₀ ⟶ T') (hM : jM ≫ d.adjoint jM = 𝟙 M)
    (hH : jH ≫ d.adjoint jH = 𝟙 H) (hX : jX ≫ d.adjoint jX = 𝟙 X) (F : X ⊗ T₀ ⟶ T₀ ⊗ X) :
    (d.adjoint (j_d ⊗ₘ ((jM ⊗ₘ 𝟙 T') ⊗ₘ jH)) ≫ d.adjoint (padLeftMap d χ T' H) ≫
        ((jM ⊗ₘ (jX ⊗ₘ 𝟙 T')) ⊗ₘ jH)) ≫ ((M' ◁ (d.adjoint (jX ⊗ₘ j₀) ≫ F ≫ (j₀ ⊗ₘ jX))) ▷ H') ≫
        (d.adjoint ((jM ⊗ₘ (𝟙 T' ⊗ₘ jX)) ⊗ₘ jH) ≫ padRightMap d χ' M T' ≫ (((jM ⊗ₘ 𝟙 T') ⊗ₘ jH) ⊗ₘ j_d)) =
      d.adjoint (j_d ⊗ₘ ((jM ⊗ₘ j₀) ⊗ₘ jH)) ≫ Chains.padPass d χ χ' F ≫ (((jM ⊗ₘ j₀) ⊗ₘ jH) ⊗ₘ j_d) := by
  have stepA : ((jM ⊗ₘ (jX ⊗ₘ 𝟙 T')) ⊗ₘ jH) ≫ ((M' ◁ (d.adjoint (jX ⊗ₘ j₀) ≫ F ≫ (j₀ ⊗ₘ jX))) ▷ H') ≫
      d.adjoint ((jM ⊗ₘ (𝟙 T' ⊗ₘ jX)) ⊗ₘ jH) = (M ◁ ((X ◁ d.adjoint j₀) ≫ F ≫ (j₀ ▷ X))) ▷ H := by
    simp only [← id_tensorHom, ← tensorHom_id, ReadWords.adjoint_tensorHom', d.adjoint_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
      Category.assoc, hM, hH, hX]
  have stepL : d.adjoint (j_d ⊗ₘ ((jM ⊗ₘ 𝟙 T') ⊗ₘ jH)) ≫ (D ◁ ((M ◁ d.adjoint j₀) ▷ H)) =
      d.adjoint (j_d ⊗ₘ ((jM ⊗ₘ j₀) ⊗ₘ jH)) := by
    simp only [← id_tensorHom, ← tensorHom_id, ReadWords.adjoint_tensorHom', d.adjoint_id,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have stepR : (((M ◁ j₀) ▷ H) ▷ D) ≫ (((jM ⊗ₘ 𝟙 T') ⊗ₘ jH) ⊗ₘ j_d) = ((jM ⊗ₘ j₀) ⊗ₘ jH) ⊗ₘ j_d := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have e₁ : (d.adjoint (j_d ⊗ₘ ((jM ⊗ₘ 𝟙 T') ⊗ₘ jH)) ≫ d.adjoint (padLeftMap d χ T' H) ≫
        ((jM ⊗ₘ (jX ⊗ₘ 𝟙 T')) ⊗ₘ jH)) ≫ ((M' ◁ (d.adjoint (jX ⊗ₘ j₀) ≫ F ≫ (j₀ ⊗ₘ jX))) ▷ H') ≫
        (d.adjoint ((jM ⊗ₘ (𝟙 T' ⊗ₘ jX)) ⊗ₘ jH) ≫ padRightMap d χ' M T' ≫ (((jM ⊗ₘ 𝟙 T') ⊗ₘ jH) ⊗ₘ j_d)) =
      d.adjoint (j_d ⊗ₘ ((jM ⊗ₘ 𝟙 T') ⊗ₘ jH)) ≫ Chains.padPass d χ χ' ((X ◁ d.adjoint j₀) ≫ F ≫ (j₀ ▷ X)) ≫
        (((jM ⊗ₘ 𝟙 T') ⊗ₘ jH) ⊗ₘ j_d) := by
    unfold Chains.padPass
    rw [← stepA]
    simp only [Category.assoc]
  rw [e₁, padPass_conj d χ χ' F j₀, ← stepL, ← stepR]
  simp only [Category.assoc]

end Supports

section Range

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)} {D M H X T : C}
  {rD : ReadWords.RangeLetterData act₀ D} {rM : ReadWords.RangeLetterData act₀ M}
  {rH : ReadWords.RangeLetterData act₀ H} {rX : ReadWords.RangeLetterData act₀ X}
  (rT : ReadWords.RangeLetterData act₀ T)

/-- **The inverse of the left padding change is range-actual** when the Morita factor is. -/
theorem RangeActual.adjoint_padLeft {χ : D ⊗ M ⟶ M ⊗ X}
    (hχ : RangeActual act₀ (rangeTensor act₀ rD rM) (rangeTensor act₀ rM rX) χ) :
    RangeActual act₀ (rangeTensor act₀ rD (rangeTensor act₀ (rangeTensor act₀ rM rT) rH))
      (rangeTensor act₀ (rangeTensor act₀ rM (rangeTensor act₀ rX rT)) rH)
      (d.adjoint (Chains.padLeftMap d χ T H)) := by
  rw [Chains.adjoint_padLeftMap]
  range_close

/-- **The right padding change is range-actual** when the mate of the Morita factor is. -/
theorem RangeActual.padRight {χ' : H ⊗ D ⟶ X ⊗ H}
    (hχ' : RangeActual act₀ (rangeTensor act₀ rH rD) (rangeTensor act₀ rX rH) χ') :
    RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ rM (rangeTensor act₀ rT rX)) rH)
      (rangeTensor act₀ (rangeTensor act₀ (rangeTensor act₀ rM rT) rH) rD) (Chains.padRightMap d χ' M T) := by
  have hχ'a := hχ'.adjoint
  unfold Chains.padRightMap
  range_close

end Range

section Tensor

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}

/-- **The frame tensor of two frame matrices** `(A ⊗ 1)(1 ⊗ B)`, the second beside the first word through the frame
cable of that word. -/
def frameTensor {u u' v v' : Word L} (A : Matrix (F.Tup sort × Fine.wordTy Y u') (F.Tup sort × Fine.wordTy Y u) ℂ)
    (B' : Matrix (F.Tup sort × Fine.wordTy Y v') (F.Tup sort × Fine.wordTy Y v) ℂ) :
    Matrix (F.Tup sort × Fine.wordTy Y (.tensor u' v')) (F.Tup sort × Fine.wordTy Y (.tensor u v)) ℂ :=
  Fine.rtensorMat A (Fine.wordTy Y v') * Fine.ltensorMat (F.framePassage (Fine.wordCar P u) sort) B'

variable {P}

/-- The frame tensor of members is a member. -/
theorem frameTensor_mem {u u' v v' : Word L}
    {A : Matrix (F.Tup sort × Fine.wordTy Y u') (F.Tup sort × Fine.wordTy Y u) ℂ}
    {B' : Matrix (F.Tup sort × Fine.wordTy Y v') (F.Tup sort × Fine.wordTy Y v) ℂ} (hA : A ∈ B.mem u u')
    (hB : B' ∈ B.mem v v') : frameTensor P A B' ∈ B.mem (.tensor u v) (.tensor u' v') :=
  B.comp_mem (B.ltensor_mem u hB) (B.rtensor_mem v' hA)

/-- The frame tensor of related matrices is related to the frame tensor of the erased matrices. -/
theorem frameTensor_related {g : SlotPerm (F.slotCount sort)} {u u' v v' : Word L}
    {A A₀ : Matrix (F.Tup sort × Fine.wordTy Y u') (F.Tup sort × Fine.wordTy Y u) ℂ}
    {B' B₀ : Matrix (F.Tup sort × Fine.wordTy Y v') (F.Tup sort × Fine.wordTy Y v) ℂ}
    (hA : Fine.ExchangeRelated sort g A A₀) (hB : Fine.ExchangeRelated sort g B' B₀) :
    Fine.ExchangeRelated sort g (frameTensor P A B') (frameTensor P A₀ B₀) :=
  Fine.ExchangeRelated.mul (hB.ltensor (Fine.wordCar P u)) (hA.rtensor (Fine.wordTy Y v'))

/-- **The slot conjugate of a member is a member** when the slot exchange beside every word is. -/
theorem slotConj_mem {g : SlotPerm (F.slotCount sort)}
    (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (Fine.wordTy Y u) (Fine.wordTy Y u) ℂ)) ∈ B.mem u u)
    {u v : Word L} {M : Matrix (F.Tup sort × Fine.wordTy Y v) (F.Tup sort × Fine.wordTy Y u) ℂ}
    (hM : M ∈ B.mem u v) : Fine.slotConj g M ∈ B.mem u v :=
  B.comp_mem (B.adjoint_mem (hS u)) (B.comp_mem hM (hS v))

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

include hcard hA h_vv in
/-- **The full member of a tensor of actual maps is the frame tensor of their full members.** -/
theorem fullMember_tensorHom {u u' v v' : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u u'}
    {ψ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ v v'}
    (hφ : φ ∈ (Fine.pairOpenedAct R hV hp P pass B).actual) (hψ : ψ ∈ (Fine.pairOpenedAct R hV hp P pass B).actual) :
    Fine.fullMember R hV hp P pass B (φ ⊗ₘ ψ) =
      frameTensor P (Fine.fullMember R hV hp P pass B φ) (Fine.fullMember R hV hp P pass B ψ) := by
  rw [tensorHom_def', Fine.fullMember_comp hcard hA h_vv ((Fine.pairOpenedAct R hV hp P pass B).whiskerLeft_mem u hψ)
    ((Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem v' hφ), Fine.fullMember_whiskerRight hcard hA h_vv hφ,
    Fine.fullMember_whiskerLeft hcard hA h_vv hψ]
  rfl

/-- **The full member of an actual map is related to itself.** -/
theorem fullMember_related (g : SlotPerm (F.slotCount sort)) {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (Fine.pairOpenedAct R hV hp P pass B).actual) :
    Fine.ExchangeRelated sort g (Fine.fullMember R hV hp P pass B φ) (Fine.fullMember R hV hp P pass B φ) :=
  Fine.ExchangeRelated.cell (Fine.pairOpened_fullMember φ)
    ((Fine.regularMat_iff_regular R).2 (Fine.fullMember_spec hφ).2.1)

end Tensor

section Witness

open ReadWords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  {Sh : ReadWords.Shores act' τ}
  (rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)) (s : τ)
  (g : SlotPerm (F.slotCount sort))
  {T₀ : BimCat (Fine.cornerRefFrobenius hV)}
  (rT₀ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) T₀)
  (rU : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read (.P s)))
  (cPT : Sh.read (.P s) ⊗ Words.real (Fine.letterRead R hV hp P pass) rT₀.base ⟶
    Words.real (Fine.letterRead R hV hp P pass) rT₀.base ⊗ Sh.read (.P s))
  (cTU : T₀ ⊗ Words.real (Fine.letterRead R hV hp P pass) rU.base ⟶
    Words.real (Fine.letterRead R hV hp P pass) rU.base ⊗ T₀)

/-- **The range projection of the transported lift** in its realization word: the slot conjugate `S e₀ Sᴴ` of the range
projection of the lift at the cell. -/
abbrev exchEY : Matrix (F.Tup sort × Fine.wordTy Y rT₀.base) (F.Tup sort × Fine.wordTy Y rT₀.base) ℂ :=
  Fine.slotConj g (padRangeMember B rT₀)

/-- **The range projection of the probe** in its realization word. -/
abbrev exchEP : Matrix (F.Tup sort × Fine.wordTy Y rU.base) (F.Tup sort × Fine.wordTy Y rU.base) ℂ :=
  padRangeMember B rU

/-- **The passage of the probe through the realization word of the lift**, supported on the range of the probe. -/
abbrev exchBP : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
    (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ :=
  rangeMapMember (rangeTensor _ rU (rangeBase _ rT₀.base)) (rangeTensor _ (rangeBase _ rT₀.base) rU) cPT

/-- The passage of the lift at the cell through the realization word of the probe. -/
abbrev exchB0 : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base))
    (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base)) ℂ :=
  rangeMapMember (rangeTensor _ rT₀ (rangeBase _ rU.base)) (rangeTensor _ (rangeBase _ rU.base) rT₀) cTU

/-- **The passage of the transported lift through the realization word of the probe**: the slot conjugate
`S B₀ Sᴴ`. -/
abbrev exchBY : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base))
    (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base)) ℂ :=
  Fine.slotConj g (exchB0 s rT₀ rU cTU)

/-- **The supported passage of the probe through the transported lift** `(e_Y ⊗ e_P) B_P(T) (e_P ⊗ e_Y)`. -/
def exchR₁ : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
    (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ :=
  frameTensor P (exchEY g rT₀) (exchEP s rU) * exchBP s rT₀ rU cPT * frameTensor P (exchEP s rU) (exchEY g rT₀)

/-- **The supported inverse of the passage of the transported lift through the probe**
`(e_Y ⊗ e_P) B_Y(U)ᴴ (e_P ⊗ e_Y)`. -/
def exchR₂ : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
    (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ :=
  frameTensor P (exchEY g rT₀) (exchEP s rU) * (exchBY s g rT₀ rU cTU)ᴴ *
    frameTensor P (exchEP s rU) (exchEY g rT₀)

/-- **The passage of the probe through the lift at the cell**: the passage through its realization word, restricted to
its range. -/
def exchPass₁ : Sh.read (.P s) ⊗ T₀ ⟶ T₀ ⊗ Sh.read (.P s) :=
  (Sh.read (.P s) ◁ rT₀.j) ≫ cPT ≫ (BimCat.bimMonoidalDagger.adjoint rT₀.j ▷ Sh.read (.P s))

/-- **The inverse of the passage of the lift at the cell through the probe**: of its passage through the realization
word of the probe, restricted to the range of the probe. -/
def exchPass₂ : Sh.read (.P s) ⊗ T₀ ⟶ T₀ ⊗ Sh.read (.P s) :=
  BimCat.bimMonoidalDagger.adjoint ((T₀ ◁ rU.j) ≫ cTU ≫ (BimCat.bimMonoidalDagger.adjoint rU.j ▷ T₀))

/-- The left padding change of the shore of the probe, on the whole realization word of the lift. -/
abbrev exchPadLeft : Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base (.tensor rU.base rT₀.base))
      (rl (.Md s)).base))
    (F.Tup sort × Fine.wordTy Y (.tensor (rl (.D s)).base (.tensor (.tensor (rl (.M s)).base rT₀.base)
      (rl (.Md s)).base))) ℂ :=
  rangeMapMember (rangeTensor _ (rl (.D s)) (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeBase _ rT₀.base))
      (rl (.Md s))))
    (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeTensor _ rU (rangeBase _ rT₀.base))) (rl (.Md s)))
    (BimCat.bimMonoidalDagger.adjoint (Chains.padLeftMap BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
      (Words.real (Fine.letterRead R hV hp P pass) rT₀.base) (Sh.read (.Md s))))

/-- The right padding change of the shore of the probe, on the whole realization word of the lift. -/
abbrev exchPadRight : Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (.tensor (rl (.M s)).base rT₀.base)
      (rl (.Md s)).base) (rl (.D s)).base))
    (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base (.tensor rT₀.base rU.base)) (rl (.Md s)).base)) ℂ :=
  rangeMapMember (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeTensor _ (rangeBase _ rT₀.base) rU)) (rl (.Md s)))
    (rangeTensor _ (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeBase _ rT₀.base)) (rl (.Md s))) (rl (.D s)))
    (Chains.padRightMap BimCat.bimMonoidalDagger (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL)
      (Sh.read (.M s)) (Words.real (Fine.letterRead R hV hp P pass) rT₀.base))

/-- A matrix of the realization words of the probe and the lift beside the padding words: `(1_M ⊗ R') ⊗ 1_H`. -/
abbrev exchMid (R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
      (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ) :
    Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base (.tensor rT₀.base rU.base))
        (rl (.Md s)).base))
      (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base (.tensor rU.base rT₀.base))
        (rl (.Md s)).base)) ℂ :=
  Fine.rtensorMat (Fine.ltensorMat (F.framePassage (Fine.wordCar P (rl (.M s)).base) sort) R')
    (Fine.wordTy Y (rl (.Md s)).base)

/-- **The padded passage** `D Z → Z D` of a supported relative passage `R'` (Lemma 15.16, the padding): the left
padding change, `1_M ⊗ R' ⊗ 1_H`, the right padding change. -/
def exchPadPass (R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
      (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ) :
    Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)
        (rl (.D s)).base))
      (F.Tup sort × Fine.wordTy Y (.tensor (rl (.D s)).base (.tensor (.tensor (rl (.M s)).base rT₀.base)
        (rl (.Md s)).base))) ℂ :=
  exchPadRight rl s rT₀ rU * exchMid rl s rT₀ rU R' * exchPadLeft rl s rT₀ rU

/-- **The range projection of the padded transported lift** `e_M ⊗ e_Y ⊗ e_H`. -/
def exchPadRange : Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base))
    (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)) ℂ :=
  frameTensor P (frameTensor P (padRangeMember B (rl (.M s))) (exchEY g rT₀)) (padRangeMember B (rl (.Md s)))

/-- The range projection of the padded lift at the cell. -/
abbrev exchRangeCell := padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT₀) (rl (.Md s)))

/-- The padded passage at the cell of a passage of the probe through the lift at the cell. -/
abbrev exchPassCell (Fc : Sh.read (.P s) ⊗ T₀ ⟶ T₀ ⊗ Sh.read (.P s)) :=
  padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT₀) (rl (.Md s))) (rl (.D s))
    (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
      (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fc)

/-! ### The relations with the exchange erased -/

/-- The full member of the range of the transported lift is exchange related to the padded range member of the lift.
-/
theorem exchEY_related :
    Fine.ExchangeRelated sort g (exchEY g rT₀) (padRangeMember B rT₀) :=
  (fullMember_related g rT₀.proj).slotConj

variable {rU cPT cTU}

/-- The first erased witness of the exchange is exchange related to the padded range member of the lift tensored with
the member of `U`, around the member of the passage `P ⊗ T → T ⊗ P` of the bank. -/
theorem exchR₁_related
    (hPT : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU (rangeBase _ rT₀.base))
      (rangeTensor _ (rangeBase _ rT₀.base) rU) cPT) :
    Fine.ExchangeRelated sort g (exchR₁ s g rT₀ rU cPT)
      (frameTensor P (padRangeMember B rT₀) (exchEP s rU) * exchBP s rT₀ rU cPT *
        frameTensor P (exchEP s rU) (padRangeMember B rT₀)) :=
  Fine.ExchangeRelated.mul (frameTensor_related (fullMember_related g rU.proj) (exchEY_related g rT₀))
    (Fine.ExchangeRelated.mul (fullMember_related g hPT)
      (frameTensor_related (exchEY_related g rT₀) (fullMember_related g rU.proj)))

/-- The second erased witness of the exchange is exchange related to the padded range members around the adjoint of
the member of the passage `T ⊗ U → U ⊗ T` of the bank. -/
theorem exchR₂_related
    (hTU : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rT₀ (rangeBase _ rU.base))
      (rangeTensor _ (rangeBase _ rU.base) rT₀) cTU) :
    Fine.ExchangeRelated sort g (exchR₂ s g rT₀ rU cTU)
      (frameTensor P (padRangeMember B rT₀) (exchEP s rU) * (exchB0 s rT₀ rU cTU)ᴴ *
        frameTensor P (exchEP s rU) (padRangeMember B rT₀)) :=
  Fine.ExchangeRelated.mul (frameTensor_related (fullMember_related g rU.proj) (exchEY_related g rT₀))
    (Fine.ExchangeRelated.mul (fullMember_related g hTU).slotConj.adjoint
      (frameTensor_related (exchEY_related g rT₀) (fullMember_related g rU.proj)))

/-! ### The erased witnesses are the full members at the cell -/

private theorem tensorHom_mem {u u' v v' : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u u'}
    {ψ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ v v'}
    (hφ : φ ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hψ : ψ ∈ (Fine.pairOpenedAct R hV hp P pass B).actual) :
    φ ⊗ₘ ψ ∈ (Fine.pairOpenedAct R hV hp P pass B).actual := by
  rw [MonoidalCategory.tensorHom_def]
  exact (Fine.pairOpenedAct R hV hp P pass B).comp_mem
    ((Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem _ hφ)
    ((Fine.pairOpenedAct R hV hp P pass B).whiskerLeft_mem _ hψ)

/-- **The passage of the probe through the lift at the cell is range-actual** when its passage through the
realization word of the lift is. -/
theorem exchPass₁_actual
    (hPT : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU (rangeBase _ rT₀.base))
      (rangeTensor _ (rangeBase _ rT₀.base) rU) cPT) :
    RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU)
      (exchPass₁ s rT₀ cPT) :=
  (RangeActual.whiskerLeft rU (RangeActual.j rT₀)).comp (hPT.comp ((RangeActual.adjoint_j rT₀).whiskerRight rU))

/-- **The inverse of the passage of the lift at the cell through the probe is range-actual** when the passage of the
lift through the realization word of the probe is. -/
theorem exchPass₂_actual
    (hTU : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rT₀ (rangeBase _ rU.base))
      (rangeTensor _ (rangeBase _ rU.base) rT₀) cTU) :
    RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU)
      (exchPass₂ s rU cTU) :=
  ((RangeActual.whiskerLeft rT₀ (RangeActual.j rU)).comp
    (hTU.comp ((RangeActual.adjoint_j rU).whiskerRight rT₀))).adjoint

/-- The left padding change of the shore of the probe on the realization word of the lift is range-actual when the
Morita factor of the shore is, the probe read in its realization word. -/
theorem exchPadLeft_actual
    (hχ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
      (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL) :
    RangeActual (Fine.pairOpenedAct R hV hp P pass B)
      (rangeTensor _ (rl (.D s)) (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeBase _ rT₀.base)) (rl (.Md s))))
      (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeTensor _ rU (rangeBase _ rT₀.base))) (rl (.Md s)))
      (BimCat.bimMonoidalDagger.adjoint (Chains.padLeftMap BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
        (Words.real (Fine.letterRead R hV hp P pass) rT₀.base) (Sh.read (.Md s)))) :=
  RangeActual.adjoint_padLeft (rangeBase _ rT₀.base) hχ

/-- The right padding change of the shore of the probe on the realization word of the lift is range-actual when the
mate of the Morita factor is. -/
theorem exchPadRight_actual
    (hχ' : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
      (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL)) :
    RangeActual (Fine.pairOpenedAct R hV hp P pass B)
      (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeTensor _ (rangeBase _ rT₀.base) rU)) (rl (.Md s)))
      (rangeTensor _ (rangeTensor _ (rangeTensor _ (rl (.M s)) (rangeBase _ rT₀.base)) (rl (.Md s))) (rl (.D s)))
      (Chains.padRightMap BimCat.bimMonoidalDagger (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL)
        (Sh.read (.M s)) (Words.real (Fine.letterRead R hV hp P pass) rT₀.base)) :=
  RangeActual.padRight (rangeBase _ rT₀.base) hχ'

section Erased

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

include hcard hA h_vv

/-- **The erased first relative passage is the full member of the passage of the probe through the lift at the
cell.** -/
theorem exchR₁_erased
    (hPT : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU (rangeBase _ rT₀.base))
      (rangeTensor _ (rangeBase _ rT₀.base) rU) cPT) :
    frameTensor P (padRangeMember B rT₀) (exchEP s rU) * exchBP s rT₀ rU cPT *
        frameTensor P (exchEP s rU) (padRangeMember B rT₀) =
      rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) (exchPass₁ s rT₀ cPT) := by
  have m₁ := tensorHom_mem rT₀.proj rU.proj
  have m₂ := tensorHom_mem rU.proj rT₀.proj
  refine (Matrix.mul_assoc _ _ _).trans (Eq.trans ?_ ((Fine.fullMember_comp hcard hA h_vv
    ((Fine.pairOpenedAct R hV hp P pass B).comp_mem m₂ hPT) m₁).symm.trans
    (congrArg (Fine.fullMember R hV hp P pass B) ?_)))
  · exact congrArg₂ (· * ·) (fullMember_tensorHom hcard hA h_vv rT₀.proj rU.proj).symm
      ((Fine.fullMember_comp hcard hA h_vv m₂ hPT).trans
        (congrArg₂ (· * ·) rfl (fullMember_tensorHom hcard hA h_vv rU.proj rT₀.proj))).symm
  · ext
    exact (Category.assoc _ _ _).trans (supported_restrict BimCat.bimMonoidalDagger rU.j rT₀.j rU.iso cPT)

/-- **The erased second relative passage is the full member of the inverse of the passage of the lift at the cell
through the probe.** -/
theorem exchR₂_erased
    (hTU : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rT₀ (rangeBase _ rU.base))
      (rangeTensor _ (rangeBase _ rU.base) rT₀) cTU) :
    frameTensor P (padRangeMember B rT₀) (exchEP s rU) * (exchB0 s rT₀ rU cTU)ᴴ *
        frameTensor P (exchEP s rU) (padRangeMember B rT₀) =
      rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) (exchPass₂ s rU cTU) := by
  have m₁ := tensorHom_mem rT₀.proj rU.proj
  have m₂ := tensorHom_mem rU.proj rT₀.proj
  have hTU' := (Fine.pairOpenedAct R hV hp P pass B).adjoint_mem hTU
  refine (Matrix.mul_assoc _ _ _).trans (Eq.trans ?_ ((Fine.fullMember_comp hcard hA h_vv
    ((Fine.pairOpenedAct R hV hp P pass B).comp_mem m₂ hTU') m₁).symm.trans
    (congrArg (Fine.fullMember R hV hp P pass B) ?_)))
  · exact congrArg₂ (· * ·) (fullMember_tensorHom hcard hA h_vv rT₀.proj rU.proj).symm
      ((Fine.fullMember_comp hcard hA h_vv m₂ hTU').trans (congrArg₂ (· * ·)
        (Fine.fullMember_adjoint hcard hA h_vv hTU) (fullMember_tensorHom hcard hA h_vv rU.proj rT₀.proj))).symm
  · ext
    exact (Category.assoc _ _ _).trans
      (supported_restrict_adjoint BimCat.bimMonoidalDagger rT₀.j rU.j rT₀.iso cTU)

/-- **The first relative passage is related to the full member at the cell of the passage of the probe through the
lift at the cell.** -/
theorem exchR₁_related_cell
    (hPT : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU (rangeBase _ rT₀.base))
      (rangeTensor _ (rangeBase _ rT₀.base) rU) cPT) :
    Fine.ExchangeRelated sort g (exchR₁ s g rT₀ rU cPT)
      (rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) (exchPass₁ s rT₀ cPT)) := by
  have h := exchR₁_related s g rT₀ hPT
  rw [exchR₁_erased s rT₀ hcard hA h_vv hPT] at h
  exact h

/-- **The second relative passage is related to the full member at the cell of the inverse of the passage of the lift
at the cell through the probe.** -/
theorem exchR₂_related_cell
    (hTU : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rT₀ (rangeBase _ rU.base))
      (rangeTensor _ (rangeBase _ rU.base) rT₀) cTU) :
    Fine.ExchangeRelated sort g (exchR₂ s g rT₀ rU cTU)
      (rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) (exchPass₂ s rU cTU)) := by
  have h := exchR₂_related s g rT₀ hTU
  rw [exchR₂_erased s rT₀ hcard hA h_vv hTU] at h
  exact h

/-- **The range projection of the padded lift with the exchange erased is the range projection at the cell**:
`e_M ⊗ e₀ ⊗ e_H` is the full member of the range projection of `M Y₀ H`. -/
theorem exchPadRange_erased :
    frameTensor P (frameTensor P (padRangeMember B (rl (.M s))) (padRangeMember B rT₀))
        (padRangeMember B (rl (.Md s))) = exchRangeCell rl s rT₀ := by
  refine Eq.trans (congrArg₂ (frameTensor P) (fullMember_tensorHom hcard hA h_vv (rl (.M s)).proj rT₀.proj).symm rfl)
    ((fullMember_tensorHom hcard hA h_vv (tensorHom_mem (rl (.M s)).proj rT₀.proj) (rl (.Md s)).proj).symm.trans
      (congrArg (Fine.fullMember R hV hp P pass B) ?_))
  ext
  have e₁ := tensor_rangeProj BimCat.bimMonoidalDagger (rl (.M s)).j rT₀.j
  have e₂ := tensor_rangeProj BimCat.bimMonoidalDagger ((rl (.M s)).j ⊗ₘ rT₀.j) (rl (.Md s)).j
  rw [← e₁] at e₂
  exact e₂

/-- **The range projection of the padded transported lift is related to the range projection of the padded lift at
the cell.** -/
theorem exchPadRange_related :
    Fine.ExchangeRelated sort g (exchPadRange rl s g rT₀) (exchRangeCell rl s rT₀) := by
  have h : Fine.ExchangeRelated sort g (exchPadRange rl s g rT₀)
      (frameTensor P (frameTensor P (padRangeMember B (rl (.M s))) (padRangeMember B rT₀))
        (padRangeMember B (rl (.Md s)))) :=
    frameTensor_related (frameTensor_related (fullMember_related g (rl (.M s)).proj) (exchEY_related g rT₀))
      (fullMember_related g (rl (.Md s)).proj)
  rw [exchPadRange_erased rl s rT₀ hcard hA h_vv] at h
  exact h

/-- **The padded passage of the full member of a passage `F` of the probe through the lift at the cell is the padded
passage of `F` at the cell**: the padding changes on the realization words and the realization words of the probe and
the lift restrict to the ranges (`padPass_supported`). -/
theorem exchPadPass_erased
    (hχ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
      (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL)
    (hχ' : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
      (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL))
    {Fc : Sh.read (.P s) ⊗ T₀ ⟶ T₀ ⊗ Sh.read (.P s)}
    (hFc : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) Fc) :
    exchPadPass rl s rT₀ rU (rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) Fc) =
      exchPassCell rl s rT₀ Fc := by
  have hW := (Fine.pairOpenedAct R hV hp P pass B).whiskerLeft_mem (rl (.M s)).base hFc
  have hW' := (Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem (rl (.Md s)).base hW
  have hL := exchPadLeft_actual rl s rT₀ hχ
  have hR := exchPadRight_actual rl s rT₀ hχ'
  have hWeq := (Fine.fullMember_whiskerRight hcard hA h_vv hW (rl (.Md s)).base).trans
    (congrArg (fun M => Fine.rtensorMat M (Fine.wordTy Y (rl (.Md s)).base))
      (Fine.fullMember_whiskerLeft hcard hA h_vv hFc (rl (.M s)).base))
  unfold exchPadPass
  refine (Matrix.mul_assoc _ _ _).trans (Eq.trans (congrArg₂ (· * ·) rfl
      ((Fine.fullMember_comp hcard hA h_vv hL hW').trans (congrArg₂ (· * ·) hWeq rfl)).symm)
    ((Fine.fullMember_comp hcard hA h_vv ((Fine.pairOpenedAct R hV hp P pass B).comp_mem hL hW') hR).symm.trans
      (congrArg (Fine.fullMember R hV hp P pass B) ?_)))
  ext
  exact (Category.assoc _ _ _).trans (padPass_supported BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
    (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) (rl (.D s)).j (rl (.M s)).j (rl (.Md s)).j rU.j rT₀.j
    (rl (.M s)).iso (rl (.Md s)).iso rU.iso Fc)

/-- **The padded passage of a relative passage related to the full member of a passage `F` at the cell is related to
the padded passage of `F` at the cell.** -/
theorem exchPadPass_related
    (hχ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
      (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL)
    (hχ' : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
      (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL))
    {Fc : Sh.read (.P s) ⊗ T₀ ⟶ T₀ ⊗ Sh.read (.P s)}
    (hFc : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) Fc)
    {R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
      (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ}
    (hR' : Fine.ExchangeRelated sort g R' (rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) Fc)) :
    Fine.ExchangeRelated sort g (exchPadPass rl s rT₀ rU R') (exchPassCell rl s rT₀ Fc) := by
  have h : Fine.ExchangeRelated sort g (exchPadPass rl s rT₀ rU R')
      (exchPadPass rl s rT₀ rU (rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) Fc)) :=
    Fine.ExchangeRelated.mul (fullMember_related g (exchPadLeft_actual rl s rT₀ hχ))
      (Fine.ExchangeRelated.mul ((hR'.ltensor (Fine.wordCar P (rl (.M s)).base)).rtensor
        (Fine.wordTy Y (rl (.Md s)).base)) (fullMember_related g (exchPadRight_actual rl s rT₀ hχ')))
  rw [exchPadPass_erased rl s rT₀ hcard hA h_vv hχ hχ' hFc] at h
  exact h

/-! ### The identities of the witnesses on all tuples -/

section Laws

variable {s₀ : σ} {i₀ i₁ : Fin (F.slotCount sort s₀)} (hi₀ : n ≤ (F.slotAt sort s₀ i₀ : ℕ))
  (hi₁ : (F.slotAt sort s₀ i₁ : ℕ) < n) (hg : g = Fine.slotTransposition sort s₀ i₀ i₁)

include hi₀ hi₁ hg

/-- **The range projection of the padded transported lift is idempotent** on all tuples, from its regular reading. -/
theorem exchPadRange_mul_self
    (hreg : Fine.regularReading sort (exchPadRange rl s g rT₀ * exchPadRange rl s g rT₀) =
      Fine.regularReading sort (exchPadRange rl s g rT₀)) :
    exchPadRange rl s g rT₀ * exchPadRange rl s g rT₀ = exchPadRange rl s g rT₀ := by
  have hE := exchPadRange_related rl s g rT₀ hcard hA h_vv
  subst hg
  exact Fine.ExchangeRelated.eq_of_erased hcard hA hi₀ hi₁ (hE.mul hE) hE (padRangeMember_mul_self hcard hA h_vv)
    hreg

/-- **The range projection of the padded transported lift is self-adjoint** on all tuples, from its regular
reading. -/
theorem exchPadRange_conjTranspose
    (hreg : Fine.regularReading sort (exchPadRange rl s g rT₀)ᴴ = Fine.regularReading sort (exchPadRange rl s g rT₀)) :
    (exchPadRange rl s g rT₀)ᴴ = exchPadRange rl s g rT₀ := by
  have hE := exchPadRange_related rl s g rT₀ hcard hA h_vv
  subst hg
  exact Fine.ExchangeRelated.eq_of_erased hcard hA hi₀ hi₁ hE.adjoint hE
    (padRangeMember_conjTranspose hcard hA h_vv) hreg

variable
  (hχ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
    (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL)
  (hχ' : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
    (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL))
  {Fc : Sh.read (.P s) ⊗ T₀ ⟶ T₀ ⊗ Sh.read (.P s)}
  (hFc : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) Fc)
  {R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
    (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ}
  (hR' : Fine.ExchangeRelated sort g R' (rangeMapMember (rangeTensor _ rU rT₀) (rangeTensor _ rT₀ rU) Fc))

include hχ hχ' hFc hR'

/-- **The Gram identity of the padded passage** on all tuples, `Nᴴ N = T_D (1_D ⊗ E) T_Dᴴ`, from its regular reading
and the Gram identity of the padded passage at the cell of a unitary passage `F` (Lemma 15.16). -/
theorem exchPadPass_gram
    (uFc : Fc ≫ BimCat.bimMonoidalDagger.adjoint Fc = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint Fc ≫ Fc = 𝟙 _)
    (hsd : (Sh.sh s).S.A.SnakeDual)
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hAp : UnitCommutes (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hreg : Fine.regularReading sort ((exchPadPass rl s rT₀ rU R')ᴴ * exchPadPass rl s rT₀ rU R') =
      Fine.regularReading sort
        (Fine.ltensorMat (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) (exchPadRange rl s g rT₀))) :
    (exchPadPass rl s rT₀ rU R')ᴴ * exchPadPass rl s rT₀ rU R' =
      Fine.ltensorMat (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) (exchPadRange rl s g rT₀) := by
  have hN := exchPadPass_related rl s g rT₀ hcard hA h_vv hχ hχ' hFc hR'
  have hE := exchPadRange_related rl s g rT₀ hcard hA h_vv
  subst hg
  exact Fine.ExchangeRelated.eq_of_erased hcard hA hi₀ hi₁ (hN.mul hN.adjoint)
    (hE.ltensor (Fine.wordCar P (rl (.D s)).base))
    (padPassMember_gram hcard hA h_vv (RangeActual.padPass hχ hχ' hFc) (Sh.padPass_unitary s hsd uFc)
      (Sh.padRange_left rl s hk hAp rT₀)) hreg

/-- **The co-Gram identity of the padded passage** on all tuples, `N Nᴴ = E ⊗ 1_D`, from its regular reading and the
co-Gram identity of the padded passage at the cell of a unitary passage `F` (Lemma 15.16). -/
theorem exchPadPass_cogram
    (uFc : Fc ≫ BimCat.bimMonoidalDagger.adjoint Fc = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint Fc ≫ Fc = 𝟙 _)
    (hsd : (Sh.sh s).S.A.SnakeDual)
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hreg : Fine.regularReading sort (exchPadPass rl s rT₀ rU R' * (exchPadPass rl s rT₀ rU R')ᴴ) =
      Fine.regularReading sort (Fine.rtensorMat (exchPadRange rl s g rT₀) (Fine.wordTy Y (rl (.D s)).base))) :
    exchPadPass rl s rT₀ rU R' * (exchPadPass rl s rT₀ rU R')ᴴ =
      Fine.rtensorMat (exchPadRange rl s g rT₀) (Fine.wordTy Y (rl (.D s)).base) := by
  have hN := exchPadPass_related rl s g rT₀ hcard hA h_vv hχ hχ' hFc hR'
  have hE := exchPadRange_related rl s g rT₀ hcard hA h_vv
  subst hg
  exact Fine.ExchangeRelated.eq_of_erased hcard hA hi₀ hi₁ (hN.adjoint.mul hN)
    (hE.rtensor (Fine.wordTy Y (rl (.D s)).base))
    (padPassMember_cogram hcard hA h_vv (RangeActual.padPass hχ hχ' hFc) (Sh.padPass_unitary s hsd uFc)
      (Sh.padRange_right rl s hk hsd rT₀)) hreg

/-- **The padded passage lies in the range of `E` on its output** on all tuples, from its regular reading. -/
theorem exchPadPass_support
    (hreg : Fine.RegularRangeSupported sort (exchPadRange rl s g rT₀) (exchPadPass rl s rT₀ rU R')) :
    Fine.RangeSupported (exchPadRange rl s g rT₀) (exchPadPass rl s rT₀ rU R') := by
  have hN := exchPadPass_related rl s g rT₀ hcard hA h_vv hχ hχ' hFc hR'
  have hE := exchPadRange_related rl s g rT₀ hcard hA h_vv
  subst hg
  exact Fine.ExchangeRelated.eq_of_erased hcard hA hi₀ hi₁
    (hN.mul (hE.rtensor (Fine.wordTy Y (rl (.D s)).base))) hN
    (padPassMember_support _ _ hcard hA h_vv (RangeActual.padPass hχ hχ' hFc)) hreg

/-- **The COPY square of the padded passage** on all tuples, from its regular reading and the COPY square of the
padded passage at the cell of a passage `F` natural for the product of the probe (Lemma 15.16), for the full member
`1 ⊗ g` of the opened product `m'` of the base word of `D`. -/
theorem exchPadPass_copy (hsd : (Sh.sh s).S.A.SnakeDual)
    (hmulF : MoritaDict.Rel (MoritaDict.tens Fc Fc) Fc (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor (rl (.D s)).base (rl (.D s)).base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j =
      (BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ⊗ₘ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j) ≫
        (Sh.sh s).S.X.DF.mul)
    (h2 : (Sh.sh s).S.X.DF.mul ≫ (rl (.D s)).j = ((rl (.D s)).j ⊗ₘ (rl (.D s)).j) ≫ m')
    (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    {gm : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base × Fine.wordTy Y (rl (.D s)).base) ℂ}
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') = (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ gm)
    (hreg : Fine.RegularCopyMember sort (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) gm
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s rT₀ rU R')) :
    Fine.CopyMember (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) gm
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s rT₀ rU R') := by
  have hN := exchPadPass_related rl s g rT₀ hcard hA h_vv hχ hχ' hFc hR'
  subst hg
  refine Fine.ExchangeRelated.eq_of_erased hcard hA hi₀ hi₁ ?_ ?_
    (padPassMember_copy _ _ hcard hA h_vv (RangeActual.padPass hχ hχ' hFc)
      (Chains.padPass_mul ((Sh.sh s).S.X.rel_mul (Sh.sh s).S.he)
        (Chains.evMate_chi_mul (Sh.sh s).S.X hsd (Sh.sh s).S.he)
        (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) hmulF) m' h1 h2 hμ hfm) hreg
  · exact Fine.ExchangeRelated.mul ((Fine.ExchangeRelated.one_kron gm).rtensor _) hN
  · exact Fine.ExchangeRelated.mul (Fine.ExchangeRelated.one_kron _)
      (Fine.ExchangeRelated.mul (hN.ltensor _) (Fine.ExchangeRelated.mul (Fine.ExchangeRelated.one_kron _)
        (Fine.ExchangeRelated.mul (hN.rtensor _) (Fine.ExchangeRelated.mul (Fine.ExchangeRelated.one_kron _)
          ((Fine.ExchangeRelated.one_kron gm).ltensor _)))))

/-- **The unit square of the padded passage** on all tuples, from its regular reading and the unit square of the
padded passage at the cell of a passage `F` passing the unit of the probe (Lemma 15.16, the
unit flip), for the full
member `1 ⊗ η` of the opened unit `u'` of the base word of `D`. -/
theorem exchPadPass_unit (hsd : (Sh.sh s).S.A.SnakeDual)
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hunitF : MoritaDict.Rel (MoritaDict.unitDict T₀) Fc (Sh.sh s).S.X.unitP (Sh.sh s).S.X.unitP)
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1u : u' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j = (Sh.sh s).S.X.DF.unit)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfmη : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y (rl (.D s)).base))
    (hreg : Fine.RegularUnitMember sort
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s rT₀ rU R') (exchPadRange rl s g rT₀)) :
    Fine.UnitMember
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s rT₀ rU R') (exchPadRange rl s g rT₀) := by
  have hN := exchPadPass_related rl s g rT₀ hcard hA h_vv hχ hχ' hFc hR'
  have hE := exchPadRange_related rl s g rT₀ hcard hA h_vv
  subst hg
  refine Fine.ExchangeRelated.eq_of_erased hcard hA hi₀ hi₁ ?_ ?_
    (padPassMember_unit _ _ hcard hA h_vv (RangeActual.padPass hχ hχ' hFc)
      (Chains.padPass_unit ((Sh.sh s).S.X.rel_unit (Sh.sh s).S.he)
        (Chains.evMate_chi_unit (Sh.sh s).S.X hsd (Sh.sh s).S.he)
        (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he).1 hunitF) u' h1u
      (Sh.padRange_right rl s hk hsd rT₀) hη hfmη) hreg
  · exact Fine.ExchangeRelated.mul ((Fine.ExchangeRelated.one_kron _).rtensor _) hN
  · exact Fine.ExchangeRelated.mul (Fine.ExchangeRelated.one_kron _)
      (Fine.ExchangeRelated.mul (Fine.ExchangeRelated.one_kron _).adjoint
        (Fine.ExchangeRelated.mul (hE.rtensor Unit) ((Fine.ExchangeRelated.one_kron _).ltensor _)))

end Laws

end Erased

/-! ### The witnesses are members of the bank -/

/-- **The padded passage of a member is a member of the bank.** -/
theorem exchPadPass_mem
    (hχ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
      (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL)
    (hχ' : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
      (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL))
    {R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
      (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ}
    (hR' : R' ∈ B.mem (.tensor rU.base rT₀.base) (.tensor rT₀.base rU.base)) :
    exchPadPass rl s rT₀ rU R' ∈
      B.mem (.tensor (rl (.D s)).base (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base))
        (.tensor (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base) (rl (.D s)).base) :=
  B.comp_mem (Fine.fullMember_spec (exchPadLeft_actual rl s rT₀ hχ)).1
    (B.comp_mem (B.rtensor_mem (rl (.Md s)).base (B.ltensor_mem (rl (.M s)).base hR'))
      (Fine.fullMember_spec (exchPadRight_actual rl s rT₀ hχ')).1)

section Exchange

variable (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (Fine.wordTy Y u) (Fine.wordTy Y u) ℂ)) ∈ B.mem u u)

include hS

/-- **The range projection of the padded transported lift is a member of the bank** when the slot exchange beside
every word is. -/
theorem exchPadRange_mem :
    exchPadRange rl s g rT₀ ∈ B.mem (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)
      (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base) :=
  frameTensor_mem (frameTensor_mem (Fine.fullMember_spec (rl (.M s)).proj).1
    (slotConj_mem hS (Fine.fullMember_spec rT₀.proj).1)) (Fine.fullMember_spec (rl (.Md s)).proj).1

end Exchange

end Witness

end SymPlGH.Evaluation.Odd.Record

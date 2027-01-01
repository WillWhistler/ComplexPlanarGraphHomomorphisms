module

public import SymPlGH.Paper.Section15StepsBundlesTauRealPassage
public import SymPlGH.Paper.Section15StepsBundlesBraidBlockRealisable
public import SymPlGH.Paper.Section15StepsBundlesBraidCharts

/-!
# Section 15.11, Lemma 15.56: the further lists pass every string by a realisable unitary

Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further numbers, `ℛ` the list wire of the further numbers.

* `furtherList_pass_realisable`: `ℛ` passes the list wire `𝒩`.
* `furtherStr_pass_realisable`: `ℛ` passes a string of legs.
* `longPhi_realisable` (Lemma 13.10(a)): `ℛ` passes `𝒩 ⊗ T` by a realisable unitary, for every string `T`.
* `longOut_realisable`: the map `Γ_T : 𝒩' ⊗ T → (𝒩 ⊗ T) ⊗ ℛ` that carries the further lists to the right is realisable.
* `realisable_through_longOut`: a realisable map between strings with the lists `𝒩` adjoined, beside the identity
  of `ℛ` and read through `Γ`, is realisable with the lists `𝒩'` adjoined.
* `hxmPass`, `besidePass_eq_hxmPass`: the passage of `ℛ` through `H`, an object of grade zero and `M`, in the planar
  order `H ⊗ X ⊗ M`; the passage `Ψ` is this passage read in the order `X ⊗ H ⊗ M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Paper.Section15 (tupCarrier)
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The passage through three wires, in two orders -/

section Generic

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {Xo Hh Mm : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]

/-- The coordinates `X ⊗ (H ⊗ M) ≃ H ⊗ (X ⊗ M)`. -/
def hxmEquiv (Xo Hh Mm : Type) : Xo × (Hh × Mm) ≃ Hh × (Xo × Mm) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The passage of the further lists through `H ⊗ X ⊗ M`**, in the planar order: `ℛ` passes `H`, then `X ⊗ M`. -/
abbrev hxmPass (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ) (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) :
    Matrix ((Hh × (Xo × Mm)) × F.Tup t) (F.Tup t × (Hh × (Xo × Mm))) ℂ :=
  successiveCarrierPassage ΦH ΦN

/-- **The passage `Ψ` through `X ⊗ H ⊗ M` is the planar passage through `H ⊗ X ⊗ M`, reordered.** -/
theorem besidePass_eq_hxmPass (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ)
    (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) :
    besidePass F t ΦH ΦN = (hxmPass F t ΦH ΦN).submatrix (Prod.map (hxmEquiv Xo Hh Mm) id)
      (Prod.map id (hxmEquiv Xo Hh Mm)) := by
  ext ⟨⟨x, h, m⟩, r⟩ ⟨r', ⟨x', h', m'⟩⟩
  simp only [besidePass, Matrix.of_apply, Matrix.submatrix_apply, Prod.map_apply, id, hxmEquiv, Equiv.coe_fn_mk,
    successiveCarrierPassage_apply]

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {Pt : ℕ} (t : Fin (Pt + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "K" => shoreKindCharts M

include xfer conj keep in
/-- **The further lists pass the list wire `𝒩`** by a realisable unitary. -/
theorem furtherList_pass_realisable {n : ℕ} (s : Fin (n + 1) → Bool) :
    (((K).listChart t).tensor ((K).listChart s)).Realisable (((K).listChart s).tensor ((K).listChart t))
      (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t)) :=
  (kindList_framePassage_realisable M xfer s (tupCarrier (shoreFamily M) t) ((K).listChart t)
    (kindList_one_realisable M xfer t) (fun r => tupCarrier_pass_realisable M xfer conj keep t r)).adjoint C conj keep

include xfer positive in
/-- **The further lists pass a string of legs** by a realisable unitary. -/
theorem furtherStr_pass_realisable (T : List Bool) :
    (((K).listChart t).tensor ((K).legString T)).Realisable (((K).legString T).tensor ((K).listChart t))
      ((shoreFamily M).framePassage ((K).strCarrier T) t) :=
  kindList_framePassage_realisable M xfer t ((K).strCarrier T) ((K).legString T)
    (legString_wire (M := M) C positive T) (fun r => strCarrier_pass_mem_side M xfer C positive r T)

include xfer conj keep positive in
/-- **Lemma 13.10(a) for the further lists: `ℛ` passes `𝒩 ⊗ T` by a realisable unitary**, the lists `𝒩` and then the
string `T`, for every string `T` of legs. -/
theorem longPhi_realisable {n : ℕ} (s : Fin (n + 1) → Bool) (T : List Bool) :
    (((K).listChart t).tensor (((K).listChart s).tensor ((K).legString T))).Realisable
      ((((K).listChart s).tensor ((K).legString T)).tensor ((K).listChart t))
      (longPhi (shoreFamily M) s t ((K).strCarrier T)) :=
  Realisable.successive (furtherList_pass_realisable M xfer conj keep t s)
    (furtherStr_pass_realisable M xfer positive t T) (listChart_wire (M := M) xfer positive s)
    (legString_wire (M := M) C positive T)

/-- `Γ_T` as a composite of regroupings and the passage of `ℛ` through `T`. -/
theorem longOut_eq_composite {N : ℕ} (s : Fin N → Bool) (T : List Bool) :
    longOut (shoreFamily M) s t ((K).strCarrier T) =
      coordRelabel (Equiv.prodAssoc ((shoreFamily M).Tup s) (strType q T) ((shoreFamily M).Tup t)) *
        ((1 : Matrix ((shoreFamily M).Tup s) ((shoreFamily M).Tup s) ℂ) ⊗ₖ
          (shoreFamily M).framePassage ((K).strCarrier T) t) *
        coordRelabel (Equiv.prodAssoc ((shoreFamily M).Tup s) ((shoreFamily M).Tup t) (strType q T)).symm *
        (((1 : Matrix ((shoreFamily M).Tup s × (shoreFamily M).Tup t) ((shoreFamily M).Tup s × (shoreFamily M).Tup t)
          ℂ).submatrix id ((shoreFamily M).tupJoinEquiv t s).symm) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  ext ⟨⟨z, y⟩, r⟩ ⟨Z, y₁⟩
  simp only [longOut, longMidEquiv, Matrix.mul_apply, coordRelabel_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Prod.map_apply, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  rcases hZ : ((shoreFamily M).tupJoinEquiv t s).symm Z with ⟨a, b⟩
  split_ifs <;> simp_all [ite_and, Finset.sum_ite_eq']

include xfer positive in
/-- **`Γ_T : 𝒩' ⊗ T → (𝒩 ⊗ T) ⊗ ℛ` is realisable**: the lists `𝒩'` are the lists `𝒩` beside `ℛ`, and `ℛ` passes `T`. -/
theorem longOut_realisable {N : ℕ} (s : Fin N → Bool) (T : List Bool) :
    (((K).listChart (CodeFamily.appendSort t s)).tensor ((K).legString T)).Realisable
      ((((K).listChart s).tensor ((K).legString T)).tensor ((K).listChart t))
      (longOut (shoreFamily M) s t ((K).strCarrier T)) := by
  have hs := listChart_wire (M := M) xfer positive s
  have ht := listChart_wire (M := M) xfer positive t
  have hT := legString_wire (M := M) C positive T
  have hj : ((K).listChart (CodeFamily.appendSort t s)).Realisable (((K).listChart s).tensor ((K).listChart t))
      ((1 : Matrix ((shoreFamily M).Tup s × (shoreFamily M).Tup t) ((shoreFamily M).Tup s × (shoreFamily M).Tup t)
        ℂ).submatrix id ((shoreFamily M).tupJoinEquiv t s).symm) := by
    have h := (Realisable.tensor_one hs ht).reindex_in ((shoreFamily M).tupJoinEquiv t s).symm
    rwa [listChart_appendSort] at h
  have r1 := hj.tensor hT
  have r2 := Realisable.assocR hs ht hT
  have r3 := hs.tensor (furtherStr_pass_realisable M xfer positive t T)
  have r4 := Realisable.assocL hs hT ht
  refine (((r1.comp r2).comp r3).comp r4).of_eq ?_
  rw [longOut_eq_composite M t s T]
  simp only [Matrix.mul_assoc]

include xfer conj keep positive in
/-- **A realisable map read through `Γ` is realisable over the longer lists**: if `A : 𝒩 ⊗ T → 𝒩 ⊗ T'` is realisable,
then so is `Γ_{T'}^* (A ⊗ 1_ℛ) Γ_T : 𝒩' ⊗ T → 𝒩' ⊗ T'`. -/
theorem realisable_through_longOut {N : ℕ} (s : Fin N → Bool) (T T' : List Bool)
    (A : Matrix ((shoreFamily M).Tup s × strType q T') ((shoreFamily M).Tup s × strType q T) ℂ)
    (hA : (K).Realisable s T T' A) :
    (K).Realisable (CodeFamily.appendSort t s) T T'
      ((longOut (shoreFamily M) s t ((K).strCarrier T'))ᴴ *
        (A ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longOut (shoreFamily M) s t ((K).strCarrier T)) := by
  have r1 := longOut_realisable M xfer positive t s T
  have r2 := hA.tensor (listChart_wire (M := M) xfer positive t)
  have r3 := (longOut_realisable M xfer positive t s T').adjoint C conj keep
  exact ((r1.comp r2).comp r3).of_eq (by simp only [Matrix.mul_assoc])

end Shores

end SymPlGH.Paper.Section15Steps

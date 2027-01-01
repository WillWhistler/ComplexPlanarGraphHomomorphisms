module

public import SymPlGH.Core.OrderedCablePassage

/-!
# Naturality on the carrier side of a cable passage

A carrier map intertwines the two passages exactly when it
intertwines every carrier block at fixed cable labels.
Taking ordered block products preserves this property.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {U V Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype Y] [Fintype Z]

omit [Fintype V] [DecidableEq V] in
/-- A carrier map intertwines two passages exactly when it intertwines all their blocks. -/
theorem matrixCarrierNaturality_iff_block
    (source : Matrix (Y × U) (U × Y) ℂ) (target : Matrix (Z × U) (U × Z) ℂ)
    (M : Matrix Z Y ℂ) :
    target * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * source ↔
      ∀ a b, passageBlock target a b * M = M * passageBlock source a b := by
  have input (z : Z) (a b : U) (y : Y) :
      (target * ((1 : Matrix U U ℂ) ⊗ₖ M)) (z, a) (b, y) =
        (passageBlock target a b * M) z y := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock, mul_ite, ite_mul]
  have output (z : Z) (a b : U) (y : Y) :
      ((M ⊗ₖ (1 : Matrix U U ℂ)) * source) (z, a) (b, y) =
        (M * passageBlock source a b) z y := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock, mul_ite, ite_mul]
  constructor
  · intro natural a b
    ext z y
    rw [← input, ← output, natural]
  · intro blocks
    ext ⟨z, a⟩ ⟨b, y⟩
    rw [input, output, blocks]

/-- A carrier map natural for each placement remains natural
for the passage through the two cables together. -/
theorem successiveCablePassage_carrierNaturality
    (sourceL : Matrix (Y × U) (U × Y) ℂ) (sourceR : Matrix (Y × V) (V × Y) ℂ)
    (targetL : Matrix (Z × U) (U × Z) ℂ) (targetR : Matrix (Z × V) (V × Z) ℂ)
    (M : Matrix Z Y ℂ)
    (left : targetL * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * sourceL)
    (right : targetR * ((1 : Matrix V V ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix V V ℂ)) * sourceR) :
    successiveCablePassage targetL targetR * ((1 : Matrix (U × V) (U × V) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (U × V) (U × V) ℂ)) * successiveCablePassage sourceL sourceR := by
  rw [matrixCarrierNaturality_iff_block] at left right ⊢
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only [passageBlock_successiveCablePassage]
  rw [Matrix.mul_assoc, right, ← Matrix.mul_assoc, left, Matrix.mul_assoc]

omit [Fintype V] [DecidableEq V] in
/-- Intertwining every one-port carrier block suffices for
naturality through the ordered cable of arbitrary width. -/
theorem orderedCablePassage_carrierNaturality [DecidableEq Y] [DecidableEq Z]
    (source : Matrix (Y × U) (U × Y) ℂ) (target : Matrix (Z × U) (U × Z) ℂ)
    (M : Matrix Z Y ℂ)
    (natural : target * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * source)
    (n : ℕ) :
    let I := (1 : Matrix (Fin n → U) (Fin n → U) ℂ)
    orderedCablePassage target n * (I ⊗ₖ M) = (M ⊗ₖ I) * orderedCablePassage source n := by
  intro I
  rw [matrixCarrierNaturality_iff_block] at natural ⊢
  have product {d : ℕ} (A : Fin d → Matrix Z Z ℂ) (B : Fin d → Matrix Y Y ℂ)
      (h : ∀ k, A k * M = M * B k) :
      (List.ofFn A).prod * M = M * (List.ofFn B).prod := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Matrix.mul_assoc,
        ih (fun k => A k.succ) (fun k => B k.succ) (fun k => h k.succ), ← Matrix.mul_assoc, h,
        Matrix.mul_assoc]
  intro a b
  exact product (fun k => passageBlock target (a k) (b k))
    (fun k => passageBlock source (a k) (b k)) (fun k => natural (a k) (b k))

omit [Fintype V] [DecidableEq V] in
/-- A natural carrier coupon has the same equation through
the inverse passages under the corresponding unitary laws. -/
theorem matrixCarrierNaturality_inverse [DecidableEq Y] [DecidableEq Z]
    (source : Matrix (Y × U) (U × Y) ℂ) (target : Matrix (Z × U) (U × Z) ℂ)
    (M : Matrix Z Y ℂ)
    (natural : target * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * source)
    (sourceUnit : source * sourceᴴ = 1) (targetUnit : targetᴴ * target = 1) :
    MatrixPassNatural sourceᴴ targetᴴ M := by
  let I := (1 : Matrix U U ℂ)
  change targetᴴ * (M ⊗ₖ I) = (I ⊗ₖ M) * sourceᴴ
  calc
    _ = targetᴴ * (((M ⊗ₖ I) * source) * sourceᴴ) := by
      rw [Matrix.mul_assoc (M ⊗ₖ I), sourceUnit, Matrix.mul_one]
    _ = targetᴴ * ((target * (I ⊗ₖ M)) * sourceᴴ) := by rw [natural]
    _ = _ := by rw [← Matrix.mul_assoc targetᴴ, ← Matrix.mul_assoc targetᴴ, targetUnit, Matrix.one_mul]

end SymPlGH.CopyPartition

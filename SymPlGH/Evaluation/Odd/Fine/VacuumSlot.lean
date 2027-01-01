module

public import SymPlGH.Evaluation.Odd.Fine.PassingComponent
public import SymPlGH.Evaluation.Odd.Fine.PassesLiteral
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Fine.RegularCorner
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Even.Record.ActionReaderPoint
public import SymPlGH.Core.FrobeniusCentralIdempotent

/-!
# The slot of the vacuum on a passing component, for any code family (Section 15)

See Section 15.
For any code family with a point of every code, point flips at the point `pt s₀` of one code, and a
family of carriers whose passages by `s₀` are natural for that point: the left multiplication by the
image of the point at a slot is a passing projection (`gen_vacPoint_passing`), on a minimal passing
component some slot carries it (`gen_exists_vacSlot`), and a minimal passing component with such a
slot and a nonzero corner exists (`gen_exists_vacuumComponent`). The fine strands
(`FineCodeData.exists_vacSlot`) and the code of the first opening on an ordinary sheet
(`atom_exists_vacuumComponent`) are instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {J : Type} {Y : J → Type} [∀ j, Fintype (Y j)]
  [∀ j, DecidableEq (Y j)] (P : ∀ j, F.Carrier (Y j)) (pt : ∀ s, F.X s) {s₀ : σ}
  (flips : F.PointFlips s₀ (pt s₀))
  (vacLit : ∀ j, MatrixPassNatural unitCarrierPassage ((P j).pass s₀) (Matrix.single (pt s₀) () (1 : ℂ)))

/-- The image of the vacuum atom of the code `s₀` at the slot `i`, as a column of the reference. -/
abbrev genVacImage (i : Fin (F.slotCount sort s₀)) : Matrix (Fin k) Unit ℂ :=
  F.compSlotImage sort R ⟨s₀, pt s₀⟩ (F.slotAt sort s₀ i)

include flips vacLit in
/-- **The left multiplication by the image of the vacuum at a slot is a passing projection**
(Lemma 15.16 and Section 13). -/
theorem gen_vacPoint_passing (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (i : Fin (F.slotCount sort s₀)) :
    PassingProj (F.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      ((fun j => F.compPass (P j) sort R.ι)) (frobeniusLeftAction (F.compMulOf sort R.ι) (genVacImage R pt i)) := by
  set m := F.compMulOf sort R.ι
  set zc := genVacImage R pt i
  have laws := R.specialDaggerFrobenius
  have central : frobeniusLeftAction m zc = m * insertRightUnit zc :=
    R.compSlotImage_central (F.card_pt_of_full sort full) flips
      (F.slotAt sort s₀ i)
  have idem : frobeniusLeftAction m zc * frobeniusLeftAction m zc = frobeniusLeftAction m zc :=
    R.compSlotImage_leftAction_idem _ _
  have mem : frobeniusLeftAction m zc ∈ regularAlg m laws :=
    frobeniusLeftAction_intertwines m zc laws.assoc
  have right : m * insertRightUnit zc = frobRight m zc := by
    ext t b
    rw [CodeFamily.mul_insertRightUnit_apply]
    rfl
  have comm : ∀ T ∈ regularAlg m laws, frobeniusLeftAction m zc * T = T * frobeniusLeftAction m zc := by
    intro T hT
    have hT' : T = frobeniusLeftAction m (T * R.unitCol) :=
      IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT
    rw [central, right, hT']
    exact (leftAction_mul_frobRight laws _ _).symm
  have unitRead : frobeniusLeftAction m zc * R.unitCol = zc := by
    rw [frobeniusLeftAction_at_unit m zc R.unitCol 1 laws.rightUnit, Matrix.one_mul]
  refine ⟨mem, idem, ?_, comm, fun j => ?_⟩
  · rw [leftAction_conjTranspose laws, frobeniusPointAdjoint_of_central_idem m R.unitCol laws zc central idem]
  · have u := R.compPass_unitary' (P j)
    refine passesCarrier_of_literal laws u.1 (R.compPass_mul' _) mem comm ?_
    rw [unitRead]
    have passes := slotPointed_passes R full pt (P j) s₀ i
    let x0 : (F.slotPointed R full pt s₀).X := pt s₀
    have vac : MatrixPassNatural unitCarrierPassage ((P j).pass s₀)
        (Matrix.single x0 () (1 : ℂ)) := vacLit j
    have nat0 := MatrixPassNatural.mul passes vac
    have col : (F.slotPointed R full pt s₀).γ i *
        Matrix.single x0 () (1 : ℂ) = zc := by
      ext t u
      rw [Matrix.mul_apply, Finset.sum_eq_single x0]
      · erw [Matrix.single_apply_same]
        rw [mul_one]
        rfl
      · intro b _ hb
        erw [Matrix.single_apply_of_row_ne (Ne.symm hb)]
        rw [mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have nat : MatrixPassNatural unitCarrierPassage
        (F.compPass (P j) sort R.ι) zc := by
      rw [← col]
      exact nat0
    intro y' t y₁
    unfold MatrixPassNatural at nat
    have e := congrFun (congrFun nat (y', t)) ((), y₁)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, unitCarrierPassage,
      Matrix.kroneckerMap_apply, mul_comm, eq_comm] using e

include flips in
/-- With all slots present, the right multiplication by a slot idempotent at the vacuum point is
    the left action of the vacuum image. -/
theorem gen_rightMul_vacImage (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (i : Fin (F.slotCount sort s₀)) :
    rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ i (pt s₀)) =
      frobeniusLeftAction (F.compMulOf sort R.ι) (genVacImage R pt i) := by
  have c : frobeniusLeftAction (F.compMulOf sort R.ι) (genVacImage R pt i) =
      F.compMulOf sort R.ι * insertRightUnit (genVacImage R pt i) :=
    R.compSlotImage_central (F.card_pt_of_full sort full) flips
      (F.slotAt sort s₀ i)
  rw [c]
  exact rightMulM_eq_insertRightUnit _ _

include flips vacLit in
/-- **On a passing component exactly as chosen by `exists_strandComponent`, the vacuum lies at one
slot** (Lemma 15.16): some slot `vac` has
`Vᴴ R(z_vac) = Vᴴ`. -/
theorem gen_exists_vacSlot (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
    (hmem : V * Vᴴ ∈ R.refAlg) (hne : V * Vᴴ ≠ 0)
    (hmin : ∀ z, PassingProj (F.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      ((fun j => F.compPass (P j) sort R.ι)) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) :
    ∃ vac : Fin (F.slotCount sort s₀),
      Vᴴ * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ vac (pt s₀)) = Vᴴ := by
  set L := fun i => frobeniusLeftAction (F.compMulOf sort R.ι) (genVacImage R pt i)
  have sum : ∑ i, L i = 1 := by
    rw [← sum_slotIdem R full s₀ (pt s₀)]
    exact Finset.sum_congr rfl fun i _ => (gen_rightMul_vacImage R pt flips full i).symm
  have ex : ∃ i, L i * (V * Vᴴ) = V * Vᴴ := by
    by_contra h
    push Not at h
    apply hne
    have z : ∀ i, L i * (V * Vᴴ) = 0 := fun i =>
      ((hmin _ (gen_vacPoint_passing R P pt flips vacLit full i)).resolve_left (h i))
    rw [← Matrix.one_mul (V * Vᴴ), ← sum, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun i _ => z i
  obtain ⟨i, hi⟩ := ex
  refine ⟨i, ?_⟩
  have hP := gen_vacPoint_passing R P pt flips vacLit full i
  rw [gen_rightMul_vacImage R pt flips full i]
  calc Vᴴ * L i = Vᴴ * (V * Vᴴ) * L i := by rw [← Matrix.mul_assoc, hV.iso, Matrix.one_mul]
    _ = Vᴴ * (L i * (V * Vᴴ)) := by
        rw [Matrix.mul_assoc, ← hP.central _ hmem]
    _ = Vᴴ := by rw [hi, ← Matrix.mul_assoc, hV.iso, Matrix.one_mul]


end SymPlGH.Evaluation.Odd.Fine

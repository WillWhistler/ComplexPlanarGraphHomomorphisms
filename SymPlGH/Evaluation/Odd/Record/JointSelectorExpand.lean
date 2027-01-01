module

public import SymPlGH.Evaluation.Odd.Record.JointSelectorCentral
public import SymPlGH.Evaluation.Odd.Record.HeadPositionSupports

/-!
# The right multiplication by the joint selector

Lemma 15.17 (A).

Right multiplications reverse the order, so the right multiplication by the joint selector `g` of the ordered word
`J ⊗ (O ⊗ L)` mapped by `M` is the multiplier of (2A):
`R(g) = Σ_z Σ_y M(z, y) R(γ_Z(e_z)) B_J(y_J) B_O(y_O) B_L(y_L)`, with `B_s(h') = Σ_h cup_s(h, h') R(γ_s(e_h))` the right
multiplication by the copairing column of the slot (`rightMulM_jointSelector`). For `M = Fᴴ`, `M(z, y) = conj F(y, z)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

namespace JointSelector

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The right multiplier of a slot at a coordinate**: the right multiplication by the copairing column,
`B_s(h') = Σ_h cup_s(h, h') R(γ_s(e_h))`. -/
def cupMult (s : σ) (i : Fin (Fintype.card (C.X s))) (h' : (F.code s).H) : Matrix (Fin k) (Fin k) ℂ :=
  ∑ h, cup s (h, h') () • rightMulM R.toSlotFrame.mul (R.copyImage s i h)

/-- Right multiplication by a sum of vectors is the sum of the right multiplications. -/
theorem rightMulM_sum {ι : Type} [Fintype ι] (u : ι → Fin k → ℂ) :
    rightMulM R.toSlotFrame.mul (∑ h, u h) = ∑ h, rightMulM R.toSlotFrame.mul (u h) := by
  simpa only [one_smul] using rightMulM_sum_smul_pos R.toSlotFrame.mul (fun _ : ι => (1 : ℂ)) u

/-- The entries of the mapped nested copairing. -/
theorem wordCup_apply (sL sO sJ sZ : σ)
    (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (x : ((F.code sL).H × (F.code sO).H) × (F.code sJ).H) (z : (F.code sZ).H) :
    wordCup sL sO sJ sZ M (x, z) () = ∑ y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H),
      M z y * (cup sL (x.1.1, y.2.2) () * cup sO (x.1.2, y.2.1) () * cup sJ (x.2, y.1) ()) := by
  have e : wordCup sL sO sJ sZ M (x, z) () = ∑ p : (((F.code sL).H × (F.code sO).H) × (F.code sJ).H) ×
      ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)),
      ((1 : Matrix (((F.code sL).H × (F.code sO).H) × (F.code sJ).H)
        (((F.code sL).H × (F.code sO).H) × (F.code sJ).H) ℂ) ⊗ₖ M) (x, z) p *
        nestCup (nestCup (cup sL) (cup sO)) (cup sJ) p () := rfl
  rw [e, Fintype.sum_prod_type, Finset.sum_eq_single x (fun x₂ _ hx => Finset.sum_eq_zero fun y _ => by
    simp [Matrix.kroneckerMap_apply, Ne.symm hx]) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, nestCup, Matrix.of_apply]

/-- **The right multiplication by the joint selector**. -/
theorem rightMulM_jointSelector (sL sO sJ sZ : σ)
    (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) :
    rightMulM R.toSlotFrame.mul (jointSelector R sL sO sJ sZ M iL iO iJ iZ) =
      ∑ z, ∑ y, M z y • (rightMulM R.toSlotFrame.mul (R.copyImage sZ iZ z) * cupMult R sJ iJ y.1 *
        cupMult R sO iO y.2.1 * cupMult R sL iL y.2.2) := by
  have hm : ∀ i a b d, ∑ t, C.compMul R.ι i (t, d) * C.compMul R.ι t (a, b) =
      ∑ t, C.compMul R.ι i (a, t) * C.compMul R.ι t (b, d) := R.toSlotFrame.mul_assoc
  set RZ : (F.code sZ).H → Matrix (Fin k) (Fin k) ℂ := fun z => rightMulM (C.compMul R.ι) (R.copyImage sZ iZ z)
  set RJ : (F.code sJ).H → Matrix (Fin k) (Fin k) ℂ := fun j => rightMulM (C.compMul R.ι) (R.copyImage sJ iJ j)
  set RO : (F.code sO).H → Matrix (Fin k) (Fin k) ℂ := fun o => rightMulM (C.compMul R.ι) (R.copyImage sO iO o)
  set RL : (F.code sL).H → Matrix (Fin k) (Fin k) ℂ := fun l => rightMulM (C.compMul R.ι) (R.copyImage sL iL l)
  have hcol : ∀ x : ((F.code sL).H × (F.code sO).H) × (F.code sJ).H,
      rightMulM (C.compMul R.ι) (fun t => wordImage R sL sO sJ iL iO iJ t x) = RJ x.2 * RO x.1.2 * RL x.1.1 := by
    intro x
    rw [wordImage_col R sL sO sJ iL iO iJ x, ← rightMulM_mul_rightMulM (C.compMul R.ι) hm,
      ← rightMulM_mul_rightMulM (C.compMul R.ι) hm, Matrix.mul_assoc]
  have hlin : ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (u : ι → Fin k → ℂ),
      rightMulM (C.compMul R.ι) (fun t => ∑ h, c h * u h t) = ∑ h, c h • rightMulM (C.compMul R.ι) (u h) := by
    intro ι _ c u
    rw [← sum_smul_eq_fun]
    exact rightMulM_sum_smul_pos (C.compMul R.ι) c u
  have hsum : ∀ {ι : Type} [Fintype ι] (u : ι → Fin k → ℂ),
      rightMulM (C.compMul R.ι) (∑ h, u h) = ∑ h, rightMulM (C.compMul R.ι) (u h) := by
    intro ι _ u
    simpa only [one_smul] using rightMulM_sum_smul_pos (C.compMul R.ι) (fun _ : ι => (1 : ℂ)) u
  show rightMulM (C.compMul R.ι) (jointSelector R sL sO sJ sZ M iL iO iJ iZ) =
    ∑ z, ∑ y, M z y • (RZ z * cupMult R sJ iJ y.1 * cupMult R sO iO y.2.1 * cupMult R sL iL y.2.2)
  have step1 : rightMulM (C.compMul R.ι) (jointSelector R sL sO sJ sZ M iL iO iJ iZ) =
      ∑ x : ((F.code sL).H × (F.code sO).H) × (F.code sJ).H,
          ∑ z : (F.code sZ).H,
          ∑ y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H),
        (M z y * (cup sL (x.1.1, y.2.2) () * cup sO (x.1.2, y.2.1) () * cup sJ (x.2, y.1) ())) •
        (RZ z * (RJ x.2 * RO x.1.2 * RL x.1.1)) := by
    rw [jointSelector_eq_sum, hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : vecProd (C.compMul R.ι) (fun t => wordImage R sL sO sJ iL iO iJ t x)
        (fun t => ∑ z, wordCup sL sO sJ sZ M (x, z) () * R.copyImage sZ iZ z t) =
        mulB (C.compMul R.ι) (fun t => wordImage R sL sO sJ iL iO iJ t x)
          (fun t => ∑ z, wordCup sL sO sJ sZ M (x, z) () * R.copyImage sZ iZ z t) := rfl
    rw [e, ← rightMulM_mul_rightMulM (C.compMul R.ι) hm, hlin, hcol, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [wordCup_apply, Finset.sum_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mul]
  rw [step1]
  calc _ = ∑ z : (F.code sZ).H,
      ∑ x : ((F.code sL).H × (F.code sO).H) × (F.code sJ).H,
      ∑ y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H),
        (M z y * (cup sL (x.1.1, y.2.2) () * cup sO (x.1.2, y.2.1) () *
          cup sJ (x.2, y.1) ())) • (RZ z * (RJ x.2 * RO x.1.2 * RL x.1.1)) := Finset.sum_comm
    _ = ∑ z : (F.code sZ).H,
        ∑ y : (F.code sJ).H × ((F.code sO).H × (F.code sL).H),
        ∑ x : ((F.code sL).H × (F.code sO).H) × (F.code sJ).H,
        (M z y * (cup sL (x.1.1, y.2.2) () * cup sO (x.1.2, y.2.1) () *
          cup sJ (x.2, y.1) ())) • (RZ z * (RJ x.2 * RO x.1.2 * RL x.1.1)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [cupMult, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
          smul_smul]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [RZ, RJ, RO, RL, mul_assoc]
        rfl

end JointSelector

end SymPlGH.Evaluation.Odd.Record

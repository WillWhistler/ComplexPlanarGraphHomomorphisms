module

public import SymPlGH.Paper.Section15GradeZeroGradeTableCut
public import SymPlGH.Paper.Section15GradeZeroNumberedSums

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemmas 15.29 and 15.30 at a component: the numbers and the labels form a magic unitary

At a component `c` of the fine opening, `Γ(γ, x)` is the right multiplication by the coordinate idempotent
of the label `x` at the number `γ`. The projection `V Vᴴ` of the component commutes with every `Γ(γ, x)`, so
the compressions `u(γ, x) = Vᴴ Γ(γ, x) V` multiply as the `Γ(γ, x)` do: they form a magic unitary
(`cutU_magic`). With the numbers given the group law of the grades (`cutGroup`), the table `ϑ` fuses the
numbers (`cutU_fuse`, from `fineCut_gradeTable_compressed`), and the number `0` reads the label `0`
(`cutU_zero`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- **The projection of the component commutes with the numbers**: `V Vᴴ Γ(γ, x) = Γ(γ, x) V Vᴴ`. -/
theorem cutGamma_comm (p : Bool) (γ : Fin (d.codeFamily.slotCount c.sort p)) (x : d.codeFamily.X p) :
    c.V * c.Vᴴ * cutGamma c p γ x = cutGamma c p γ x * (c.V * c.Vᴴ) := by
  have h := actionReader_left_comm c.R.specialDaggerFrobenius (X := Unit) (Y := Unit)
    (fun _ => slotIdem c.R p γ x) (fun _ => (1 : Matrix Unit Unit ℂ)) c.hp
  ext i j
  have e := congrFun (congrFun h (i, ())) (j, ())
  simp only [actionReader, Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Fintype.sum_unique] at e
  simp only [Matrix.mul_apply]
  rw [← e]

/-- The compression `Vᴴ X V` of a product is the product of the compressions when the second factor
commutes with `V Vᴴ`. -/
theorem cut_compress_mul (X Y : Matrix (Fin c.k) (Fin c.k) ℂ) (hY : c.V * c.Vᴴ * Y = Y * (c.V * c.Vᴴ)) :
    c.Vᴴ * (X * Y) * c.V = (c.Vᴴ * X * c.V) * (c.Vᴴ * Y * c.V) := by
  have iso : c.Vᴴ * c.V = 1 := c.hV.iso
  calc c.Vᴴ * (X * Y) * c.V = c.Vᴴ * X * (Y * (c.V * c.Vᴴ) * c.V) := by
        rw [Matrix.mul_assoc Y (c.V * c.Vᴴ), Matrix.mul_assoc c.V, iso, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = c.Vᴴ * X * (c.V * c.Vᴴ * Y * c.V) := by rw [← hY]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The numbers of the side `p` at the component, with the group law of the grades. -/
def CutNum (p : Bool) : Type := Fin (d.codeFamily.slotCount c.sort p)

instance (p : Bool) : Fintype (CutNum c p) := inferInstanceAs (Fintype (Fin _))
instance (p : Bool) : DecidableEq (CutNum c p) := inferInstanceAs (DecidableEq (Fin _))

/-- **The group law of the grades on the numbers** of the side `p`. -/
instance cutGroup (p : Bool) : AddCommGroup (CutNum c p) :=
  (cutSlot c p).addCommGroup

theorem cutAdd_eq (p : Bool) (α β : CutNum c p) : cutAdd c p α β = α + β := rfl

/-- **The numbers and the labels at the component**: `u(γ, x) = Vᴴ Γ(γ, x) V`. -/
def cutU (p : Bool) (γ : CutNum c p) (x : d.codeFamily.X p) : Matrix (Fin c.r) (Fin c.r) ℂ :=
  c.Vᴴ * cutGamma c p γ x * c.V

theorem cutU_mul (p : Bool) (γ γ' : CutNum c p) (x x' : d.codeFamily.X p) :
    cutU c p γ x * cutU c p γ' x' = c.Vᴴ * (cutGamma c p γ x * cutGamma c p γ' x') * c.V :=
  (cut_compress_mul c _ _ (cutGamma_comm c p γ' x')).symm

section Fin

variable (p : Bool)
local notation "Γc" => cutGamma c p

theorem cut_row_mul (g : Fin (d.codeFamily.slotCount c.sort p)) (a b : d.codeFamily.X p) :
    c.Vᴴ * Γc g a * c.V * (c.Vᴴ * Γc g b * c.V) = if a = b then c.Vᴴ * Γc g a * c.V else 0 := by
  rw [← cut_compress_mul c _ _ (cutGamma_comm c p g b), slotIdem_mul_points]
  split_ifs <;> simp

theorem cut_col_mul (g h : Fin (d.codeFamily.slotCount c.sort p)) (a : d.codeFamily.X p) :
    c.Vᴴ * Γc g a * c.V * (c.Vᴴ * Γc h a * c.V) = if g = h then c.Vᴴ * Γc g a * c.V else 0 := by
  rw [← cut_compress_mul c _ _ (cutGamma_comm c p h a), slotIdem_mul c.R c.full]
  split_ifs <;> simp

theorem cut_row_sum (g : Fin (d.codeFamily.slotCount c.sort p)) : ∑ a, c.Vᴴ * Γc g a * c.V = 1 := by
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_points_slotIdem', Matrix.mul_one, c.hV.iso]

theorem cut_col_sum (a : d.codeFamily.X p) :
    ∑ g : Fin (d.codeFamily.slotCount c.sort p), c.Vᴴ * Γc g a * c.V = 1 := by
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_slotIdem c.R c.full, Matrix.mul_one, c.hV.iso]

end Fin

/-- **The numbers and the labels form a magic unitary** at the component. -/
theorem cutU_magic (p : Bool) : MagicUnitary (cutU c p) where
  row_mul g a b := cut_row_mul c p g a b
  row_sum g := cut_row_sum c p g
  col_mul g h a := cut_col_mul c p g h a
  col_sum a := cut_col_sum c p a

/-- **The table fuses the numbers** at the component. -/
theorem cutU_fuse (p : Bool) (α β : CutNum c p) (e : d.codeFamily.X p) :
    ∑ a, ∑ b, gradeTable d p a b e • (cutU c p α a * cutU c p β b) = cutU c p (α + β) e := by
  refine (cutU_magic c p).fuse (fun a b e => gradeTable d p a b e) (fun α β ε => ?_) α β e
  rw [← cutAdd_eq]
  refine Eq.trans ?_ (fineCut_gradeTable_compressed c p α β ε)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [cutU_mul]
  exact (cut_compress_mul c _ _ (cutGamma_comm c p β b)).symm

theorem cutStrand_vac (p : Bool) :
    (cutStrand c p).vac = (match p with | true => c.vacR | false => c.vacL) := by
  cases p <;> rfl

/-- **The number `0` reads the label `0`** at the component: `u(0, 0) = 1`. -/
theorem cutU_zero (p : Bool) : cutU c p 0 (d.root p) = 1 := by
  have h0 : (0 : CutNum c p) = (cutSlot c p).symm (cutStrand c p).vac := by
    show (cutSlot c p).symm 0 = _
    rw [(StrandComponent.positionGroup_spec (cutStrand c p)).1]
  rw [h0, cutStrand_vac]
  unfold cutU
  cases p
  · show c.Vᴴ * cutGamma c false c.vacL (d.root false) * c.V = 1
    rw [c.hzL, c.hV.iso]
  · show c.Vᴴ * cutGamma c true c.vacR (d.root true) * c.V = 1
    rw [c.hzR, c.hV.iso]

end SymPlGH.Paper.Section15Steps

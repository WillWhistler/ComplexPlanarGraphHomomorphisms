module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Marked.MarkedOperatorCup

/-!
# Bend a paid map along its original signed boundary

The dual reverses the word and negates its current row. The bend uses
one original marked rectangle, with its field payment unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "Colour" => Fin l ⊕ Fin r

/-- The scalar chart is occupied by the empty marked graph. -/
def empty (R : ResiduePalette P) (embed : P.field.K →+* ℂ) :
    NativePacketCut R embed (Fin.elim0 : Fin 0 → Bool) 0 Unit where
  chart := emptyPacketChart
  isometry := by
    ext ⟨⟩ ⟨⟩
    simp [emptyPacketChart, Matrix.mul_apply]
  gauge := 1
  projector := (UniformNeutralMarkedOperator.empty R false).castWordsAndCurrents
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl rfl
  projectorScale := 1
  projectorRead := by
    rw [table_castWordsAndCurrents]
    ext y x
    simp [UniformNeutralMarkedOperator.table_empty, emptyPacketChart, Matrix.mul_apply]

private def reverseAssignments (n : ℕ) : (Fin n → Colour) ≃ (Fin n → Colour) where
  toFun x := x ∘ Fin.rev
  invFun x := x ∘ Fin.rev
  left_inv x := by funext i; simp only [Function.comp_apply, Fin.rev_rev]
  right_inv x := by funext i; simp only [Function.comp_apply, Fin.rev_rev]

theorem reverseAssignment_twice {n : ℕ} (x : Fin n → Colour) :
    (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply, Fin.rev_rev]

variable (A : NativePacketCut R embed u p X)

theorem dualChart_isometry :
    (reverseDualProbeChart A.chart)ᴴ * reverseDualProbeChart A.chart = 1 := by
  let J := A.chart.map (starRingEnd ℂ)
  have starIso : Jᴴ * J = 1 := by
    have read := congrArg (fun M : Matrix X X ℂ => M.map (starRingEnd ℂ)) A.isometry
    rwa [Matrix.map_mul, Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),
      Matrix.map_one _ (map_zero _) (map_one _)] at read
  change (J.submatrix (reverseAssignments a) (Equiv.refl X))ᴴ *
    J.submatrix (reverseAssignments a) (Equiv.refl X) = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, starIso]
  exact Matrix.submatrix_one_equiv _

theorem dualChart_projector : A.projector.dualTranspose.table.map embed =
    embed (A.projectorScale : P.field.K) • (reverseDualProbeChart A.chart * (reverseDualProbeChart A.chart)ᴴ) := by
  ext x y
  obtain ⟨x,rfl⟩ := (reverseAssignments a).surjective x
  obtain ⟨y,rfl⟩ := (reverseAssignments a).surjective y
  change embed (A.projector.dualTranspose.table (x ∘ Fin.rev) (y ∘ Fin.rev)) = _
  rw [A.projector.table_dualTranspose]
  have read := congrArg (fun M : Matrix (Fin a → Colour) (Fin a → Colour) ℂ => M y x) A.projectorRead
  rw [Matrix.map_apply] at read
  rw [read]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    reverseAssignments, Equiv.coe_fn_mk, reverseDualProbeChart, Matrix.of_apply, reverseAssignment_twice, star_star]
  exact congrArg (embed (A.projectorScale : P.field.K) * ·)
    (Finset.sum_congr rfl fun h _ => mul_comm _ _)

/-- The occupied dual uses the original reversed projector and the
conjugate coordinates. Its reciprocal gauge is the one seen by a bend. -/
def dual : NativePacketCut R embed (u ∘ Fin.rev) (fun j => -p j.rev) X where
  chart := reverseDualProbeChart A.chart
  isometry := A.dualChart_isometry
  gauge := A.gauge⁻¹
  projector := A.projector.dualTranspose
  projectorScale := A.projectorScale
  projectorRead := A.dualChart_projector

namespace PaidMap

variable {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y} {f : Matrix Y X ℂ}

/-- The literal filled state of the original coupon. Its output is
the old target followed by the reversed dual of the old source. -/
def bend (F : A.PaidMap B f) :
    (empty R embed).PaidMap (B.tensor A.dual) (Matrix.of fun (j,i) (_ : Unit) => f j i) where
  placed := F.placed.bendInput.castWordsAndCurrents rfl rfl (Subsingleton.elim _ _) rfl
  scale := F.scale
  read := by
    rw [table_castWordsAndCurrents]
    have factor : (empty R embed).multiplier (B.tensor A.dual) F.scale = A.multiplier B F.scale := by
      change embed (F.scale : P.field.K) * ((B.gauge * A.gauge⁻¹ / 1 : ℂˣ) : ℂ) = _
      rw [div_one, ← div_eq_mul_inv]
      rfl
    rw [factor]
    ext y x
    obtain ⟨⟨out,tail⟩,rfl⟩ := (Fin.appendEquiv b a).surjective y
    let input := tail ∘ Fin.rev
    have tailRead : input ∘ Fin.rev = tail := by funext j; simp only [input, Function.comp_apply, Fin.rev_rev]
    have emptyRead : x = Fin.elim0 := Subsingleton.elim _ _
    change embed (F.placed.bendInput.table (Fin.append out tail) x) = _
    rw [emptyRead, ← tailRead, F.placed.table_bendInput]
    have raw := congrArg (fun M : Matrix (Fin b → Colour) (Fin a → Colour) ℂ => M out input) F.read
    rw [Matrix.map_apply] at raw
    rw [raw]
    simp only [Matrix.smul_apply, smul_eq_mul]
    apply congrArg (A.multiplier B F.scale * ·)
    change (B.chart * f * A.chartᴴ) out input =
      (orderedProductChart B.chart (reverseDualProbeChart A.chart) *
        (Matrix.of fun (j,i) (_ : Unit) => f j i) * emptyPacketChartᴴ)
        (Fin.append out (input ∘ Fin.rev)) Fin.elim0
    have entry (j : Y) (i : X) :
        orderedProductChart B.chart (reverseDualProbeChart A.chart)
          (Fin.append out (input ∘ Fin.rev)) (j,i) = B.chart out j * star (A.chart input i) := by
      change (B.chart ⊗ₖ reverseDualProbeChart A.chart)
        ((Fin.appendEquiv b a).symm ((Fin.appendEquiv b a) (out,input ∘ Fin.rev))) (j,i) = _
      rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
      simp only [reverseDualProbeChart, Matrix.of_apply, reverseAssignment_twice]
    simp only [Matrix.mul_apply, Fintype.sum_unique, emptyPacketChart, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_one, mul_one, Fintype.sum_prod_type, entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The bend keeps every coefficient on the same physical pins. -/
theorem bend_table (F : A.PaidMap B f) (x : Fin a → Colour) (y : Fin b → Colour) :
    F.bend.placed.table (Fin.append y (x ∘ Fin.rev)) Fin.elim0 = F.placed.table y x := by
  change (F.placed.bendInput.castWordsAndCurrents rfl rfl (Subsingleton.elim _ _) rfl).table
    (Fin.append y (x ∘ Fin.rev)) Fin.elim0 = _
  rw [table_castWordsAndCurrents, F.placed.table_bendInput]

end PaidMap
end SymPlGH.TwoSorted.NativePacketCut

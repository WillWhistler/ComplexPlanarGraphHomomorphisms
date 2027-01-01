module

public import SymPlGH.Problem.PairedSignedStarFrame
public import SymPlGH.Problem.Cyclic.CyclicBoundaryGadgets

/-!
# Full-period tags for the signed-star placement

The two private row centres are neutral. The marked column
between them consumes a grade-zero word. The four exposed
ports keep the complementary carrier charges in order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PairedSignedStars

open scoped Classical

theorem right_internal (period : ℕ) (v : Fin 5)
    (off : (Sum.inr v : ShoreVertices (plane period).val) ∉ Set.range (ports period)) :
    v = 1 := by
  fin_cases v
  · exact (off ⟨0, rfl⟩).elim
  · rfl
  · exact (off ⟨2, rfl⟩).elim
  · exact (off ⟨3, rfl⟩).elim
  · exact (off ⟨1, rfl⟩).elim

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  (period : ℕ)

/-- Place a literal grade-zero mark word at the common internal
column. The other six vertices are unmarked. -/
def taggedGadget (positive : 0 < period) (marks : List (Fin P.rightFields.length × Fin period))
    (lifts : ∀ mark ∈ marks, mark.2.val ≡ R.right_grade mark.1 [MOD R.rightOrder])
    (grade : (marks.map fun mark => mark.2.val).sum ≡ 0 [MOD period]) :
    CyclicBoundaryGadget R period (fun _ : Fin 4 => true) where
  graph := plane period
  ports := ports period
  typed := by intro i; fin_cases i <;> rfl
  ordered := plane_ordered period
  left := fun _ => []
  right := fun (v : Fin 5) => if v = 1 then marks else []
  leftLift := by simp
  rightLift := by
    intro v mark inside
    change Fin 5 at v
    by_cases same : v = 1
    · exact lifts mark (by simpa [same] using inside)
    · simp [same] at inside
  leftClosed := by
    intro v _
    change Fin 2 at v
    change 0 ≡ (plane period).val.leftDegree v [MOD period]
    rw [leftDegree period positive]
    exact Nat.modEq_zero_iff_dvd.mpr ⟨2, by omega⟩ |>.symm
  rightClosed := by
    intro v off
    change Fin 5 at v
    have same : v = (1 : Fin 5) := right_internal period v off
    subst v
    change (marks.map fun mark => mark.2.val).sum ≡ (plane period).val.rightDegree (1 : Fin 5) [MOD period]
    rw [rightDegree period positive]
    exact grade.trans ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl period)).symm)

private theorem portDegree (positive : 0 < period) (i : Fin 4) :
    TwinPhaseCompletionData.boundaryVertexDegree (plane period).val (ports period i) =
      ![period, 1, period, period - 1] i := by
  fin_cases i <;> change (plane period).val.rightDegree _ = _ <;> rw [rightDegree period positive] <;> rfl

end SymPlGH.TwoSorted.PairedSignedStars

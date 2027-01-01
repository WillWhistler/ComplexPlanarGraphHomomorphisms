module

public import SymPlGH.Problem.Native.NativeSchurPayment

/-!
# Fixed scalar correction for a paid label

The exact product maps divide an occurrence product by the scalar
raised to the number of occurrences. All previous labels remain
available in the same paid language, including the original block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation PlanarHom.ProductCompatibility

variable {F : ExactFieldPresentation} {l r c d : ℕ}
variable {D : TwinPhaseCompletionData F l r c d} {s t : Fin 2}
variable {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

/-- Divide a placed table by a fixed field scalar, with the original
label's legal placements. -/
def divPayment (Q : D.PaidNativeSchurBinary s t A) (scale : F.K) :
    D.PaidNativeSchurBinary s t (fun i j => A i j / scale) := by
  let target : Matrix (Fin (l+r)) (Fin (l+r)) F.K := fun i j => Q.tables Q.selected i j / scale
  let place := Q.policy Q.selected
  let U : Fin 0 → Fin (l+r) → F.K := Fin.elim0
  have compatible : HasProductMaps (fun p : Fin (l+r) × Fin (l+r) => Q.tables Q.selected p.1 p.2)
      (fun p => target p.1 p.2) := by
    intro n _
    refine ⟨fun x => x.val / scale ^ n, ?_⟩
    intro indices length _
    let source (p : Fin (l+r) × Fin (l+r)) := Q.tables Q.selected p.1 p.2
    have product (xs : List (Fin (l+r) × Fin (l+r))) :
        (xs.map (fun p => source p / scale)).prod = (xs.map source).prod / scale ^ xs.length := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
        rw [div_mul_div_comm, mul_comm (scale ^ xs.length) scale]
    simpa only [length] using (product indices).symm
  refine {
    count := Q.count + 1
    tables := appendOne Q.tables target
    policy := appendOne Q.policy place
    original := Fin.castAdd 1 Q.original
    selected := Fin.last Q.count
    originalTable := (appendOne_old _ _ _).trans Q.originalTable
    originalPolicy := (appendOne_old _ _ _).trans Q.originalPolicy
    selectedTable := ?_
    placed := ?_
    access := Q.access.comp (domainBinaryAppendProductStructuredFiniteQuery F.planarHomBasis
      Q.tables U (fun _ => 1) (crossDomains l r) Q.policy emptyPolicies place
      target Q.selected (fun _ _ h => h) (by intro i j h; simp [target, h]) compatible)
  }
  · rw [appendOne_aux]
    simp only [target, Q.selectedTable]
    rfl
  · rw [appendOne_aux]
    exact Q.placed

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary

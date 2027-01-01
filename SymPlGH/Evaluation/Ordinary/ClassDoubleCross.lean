module

public import SymPlGH.Evaluation.Ordinary.ClassEndRail
public import SymPlGH.Evaluation.Structural.Atoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# Item 2 for the double crossing

See Section 17.
The double crossing `R²` of two strands, with an idle third strand, is a placed unitary of the
class library on either strand as host: on the first strand it fixes every vector constant on the
host (`R²(η ⊗ b) = η ⊗ b`) and `v ⊗ η ⊗ η`; on the second strand, read with the third rail first,
it fixes every vector constant on the host and `η ⊗ η ⊗ v`. The anchored host expectation and the
maximality of the code put its rail coefficients in the code (`doubleCrossCoefficients_of_lift`),
so `R²` is a scalar on every `P_a ⊗ P_b` (`doubleCross_mul_kron_atoms_of_lift`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Four

variable {n : ℕ} (D : TriangleData n)

/-- `R²` fixes every vector constant on the first strand. -/
theorem four_sq_mulVec_constLeft (b : Fin n → ℂ) :
    (fourCycle D * fourCycle D) *ᵥ (fun q : Fin n × Fin n => b q.2) = fun q => b q.2 := by
  funext ⟨j, k⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, four_sq_colLeft]
  simp

/-- The square of the four-cycle is an isometry. -/
theorem four_sq_isometry :
    (fourCycle D * fourCycle D)ᴴ * (fourCycle D * fourCycle D) = 1 := by
  rw [Matrix.conjTranspose_mul]
  exact four_sq_unitary D

end Four

section Placement

variable {n : ℕ} (D : TriangleData n)

/-- The double crossing as a structural diagram. -/
def doubleCrossDiagram : Diagram (structuralAlphabet D).Gen (.tensor (.letter ()) (.letter ()))
    (.tensor (.letter ()) (.letter ())) :=
  .comp (.gen StructuralGen.four) (.gen StructuralGen.four)

/-- The double crossing on the last two of three letters. -/
def doubleCrossDiagram23 : Diagram (structuralAlphabet D).Gen
    (.tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
    (.tensor (.letter ()) (.tensor (.letter ()) (.letter ()))) :=
  .tensor (.id _) (doubleCrossDiagram D)

/-- The reading of the double crossing on the last two rails is `rail23` of the square of the
    four-cycle. -/
theorem read_doubleCrossDiagram23 :
    (structuralAlphabet D).read' (doubleCrossDiagram23 D) =
      rail23 (V := Fin n) (fourCycle D * fourCycle D) := by
  rw [rail23_eq]
  rfl

end Placement

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Item 2 for a placed host unitary**: the host coefficients of a unitary on three strands of
the class library, placed on its flat ports, fixing every vector constant on the host and one
anchored vector, lie in the code. -/
theorem hostCoefficients_mem_code (scale : L.scale = 1) (frt : OrdinaryFRT M)
    (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ))
    (T : Matrix (Fin L.order × (Fin L.order × Fin L.order))
      (Fin L.order × (Fin L.order × Fin L.order)) ℂ)
    (F : PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (T.submatrix (ordinaryHeadPairEquiv (Fin L.order)) (ordinaryHeadPairEquiv (Fin L.order))))
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1)
    (uniform : ∀ w : Fin L.order × Fin L.order → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2)
    (ancilla : ∀ v : Fin L.order → ℂ, T *ᵥ (fun p => v p.1) = fun p => v p.1)
    (z : (Fin L.order × Fin L.order) × (Fin L.order × Fin L.order)) :
    adjacentKraus (unitaryHostKraus T) z ∈ (codeAtomsOf S).code := by
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let mate := ((conjPlace hstar F).transpose).congr (by ext y x; rfl)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have anc : ∃ xi : Fin L.order × Fin L.order → ℂ, xi ≠ 0 ∧
      ∀ v : Fin L.order → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2 := by
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (⟨0, L.order_pos⟩, ⟨0, L.order_pos⟩)),
      fun v => ?_⟩
    simp only [mul_one]
    exact ancilla v
  have member := PlacedRectangular.anchored_host_expectation T F mate iso coiso uniform anc fin4
  exact hostKraus_mem_code S T iso coiso member z

/-- **The double crossing has its rail coefficients in the code** (Theorem 17.5 for
`M = R²`): the hypotheses of `CodeAtoms.mul_kron_atoms_of_coefficients` at an ordinary sheet. -/
theorem doubleCrossCoefficients_of_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) :
    (∀ u v, CodeAtoms.railOne (fourCycle (triangleDataOfLift L hdiag) *
        fourCycle (triangleDataOfLift L hdiag)) u v ∈ (codeAtomsOf S).code) ∧
      ∀ x y, CodeAtoms.railTwo (fourCycle (triangleDataOfLift L hdiag) *
        fourCycle (triangleDataOfLift L hdiag)) x y ∈ (codeAtomsOf S).code := by
  set D := triangleDataOfLift L hdiag
  set R2 := fourCycle D * fourCycle D with hR2
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  have k0 : Fin L.order := ⟨0, L.order_pos⟩
  constructor
  · -- the first strand as host, the third strand idle
    set T := rail12 (V := Fin L.order) R2 with hT
    have iso : Tᴴ * T = 1 := by
      rw [hT, rail12_conjTranspose, rail12_mul, hR2, four_sq_isometry, rail12_one]
    have coiso : T * Tᴴ = 1 := by rw [mul_eq_one_comm]; exact iso
    have uniform : ∀ w : Fin L.order × Fin L.order → ℂ,
        T *ᵥ (fun p => w p.2) = fun p => w p.2 := by
      intro w
      funext ⟨i, j, k⟩
      rw [hT, rail12_mulVec, Finset.sum_comm]
      have e := congrFun (four_sq_mulVec_constLeft D (fun j' => w (j', k))) (i, j)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at e
      rw [Finset.sum_comm] at e
      exact e
    have ancilla : ∀ v : Fin L.order → ℂ, T *ᵥ (fun p => v p.1) = fun p => v p.1 := by
      intro v
      funext ⟨i, j, k⟩
      rw [hT, rail12_mulVec]
      simp only [← Finset.sum_mul]
      have : ∀ i', ∑ j', R2 (i, j) (i', j') = if i = i' then 1 else 0 :=
        fun i' => four_sq_col D i j i'
      simp only [this]
      simp
    obtain ⟨P0⟩ := exists_placed_read D L.order_pos hstar (unit_mem L) (wire_mem L)
      (copy_mem L) (four_mem L) (railDiagram12 D (doubleCrossDiagram D))
    have same : rectOf L.order ((structuralAlphabet D).read' (railDiagram12 D (doubleCrossDiagram D))) =
        T.submatrix (ordinaryHeadPairEquiv (Fin L.order)) (ordinaryHeadPairEquiv (Fin L.order)) := by
      ext y x
      exact congrFun (congrFun (read_railDiagram12 D (doubleCrossDiagram D)) _) _
    intro u v
    have := hostCoefficients_mem_code L scale frt S T (P0.congr same) iso coiso uniform ancilla
      ((u, k0), (v, k0))
    convert this using 1
    ext x y
    simp [CodeAtoms.railOne, unitaryHostKraus_adjacent, hT, rail12]
  · -- the second strand as host, read with the third rail first, the first strand idle
    set W := rail23 (V := Fin L.order) R2 with hW
    set T := W.submatrix (hostFirst L.order) (hostFirst L.order) with hT
    have isoW : Wᴴ * W = 1 := by
      rw [hW, rail23_conjTranspose, rail23_mul, hR2, four_sq_isometry, rail23_one]
    have iso : Tᴴ * T = 1 := by
      rw [hT, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, isoW]
      exact Matrix.submatrix_one_equiv _
    have coiso : T * Tᴴ = 1 := by rw [mul_eq_one_comm]; exact iso
    have uniform : ∀ w : Fin L.order × Fin L.order → ℂ,
        T *ᵥ (fun p => w p.2) = fun p => w p.2 := by
      intro w
      rw [hT, Matrix.submatrix_mulVec_equiv]
      have := rail23_mulVec_const R2 (four_sq_col D) (fun p => w (p.2, p.1))
      funext p
      exact congrFun this (hostFirst L.order p)
    have ancilla : ∀ v : Fin L.order → ℂ, T *ᵥ (fun p => v p.1) = fun p => v p.1 := by
      intro v
      rw [hT, Matrix.submatrix_mulVec_equiv]
      have s2 : W *ᵥ (fun p : Fin L.order × (Fin L.order × Fin L.order) => v p.2.2) =
          fun p => v p.2.2 := by
        funext ⟨i, j, k⟩
        rw [hW, hR2, rail23_mulVec, Finset.sum_comm]
        simp only [← Finset.sum_mul, four_sq_colLeft]
        simp
      funext p
      exact congrFun s2 (hostFirst L.order p)
    obtain ⟨P0⟩ := exists_placed_read D L.order_pos hstar (unit_mem L) (wire_mem L)
      (copy_mem L) (four_mem L) (doubleCrossDiagram23 D)
    have same : (rectOf L.order ((structuralAlphabet D).read' (doubleCrossDiagram23 D))).submatrix
        (fun y => y ∘ Fin.rev) (fun x => x ∘ Fin.rev) =
        T.submatrix (ordinaryHeadPairEquiv (Fin L.order)) (ordinaryHeadPairEquiv (Fin L.order)) := by
      ext y x
      exact congrFun (congrFun (read_doubleCrossDiagram23 D) _) _
    intro x y
    have := hostCoefficients_mem_code L scale frt S T ((reversePlace P0).congr same) iso coiso
      uniform ancilla ((x, k0), (y, k0))
    convert this using 1
    ext k k'
    simp [CodeAtoms.railTwo, unitaryHostKraus_adjacent, hT, hW, rail23, hostFirst]

/-- **The double crossing is graded on an ordinary sheet** (Lemma 17.16, with `M = R²`): `R²` is
a scalar on every `P_a ⊗ P_b` of the code. -/
theorem doubleCross_mul_kron_atoms_of_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ))
    (a b : (codeAtomsOf S).A) :
    ∃ z : ℂ, (fourCycle (triangleDataOfLift L hdiag) * fourCycle (triangleDataOfLift L hdiag)) *
        ((codeAtomsOf S).P a ⊗ₖ (codeAtomsOf S).P b) =
      z • ((codeAtomsOf S).P a ⊗ₖ (codeAtomsOf S).P b) := by
  obtain ⟨one, two⟩ := doubleCrossCoefficients_of_lift L hdiag scale frt S
  exact ⟨_, (codeAtomsOf S).mul_kron_atoms_of_coefficients _ one two a b⟩

end Lift

end SymPlGH.Evaluation.Ordinary

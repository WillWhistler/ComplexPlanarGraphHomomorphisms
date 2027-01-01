module

public import SymPlGH.Paper.Section15FlatAtLegs
public import SymPlGH.Paper.Section15ClassesAtLegs
public import SymPlGH.Evaluation.Odd.Structure.PointProjections

/-!
# The two forms of the matrix, from finite type at the legs of Lemma 15.8 and Theorem 15.9

Corollary 15.10 of the paper with its printed hypotheses: finite type at the legs of
Lemma 15.8 (one leg `R_{-1}` and one leg `L_1`) and at the legs of Theorem 15.9 for both
sides (two legs of current zero and four legs of the currents `1, -1, 1, -1`, on the left and
on the right). With the weight at degree one on the right, the support pair `(S, T)` then
gives the S-form of the matrix on `S` and the T-form on `T` (the double Hadamard charts), the
class refinement (`S` and `T` are coarse classes, every fine class lies in one coarse class of
its side, every coarse class contains the same number of fine classes, which gives
`n = n_L f n_R`), and the traces `Tr(P_λ H P_μ H^*)`.

The right side is read through the exchange of the two sides, which carries right legs to
left legs with the same currents.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r}

namespace ResidueBoundaryGadget

/-- The lines of the nonzero values of the gadgets on `n` right terminals whose currents
are `c`. -/
def rightLegRays (R : ResiduePalette P) {n : ℕ} (c : Fin n → ZMod R.rightOrder) :
    Set (Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :=
  {ray | ∃ G : ResidueBoundaryGadget R (fun _ : Fin n => true),
    (∀ i, (G.portCurrent i).2 = c i) ∧ G.tensor ≠ 0 ∧ projectiveRay P.field.K G.tensor = ray}

/-- Finite type at the list of right legs `c`. -/
def FiniteTypeAtRightLegs (R : ResiduePalette P) {n : ℕ} (c : Fin n → ZMod R.rightOrder) : Prop :=
  (rightLegRays R c).Finite

variable {R : ResiduePalette P}

/-- Finite type at all right words of length `n` gives finite type at each list of right legs. -/
theorem finiteTypeAtRightLegs_of_rays {n : ℕ} {c : Fin n → ZMod R.rightOrder}
    (finite : (rays R (fun _ : Fin n => true)).Finite) : FiniteTypeAtRightLegs R c := by
  apply finite.subset
  rintro _ ⟨G, _, live, rfl⟩
  exact ⟨G, live, rfl⟩

/-- The exchange of the sides carries right legs to left legs with the same currents. -/
theorem finiteTypeAtLeftLegs_transpose {n : ℕ} {c : Fin n → ZMod R.rightOrder}
    (finite : FiniteTypeAtRightLegs R c) : FiniteTypeAtLeftLegs R.transpose c := by
  let transport (ray : Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :
      Submodule P.field.K ((Fin n → Fin r ⊕ Fin l) → P.field.K) :=
    ray.map (swapTensorLinear P n)
  refine (finite.image transport).subset ?_
  rintro ray ⟨H, current, live, read⟩
  let G : ResidueBoundaryGadget R (fun _ : Fin n => true) := H.swapShores (fun _ => rfl)
  have tensors : swapTensorLinear P n G.tensor = H.tensor := by
    funext colour
    exact H.swapShores_tensor (fun _ => rfl) colour
  have nonzero : G.tensor ≠ 0 := fun zero => live (by
    rw [← tensors, zero, map_zero]
    rfl)
  have currents (i : Fin n) : (G.portCurrent i).2 = c i :=
    (congrArg Prod.snd (H.swapShores_portCurrent (fun _ => rfl) i)).trans (current i)
  refine ⟨projectiveRay P.field.K G.tensor, ⟨G, currents, nonzero, rfl⟩, ?_⟩
  change (projectiveRay P.field.K G.tensor).map (swapTensorLinear P n) = ray
  rw [projectiveRay_map, tensors]
  exact read

/-- The exchange of the sides carries the leg `(false, u)` to the leg `(true, u)` of the
transposed palette. -/
theorem finiteTypeAtLeg_transpose {u : ZMod (R.shoreOrder false)}
    (finite : FiniteTypeAtLeg R false u) : FiniteTypeAtLeg R.transpose true u := by
  let transport (ray : Submodule P.field.K ((Fin 1 → Fin l ⊕ Fin r) → P.field.K)) :
      Submodule P.field.K ((Fin 1 → Fin r ⊕ Fin l) → P.field.K) :=
    ray.map (swapTensorLinear P 1)
  refine (Set.Finite.image transport finite).subset ?_
  rintro ray ⟨H, current, live, read⟩
  let G : ResidueBoundaryGadget R (fun _ : Fin 1 => false) := H.swapShores (fun _ => rfl)
  have tensors : swapTensorLinear P 1 G.tensor = H.tensor := by
    funext colour
    exact H.swapShores_tensor (fun _ => rfl) colour
  have nonzero : G.tensor ≠ 0 := fun zero => live (by
    rw [← tensors, zero, map_zero]
    rfl)
  have currents : G.unaryCurrent = u :=
    (unaryCurrent_left G).trans ((congrArg Prod.fst (H.swapShores_portCurrent (fun _ => rfl) 0)).trans
      ((unaryCurrent_right H).symm.trans current))
  refine ⟨projectiveRay P.field.K G.tensor, ⟨G, currents, nonzero, rfl⟩, ?_⟩
  change (projectiveRay P.field.K G.tensor).map (swapTensorLinear P 1) = ray
  rw [projectiveRay_map, tensors]
  exact read

end ResidueBoundaryGadget

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget Matrix
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

set_option backward.isDefEq.respectTransparency false in
/-- **Corollary 15.10**, the two forms. Let the weight at degree one be on the right
(`pair.right` of grade one, `pair.left` of grade `-1`), let both moduli of the palette divide a
period `N` of the Hadamard core, and let the instance have finite type at the legs of
Lemma 15.8 (`R_{-1}` and `L_1`) and of Theorem 15.9 for both sides. Then the support pair
`(S, T)` gives the S-form of the matrix on `S` and the T-form on `T`. -/
theorem OddSupportPair.exists_doubleHadamardCharts_atLegs (pair : OddSupportPair R)
    (right_grade : pair.right.grade = 1) (left_grade : pair.left.grade = -1)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.field.complexEmbedding (P.block x y) ^ N = 1)
    (hadamard : (core P).IsHadamard)
    (flatRight : FiniteTypeAtLeg R true (-1)) (flatLeft : FiniteTypeAtLeg R false 1)
    (twoLeft : FiniteTypeAtLeftLegs R (fun _ : Fin 2 => 0))
    (fourLeft : FiniteTypeAtLeftLegs R ![1, -1, 1, -1])
    (twoRight : FiniteTypeAtRightLegs R (fun _ : Fin 2 => 0))
    (fourRight : FiniteTypeAtRightLegs R ![1, -1, 1, -1]) :
    Nonempty (DoubleHadamardCharts P pair.rightSupport pair.leftSupport) := by
  let embed := P.field.complexEmbedding
  obtain ⟨leftResourcesAtR, rightResources⟩ :=
    pair.flatSupportResources_atLegs right_grade left_grade flatRight flatLeft
  obtain ⟨rightMask⟩ := pair.right.nonempty_rightMask rightResources
  obtain ⟨C, ⟨F⟩⟩ := nonempty_doubleHadamard_of_placedMask_atLegs embed N positive leftDivides
    rightDivides torsion hadamard pair.right.rightMaskTable rightMask _
    pair.right.rightSupport_nonempty (pair.right.rightMaskTable_read embed) twoLeft fourLeft
  let left := pair.left.swapShores
  have leftLeg : FiniteTypeAtLeg R.transpose true left.gadget.unaryCurrent := by
    have current : pair.left.gadget.unaryCurrent = 1 := by
      rw [pair.left.unaryCurrent_eq_neg_grade, left_grade, neg_neg]
    have same : left.gadget.unaryCurrent = pair.left.gadget.unaryCurrent := by
      change (pair.left.gadget.swapShores (fun _ => rfl)).unaryCurrent = _
      rw [unaryCurrent_right, swapShores_portCurrent, unaryCurrent_left]
      rfl
    rw [same, current]
    exact finiteTypeAtLeg_transpose flatLeft
  have leftResources := left.flatSupportResources_atLeg leftLeg
  obtain ⟨leftMask⟩ := left.nonempty_rightMask leftResources
  obtain ⟨A, ⟨G⟩⟩ := nonempty_doubleHadamard_of_placedMask_atLegs (R := R.transpose) embed N
    positive rightDivides leftDivides (fun x y => torsion y x) hadamard.transpose
    left.rightMaskTable leftMask _ left.rightSupport_nonempty (left.rightMaskTable_read embed)
    (finiteTypeAtLeftLegs_transpose twoRight) (finiteTypeAtLeftLegs_transpose fourRight)
  exact ⟨⟨C, F, A, G⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Corollary 15.10 (the two forms; `n = n_L f n_R`).** Under the hypotheses of
`OddSupportPair.exists_doubleHadamardCharts_atLegs`, there are the two charts, and with them:
`T` is a union of fine classes of rows of the S-form and `S` a union of fine classes of the
T-form; every fine class lies in one coarse class of its side; the number of fine classes in
a coarse class is one number `f` for both sides, with `n_R f = |T|`; and
`Tr(P_λ H P_μ H^*) = n_R n_L` for every fine class `λ` of rows and `μ` of columns. -/
theorem OddSupportPair.twoForms_atLegs (pair : OddSupportPair R)
    (right_grade : pair.right.grade = 1) (left_grade : pair.left.grade = -1)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.field.complexEmbedding (P.block x y) ^ N = 1)
    (hadamard : (core P).IsHadamard)
    (flatRight : FiniteTypeAtLeg R true (-1)) (flatLeft : FiniteTypeAtLeg R false 1)
    (twoLeft : FiniteTypeAtLeftLegs R (fun _ : Fin 2 => 0))
    (fourLeft : FiniteTypeAtLeftLegs R ![1, -1, 1, -1])
    (twoRight : FiniteTypeAtRightLegs R (fun _ : Fin 2 => 0))
    (fourRight : FiniteTypeAtRightLegs R ![1, -1, 1, -1]) :
    ∃ charts : DoubleHadamardCharts P pair.rightSupport pair.leftSupport,
      ((∀ a b, (charts.right.row a).2 = (charts.right.row b).2 →
          (a ∈ pair.leftSupport ↔ b ∈ pair.leftSupport)) ∧
        (∀ a b, (charts.left.row a).2 = (charts.left.row b).2 →
          (a ∈ pair.rightSupport ↔ b ∈ pair.rightSupport)) ∧
        (∀ a b, (charts.right.row a).2 = (charts.right.row b).2 →
          (charts.left.column a).1 = (charts.left.column b).1) ∧
        (∀ a b, (charts.left.row a).2 = (charts.left.row b).2 →
          (charts.right.column a).1 = (charts.right.column b).1) ∧
        (∀ I J, Fintype.card {l : pair.rightSupport // charts.right.outerOfFine charts.left l = I} =
          Fintype.card {μ : pair.leftSupport // charts.left.outerOfFine charts.right μ = J}) ∧
        (∀ I, Fintype.card (Fin (q / pair.rightSupport.card)) *
          Fintype.card {l : pair.rightSupport // charts.right.outerOfFine charts.left l = I} =
            pair.leftSupport.card)) ∧
      ∀ (l : pair.rightSupport) (μ : pair.leftSupport),
        Matrix.trace (diagonal (fun a => if a ∈ Finset.univ.filter (fun a => (charts.right.row a).2 = l)
            then (1 : ℂ) else 0) *
          core P * diagonal (fun j => if j ∈ Finset.univ.filter (fun j => (charts.left.row j).2 = μ)
            then (1 : ℂ) else 0) * (core P)ᴴ) =
        ((Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) : ℂ) *
          Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) := by
  obtain ⟨charts⟩ := pair.exists_doubleHadamardCharts_atLegs right_grade left_grade N positive
    leftDivides rightDivides torsion hadamard flatRight flatLeft twoLeft fourLeft twoRight fourRight
  exact ⟨charts, pair.classRefinement hadamard charts,
    fun l μ => DoubleHadamardCharts.trace_fine_fine charts hadamard l μ⟩

end SymPlGH.Evaluation.Odd

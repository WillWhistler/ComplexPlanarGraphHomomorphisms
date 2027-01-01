module

public import SymPlGH.Problem.Marked.MarkedBendTail
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Marked.MarkedNeutralTensorCut
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead

/-!
# The cofacial coefficient cut of a placed rectangular operator

The first word's reversed input and forward output remain adjacent.
Turning the other two intervals into one input gives the coefficient
matrix on the original sites. The bend does not change its field
multiplier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix SymPlGH
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "retained[" u "]" => Fin.append (u ∘ Fin.rev) u
local notation "discarded[" v "]" => Fin.append v (v ∘ Fin.rev)

private theorem zeroAppend (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private theorem reverseAssignment_reverse {n : ℕ} (x : Fin n → Colour) :
    (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply, Fin.rev_rev]

private def reverseAssignment (n : ℕ) : Equiv.Perm (Fin n → Colour) where
  toFun x := x ∘ Fin.rev
  invFun x := x ∘ Fin.rev
  left_inv := reverseAssignment_reverse
  right_inv := reverseAssignment_reverse

private theorem dualChart_entry {n : ℕ} {D : Type} (J : Matrix (Fin n → Colour) D ℂ)
    (x : Fin n → Colour) (i : D) :
    reverseDualProbeChart J (x ∘ Fin.rev) i = star (J x i) := by
  change star (J ((x ∘ Fin.rev) ∘ Fin.rev) i) = _
  rw [reverseAssignment_reverse]

private theorem productChart_entry {n m : ℕ} {I J : Type}
    (A : Matrix (Fin n → Colour) I ℂ) (B : Matrix (Fin m → Colour) J ℂ)
    (x : Fin n → Colour) (y : Fin m → Colour) (i : I) (j : J) :
    orderedProductChart A B (Fin.append x y) (i,j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (x,y))) (i,j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

/-- Adjoint color coordinates retain their isometry after reversing
the physical order of their word. -/
theorem reverseDualProbeChart_isometry {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (J : Matrix (Fin n → Colour) D ℂ) (iso : Jᴴ * J = 1) :
    (reverseDualProbeChart J)ᴴ * reverseDualProbeChart J = 1 := by
  let e := reverseAssignment (l := l) (r := r) n
  let f := Equiv.refl D
  change ((J.map (starRingEnd ℂ)).submatrix e f)ᴴ * (J.map (starRingEnd ℂ)).submatrix e f = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have gram : (J.map (starRingEnd ℂ))ᴴ * J.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl), ← Matrix.map_mul, iso,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [gram, Matrix.submatrix_one_equiv]

/-- The first two coefficient coordinates are the input and output
of the retained word. The discarded coordinates remain output-input. -/
def cofacialCoefficientMatrix {A B : Type} (U : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × A) (B × B) ℂ :=
  Matrix.of fun a b => U (a.2,b.1) (a.1,b.2)

private theorem exists_cofacialCoefficientCut
    (G : MarkedRectangularOperator R (Fin.append u v) (Fin.append u v) 0 0) :
    ∃ F : MarkedRectangularOperator R (discarded[v] ∘ Fin.rev) retained[u] 0 0,
      ∀ (x y : Fin a → Colour) (s t : Fin b → Colour),
      F.table (Fin.append (x ∘ Fin.rev) y) (Fin.append t (s ∘ Fin.rev) ∘ Fin.rev) =
        G.table (Fin.append y t) (Fin.append x s) := by
  let G₀ := G.castWordsAndCurrents rfl rfl (zeroAppend a b).symm (zeroAppend a b).symm
  let H := G₀.bendTail.associateOutputRight
  have lastZero : (fun i : Fin b => -(0 : Fin b → R.PortCurrent) i.rev) = 0 := by
    funext i
    exact neg_zero
  have neutral_currents :
      Fin.append (0 : Fin a → R.PortCurrent) (Fin.append (0 : Fin b → R.PortCurrent)
        (fun i : Fin b => -(0 : Fin b → R.PortCurrent) i.rev)) = 0 := by
    rw [lastZero, zeroAppend b b, zeroAppend a (b+b)]
  let H₀ := H.castWordsAndCurrents rfl rfl rfl neutral_currents
  let assoc := Nat.add_assoc a a (b+b)
  have layout :
      operatorContour u (Fin.append u discarded[v]) ∘ Fin.cast assoc =
        Fin.append retained[u] discarded[v] := by
    unfold operatorContour
    rw [Fin.append_assoc]
  let S : ResidueBoundaryGadget R (Fin.append retained[u] discarded[v]) :=
    layout ▸ H₀.gadget.castMarkedBoundary assoc
  have neutral : S.HasNeutralPorts := by
    intro i
    dsimp only [S]
    rw [ResidueBoundaryGadget.castMarkedWord_current, ResidueBoundaryGadget.castMarkedBoundary_current,
      ← congrFun layout i]
    exact H₀.hasNeutralPorts_of_zeroCurrents (Fin.cast assoc i)
  refine ⟨S.openNeutralTensor neutral, fun x y s t => ?_⟩
  rw [ResidueBoundaryGadget.table_openNeutralTensor]
  dsimp only [S]
  rw [ResidueBoundaryGadget.castMarkedWord_tensor, ResidueBoundaryGadget.castMarkedBoundary_tensor]
  have pinOrder :
      Fin.append (Fin.append (x ∘ Fin.rev) y) (Fin.append t (s ∘ Fin.rev)) ∘ Fin.cast assoc.symm =
        operatorContour x (Fin.append y (Fin.append t (s ∘ Fin.rev))) := by
    rw [Fin.append_assoc]
    rfl
  rw [pinOrder]
  change H₀.table (Fin.append y (Fin.append t (s ∘ Fin.rev))) x = _
  dsimp only [H₀, H]
  rw [table_castWordsAndCurrents, table_associateOutputRight, table_bendTail]
  exact congrArg (fun T => T (Fin.append y t) (Fin.append x s)) (table_castWordsAndCurrents G rfl rfl _ _)

/-- The exact cofacial cut has the same field read in both retained
and discarded charts. Its two bends only reindex original ports. -/
theorem exists_nativeCofacialCoefficientPlacement
    {A B : Type} [Fintype A] [Fintype B]
    (G : MarkedRectangularOperator R (Fin.append u v) (Fin.append u v) 0 0)
    (J : Matrix (Fin a → Colour) A ℂ) (K : Matrix (Fin b → Colour) B ℂ)
    (M : Matrix (A × B) (A × B) ℂ) (embed : P.field.K →+* ℂ) (s : P.field.K)
    (read : G.table.map embed = embed s •
      (orderedProductChart J K * M * (orderedProductChart J K)ᴴ)) :
    ∃ F : MarkedRectangularOperator R (discarded[v] ∘ Fin.rev) retained[u] 0 0,
      F.table.map embed = embed s •
        (orderedProductChart (reverseDualProbeChart J) J * cofacialCoefficientMatrix M *
          (reverseDualProbeChart (orderedProductChart K (reverseDualProbeChart K)))ᴴ) := by
  obtain ⟨F, raw⟩ := exists_cofacialCoefficientCut G
  refine ⟨F, ?_⟩
  ext o i
  obtain ⟨⟨q,y⟩,rfl⟩ := (Fin.appendEquiv a a).surjective o
  obtain ⟨x,rfl⟩ := (reverseAssignment (l := l) (r := r) a).surjective q
  obtain ⟨w,rfl⟩ := (reverseAssignment (l := l) (r := r) (b+b)).surjective i
  obtain ⟨⟨t,z⟩,rfl⟩ := (Fin.appendEquiv b b).surjective w
  obtain ⟨s₀,rfl⟩ := (reverseAssignment (l := l) (r := r) b).surjective z
  change embed (F.table (Fin.append (x ∘ Fin.rev) y) (Fin.append t (s₀ ∘ Fin.rev) ∘ Fin.rev)) = _
  rw [raw]
  change (G.table.map embed) (Fin.append y t) (Fin.append x s₀) = _
  rw [read]
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  let e : ((A × B) × (A × B)) ≃ ((B × B) × (A × A)) :=
    ⟨fun p => ((p.2.2,p.1.2),(p.1.1,p.2.1)), fun p => ((p.2.1,p.1.2),(p.2.2,p.1.1)),
      fun _ => rfl, fun _ => rfl⟩
  let near (p : (A × B) × (A × B)) :=
    orderedProductChart J K (Fin.append y t) p.2 * M p.2 p.1 *
      star (orderedProductChart J K (Fin.append x s₀) p.1)
  let far (p : (B × B) × (A × A)) :=
    orderedProductChart (reverseDualProbeChart J) J (Fin.append (x ∘ Fin.rev) y) p.2 *
        cofacialCoefficientMatrix M p.2 p.1 *
      star (reverseDualProbeChart (orderedProductChart K (reverseDualProbeChart K))
        (Fin.append t (s₀ ∘ Fin.rev) ∘ Fin.rev) p.1)
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
  change (∑ j : A × B, ∑ i : A × B, near (j,i)) = ∑ j : B × B, ∑ i : A × A, far (j,i)
  rw [← Fintype.sum_prod_type near, ← Fintype.sum_prod_type far]
  apply Fintype.sum_equiv e
  rintro ⟨⟨a₀,b₀⟩,⟨a₁,b₁⟩⟩
  change orderedProductChart J K (Fin.append y t) (a₁,b₁) * M (a₁,b₁) (a₀,b₀) *
      star (orderedProductChart J K (Fin.append x s₀) (a₀,b₀)) =
    orderedProductChart (reverseDualProbeChart J) J (Fin.append (x ∘ Fin.rev) y) (a₀,a₁) *
      M (a₁,b₁) (a₀,b₀) * star (reverseDualProbeChart (orderedProductChart K (reverseDualProbeChart K))
        (Fin.append t (s₀ ∘ Fin.rev) ∘ Fin.rev) (b₁,b₀))
  simp only [dualChart_entry, star_star, productChart_entry, star_mul]
  ring

end SymPlGH.TwoSorted.MarkedRectangularOperator

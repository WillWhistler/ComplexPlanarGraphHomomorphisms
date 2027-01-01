module

public import SymPlGH.Problem.ConnectedColumnInput
public import SymPlGH.Problem.Native.NativeColumnRestrictionValue
public import SymPlGH.Problem.Paid.PaidColumnSector

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of the restricted column presentation

At a connected edgeful input, the row-first graph recovers the
partition function of the selected physical column class.
-/

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open scoped Classical

variable {C V I K : Type} [Fintype C] [Fintype V] [CommSemiring K]

/-- The column sector value is invariant under relabelling colours by an equivalence. -/
theorem columnSectorValue_color_equiv (e : C ≃ V)
    (classOf : V → I) (sector : I) (A : Matrix V V K) (g : MixedCode) :
    columnSectorValue (classOf ∘ e) sector (fun x y => A (e x) (e y)) Fin.elim0 (fun _ => 1) g =
      columnSectorValue classOf sector A Fin.elim0 (fun _ => 1) g := by
  unfold columnSectorValue
  split_ifs with valid
  case neg => rfl
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin g.vertices)) e)
  intro f
  change (if ∀ edge : Fin g.edges.length, classOf (e (f ((g.toMultiGraph valid).dst edge))) = sector then
      sourceAssignmentWeight g (fun x y => A (e x) (e y)) Fin.elim0 (fun _ => 1) f else 0) =
    (if ∀ edge : Fin g.edges.length, classOf (e (f ((g.toMultiGraph valid).dst edge))) = sector then
      sourceAssignmentWeight g A Fin.elim0 (fun _ => 1) (e ∘ f) else 0)
  simp only [sourceAssignmentWeight, unaries_nil_of_valid_zero g valid, List.map_nil, List.prod_nil,
    mul_one, Finset.prod_const_one, one_mul]
  congr 1

end SymPlGH.TwoSorted.ColumnCorners

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open SymPlGH.TwoSorted.ColumnCorners PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open scoped Classical

variable {l r t : ℕ} {I : Type}

/-- The class of a colour: none on the left, the column class on the right. -/
def ambientColumnClass (classOf : Fin r → I) : Fin (l+r) → Option I :=
  Fin.addCases (fun _ : Fin l => none) (some ∘ classOf)

/-- Numbering the chosen physical column class gives a smaller fixed
presentation. Its original row colours are unchanged. -/
def restrictPhysicalColumn (P : Presentation l r) (classOf : Fin r → I) (sector : I)
    (cols : Fin t ≃ {i : Fin r // classOf i = sector}) : Presentation l t :=
  (restrictColumnClass P.transpose classOf sector cols).transpose

set_option backward.isDefEq.respectTransparency false in
/-- The forward column sector equals the bare value. -/
theorem forwardColumnSector_eq_bareValue
    (P : Presentation l r) (M : Matrix (Fin (l+r)) (Fin (l+r)) P.field.K)
    (block : ∀ i j, M (Fin.castAdd r i) (Fin.natAdd l j) = P.block i j)
    (classOf : Fin r → I) (sector : I)
    (cols : Fin t ≃ {i : Fin r // classOf i = sector})
    (input : ConnectedHostNonemptyPlaneInput) (edgeful : 0 < input.val.val.edges.length) :
    columnSectorValue (ambientColumnClass (l := l) classOf) (some sector)
      (forwardBlockMask colourSide M) Fin.elim0 (fun _ => 1) (forwardCode input.val) =
      bareValue (restrictPhysicalColumn P classOf sector cols) input.val := by
  let f : Fin l ⊕ Fin r ≃ Fin (l+r) := finSumFinEquiv
  let g := forwardCode input.val
  let word := Classical.choice (nativeSectorValid_forwardCode input edgeful).2
  have classes : ambientColumnClass (l := l) classOf ∘ f = taggedClass classOf := by
    funext x
    cases x <;> simp [ambientColumnClass,taggedClass,f]
  have entries : (fun (x y : Fin l ⊕ Fin r) => forwardBlockMask colourSide M (f x) (f y)) =
      forwardShoreTable P.block := by
    funext x y
    cases x <;> cases y <;> simp [f,forwardBlockMask,forwardShoreTable,block]
  rw [← columnSectorValue_color_equiv f, classes, entries]
  let Q := restrictPhysicalColumn P classOf sector cols
  have exactSector := columnSectorValue_eq_restrictColumnClass P.transpose classOf sector cols g
    (forwardCode_plane input.val).1 word
  change columnSectorValue (taggedClass classOf) (some sector) (forwardShoreTable P.block)
    Fin.elim0 (fun _ => 1) g =
      totalEvaluation (fun _ : Fin 1 => forwardShoreTable Q.block) Fin.elim0 (fun _ => 1) g at exactSector
  exact exactSector.trans (forwardCode_value_eq_bareValue Q input.val word)

end SymPlGH.TwoSorted.NativeColumnCoupon

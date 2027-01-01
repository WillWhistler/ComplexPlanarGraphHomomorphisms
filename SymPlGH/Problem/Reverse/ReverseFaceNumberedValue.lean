module

public import SymPlGH.Problem.Reverse.ReverseFacePaidValue
public import SymPlGH.Problem.Local.LocalPeriodOrderedBoundary

/-!
# Read the exact paid graph in the ordinary two-sorted input format

The published numbering keeps the old row sites, every copied rim
site, and each selected arm. The pure block input is obtained by the
planar edge-occurrence replication.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarHom PlanarHom.MultiGraph SymPlGH.TwoSorted
open scoped Classical BigOperators

variable {O V : Type} [Fintype O] [Fintype V] {tail : O → ℕ}
    (negative : ∀ o : O, Fin (tail o+1) → Bool) (arrive : ReverseFaceVisit tail → V)

local notation "graph" => reversePaidFaceGraph negative arrive

def reversePaidFaceLeft : V ⊕ ReverseFaceVisit tail ≃ (graph).Left where
  toFun v := ⟨.inl v,rfl⟩
  invFun v := by
    rcases v with ⟨v,side⟩
    cases v with
    | inl v => exact v
    | inr _ => cases side
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(v | v),side⟩
    · rfl
    · cases side

/-- The numbering of the left vertices of the paid face graph. -/
def reversePaidFaceLeftNumber : V ⊕ ReverseFaceVisit tail ≃ Fin (graph).code.leftVertices :=
  (reversePaidFaceLeft negative arrive).trans (graph).leftNumber

variable (period : ℕ)

/-- Numerical old positions read the original fields. The new rim
sites carry the constant unit. -/
def reversePaidFaceWeights {q : ℕ} (weight : V → Fin q → ℂ) :
    Fin (graph).code.leftVertices → Fin q → ℂ :=
  Sum.elim weight (fun _ _ => 1) ∘ (reversePaidFaceLeftNumber negative arrive).symm

/-- Old vertices keep their weights. -/
@[simp] theorem reversePaidFaceWeights_old {q : ℕ} (weight : V → Fin q → ℂ) (v : V) :
    reversePaidFaceWeights negative arrive weight (reversePaidFaceLeftNumber negative arrive (.inl v)) =
      weight v := by
  simp [reversePaidFaceWeights]

set_option backward.isDefEq.respectTransparency false in
/-- Any literal numbering of the same paid incidence graph gives the
same fully weighted value, including every occurrence's copies. -/
theorem reverse_paid_face_replicated_value {q : ℕ} (F : Matrix (Fin q) (Fin q) ℂ)
    (weight : V → Fin q → ℂ) (base : PlaneInput)
    (rows : V ⊕ ReverseFaceVisit tail ≃ Fin base.val.leftVertices)
    (cols : ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative ≃ Fin base.val.rightVertices)
    (edges : ReversePaidFaceEdge negative ≃ Fin base.val.edges.length)
    (count : Fin base.val.edges.length → ℕ)
    (ends : ∀ e : ReversePaidFaceEdge negative, base.val.edges.get (edges e) =
      ((rows (reversePaidFaceSource negative arrive e)).val,(cols (reversePaidFaceTarget negative e)).val))
    (edgeCount : ∀ e : ReversePaidFaceEdge negative, count (edges e) = reversePaidFaceArmCopies negative period e) :
    let input := base.replicateEdgeOccurrences count
    let liftWeight : Fin base.val.leftVertices → Fin q → ℂ := Sum.elim weight (fun _ _ => 1) ∘ rows.symm
    weightedEdgeTableValue input.val (Classical.choose input.property) (fun _ => F)
      liftWeight (fun _ _ => 1) = reversePaidFaceValue negative arrive F period weight := by
  intro input liftWeight
  refine (weightedEdgeTableValue_replicateEdgeOccurrences base count F liftWeight (fun _ _ => 1)).trans ?_
  let chooseL := (Equiv.sumArrowEquivProdArrow V (ReverseFaceVisit tail) (Fin q)).symm.trans
    (Equiv.arrowCongr rows (Equiv.refl (Fin q)))
  let chooseR := Equiv.arrowCongr cols (Equiv.refl (Fin q))
  let valid := Classical.choose base.property
  let src (j : Fin base.val.edges.length) : Fin base.val.leftVertices := ⟨(base.val.edges.get j).1,(valid j).1⟩
  let dst (j : Fin base.val.edges.length) : Fin base.val.rightVertices := ⟨(base.val.edges.get j).2,(valid j).2⟩
  have leftEnds (e : ReversePaidFaceEdge negative) :
      src (edges e) = rows (reversePaidFaceSource negative arrive e) :=
    Fin.ext (congrArg Prod.fst (ends e))
  have rightEnds (e : ReversePaidFaceEdge negative) :
      dst (edges e) = cols (reversePaidFaceTarget negative e) :=
    Fin.ext (congrArg Prod.snd (ends e))
  let integrand (left : Fin base.val.leftVertices → Fin q) (right : Fin base.val.rightVertices → Fin q) :=
    (∏ e, F (left (src e)) (right (dst e)) ^ count e) *
      (∏ v, liftWeight v (left v))
  have splitL (old : V → Fin q) (pin : ReverseFaceVisit tail → Fin q) (v : V ⊕ ReverseFaceVisit tail) :
      chooseL (old,pin) (rows v) = Sum.elim old pin v := by
    change Sum.elim old pin (rows.symm (rows v)) = _
    rw [Equiv.symm_apply_apply]
  have splitR (column : ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative → Fin q)
      (v : ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative) :
      chooseR column (cols v) = column v := by
    change column (cols.symm (cols v)) = _
    rw [Equiv.symm_apply_apply]
  have readWeights (old : V → Fin q) (pin : ReverseFaceVisit tail → Fin q) :
      (∏ v, liftWeight v (chooseL (old,pin) v)) =
        ∏ v, weight v (old v) := by
    calc
      _ = ∏ v : V ⊕ ReverseFaceVisit tail, Sum.elim weight (fun _ _ => 1) v (Sum.elim old pin v) := by
        symm
        apply Fintype.prod_equiv rows
        intro v
        rw [splitL]
        change _ = Sum.elim weight (fun _ _ => 1) (rows.symm (rows v)) (Sum.elim old pin v)
        rw [Equiv.symm_apply_apply]
      _ = _ := by rw [Fintype.prod_sum_type]; simp
  simp only [weightedEdgeTableValue,Finset.prod_const_one,mul_one]
  change (∑ left, ∑ right, integrand left right) = _
  calc
    _ = ∑ pair, ∑ right, integrand (chooseL pair) right := by
      symm
      exact Fintype.sum_equiv chooseL _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold reversePaidFaceValue reversePaidFaceAt
      apply Finset.sum_congr rfl
      intro old _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro pin _
      calc
        _ = ∑ column, integrand (chooseL (old,pin)) (chooseR column) := by
          symm
          exact Fintype.sum_equiv chooseR _ _ (fun _ => rfl)
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro column _
          unfold integrand
          rw [readWeights]
          congr 1
          symm
          unfold reversePaidFaceProduct
          apply Fintype.prod_equiv edges
          intro e
          rw [leftEnds,rightEnds,edgeCount,splitL,splitR]

end SymPlGH.ProjectingSpider

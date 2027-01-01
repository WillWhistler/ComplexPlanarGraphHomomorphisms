module

public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Problem.Marked.MarkedLabelThroughTwoCarriers
public import SymPlGH.Problem.Marked.MarkedCutAction
public import SymPlGH.Problem.NeutralCodeMapBankAssociator

/-!
# Successive marked passages on occupied charts

The two actual stages sew along one ordered cut. The spectator
carriers each contribute the multiplier of their own placed wire.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Kronecker Classical BigOperators

private def appendAssocAssignment {A : Type} (a b c : ℕ) :
    (Fin (a + (b + c)) → A) ≃ (Fin ((a + b) + c) → A) where
  toFun x := x ∘ Fin.cast (Nat.add_assoc a b c)
  invFun x := x ∘ Fin.cast (Nat.add_assoc a b c).symm
  left_inv x := by funext i; rfl
  right_inv x := by funext i; rfl

private theorem chart_reindex
    {U V X Y U' V' X' Y' : Type} [Fintype U] [Fintype Y] [Fintype U'] [Fintype Y']
    (K : Matrix V U ℂ) (A : Matrix U X ℂ) (B : Matrix V Y ℂ) (M : Matrix Y X ℂ)
    (s : ℂ) (read : K * A = s • (B * M))
    (source : U' ≃ U) (target : V' ≃ V) (input : X' ≃ X) (output : Y' ≃ Y) :
    K.submatrix target source * A.submatrix source input =
      s • (B.submatrix target output * M.submatrix output input) := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, read]
  rfl

private theorem successiveCarrierPassage_asStages
    {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (L : Matrix (X × U) (U × X) ℂ) (R : Matrix (Y × U) (U × Y) ℂ) :
    (((1 : Matrix X X ℂ) ⊗ₖ R).submatrix (Equiv.prodAssoc X Y U) id) *
        ((L ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X U Y).symm
          (Equiv.prodAssoc U X Y).symm) = successiveCarrierPassage L R := by
  ext ⟨⟨x,y⟩,v⟩ ⟨u,a,b⟩
  rw [successiveCarrierPassage_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kronecker_apply, id_eq, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun h _ => mul_comm (R (y,v) (h,b)) (L (x,h) (u,a))

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {label : Fin a → Bool} {left : Fin b → Bool} {right : Fin c → Bool}
  {g : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent} {q : Fin c → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

private theorem table_firstCarrier_reindex
    (rightWire : MarkedRectangularOperator R right right q q)
    (first : MarkedRectangularOperator R (Fin.append label left) (Fin.append left label)
      (Fin.append g p) (Fin.append p g)) (embed : P.field.K →+* ℂ) :
    (placedLabelThroughFirstCarrier rightWire first).table.map embed =
      ((first.parallel rightWire).table.map embed).submatrix
        (appendAssocAssignment b a c) (appendAssocAssignment a b c) := by
  ext output input
  obtain ⟨⟨u,tail⟩,rfl⟩ := (Fin.appendEquiv b (a+c)).surjective output
  obtain ⟨⟨t,v⟩,rfl⟩ := (Fin.appendEquiv a c).surjective tail
  obtain ⟨⟨s,tail⟩,rfl⟩ := (Fin.appendEquiv a (b+c)).surjective input
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv b c).surjective tail
  change embed ((placedLabelThroughFirstCarrier rightWire first).table (Fin.append u (Fin.append t v))
      (Fin.append s (Fin.append x y))) =
    embed ((first.parallel rightWire).table (appendAssocAssignment b a c (Fin.append u (Fin.append t v)))
      (appendAssocAssignment a b c (Fin.append s (Fin.append x y))))
  change _ = embed ((first.parallel rightWire).table
    (Fin.append u (Fin.append t v) ∘ Fin.cast (Nat.add_assoc b a c))
    (Fin.append s (Fin.append x y) ∘ Fin.cast (Nat.add_assoc a b c)))
  rw [← Fin.append_assoc, ← Fin.append_assoc, table_parallel, placedLabelThroughFirstCarrier_table]

private theorem table_outputLeft_reindex {n : ℕ} {w : Fin n → Bool} {currents : Fin n → R.PortCurrent}
    (F : MarkedRectangularOperator R w (Fin.append left (Fin.append right label)) currents
      (Fin.append p (Fin.append q g))) (embed : P.field.K →+* ℂ) :
    F.associateOutputLeft.table.map embed =
      (F.table.map embed).submatrix (appendAssocAssignment b c a).symm id := by
  ext output input
  obtain ⟨⟨head,t⟩,rfl⟩ := (Fin.appendEquiv (b+c) a).surjective output
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv b c).surjective head
  change embed (F.associateOutputLeft.table (Fin.append (Fin.append u v) t) input) =
    embed (F.table (Fin.append (Fin.append u v) t ∘ Fin.cast (Nat.add_assoc b c a).symm) input)
  rw [table_associateOutputLeft, Fin.append_assoc]
  rfl

/-- Moving through both carriers reads the successive passage
at the product of the two passage and two spectator wire scales. -/
theorem table_map_placedLabelThroughTwoCarriers_onChart
    {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (leftWire : MarkedRectangularOperator R left left p p)
    (rightWire : MarkedRectangularOperator R right right q q)
    (first : MarkedRectangularOperator R (Fin.append label left) (Fin.append left label)
      (Fin.append g p) (Fin.append p g))
    (second : MarkedRectangularOperator R (Fin.append label right) (Fin.append right label)
      (Fin.append g q) (Fin.append q g))
    (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin a → Colour) U ℂ) (A : Matrix (Fin b → Colour) X ℂ)
    (B : Matrix (Fin c → Colour) Y ℂ)
    (L : Matrix (X × U) (U × X) ℂ) (M : Matrix (Y × U) (U × Y) ℂ)
    (x y l r : P.field.K)
    (readX : leftWire.table.map embed * A = embed x • (A * (1 : Matrix X X ℂ)))
    (readY : rightWire.table.map embed * B = embed y • (B * (1 : Matrix Y Y ℂ)))
    (readFirst : first.table.map embed * orderedProductChart H A =
      embed l • (orderedProductChart A H * L))
    (readSecond : second.table.map embed * orderedProductChart H B =
      embed r • (orderedProductChart B H * M)) :
    (placedLabelThroughTwoCarriers leftWire rightWire first second).table.map embed *
        orderedProductChart H (orderedProductChart A B) =
      embed ((x * r) * (l * y)) •
        (orderedProductChart (orderedProductChart A B) H * successiveCarrierPassage L M) := by
  have stepOne := table_map_parallel_onChart first rightWire embed
    (orderedProductChart H A) (orderedProductChart A H) B B L 1 l y readFirst readY
  have stepTwo := table_map_parallel_onChart leftWire second embed A A
    (orderedProductChart H B) (orderedProductChart B H) 1 M x r readX readSecond
  let K := L ⊗ₖ (1 : Matrix Y Y ℂ)
  let T := (1 : Matrix X X ℂ) ⊗ₖ M
  have firstRead := chart_reindex ((first.parallel rightWire).table.map embed)
    (orderedProductChart (orderedProductChart H A) B) (orderedProductChart (orderedProductChart A H) B)
    K (embed (l * y)) stepOne (appendAssocAssignment a b c) (appendAssocAssignment b a c)
    (Equiv.prodAssoc U X Y).symm (Equiv.prodAssoc X U Y).symm
  have secondRead := chart_reindex ((leftWire.parallel second).table.map embed)
    (orderedProductChart A (orderedProductChart H B)) (orderedProductChart A (orderedProductChart B H))
    T (embed (x * r)) stepTwo (Equiv.refl _) (appendAssocAssignment b c a).symm
    (Equiv.refl _) (Equiv.prodAssoc X Y U)
  change ((first.parallel rightWire).table.map embed).submatrix (appendAssocAssignment b a c)
      (appendAssocAssignment a b c) *
      (orderedProductChart (orderedProductChart H A) B).submatrix
        (fun u => u ∘ Fin.cast (Nat.add_assoc a b c)) (Equiv.prodAssoc U X Y).symm =
    embed (l * y) • ((orderedProductChart (orderedProductChart A H) B).submatrix
        (fun u => u ∘ Fin.cast (Nat.add_assoc b a c)) (Equiv.prodAssoc X U Y).symm *
      K.submatrix (Equiv.prodAssoc X U Y).symm (Equiv.prodAssoc U X Y).symm) at firstRead
  change ((leftWire.parallel second).table.map embed).submatrix (appendAssocAssignment b c a).symm id *
      orderedProductChart A (orderedProductChart H B) =
    embed (x * r) • ((orderedProductChart A (orderedProductChart B H)).submatrix
        (fun u => u ∘ Fin.cast (Nat.add_assoc b c a).symm) (Equiv.prodAssoc X Y U) *
      T.submatrix (Equiv.prodAssoc X Y U) id) at secondRead
  rw [← table_firstCarrier_reindex, orderedProductChart_assocRight, orderedProductChart_assocRight] at firstRead
  rw [← table_outputLeft_reindex, orderedProductChart_assocLeft] at secondRead
  have placed := table_map_series_onChart (placedLabelThroughFirstCarrier rightWire first)
    (leftWire.parallel second).associateOutputLeft embed _ _ _ _ _ (l * y) (x * r) firstRead secondRead
  change ((placedLabelThroughTwoCarriers leftWire rightWire first second).table.map embed *
    orderedProductChart H (orderedProductChart A B)) = _
  rw [← successiveCarrierPassage_asStages]
  exact placed

end SymPlGH.TwoSorted.MarkedRectangularOperator

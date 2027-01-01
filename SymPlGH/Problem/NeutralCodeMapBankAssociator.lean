module

public import SymPlGH.Problem.NeutralCodeMapBankParallel
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbePlacement

/-!
# Reassociate charts without changing a physical cut

A change of product parentheses leaves every port in place.
The logical matrix is read in the corresponding reindexed
chart, with exactly the same native table and multiplier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r a b c : ℕ} {I J K : Type}
local notation "Colour" => Fin l ⊕ Fin r

private theorem orderedProductChart_entry {n m : ℕ} {A B : Type}
    (U : Matrix (Fin n → Colour) A ℂ) (V : Matrix (Fin m → Colour) B ℂ)
    (x : Fin n → Colour) (y : Fin m → Colour) (i : A) (j : B) :
    orderedProductChart U V (Fin.append x y) (i,j) = U x i * V y j := by
  change (U ⊗ₖ V) ((Fin.appendEquiv n m).symm (Fin.appendEquiv n m (x,y))) (i,j) = _
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]

private theorem append_assoc_cast {T : Type} (x : Fin a → T) (y : Fin b → T) (z : Fin c → T) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

/-- Ordered product charts reassociate to the right. -/
theorem orderedProductChart_assocRight (A : Matrix (Fin a → Colour) I ℂ)
    (B : Matrix (Fin b → Colour) J ℂ) (C : Matrix (Fin c → Colour) K ℂ) :
    (orderedProductChart (orderedProductChart A B) C).submatrix
      (fun u => u ∘ Fin.cast (Nat.add_assoc a b c)) (Equiv.prodAssoc I J K).symm =
        orderedProductChart A (orderedProductChart B C) := by
  ext u ⟨i,j,k⟩
  obtain ⟨⟨x,rest⟩,rfl⟩ := (Fin.appendEquiv a (b+c)).surjective u
  obtain ⟨⟨y,z⟩,rfl⟩ := (Fin.appendEquiv b c).surjective rest
  change orderedProductChart (orderedProductChart A B) C
    ((Fin.append x (Fin.append y z)) ∘ Fin.cast (Nat.add_assoc a b c)) ((i,j),k) =
      orderedProductChart A (orderedProductChart B C) (Fin.append x (Fin.append y z)) (i,(j,k))
  rw [← Fin.append_assoc]
  simp only [orderedProductChart_entry,mul_assoc]

/-- Ordered product charts reassociate to the left. -/
theorem orderedProductChart_assocLeft (A : Matrix (Fin a → Colour) I ℂ)
    (B : Matrix (Fin b → Colour) J ℂ) (C : Matrix (Fin c → Colour) K ℂ) :
    (orderedProductChart A (orderedProductChart B C)).submatrix
      (fun u => u ∘ Fin.cast (Nat.add_assoc a b c).symm) (Equiv.prodAssoc I J K) =
        orderedProductChart (orderedProductChart A B) C := by
  ext u ⟨⟨i,j⟩,k⟩
  obtain ⟨⟨front,z⟩,rfl⟩ := (Fin.appendEquiv (a+b) c).surjective u
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv a b).surjective front
  change orderedProductChart A (orderedProductChart B C)
    ((Fin.append (Fin.append x y) z) ∘ Fin.cast (Nat.add_assoc a b c).symm) (i,(j,k)) =
      orderedProductChart (orderedProductChart A B) C (Fin.append (Fin.append x y) z) ((i,j),k)
  rw [append_assoc_cast]
  simp only [orderedProductChart_entry,mul_assoc]

namespace FramedProductData

private theorem neutralCodeMapBank_recastCuts {l r a b c d : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} (D : FramedProductData P R)
    {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {u' : Fin c → Bool} {v' : Fin d → Bool}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {A' : Matrix (Fin c → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin d → Fin l ⊕ Fin r) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ D.neutralCodeMapBank u v A B)
    (input : c = a) (output : d = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ D.neutralCodeMapBank u' v' A' B' := by
  obtain ⟨G,s,live,table⟩ := actual
  let H := recastNeutralCuts G input output uEq vEq rfl rfl
  refine ⟨H,s,live,?_⟩
  let read := D.presentation.field.complexEmbedding
  have h : H.table.map read =
      (G.table.map read).submatrix (fun pins => pins ∘ Fin.cast output.symm)
        (fun pins => pins ∘ Fin.cast input.symm) := by
    ext y x
    change read ((recastNeutralCuts G input output uEq vEq rfl rfl).table y x) =
      read (G.table (y ∘ Fin.cast output.symm) (x ∘ Fin.cast input.symm))
    rw [table_recastNeutralCuts]
  rw [h,table,← sourceChart,← targetChart]
  ext y x
  change (s • ((B*T*Aᴴ).submatrix (fun pins => pins ∘ Fin.cast output.symm)
    (fun pins => pins ∘ Fin.cast input.symm))) y x = _
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv _ _ _ target _,
    Matrix.submatrix_mul_equiv _ _ _ source _]

variable {l r n a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I J K E : Type} [Fintype I] [Fintype J] [Fintype K]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {word : Fin n → Bool}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ} {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ}
  {F : Matrix (Fin n → Fin l ⊕ Fin r) E ℂ}

/-- Reassociate three adjacent input intervals to the right,
with the same actual placed table. -/
theorem neutralCodeMapBank_assocInputRight [Fintype E] {T : Matrix E ((I×J)×K) ℂ}
    (actual : T ∈ D.neutralCodeMapBank (Fin.append (Fin.append u v) w) word
      (orderedProductChart (orderedProductChart A B) C) F) :
    T.submatrix id (Equiv.prodAssoc I J K).symm ∈
      D.neutralCodeMapBank (Fin.append u (Fin.append v w)) word (orderedProductChart A (orderedProductChart B C)) F :=
  D.neutralCodeMapBank_recastCuts actual (Nat.add_assoc a b c).symm rfl (append_assoc_cast u v w) rfl
    (Equiv.prodAssoc I J K).symm (Equiv.refl E) (orderedProductChart_assocRight A B C) rfl

/-- Reassociate three adjacent output intervals to the right. -/
theorem neutralCodeMapBank_assocOutputRight [Fintype E] {T : Matrix ((I×J)×K) E ℂ}
    (actual : T ∈ D.neutralCodeMapBank word (Fin.append (Fin.append u v) w)
      F (orderedProductChart (orderedProductChart A B) C)) :
    T.submatrix (Equiv.prodAssoc I J K).symm id ∈
      D.neutralCodeMapBank word (Fin.append u (Fin.append v w)) F
        (orderedProductChart A (orderedProductChart B C)) :=
  D.neutralCodeMapBank_recastCuts actual rfl (Nat.add_assoc a b c).symm rfl (append_assoc_cast u v w)
    (Equiv.refl E) (Equiv.prodAssoc I J K).symm rfl (orderedProductChart_assocRight A B C)

/-- Reassociate the same three intervals to the left at
both ends of a square placed operator. -/
theorem neutralCodeMapBank_assocBothLeft {T : Matrix (I×(J×K)) (I×(J×K)) ℂ}
    (actual : T ∈ D.neutralCodeMapBank (Fin.append u (Fin.append v w)) (Fin.append u (Fin.append v w))
      (orderedProductChart A (orderedProductChart B C)) (orderedProductChart A (orderedProductChart B C))) :
    T.submatrix (Equiv.prodAssoc I J K) (Equiv.prodAssoc I J K) ∈
      D.neutralCodeMapBank (Fin.append (Fin.append u v) w) (Fin.append (Fin.append u v) w)
        (orderedProductChart (orderedProductChart A B) C) (orderedProductChart (orderedProductChart A B) C) :=
  D.neutralCodeMapBank_recastCuts actual (Nat.add_assoc a b c) (Nat.add_assoc a b c)
    (Fin.append_assoc u v w).symm (Fin.append_assoc u v w).symm (Equiv.prodAssoc I J K) (Equiv.prodAssoc I J K)
    (orderedProductChart_assocLeft A B C) (orderedProductChart_assocLeft A B C)

end FramedProductData
end SymPlGH.TwoSorted

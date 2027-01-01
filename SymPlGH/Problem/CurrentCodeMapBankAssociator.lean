module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Util.SharedFacts

/-!
# Reassociate a supported marked cut

The chart columns change their parentheses. The ordered
physical sites and their currents retain the original positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Current" => R.PortCurrent

/-- A change of grouping of the two physical cuts, accompanied
by equivalences of their occupied chart coordinates. -/
theorem currentCodeMapBank_recastCuts {a b c d : ℕ}
    {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {u' : Fin c → Bool} {v' : Fin d → Bool}
    {p : Fin a → Current} {q : Fin b → Current}
    {p' : Fin c → Current} {q' : Fin d → Current}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {A' : Matrix (Fin c → Colour) I' ℂ} {B' : Matrix (Fin d → Colour) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ R.currentCodeMapBank u v p q A B)
    (input : c = a) (output : d = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (pEq : p ∘ Fin.cast input = p') (qEq : q ∘ Fin.cast output = q')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ R.currentCodeMapBank u' v' p' q' A' B' := by
  subst c d
  simp only [Fin.cast_refl, Function.comp_id] at uEq vEq pEq qEq sourceChart targetChart
  subst u' v' p' q'
  obtain ⟨G,g,live,table⟩ := actual
  refine ⟨G,g,live,?_⟩
  rw [table, ← sourceChart, ← targetChart, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ target _, Matrix.submatrix_mul_equiv _ _ _ source _]
  rfl

private alias append_assoc_cast := SymPlGH.Shared.append_append_comp_cast

variable {n a b c : ℕ} {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {word : Fin n → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin n → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {F : Matrix (Fin n → Fin l ⊕ Fin r) E ℂ}

/-- Reassociate the input map across three consecutive intervals. -/
theorem currentCodeMapBank_assocInputRight {T : Matrix E ((I×J)×K) ℂ}
    (actual : T ∈ R.currentCodeMapBank (Fin.append (Fin.append u v) w) word
      (Fin.append (Fin.append p q) s) t (orderedProductChart (orderedProductChart A B) C) F) :
    T.submatrix id (Equiv.prodAssoc I J K).symm ∈ R.currentCodeMapBank (Fin.append u (Fin.append v w)) word
      (Fin.append p (Fin.append q s)) t (orderedProductChart A (orderedProductChart B C)) F :=
  R.currentCodeMapBank_recastCuts actual (Nat.add_assoc a b c).symm rfl (append_assoc_cast u v w) rfl
    (append_assoc_cast p q s) rfl (Equiv.prodAssoc I J K).symm (Equiv.refl E)
    (orderedProductChart_assocRight A B C) rfl

/-- The matching reassociation at the output cut. -/
theorem currentCodeMapBank_assocOutputRight {T : Matrix ((I×J)×K) E ℂ}
    (actual : T ∈ R.currentCodeMapBank word (Fin.append (Fin.append u v) w) t
      (Fin.append (Fin.append p q) s) F (orderedProductChart (orderedProductChart A B) C)) :
    T.submatrix (Equiv.prodAssoc I J K).symm id ∈ R.currentCodeMapBank word (Fin.append u (Fin.append v w)) t
      (Fin.append p (Fin.append q s)) F (orderedProductChart A (orderedProductChart B C)) :=
  R.currentCodeMapBank_recastCuts actual rfl (Nat.add_assoc a b c).symm rfl (append_assoc_cast u v w)
    rfl (append_assoc_cast p q s) (Equiv.refl E) (Equiv.prodAssoc I J K).symm rfl
    (orderedProductChart_assocRight A B C)

/-- The inverse output reassociation, keeping the same currents. -/
theorem currentCodeMapBank_assocOutputLeft {T : Matrix (I×(J×K)) E ℂ}
    (actual : T ∈ R.currentCodeMapBank word (Fin.append u (Fin.append v w)) t
      (Fin.append p (Fin.append q s)) F (orderedProductChart A (orderedProductChart B C))) :
    T.submatrix (Equiv.prodAssoc I J K) id ∈ R.currentCodeMapBank word (Fin.append (Fin.append u v) w) t
      (Fin.append (Fin.append p q) s) F (orderedProductChart (orderedProductChart A B) C) :=
  R.currentCodeMapBank_recastCuts actual rfl (Nat.add_assoc a b c) rfl (Fin.append_assoc u v w).symm
    rfl (Fin.append_assoc p q s).symm (Equiv.refl E) (Equiv.prodAssoc I J K) rfl
    (orderedProductChart_assocLeft A B C)

omit [Fintype E] in
/-- Reassociate the same three intervals to the left at both cuts. -/
theorem currentCodeMapBank_assocBothLeft {T : Matrix (I×(J×K)) (I×(J×K)) ℂ}
    (actual : T ∈ R.currentCodeMapBank (Fin.append u (Fin.append v w)) (Fin.append u (Fin.append v w))
      (Fin.append p (Fin.append q s)) (Fin.append p (Fin.append q s))
      (orderedProductChart A (orderedProductChart B C)) (orderedProductChart A (orderedProductChart B C))) :
    T.submatrix (Equiv.prodAssoc I J K) (Equiv.prodAssoc I J K) ∈
      R.currentCodeMapBank (Fin.append (Fin.append u v) w) (Fin.append (Fin.append u v) w)
        (Fin.append (Fin.append p q) s) (Fin.append (Fin.append p q) s)
        (orderedProductChart (orderedProductChart A B) C) (orderedProductChart (orderedProductChart A B) C) :=
  R.currentCodeMapBank_recastCuts actual (Nat.add_assoc a b c) (Nat.add_assoc a b c)
    (Fin.append_assoc u v w).symm (Fin.append_assoc u v w).symm (Fin.append_assoc p q s).symm
    (Fin.append_assoc p q s).symm (Equiv.prodAssoc I J K) (Equiv.prodAssoc I J K)
    (orderedProductChart_assocLeft A B C) (orderedProductChart_assocLeft A B C)

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.TwoSorted.FramedProductData

@[inherit_doc ResiduePalette.currentCodeMapBank_recastCuts]
abbrev currentCodeMapBank_recastCuts {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R) {a b c d : ℕ}
    {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] :=
  @ResiduePalette.currentCodeMapBank_recastCuts l r D.presentation D.residuePalette a b c d I I' J J' _ _ _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_assocInputRight]
abbrev currentCodeMapBank_assocInputRight {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R) {n a b c : ℕ}
    {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E] :=
  @ResiduePalette.currentCodeMapBank_assocInputRight l r D.presentation D.residuePalette n a b c I J K E _ _ _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_assocOutputRight]
abbrev currentCodeMapBank_assocOutputRight {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R) {n a b c : ℕ}
    {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E] :=
  @ResiduePalette.currentCodeMapBank_assocOutputRight l r D.presentation D.residuePalette n a b c I J K E _ _ _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_assocOutputLeft]
abbrev currentCodeMapBank_assocOutputLeft {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R) {n a b c : ℕ}
    {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E] :=
  @ResiduePalette.currentCodeMapBank_assocOutputLeft l r D.presentation D.residuePalette n a b c I J K E _ _ _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_assocBothLeft]
abbrev currentCodeMapBank_assocBothLeft {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R) {a b c : ℕ}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] :=
  @ResiduePalette.currentCodeMapBank_assocBothLeft l r D.presentation D.residuePalette a b c I J K _ _ _

end SymPlGH.TwoSorted.FramedProductData

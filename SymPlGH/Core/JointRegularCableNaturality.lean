module

public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.Physical.PhysicalCableCopyOrderedPassage
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Core.HadamardClassIncidencePassage
public import SymPlGH.Core.OrderedCarrierMerge
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# The product of two regular cables on one carrier

The tensor product of the regular products uses interleaved inputs.
Commuting carrier blocks allow the corresponding interchange of the
two middle cables. A literal exchange has this property at every width.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V X : Type} [Fintype U] [Fintype V] [Fintype X] [DecidableEq X]

omit [Fintype U] [Fintype V] in
/-- Every ordered word of literal exchanges is itself literal exchange. -/
theorem orderedCablePassage_coordinateCodeExchange [DecidableEq U] (n : ℕ) :
    orderedCablePassage (coordinateCodeExchange (D := U) (X := X)) n = coordinateCodeExchange := by
  have product {k : ℕ} (a b : Fin k → U) :
      (List.ofFn (fun i => if a i = b i then (1 : Matrix X X ℂ) else 0)).prod =
        if a = b then 1 else 0 := by
    induction k with
    | zero => simp [Subsingleton.elim a b]
    | succ k ih =>
      have tail := ih (a ∘ Fin.succ) (b ∘ Fin.succ)
      simp only [Function.comp_apply] at tail
      rw [List.ofFn_succ,List.prod_cons,tail]
      have same : a = b ↔ a 0 = b 0 ∧ a ∘ Fin.succ = b ∘ Fin.succ := by
        refine ⟨fun h => h ▸ ⟨rfl,rfl⟩,fun ⟨first,rest⟩ => ?_⟩
        funext i
        exact Fin.cases first (fun j => congrFun rest j) i
      simp only [same]
      by_cases h : a 0 = b 0 <;> by_cases h' : a ∘ Fin.succ = b ∘ Fin.succ <;> simp [h,h']
  ext ⟨x,a⟩ ⟨b,y⟩
  change (List.ofFn (fun i => passageBlock (coordinateCodeExchange (D := U) (X := X)) (a i) (b i))).prod x y =
    passageBlock (coordinateCodeExchange (D := Fin n → U) (X := X)) a b x y
  simp only [coordinateCodeExchange_block,product]

section Carrier

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq U]

omit [Fintype V] [Fintype X] [Fintype Y] in
/-- Literal exchange stays literal on two adjacent carrier rails. -/
theorem successiveCarrierPassage_coordinateCodeExchange :
    successiveCarrierPassage (coordinateCodeExchange (D := U) (X := X))
      (coordinateCodeExchange (D := U) (X := Y)) = coordinateCodeExchange := by
  ext ⟨⟨x',y'⟩,a⟩ ⟨b,x,y⟩
  rw [successiveCarrierPassage_apply]
  by_cases hx : x' = x <;> by_cases hy : y' = y <;>
    simp [coordinateCodeExchange,Matrix.one_apply,hx,hy,mul_ite]

end Carrier

end SymPlGH.CopyPartition

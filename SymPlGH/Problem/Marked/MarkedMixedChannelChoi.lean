module

public import SymPlGH.Problem.Marked.MarkedChannelFamily
public import SymPlGH.Problem.Marked.MarkedMixedChannelRotation
public import SymPlGH.Problem.SupportedCodePair

/-!
# The placed Choi operator of a mixed-code Gram

Two real supported charts give an ordered product inclusion for
the Gram. Its rotated cut uses the doubled source chart and the
doubled target chart, with the native graph unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical BigOperators

variable {C I J : Type}

/-- Read two independent ordinary sites on the original ordered
boundary, using its first and second port respectively. -/
def adjacentCodeInclusion (left : Matrix (Fin 1 → C) I ℂ) (right : Matrix (Fin 1 → C) J ℂ) :
    Matrix (Fin 2 → C) (I × J) ℂ :=
  supportPairInclusion (left.submatrix (Equiv.funUnique (Fin 1) C).symm id)
    (right.submatrix (Equiv.funUnique (Fin 1) C).symm id)

theorem adjacentCodeInclusion_apply
    (left : Matrix (Fin 1 → C) I ℂ) (right : Matrix (Fin 1 → C) J ℂ)
    (a b : C) (x : I) (y : J) :
    adjacentCodeInclusion left right ![a,b] (x,y) = left (fun _ => a) x * right (fun _ => b) y := rfl

theorem bentCodeInclusion_apply
    {X : Type} (chart : Matrix (Fin 1 → C) X ℂ)
    (real : ∀ pins x, star (chart pins x) = chart pins x)
    (a b : C) (x y : X) :
    bentCupInclusion chart ![a,b] (x,y) = chart (fun _ => a) x * chart (fun _ => b) y := by
  have pins : ![a,b] = Fin.append (fun _ : Fin 1 => a) ((fun _ : Fin 1 => b) ∘ Fin.rev) := by
    funext k
    fin_cases k <;> rfl
  rw [pins,bentCupInclusion_apply,real]

theorem codeSandwich_apply
    [Fintype I] [Fintype J]
    (left : Matrix (Fin 2 → C) I ℂ) (right : Matrix (Fin 2 → C) J ℂ)
    (A : Matrix J I ℂ) (out inp : Fin 2 → C) :
    (right * A * leftᴴ) out inp =
      ∑ p : I × J, right out p.2 * A p.2 p.1 * star (left inp p.1) := by
  simp only [Matrix.mul_apply,Finset.sum_mul,Fintype.sum_prod_type,Matrix.conjTranspose_apply]

def adjacentChoiIndices (I J : Type) : ((I × I) × (J × J)) ≃ ((I × J) × (I × J)) where
  toFun p := ((p.1.2,p.2.2),(p.1.1,p.2.1))
  invFun p := ((p.2.1,p.1.1),(p.2.2,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype J]
theorem rotatedAdjacentCode_read
    (left : Matrix (Fin 1 → C) I ℂ) (right : Matrix (Fin 1 → C) J ℂ)
    (realLeft : ∀ pins x, star (left pins x) = left pins x)
    (realRight : ∀ pins y, star (right pins y) = right pins y)
    (A : Matrix (I × J) (I × J) ℂ) (a b c d : C) :
    (bentCupInclusion right * adjacentChoiOperator A * (bentCupInclusion left)ᴴ) ![a,b] ![c,d] =
      (adjacentCodeInclusion left right * A * (adjacentCodeInclusion left right)ᴴ) ![c,a] ![d,b] := by
  rw [codeSandwich_apply,codeSandwich_apply]
  apply Fintype.sum_equiv (adjacentChoiIndices I J)
  rintro ⟨⟨i,k⟩,⟨j,m⟩⟩
  simp only [adjacentChoiIndices,Equiv.coe_fn_mk,adjacentChoiOperator,Matrix.of_apply,
    bentCodeInclusion_apply _ realLeft,bentCodeInclusion_apply _ realRight,
    adjacentCodeInclusion_apply,star_mul,realLeft,realRight]
  ring


namespace FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {s t : Bool}

local notation "sitePair[" a "," b "]" => MarkedRectangularOperator.mixedChannelWord a b
local notation "doubled[" a "]" => MarkedRectangularOperator.neutralChannelWord a

/-- The rotated mixed Gram belongs to the same selected native
bank at its typed source and target channel words. -/
theorem adjacentChoiOperator_mem_neutralCodeMapBank
    (left : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ) (right : Matrix (Fin 1 → Fin l ⊕ Fin r) J ℂ)
    (realLeft : ∀ pins x, star (left pins x) = left pins x)
    (realRight : ∀ pins y, star (right pins y) = right pins y)
    {A : Matrix (I × J) (I × J) ℂ}
    (actual : A ∈ D.neutralCodeMapBank sitePair[s,t] sitePair[s,t]
      (adjacentCodeInclusion left right) (adjacentCodeInclusion left right)) :
    adjacentChoiOperator A ∈ D.neutralCodeMapBank doubled[s] doubled[t]
      (bentCupInclusion left) (bentCupInclusion right) := by
  obtain ⟨G,scale,live,entry⟩ := actual
  refine ⟨G.rotateNeutralMixedChannel,scale,live,?_⟩
  ext x y
  have layout (p : Fin 2 → Fin l ⊕ Fin r) : p = ![p 0,p 1] := by
    funext i
    fin_cases i <;> rfl
  let a := x 0
  let b := x 1
  let c := y 0
  let d := y 1
  have outPins : x = ![a,b] := layout x
  have inPins : y = ![c,d] := layout y
  rw [outPins,inPins,Matrix.map_apply,G.table_rotateNeutralMixedChannel,Matrix.smul_apply,
    rotatedAdjacentCode_read left right realLeft realRight]
  exact congrFun (congrFun entry ![c,a]) ![d,b]

end FramedProductData
end SymPlGH.TwoSorted

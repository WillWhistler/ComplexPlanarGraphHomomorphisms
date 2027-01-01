module

public import SymPlGH.Problem.TwoSorted.TwoSortedShoreTypedSignature

/-!
# Open signature with explicit shore restrictions

At a legal assignment the oriented edge table agrees with the symmetric
extension of the block. If every private vertex touches an edge, all
wrong-shore assignments have zero weight even before a vertex restriction
is included.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom

noncomputable section

variable {L R F : Type} [CommSemiring F]

/-- The shore of a colour of `L ⊕ R`. -/
def sumColourShore : L ⊕ R → Bool
  | .inl _ => false
  | .inr _ => true

/-- The symmetric extension reads the rectangular table on either
orientation of a physical edge. -/
def symmetricShoreTable (A : Matrix L R F) : Matrix (L ⊕ R) (L ⊕ R) F :=
  forwardShoreTable A + (forwardShoreTable A).transpose

namespace ShoreTyped

variable {I E : Type} {G : TwoTerminal I E} {a b : Bool}

variable [Fintype I] [Fintype E] [Fintype L] [Fintype R]

/-- Pin the exposed colours. Each private vertex contributes its field
on its declared shore, and each edge reads the symmetric block. -/
def privateMarkedPhysicalSum (g : ShoreTyped G a b) (A : Matrix L R F)
    (w : I → L ⊕ R → F) (u v : L ⊕ R) : F := by
  classical
  exact ∑ η : I → L ⊕ R,
    (∏ i, if sumColourShore (η i) = g.side (.inr i) then w i (η i) else 0) *
      ∏ e, symmetricShoreTable A
        (TwoTerminal.extend u v η (G.src e)) (TwoTerminal.extend u v η (G.dst e))

variable {J D : Type} [Fintype J] [Fintype D] {H : TwoTerminal J D}

open TwoTerminal in
/-- Parallel gadgets sum their private colours independently. -/
theorem privateMarkedPhysicalSum_parallel (g : ShoreTyped G a b) (h : ShoreTyped H a b)
    (A : Matrix L R F) (first : I → L ⊕ R → F) (second : J → L ⊕ R → F)
    (u v : L ⊕ R) :
    (g.parallel h).privateMarkedPhysicalSum A (Sum.elim first second) u v =
      g.privateMarkedPhysicalSum A first u v * h.privateMarkedPhysicalSum A second u v := by
  classical
  unfold privateMarkedPhysicalSum
  rw [sum_colorings_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro right _
  simp only [Fintype.prod_sum_type, TwoTerminal.parallel,
    Sum.elim_inl, Sum.elim_inr, extend_parallelLeft, extend_parallelRight,
    ShoreTyped.parallel, parallelSide]
  ac_rfl


end ShoreTyped
end
end SymPlGH.TwoSorted

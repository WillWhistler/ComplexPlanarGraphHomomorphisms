module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Core.OrderedCodePassageSquares

/-!
# Natural return through the three fixed code words
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V A B C H : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

local notation "Power[" f "," n "]" => ((orderedCablePassage (f)ᴴ n)ᴴ)

omit [DecidableEq U] [DecidableEq V] in
/-- Relabeling the independent carrier retains every coefficient
of a natural rectangular operation. -/
theorem MatrixPassNatural.reindexCarrier {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {p : Matrix (X × U) (U × X) ℂ} {q : Matrix (X × V) (V × X) ℂ} {h : Matrix V U ℂ}
    (read : MatrixPassNatural p q h) (labels : Y ≃ X) :
    MatrixPassNatural (reindexCarrierPassage labels p) (reindexCarrierPassage labels q) h := by
  rw [matrixPassNatural_iff_block] at read ⊢
  intro i j
  ext x y
  have before := congrFun (congrFun (read i j) (labels x)) (labels y)
  simp only [Matrix.sum_apply,Matrix.smul_apply] at before ⊢
  exact before

variable {p : Matrix (A × U) (U × A) ℂ} {q : Matrix (B × U) (U × B) ℂ} {s : Matrix (C × U) (U × C) ℂ}
  {p' : Matrix (A × V) (V × A) ℂ} {q' : Matrix (B × V) (V × B) ℂ} {s' : Matrix (C × V) (V × C) ℂ}
  (a b c : ℕ)

local notation "Pass" => (successiveCarrierPassage (Power[p,a]) (successiveCarrierPassage (Power[q,b]) (Power[s,c])))

end SymPlGH.CopyPartition

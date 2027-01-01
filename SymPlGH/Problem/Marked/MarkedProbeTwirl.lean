module

public import SymPlGH.Problem.Marked.MarkedRectangularPartialTrace
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Native placement of an exterior probe twirl

Place the probe and the source beside one another. Pass the
probe to the opposite exterior interval, use its genuine
mate, and close only the probe on that side of the host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r

private theorem appendZero {n m : ℕ} :
    Fin.append (fun _ : Fin n => (0 : R.PortCurrent)) (fun _ : Fin m => 0) = fun _ => 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private def transportCurrents {n m : ℕ} {u : Fin n → Bool} {v : Fin m → Bool}
    {p p' : Fin n → R.PortCurrent} {q q' : Fin m → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (source : p = p') (target : q = q') :
    MarkedRectangularOperator R u v p' q' := by
  subst p' q'
  exact G

private theorem table_transportCurrents {n m : ℕ} {u : Fin n → Bool} {v : Fin m → Bool}
    {p p' : Fin n → R.PortCurrent} {q q' : Fin m → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (source : p = p') (target : q = q') :
    (transportCurrents G source target).table = G.table := by
  subst p' q'
  rfl

/-- The complete input tensor of the twirl reads the probe and
host separately in their successive physical port intervals. -/
def probeAndHostTable {K : Type} [Field K]
    (A : Matrix (Fin b → Colour) (Fin b → Colour) K) (B : Matrix (Fin a → Colour) (Fin a → Colour) K) :
    Matrix (Fin (b+a) → Colour) (Fin (b+a) → Colour) K :=
  (A ⊗ₖ B).submatrix (Fin.appendEquiv b a).symm (Fin.appendEquiv b a).symm

/-- The planar closure computes the exterior partial trace of
the sandwiched probe-and-host operator. The mate uses exact
conjugate edge and mark labels in the original presentation. -/
theorem exists_neutralProbeTwirl
    (G : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0))
    (I : MarkedRectangularOperator R probe probe (fun _ => 0) (fun _ => 0))
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) (fun _ => 0) (fun _ => 0))
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x))) :
    ∃ T : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0),
      ∀ y x, embed (T.table y x) = ∑ z : Fin b → Colour,
        ((L.table.map embed) * probeAndHostTable (I.table.map embed) (G.table.map embed) * (L.table.map embed)ᴴ)
          (Fin.append y z) (Fin.append x z) := by
  let B : MarkedRectangularOperator R (Fin.append probe host) (Fin.append probe host)
      (fun _ => 0) (fun _ => 0) := transportCurrents (I.parallel G) appendZero appendZero
  have table : B.table = (I.parallel G).table :=
    table_transportCurrents (I.parallel G) appendZero appendZero
  have hB : B.table.map embed = probeAndHostTable (I.table.map embed) (G.table.map embed) := by
    ext y x
    obtain ⟨⟨probeY,hostY⟩,rfl⟩ := (Fin.appendEquiv b a).surjective y
    obtain ⟨⟨probeX,hostX⟩,rfl⟩ := (Fin.appendEquiv b a).surjective x
    change embed (B.table (Fin.append probeY hostY) (Fin.append probeX hostX)) = _
    rw [table,table_parallel,map_mul]
    change _ = (I.table.map embed ⊗ₖ G.table.map embed)
      ((Fin.appendEquiv b a).symm ((Fin.appendEquiv b a) (probeY,hostY)))
      ((Fin.appendEquiv b a).symm ((Fin.appendEquiv b a) (probeX,hostX)))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.kronecker_apply]
    rfl
  let Q := ((L.adjoint mirror).series B).series L
  have value : Q.table.map embed = (L.table.map embed) *
      probeAndHostTable (I.table.map embed) (G.table.map embed) * (L.table.map embed)ᴴ := by
    unfold Q
    rw [table_map_series,table_map_series,hB,table_map_adjoint _ _ _ edge left right,Matrix.mul_assoc]
  obtain ⟨T,trace⟩ := Q.exists_neutralTraceLastWord probe
  refine ⟨T,fun y x => ?_⟩
  rw [trace,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact congrFun (congrFun value (Fin.append y z)) (Fin.append x z)

end SymPlGH.TwoSorted.MarkedRectangularOperator

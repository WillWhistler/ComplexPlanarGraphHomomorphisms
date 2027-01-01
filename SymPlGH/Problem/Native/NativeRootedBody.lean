module

public import SymPlGH.Problem.Native.NativeBodyWordGrouping

/-!
# Paid expansions preserve the marked input column

An occupied scalar column has a definite root coordinate. Bracket
changes read that same coordinate, while sequential and parallel
maps preserve it in the original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I]

local notation "Port" => NativeBodyPort R embed I
local notation "Colour" => Fin l ⊕ Fin r

/-- The final empty word contributes its genuine unitor. -/
def Reindex.rightUnit (A : Port) : Reindex (A.tensor (empty : Port)) A := by
  let chart : (A.tensor (empty : Port)).cut.OrderedReindex A.cut := {
    arity := rfl
    labels := (Equiv.prodUnique A.Index Unit).symm
    shore := by
      change Fin.append A.shores (Fin.elim0 : Fin 0 → Bool) ∘ Fin.cast _ = A.shores
      rw [Fin.append_elim0]
      rfl
    currents := by
      change Fin.append A.currents (0 : Fin 0 → R.PortCurrent) ∘ Fin.cast _ = A.currents
      rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _,Fin.append_elim0]
      rfl
    gauge := mul_one _
    chart := by
      ext pins x
      change orderedProductChart A.cut.chart emptyPacketChart (pins ∘ Fin.cast rfl) (x,()) = A.cut.chart pins x
      have placed : pins ∘ Fin.cast rfl = Fin.append pins (Fin.elim0 : Fin 0 → Colour) := by
        rw [Fin.append_elim0]
      rw [placed]
      change (A.cut.chart ⊗ₖ emptyPacketChart)
        ((Fin.appendEquiv A.arity 0).symm ((Fin.appendEquiv A.arity 0) (pins,Fin.elim0))) (x,()) = _
      rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
      simp only [emptyPacketChart,Matrix.of_apply,mul_one] }
  refine ⟨chart,?_⟩
  intro side
  ext ⟨i,x⟩ ⟨y,j⟩
  change A.inverse side (i,x) (y,j) = (passageBlock (A.inverse side) x y * (1 : Matrix I I ℂ)) i j
  rw [Matrix.mul_one]
  rfl

/-- The exact signed cut and the occupied coordinate that carries
its marked vacuum. -/
structure Rooted where
  port : NativeBodyPort R embed I
  root : port.Index

namespace Rooted

local notation "Carrier" => Rooted (R := R) (embed := embed) (I := I)

/-- The empty signed cut has its unique scalar coordinate. -/
def unit : Carrier := ⟨NativeBodyPort.empty,()⟩

/-- Physical juxtaposition retains both occupied vacuum coordinates. -/
def tensor (A B : Carrier) : Carrier := ⟨A.port.tensor B.port,(A.root,B.root)⟩

/-- A paid map sends the original vacuum column to the original
vacuum column of its output. -/
structure Paid (A B : Carrier) where
  map : A.port.Paid B.port
  vacuum : map.matrix.col A.root = Pi.single B.root 1

namespace Paid

/-- Keep the original paid identity on the marked cut. -/
def identity (A : Carrier) : Paid A A := by
  refine ⟨NativeBodyPort.Paid.identity A.port,?_⟩
  funext x
  change (1 : Matrix A.port.Index A.port.Index ℂ) x A.root = (Pi.single A.root 1 : A.port.Index → ℂ) x
  rw [Matrix.one_apply,Pi.single_apply]

/-- Compose two paid maps on their shared marked coordinates. -/
def series {A B C : Carrier} (F : Paid A B) (G : Paid B C) : Paid A C := by
  refine ⟨F.map.series G.map,?_⟩
  change (G.map.matrix * F.map.matrix).col A.root = _
  rw [Matrix.col_mul_eq_mulVec_col,F.vacuum,Matrix.mulVec_single_one]
  exact G.vacuum

/-- Place two original paid maps in the given order. -/
def tensor {A B C D : Carrier} (F : Paid A B) (G : Paid C D) :
    Paid (A.tensor C) (B.tensor D) := by
  refine ⟨F.map.tensor G.map,?_⟩
  funext ⟨x,y⟩
  change F.map.matrix x A.root * G.map.matrix y C.root =
      (Pi.single (B.root, D.root) 1 : B.port.Index × D.port.Index → ℂ) (x, y)
  have front := congrFun F.vacuum x
  have back := congrFun G.vacuum y
  change F.map.matrix x A.root = _ at front
  change G.map.matrix y C.root = _ at back
  rw [front,back]
  by_cases a : x = B.root <;> by_cases b : y = D.root <;> simp [a,b]

/-- A change of grouping uses the exact old unit or permutation and
the original occupied projector. -/
def ofReindex {A B : Carrier} (same : Reindex A.port B.port)
    (roots : same.chart.labels B.root = A.root) : Paid A B := by
  refine ⟨(NativeBodyPort.Paid.identity A.port).outputAlong same,?_⟩
  funext x
  change (1 : Matrix A.port.Index A.port.Index ℂ) (same.chart.labels x) A.root =
      (Pi.single B.root 1 : B.port.Index → ℂ) x
  simp only [Matrix.one_apply,← roots,same.chart.labels.injective.eq_iff,Pi.single_apply]

end Paid

/-- Reassociating three factors keeps their original ordered roots. -/
def assoc (A B C : Carrier) : Paid ((A.tensor B).tensor C) (A.tensor (B.tensor C)) :=
  Paid.ofReindex (Reindex.assocRight A.port B.port C.port) rfl

/-- Move the brackets back to the original pair. -/
def assocInv (A B C : Carrier) : Paid (A.tensor (B.tensor C)) ((A.tensor B).tensor C) :=
  Paid.ofReindex (Reindex.assocRight A.port B.port C.port).symm rfl

/-- Discard the leading unit. -/
def leftUnit (A : Carrier) : Paid (unit.tensor A) A :=
  Paid.ofReindex (Reindex.leftUnit A.port) rfl

/-- Restore the leading unit with the same original root. -/
def leftUnitInv (A : Carrier) : Paid A (unit.tensor A) :=
  Paid.ofReindex (Reindex.leftUnit A.port).symm rfl

/-- Discard the ending unit. -/
def rightUnit (A : Carrier) : Paid (A.tensor unit) A :=
  Paid.ofReindex (Reindex.rightUnit A.port) rfl

/-- Restore the ending unit with the same original root. -/
def rightUnitInv (A : Carrier) : Paid A (A.tensor unit) :=
  Paid.ofReindex (Reindex.rightUnit A.port).symm rfl

end Rooted
end SymPlGH.TwoSorted.NativeBodyPort

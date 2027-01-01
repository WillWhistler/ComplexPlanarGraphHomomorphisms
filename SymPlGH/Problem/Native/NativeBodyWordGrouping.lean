module

public import SymPlGH.Problem.Native.NativeBodyWordAssociation
public import SymPlGH.Problem.NativePacket.NativePacketOrderedReindex

/-!
# Group the old contour without changing any signed port

The append comparison is the order-preserving regrouping of the
original chart. Both carrier matrices use its same permutation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I]

local notation "Port" => NativeBodyPort R embed I
local notation "Colour" => Fin l ⊕ Fin r

/-- A change of brackets keeps the actual signed chart and
renumbers both of its probe passages with the same equivalence. -/
structure Reindex (A B : Port) where
  chart : A.cut.OrderedReindex B.cut
  inverse : ∀ side, B.inverse side = reindexMatrixPassage chart.labels (A.inverse side)

namespace Reindex

/-- Both sides read the original port. -/
def refl (A : Port) : Reindex A A :=
  ⟨NativePacketCut.OrderedReindex.refl A.cut,fun _ => rfl⟩

/-- Compose two consecutive changes of coordinates, retaining
the same original fine word and chart gauge. -/
def trans {A B C : Port} (first : Reindex A B) (last : Reindex B C) : Reindex A C := by
  let f := first.chart
  let g := last.chart
  let chart : A.cut.OrderedReindex C.cut := {
    arity := g.arity.trans f.arity
    labels := g.labels.trans f.labels
    shore := by
      funext i
      exact (congrFun f.shore (Fin.cast g.arity i)).trans (congrFun g.shore i)
    currents := by
      funext i
      exact (congrFun f.currents (Fin.cast g.arity i)).trans (congrFun g.currents i)
    gauge := f.gauge.trans g.gauge
    chart := by
      rw [← g.chart,← f.chart,Matrix.submatrix_submatrix]
      ext pins x
      change A.cut.chart (pins ∘ Fin.cast (g.arity.trans f.arity).symm) (f.labels (g.labels x)) =
        A.cut.chart ((pins ∘ Fin.cast g.arity.symm) ∘ Fin.cast f.arity.symm) (f.labels (g.labels x))
      congr 1 }
  refine ⟨chart,?_⟩
  intro side
  rw [last.inverse,first.inverse]
  rfl

/-- Read the same marked interval from its other grouping. -/
def symm {A B : Port} (r : Reindex A B) : Reindex B A := by
  let f := r.chart
  let chart : B.cut.OrderedReindex A.cut := {
    arity := f.arity.symm
    labels := f.labels.symm
    shore := by
      funext i
      have h := congrFun f.shore (Fin.cast f.arity.symm i)
      change A.shores (Fin.cast f.arity (Fin.cast f.arity.symm i)) = B.shores (Fin.cast f.arity.symm i) at h
      rw [Fin.cast_cast,Fin.cast_eq_self] at h
      exact h.symm
    currents := by
      funext i
      have h := congrFun f.currents (Fin.cast f.arity.symm i)
      change A.currents (Fin.cast f.arity (Fin.cast f.arity.symm i)) = B.currents (Fin.cast f.arity.symm i) at h
      rw [Fin.cast_cast,Fin.cast_eq_self] at h
      exact h.symm
    gauge := f.gauge.symm
    chart := by
      rw [← f.chart,Matrix.submatrix_submatrix]
      ext pins x
      change A.cut.chart ((pins ∘ Fin.cast f.arity) ∘ Fin.cast f.arity.symm) (f.labels (f.labels.symm x)) =
        A.cut.chart pins x
      rw [Equiv.apply_symm_apply]
      congr 1 }
  refine ⟨chart,?_⟩
  intro side
  rw [r.inverse]
  ext ⟨i,x⟩ ⟨y,j⟩
  change A.inverse side (i,x) (y,j) =
    A.inverse side (i,f.labels (f.labels.symm x)) (f.labels (f.labels.symm y),j)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- The two neighboring reindexings keep their tensor order. -/
def tensor {A B C D : Port} (left : Reindex A B) (right : Reindex C D) : Reindex (A.tensor C) (B.tensor D) := by
  refine ⟨left.chart.tensor right.chart,?_⟩
  intro side
  change successiveCablePassage (B.inverse side) (D.inverse side) = _
  rw [left.inverse,right.inverse]
  rfl

/-- Regroup three consecutive old packets with no placed change. -/
def assocRight (A B C : Port) : Reindex ((A.tensor B).tensor C) (A.tensor (B.tensor C)) := by
  let chart : ((A.tensor B).tensor C).cut.OrderedReindex (A.tensor (B.tensor C)).cut := {
    arity := (Nat.add_assoc A.arity B.arity C.arity).symm
    labels := (Equiv.prodAssoc A.Index B.Index C.Index).symm
    shore := by
      change Fin.append (Fin.append A.shores B.shores) C.shores ∘ Fin.cast _ =
        Fin.append A.shores (Fin.append B.shores C.shores)
      rw [Fin.append_assoc]
      rfl
    currents := by
      change Fin.append (Fin.append A.currents B.currents) C.currents ∘ Fin.cast _ =
        Fin.append A.currents (Fin.append B.currents C.currents)
      rw [Fin.append_assoc]
      rfl
    gauge := mul_assoc _ _ _
    chart := orderedProductChart_assocRight A.cut.chart B.cut.chart C.cut.chart }
  exact ⟨chart,fun side => (inverse_associateRight A B C side).symm⟩

/-- Discard an empty initial factor, keeping every original port
and the already paid ordered rectangle. -/
def leftUnit (A : Port) : Reindex ((empty : Port).tensor A) A := by
  let chart : ((empty : Port).tensor A).cut.OrderedReindex A.cut := {
    arity := (Nat.zero_add A.arity).symm
    labels := (Equiv.uniqueProd A.Index Unit).symm
    shore := by
      change Fin.append (Fin.elim0 : Fin 0 → Bool) A.shores ∘ Fin.cast _ = A.shores
      rw [Fin.elim0_append]
      rfl
    currents := by
      change Fin.append (0 : Fin 0 → R.PortCurrent) A.currents ∘ Fin.cast _ = A.currents
      rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _, Fin.elim0_append]
      rfl
    gauge := one_mul _
    chart := by
      ext pins x
      change orderedProductChart emptyPacketChart A.cut.chart (pins ∘ Fin.cast (Nat.zero_add A.arity)) ((),x) =
        A.cut.chart pins x
      have aligned : pins ∘ Fin.cast (Nat.zero_add A.arity) = Fin.append (Fin.elim0 : Fin 0 → Colour) pins := by
        rw [Fin.elim0_append]
      rw [aligned]
      change (emptyPacketChart ⊗ₖ A.cut.chart)
        ((Fin.appendEquiv 0 A.arity).symm ((Fin.appendEquiv 0 A.arity) (Fin.elim0,pins))) ((),x) = _
      rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
      simp only [emptyPacketChart,Matrix.of_apply,one_mul] }
  refine ⟨chart,?_⟩
  intro side
  ext ⟨i,x⟩ ⟨y,j⟩
  change A.inverse side (i,x) (y,j) = ((1 : Matrix I I ℂ) * passageBlock (A.inverse side) x y) i j
  rw [Matrix.one_mul]
  rfl

end Reindex

namespace Paid

/-- Retype the output chart and both of its passage squares. -/
def outputAlong {A B S : Port} (F : S.Paid A) (r : Reindex A B) : S.Paid B where
  matrix := F.matrix.submatrix r.chart.labels id
  payment := r.chart.output F.payment
  natural side := by
    rw [r.inverse]
    exact (F.natural side).reindex (Equiv.refl S.Index) r.chart.labels

/-- Transporting along the output keeps the payment scale. -/
@[simp] theorem outputAlong_scale {A B S : Port} (F : S.Paid A) (r : Reindex A B) :
    (F.outputAlong r).payment.scale = F.payment.scale := rfl

end Paid

/-- Group two successive pieces of the actual numbered contour.
This changes only the parentheses and removes the empty factor
between the two pieces. -/
def wordAppend {A : Type} (port : A → Port) (back : List A) :
    (front : List A) → Reindex ((word port front).tensor (word port back)) (word port (front ++ back))
  | [] => Reindex.leftUnit (word port back)
  | a :: rest => (Reindex.assocRight (port a) (word port rest) (word port back)).trans
      ((Reindex.refl (port a)).tensor (wordAppend port back rest))

end SymPlGH.TwoSorted.NativeBodyPort

module

public import SymPlGH.Problem.NativePacket.NativePacketInputAssociation

/-!
# Change the enumeration of a paid occupied chart

The fine ports are the same ordered interval. A new index type
only enumerates that same chart. Its shore labels, currents and
chart gauge give exactly the same marked linear operation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {X Y Z W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  (A : NativePacketCut R emb u p X) (B : NativePacketCut R emb v q Y)
  (C : NativePacketCut R emb w s Z) (D : NativePacketCut R emb z t W)

local notation "Colour" => Fin l ⊕ Fin r

/-- The new chart renumbers the existing occupied vectors on
the same ordered ports. -/
structure OrderedReindex where
  arity : b = a
  labels : Y ≃ X
  shore : u ∘ Fin.cast arity = v
  currents : p ∘ Fin.cast arity = q
  gauge : A.gauge = B.gauge
  chart : A.chart.submatrix (fun pins => pins ∘ Fin.cast arity.symm) labels = B.chart

namespace OrderedReindex

variable {A B C D}

/-- The charts of a paid input can be renumbered without a
new graph operation. -/
def input (tag : A.OrderedReindex B) {f : Matrix Z X ℂ} (F : A.PaidMap C f) :
    B.PaidMap C (f.submatrix id tag.labels) where
  placed := F.placed.reindexInput tag.arity tag.shore tag.currents
  scale := F.scale
  read := by
    let columns := fun pins : Fin b → Colour => pins ∘ Fin.cast tag.arity.symm
    let e := tag.labels
    have literal : (F.placed.reindexInput tag.arity tag.shore tag.currents).table.map emb =
        (F.placed.table.map emb).submatrix id columns := by
      ext y x
      exact congrArg emb (F.placed.table_reindexInput tag.arity tag.shore tag.currents y x)
    have ratio : A.multiplier C F.scale = B.multiplier C F.scale := by rw [multiplier,multiplier,tag.gauge]
    rw [literal,F.read,ratio]
    have read : (C.chart * f * A.chartᴴ).submatrix id columns = C.chart * (f.submatrix id e) * B.chartᴴ := by
      rw [← Matrix.submatrix_mul_equiv (C.chart * f) A.chartᴴ id e columns,
        ← Matrix.conjTranspose_submatrix,tag.chart,
        Matrix.submatrix_mul _ _ id id e Function.bijective_id,Matrix.submatrix_id_id]
    exact congrArg (B.multiplier C F.scale • ·) read

/-- Renumber the original output chart while keeping the same
literal placed rectangle and its field payment. -/
def output (tag : A.OrderedReindex B) {f : Matrix X Z ℂ} (F : C.PaidMap A f) :
    C.PaidMap B (f.submatrix tag.labels id) where
  placed := (F.placed.castOutputArity tag.arity).castOutputWord tag.shore tag.currents
  scale := F.scale
  read := by
    let rows := fun pins : Fin b → Colour => pins ∘ Fin.cast tag.arity.symm
    let e := tag.labels
    have literal : ((F.placed.castOutputArity tag.arity).castOutputWord tag.shore tag.currents).table.map emb =
        (F.placed.table.map emb).submatrix rows id := by
      ext y x
      change emb (((F.placed.castOutputArity tag.arity).castOutputWord tag.shore tag.currents).table y x) =
        emb (F.placed.table (rows y) x)
      rw [table_castOutputWord, table_castOutputArity]
    have ratio : C.multiplier A F.scale = C.multiplier B F.scale := by rw [multiplier,multiplier,tag.gauge]
    rw [literal,F.read,ratio]
    have read : (A.chart * f * C.chartᴴ).submatrix rows id = B.chart * (f.submatrix e id) * C.chartᴴ := by
      rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id,← tag.chart]
      congr 1
      exact (Matrix.submatrix_mul_equiv A.chart f rows e id).symm
    exact congrArg (C.multiplier B F.scale • ·) read

/-- The literal chart itself retains every occupied coordinate. -/
def refl (A : NativePacketCut R emb u p X) : A.OrderedReindex A where
  arity := rfl
  labels := Equiv.refl X
  shore := rfl
  currents := rfl
  gauge := rfl
  chart := rfl

theorem NativePacketOrderedReindex.append_cast {T : Type} {a b c d : ℕ} (x : Fin a → T) (y : Fin c → T)
    (h : b = a) (k : d = c) : Fin.append x y ∘ Fin.cast (congrArg₂ (·+·) h k) =
      Fin.append (x ∘ Fin.cast h) (y ∘ Fin.cast k) := by
  subst b d
  rfl
open NativePacketOrderedReindex

/-- The ordered tensor of two reindexings preserves the actual
concatenation of the fine cuts. -/
def tensor (first : A.OrderedReindex B) (second : C.OrderedReindex D) :
    (A.tensor C).OrderedReindex (B.tensor D) where
  arity := congrArg₂ (·+·) first.arity second.arity
  labels := first.labels.prodCongr second.labels
  shore := (append_cast u w first.arity second.arity).trans (congrArg₂ Fin.append first.shore second.shore)
  currents := (append_cast p s first.arity second.arity).trans
    (congrArg₂ Fin.append first.currents second.currents)
  gauge := congrArg₂ (·*·) first.gauge second.gauge
  chart := by
    ext pins ⟨y,z⟩
    obtain ⟨⟨left,right⟩,rfl⟩ := (Fin.appendEquiv (α := Colour) b d).surjective pins
    have castSlots : (Fin.append left right) ∘ Fin.cast (congrArg₂ (·+·) first.arity second.arity).symm =
        Fin.append (left ∘ Fin.cast first.arity.symm) (right ∘ Fin.cast second.arity.symm) :=
      append_cast left right first.arity.symm second.arity.symm
    change orderedProductChart A.chart C.chart
      ((Fin.append left right) ∘ Fin.cast (congrArg₂ (·+·) first.arity second.arity).symm)
      (first.labels y,second.labels z) = orderedProductChart B.chart D.chart (Fin.append left right) (y,z)
    rw [castSlots]
    change (A.chart ⊗ₖ C.chart) ((Fin.appendEquiv a c).symm ((Fin.appendEquiv a c)
      (left ∘ Fin.cast first.arity.symm,right ∘ Fin.cast second.arity.symm))) (first.labels y,second.labels z) =
      (B.chart ⊗ₖ D.chart) ((Fin.appendEquiv b d).symm ((Fin.appendEquiv b d) (left,right))) (y,z)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.kronecker_apply,Matrix.kronecker_apply]
    exact congrArg₂ (·*·) (congrFun (congrFun first.chart left) y) (congrFun (congrFun second.chart right) z)

end OrderedReindex

end SymPlGH.TwoSorted.NativePacketCut

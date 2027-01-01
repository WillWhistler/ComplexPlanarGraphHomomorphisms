module

public import SymPlGH.Problem.Marked.MarkedUniformOperators
public import SymPlGH.Problem.Marked.MarkedCableChart

/-!
# Actual ordered routes on a repeated marked code

A route stores its original graph and exact projective scale.
The read maps and inclusion columns stay fixed through every
parallel placement, serial join and change of arity expression.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {O F : Type} [Field F] [Fintype O] {side : Bool}

local notation "Colour" => Fin l ⊕ Fin r

/-- A deterministic route realized by a scaled native operator
on the displayed dual chart. -/
structure MarkedCableRoute (R : ResiduePalette P) (side : Bool) (embed : P.field.K →+* F)
    (read write : O → Colour → F) (route : (Fin a → O) → (Fin b → O)) where
  operator : UniformNeutralMarkedOperator R side a b
  scalar : Fˣ
  table : operator.table.map embed = (scalar : F) • cableChartRoute read write route

namespace MarkedCableRoute

/-- The embedded table entry of a marked cable route at `(y, x)` is its scalar times the cable
    chart route value at `(y, x)`. -/
theorem table_apply
    {embed : P.field.K →+* F} {read write : O → Colour → F}
    {route : (Fin a → O) → (Fin b → O)}
    (G : MarkedCableRoute R side embed read write route) (y : Fin b → Colour) (x : Fin a → Colour) :
    embed (G.operator.table y x) = (G.scalar : F) * cableChartRoute read write route y x :=
  congrFun (congrFun G.table y) x

/-- The empty graph realizes the empty route. -/
def empty (R : ResiduePalette P) (side : Bool) (embed : P.field.K →+* F)
    (read write : O → Colour → F) : MarkedCableRoute R side embed read write (id : (Fin 0 → O) → Fin 0 → O) where
  operator := UniformNeutralMarkedOperator.empty R side
  scalar := 1
  table := by
    let _ : Unique (Fin 0 → O) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
    ext y x
    simp [cableChartRoute, cableChartRow, UniformNeutralMarkedOperator.table_empty]

/-- Place two independent routes side by side. -/
def parallel
    {embed : P.field.K →+* F} {read write : O → Colour → F}
    {f : (Fin a → O) → (Fin b → O)} {g : (Fin c → O) → (Fin d → O)}
    (G : MarkedCableRoute R side embed read write f) (H : MarkedCableRoute R side embed read write g) :
    MarkedCableRoute R side embed read write (cableParallelRoute f g) := by
  refine ⟨UniformNeutralMarkedOperator.parallel G.operator H.operator, G.scalar * H.scalar, ?_⟩
  ext out ins
  obtain ⟨⟨x₀, x₁⟩, rfl⟩ := (Fin.appendEquiv a c).surjective ins
  obtain ⟨⟨y₀, y₁⟩, rfl⟩ := (Fin.appendEquiv b d).surjective out
  change embed ((UniformNeutralMarkedOperator.parallel G.operator H.operator).table
        (Fin.append y₀ y₁) (Fin.append x₀ x₁)) =
    ((G.scalar * H.scalar : Fˣ) : F) *
      cableChartRoute read write (cableParallelRoute f g) (Fin.append y₀ y₁) (Fin.append x₀ x₁)
  rw [UniformNeutralMarkedOperator.table_parallel, map_mul, G.table_apply, H.table_apply,
    cableChartRoute_parallel, Units.val_mul]
  ring

/-- Sew the routes at the original common code, retaining both
physical scale factors. -/
def series [DecidableEq O]
    {embed : P.field.K →+* F} {read write : O → Colour → F}
    (dual : ∀ i j, (∑ x : Colour, read i x * write j x) = if i = j then 1 else 0)
    {f : (Fin a → O) → (Fin b → O)} {g : (Fin b → O) → (Fin c → O)}
    (G : MarkedCableRoute R side embed read write f) (H : MarkedCableRoute R side embed read write g) :
    MarkedCableRoute R side embed read write (g ∘ f) := by
  refine ⟨G.operator.series H.operator, H.scalar * G.scalar, ?_⟩
  rw [G.operator.table_series H.operator, Matrix.map_mul, G.table, H.table,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, cableChartRoute_comp read write dual, Units.val_mul]

/-- Reexpress the cut lengths without changing the placement. -/
def castArity
    {embed : P.field.K →+* F} {read write : O → Colour → F}
    {route : (Fin a → O) → (Fin b → O)}
    (G : MarkedCableRoute R side embed read write route) (ha : c = a) (hb : d = b) :
    MarkedCableRoute R side embed read write (fun i => route (i ∘ Fin.cast ha.symm) ∘ Fin.cast hb) := by
  refine ⟨G.operator.castArity ha hb, G.scalar, ?_⟩
  ext y x
  change embed ((G.operator.castArity ha hb).table y x) =
    (G.scalar : F) * cableChartRoute read write
      (fun i => route (i ∘ Fin.cast ha.symm) ∘ Fin.cast hb) y x
  rw [UniformNeutralMarkedOperator.table_castArity, G.table_apply,
    cableChartRoute_cast read write ha hb route y x]

end MarkedCableRoute

end SymPlGH.TwoSorted

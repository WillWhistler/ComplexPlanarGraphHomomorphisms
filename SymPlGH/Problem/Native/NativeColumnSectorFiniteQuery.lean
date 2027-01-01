module

public import SymPlGH.Problem.Native.NativeColumnCornerValue
public import SymPlGH.Problem.PoweredColumnNativeCoupon

/-!
# Costed column sectors with native coupons

Each emitted word respects the original cross-edge degrees and uses
the measured class table only on the column shore. The class-extraction
program can therefore use a literal neutral return as its oracle label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open SymPlGH.TwoSorted.ColumnCorners
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

/-- Connected oriented sources that respect the native degree guard. -/
def NativeSectorValid (permitted : Bool → ℕ → Prop) (g : MixedCode) : Prop :=
  ConnectedCornerValid 0 g ∧ Nonempty (ColumnWord permitted g)

/-- The native guard is retained by both corner writing and class
extraction from the column root. -/
def nativeColumnSectorFiniteQuery
    {C I K : Type} [Fintype C] [Fintype I] [Field K] [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (classOf : C → I) (sector : I)
    (A : Matrix C C K) (scale : K) (nonzero : scale ≠ 0)
    (permitted : Bool → ℕ → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeSectorValid permitted))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeColumnValid permitted))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // NativeSectorValid permitted g} =>
        columnSectorValue classOf sector A Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // NativeColumnValid permitted g} =>
        totalEvaluation (cornerTables A (cornerProjector classOf scale))
          Fin.elim0 (fun _ => 1) g.val) :=
  (rootedClassNativeColumnFiniteQuery basis (cornerTables A (cornerProjector classOf scale))
    classOf sector scale nonzero (fun _ _ => rfl) permitted).comp
    (sectorToRootedCornerQueryOn basis classOf sector A scale nonzero
      (NativeSectorValid permitted) (NativeRootedValid permitted) (fun _ h => by exact h.1)
      (fun g h => rootedCornerCode_nativeValid g h.1 (Classical.choice h.2)))

/-- The full class table used in the probe proof can be replaced in
every issued query by the literal column table. -/
def nativeColumnSectorLiteralCouponFiniteQuery
    {C I K : Type} [Fintype C] [Fintype I] [Field K] [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (classOf : C → I) (sector : I)
    (A Q : Matrix C C K) (scale : K) (nonzero : scale ≠ 0)
    (permitted : Bool → ℕ → Prop) (colourShore : C → Bool)
    (crossSupport : ∀ x y, A x y ≠ 0 → colourShore x = false ∧ colourShore y = true)
    (agree : ∀ x y, colourShore x = true → colourShore y = true →
      cornerProjector classOf scale x y = Q x y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeSectorValid permitted))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeColumnValid permitted))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // NativeSectorValid permitted g} =>
        columnSectorValue classOf sector A Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // NativeColumnValid permitted g} =>
        totalEvaluation (cornerTables A Q) Fin.elim0 (fun _ => 1) g.val) := by
  let query := nativeColumnSectorFiniteQuery basis classOf sector A scale nonzero permitted
  refine {
    queries := query.queries
    recover := query.recover
    queryProgram := query.queryProgram
    recoveryProgram := query.recoveryProgram
    queryProgram_run := query.queryProgram_run
    recoveryProgram_run := query.recoveryProgram_run
    correct := ?_ }
  intro input
  have equalValue (g : {g : MixedCode // NativeColumnValid permitted g}) :
      totalEvaluation (cornerTables A Q) Fin.elim0 (fun _ => 1) g.val =
        totalEvaluation (cornerTables A (cornerProjector classOf scale))
          Fin.elim0 (fun _ => 1) g.val := by
    rw [totalEvaluation_valid _ _ _ _ g.property.1.1,
      totalEvaluation_valid _ _ _ _ g.property.1.1]
    exact (evaluate_agrees_on_columnCoupon g.val g.property.1.1 (Classical.choice g.property.2)
      A (cornerProjector classOf scale) Q colourShore crossSupport agree).symm
  change query.recover input ((query.queries input).map
    (fun g => totalEvaluation (cornerTables A Q) Fin.elim0 (fun _ => 1) g.val)) = _
  rw [List.map_congr_left (fun g _ => equalValue g)]
  exact query.correct input

/-- The column class has a separate tag from all row colours. -/
def taggedClass {q r : ℕ} {W : Type} (classOf : Fin r → W) : Fin q ⊕ Fin r → Option W
  | .inl _ => none
  | .inr x => some (classOf x)

end SymPlGH.TwoSorted.NativeColumnCoupon

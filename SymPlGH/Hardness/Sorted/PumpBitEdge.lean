module

public import SymPlGH.Hardness.Sorted.PumpAtomData
public import SymPlGH.Hardness.Sorted.PumpAtoms
public import SymPlGH.Hardness.Sorted.PumpExclusion

/-!
# The bit edge of the Theorem 28.6 palette as a drawn atom

Theorem 28.6: at a constraint the corresponding
uncompressed native tensor is put, with `R` for `D`. The bit edge
`D = a² ⊗ W(ρ_t)` of the palette is the block compression of the fixed
pump `R = δ (I_k ⊗ ⊗ W(ρ_t) ⊗ J_a)`. As a drawn atom it is a single edge
between two ports on the pump's shore whose label reads `R` on the classes
with charge zero: summed over the coordinates `u` of the two ports at the
block `l`, the class value is `δ a² ⊗ W(ρ_t)` (`blockComp_cubeR`), so the
atom is drawn with the scalar `δ` (`drawnBitEdge`). Its conjugate mirror is
itself, since `R` is real and symmetric.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {F : ExactFieldPresentation} {l r q : ℕ}

/-- The signature of the bit edge: the label `j` between two ports, summed
over their coordinates at every block. -/
def bitEdgeSig {k e a b d : ℕ} (lab : Fin q ≃ Lab k e × Fin a)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (cube : Fin d ≃ Cube e) (j : Fin b) :
    SymPlGH.Statement.Signature (Fin k → ℂ) d where
  arity := 2
  table x l := ∑ u : Fin 2 → Fin a,
    tables j (lab.symm ((l, cube (x 0)), u 0)) (lab.symm ((l, cube (x 1)), u 1))

/-- The typed weighted value of the single-edge graph on one shore is its edge weight. -/
theorem typedWeightedValue_boundaryEdge {C S : Type} [Fintype C] (W : Unit → Matrix C C ℂ)
    (tag : C → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (weight : Empty → C → ℂ) (y : Fin 2 → C) :
    typedWeightedValue boundaryEdgeGraph W tag (fun _ => s₀) weight y = W () (y 0) (y 1) := by
  rw [typedWeightedValue_single boundaryEdgeGraph W tag (fun _ => s₀) s₀ htag (fun _ => rfl) weight y]
  simp [boundaryEdgeGraph]

/-- With zero charges, the charge divergence at every vertex is zero. -/
theorem chargeDivergence_of_zero {V E : Type} [Fintype E] [DecidableEq V]
    (G : PlanarHom.MultiGraph V E) (charge : E → ℤ) (v : V) (h : ∀ ε, charge ε = 0) :
    PlanarHom.MultiGraph.chargeDivergence G charge v = 0 := by
  rw [MultiGraph.chargeDivergence_eq_sub]
  simp [h]

/-- **The bit edge is a drawn atom**: one edge on the pump's shore whose
label reads `R = δ cubeR` on the classes, with charge zero. -/
def drawnBitEdge (D : TwinPhaseCompletionData F l r q q) (w : Fin 2 → ℕ) {k e a b d : ℕ}
    (lab : Fin q ≃ Lab k e × Fin a) {S : Type} (tag : Fin q → S) (s₀ : S)
    (htag : ∀ c, tag c = s₀) (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ)
    (cube : Fin d ≃ Cube e) (l₀ : Fin k) (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K)
    (readScale : Fin b → F.K) (j : Fin b) (δ : ℝ) (hδ : 0 < δ) (hδmem : ∃ c : F.K, F.complexEmbedding c = δ)
    (ρ : Fin e → ℝ) (htab : tables j = (δ : ℂ) • cubeR lab ρ) (hch : charge j = 0)
    (hread : ∀ x y, F.complexEmbedding (M j x y) = F.complexEmbedding (readScale j) *
      (if nativeColourTag x = 0 ∧ nativeColourTag y = 0 then 1 else 0) *
        tables j (D.quotientClass x) (D.quotientClass y)) :
    DrawnAtom D w lab tag s₀ tables charge cube l₀ 0 M readScale 2 (bitEdgeAtom a ρ) where
  scale := δ
  scale_ne := by exact_mod_cast hδ.ne'
  scale_mem := hδmem
  sig := bitEdgeSig lab tables cube j
  arity := rfl
  table x := by
    simp only [bitEdgeSig, htab, Matrix.smul_apply, smul_eq_mul, cubeR, Matrix.of_apply,
      Equiv.apply_symm_apply, cubeT, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, bitEdgeAtom]
    simp only [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ]
    push_cast
    rw [mul_left_comm]
    rfl
  drawing := {
    V := Empty
    E := Unit
    graph := boundaryEdgeGraph
    drawing := boundaryEdgeOrderedDrawing
    kind := fun _ => j
    sort := fun _ => s₀
    side := fun _ => 0
    portBalanced := fun p => by
      exact Dvd.intro 0 (by
        rw [mul_zero]
        exact (chargeDivergence_of_zero (V := Fin 2 ⊕ Empty) boundaryEdgeGraph
          (fun _ => charge j) (Sum.inl p) (fun _ => hch)).symm)
    value := fun l x => by
      simp only [bitEdgeSig]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact (typedWeightedValue_boundaryEdge (fun _ => tables j) tag s₀ htag _
        (fun p : Fin 2 => lab.symm ((l, cube (x p)), u p))).symm }
  single := fun _ => rfl
  portSide := fun _ => rfl
  incident := fun v => v.elim
  portConnected := fun v => v.elim
  reads := fun ε x y => by
    simp only [hch, zpow_zero, Units.val_one, mul_one]
    exact hread x y

end SymPlGH.Hardness.Sorted.Pump

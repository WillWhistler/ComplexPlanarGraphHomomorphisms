module

public import SymPlGH.Hardness.Ordinary.MomentChart
public import SymPlGH.Hardness.Ordinary.MomentAlgebraic
public import SymPlGH.Hardness.Ordinary.MomentPumpAlgebraic
public import SymPlGH.Hardness.Sorted.CyclesGenerated
public import SymPlGH.Hardness.Sorted.CyclesAssemble
public import SymPlGH.Hardness.Sorted.CutBinariesProof

/-!
# The block palette of a cable

Lemma 37.2: on a live
cable `b = (i, p, k)` the palette of the class `(i, p, k)` consists of the
cabled unary `|d_b|²`, the active block `T_i` of the selected pump, the
four-root tensor and its conjugate mirror (`blockPalette`). The component test of
Lemma 31.6 restricts the palette to the class; Lemma 31.7 is applied
to the plane class it generates with the tied frame edges. The class of the palette with the tied edges of its frame is
`PlaneClass.ofFrame` (Theorem 27.1); the block classes follow from it in
`MomentBlockFrame` and `MomentBlockAccess`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The active block `T_i` of the selected pump as a binary of Cycles. -/
def isingTensor (i : Fin C.h) : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e := fun l =>
  (Moments.ising (C.ρ i) (toZ (l.getD 0 cube0)) (toZ (l.getD 1 cube0)) : ℂ)

/-- The isotropic binary `W(w₀)^{⊗e}` of Lemma 37.3 (the compression of
`h R(w₀) ⊗ [k = k']` to a class), as a binary of Cycles. -/
def isoTensor (w₀ : ℝ) : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e := fun l =>
  (Moments.ising (fun _ => w₀) (toZ (l.getD 0 cube0)) (toZ (l.getD 1 cube0)) : ℂ)

/-- **The block palette** of a cable: the cabled unary, the active block,
the isotropic binary, the four-root tensor and its conjugate mirror. -/
def blockPalette (n : ℕ) (b : Cable C) (w₀ : ℝ) :
    ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor C.e) :=
  fun k => if k = 1 then {unaryTensor C n b}
    else if k = 2 then {isingTensor C b.1, isoTensor C w₀}
    else if k = 4 then {fourTensor C n b, fun l => conj (fourTensor C n b l.reverse)}
    else ∅

/-- **The Boolean step of Lemma 27.12 at arity four** for a plane class: the
one-bit signatures of the one-constraint factorization of every normalized
four-leg member are matchgates. -/
def FourMatchgate {G : Type} {group : Fin C.e → G} (C' : PlaneClass group) : Prop :=
  ∀ Q ∈ C'.mem 4,
    (∀ as : List (PlanarHom.Boolean.Cube C.e), as.length = 4 → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
    walshL (List.replicate 4 cube0) Q = 1 →
    ∀ F₁ : (oneNet 4).Factorization group (fun _ => walshFn 4 Q),
      ∀ g, SymPlGH.Bridge.CaiFuMatchgateIdentities (phi F₁ g)

/-- The Ising matrix in integer coordinates agrees with the Boolean Ising tensor. -/
theorem ising_toZ {e : ℕ} (ρ : Fin e → ℝ) (x y : PlanarHom.Boolean.Cube e) :
    ising ρ (toZ x) (toZ y) = PlanarHom.Boolean.tensor ρ x y := by
  unfold ising PlanarHom.Boolean.tensor
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [toZ]
  rcases Bool.eq_false_or_eq_true (x c) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (y c) with hy | hy <;> simp [hx, hy, PlanarHom.Boolean.W]

/-- The isotropic binary of the block palette is the Ising tensor
`W(w₀)^{⊗e}` of the Boolean cube (the strict Ising point of the frame of
Theorem 27.1 when `0 < w₀ < 1`). -/
theorem isoTensor_pair (w₀ : ℝ) (x y : PlanarHom.Boolean.Cube C.e) :
    isoTensor C w₀ [x, y] = (PlanarHom.Boolean.tensor (fun _ => w₀) x y : ℂ) := by
  simp [isoTensor, ising_toZ]

end SymPlGH.Hardness.Ordinary.Moments

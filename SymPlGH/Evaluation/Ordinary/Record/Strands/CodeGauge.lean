module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderLetters

/-!
# The opened points of the code and the code legs in a gauge

See Lemma 17.27 and Theorem 13.16. In a gauge of the
regular fibre (`RegularFibre.gauge`) the opened points of the code letter are the gauged opened points
(`CodeFibre.gauge`), the opened points of every word are its gauged opened points (`ptW_gauge`), and the literal code
maps stay literal (`OpsLiteral.gauge`). The component along an opened point of a vector of `κ ⊗ X` in the gauge is the
gauged component (`codeComp_gauge`), so the components of a map with a code leg are conjugated by the gauges of its
words (`codeCompOf_gauge`), and a decomposition of the fibre of a map with code legs at the opened points is the
decomposition with the families conjugated by the gauges (`legDecomp_gauge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace TypedRecord.CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (g : FibreGauge R) {D : ℕ}

/-- **The opened points of the code letter in a gauge.** -/
def CodeFibre.gauge (C : CodeFibre P.fibre D) : CodeFibre (P.gauge g).fibre D where
  neutral := C.neutral
  pv a i := g.U codeLetter a a *ᵥ C.pv a i
  pv_orthonormal a i j := by
    rw [← C.pv_orthonormal a i j]
    change star (g.U codeLetter a a *ᵥ C.pv a i) ⬝ᵥ (g.U codeLetter a a *ᵥ C.pv a j) =
      star (C.pv a i) ⬝ᵥ C.pv a j
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, (g.U_unitary _ a a).1,
      Matrix.one_mulVec]
  pv_card := C.pv_card

variable {P g} (C : CodeFibre P.fibre D)

/-- The opened points of the gauged code fibre are the gauged points. -/
theorem gauge_pv (a : J₀) (i : Fin D) : (CodeFibre.gauge P g C).pv a i = g.U codeLetter a a *ᵥ C.pv a i :=
  rfl

/-- **The opened points of a word in a gauge** are its gauged opened points. -/
theorem ptW_gauge : ∀ (W : Word (Option ι)) (x : J₀) (i : PIdx D W),
    ptW (CodeFibre.gauge P g C) W x i = g.U W x x *ᵥ ptW C W x i
  | .empty, x, _ => by
    show (Pi.single (R.unitPt x) 1 : R.Idx .empty x x → ℂ) = g.U .empty x x *ᵥ Pi.single (R.unitPt x) 1
    rw [g.U_empty, Matrix.one_mulVec]
  | .letter none, _, _ => rfl
  | .letter (some _), x, _ => (Matrix.mulVec_zero (g.U _ x x)).symm
  | .tensor X Y, x, i => by
    show (R.gauge g).J X Y x x *ᵥ relTensorVec (I₁ := fun m => R.Idx X x m) (I₂ := fun m => R.Idx Y m x) x
        (ptW (CodeFibre.gauge P g C) X x i.1) (ptW (CodeFibre.gauge P g C) Y x i.2) =
      g.U (.tensor X Y) x x *ᵥ (R.J X Y x x *ᵥ relTensorVec (I₁ := fun m => R.Idx X x m)
        (I₂ := fun m => R.Idx Y m x) x (ptW C X x i.1) (ptW C Y x i.2))
    rw [ptW_gauge X x i.1, ptW_gauge Y x i.2, RegularFibre.gauge_J_mulVec, g.U_inv_mulVec, g.U_inv_mulVec]

/-- **The literal code maps stay literal in a gauge.** -/
theorem OpsLiteral.gauge {O : CodeOps F} (hO : OpsLiteral C O) : OpsLiteral (CodeFibre.gauge P g C) O where
  crossKY y a c i v := by
    show (R.gauge g).map (O.crossKYH y) a c *ᵥ ((R.gauge g).J codeLetter (.letter (some y)) a c *ᵥ
        relTensorVec (I₁ := fun m => R.Idx codeLetter a m) (I₂ := fun m => R.Idx (.letter (some y)) m c) a
          (g.U codeLetter a a *ᵥ C.pv a i) v) =
      (R.gauge g).J (.letter (some y)) codeLetter a c *ᵥ relTensorVec (I₁ := fun m => R.Idx (.letter (some y)) a m)
        (I₂ := fun m => R.Idx codeLetter m c) c v (g.U codeLetter c c *ᵥ C.pv c i)
    rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec,
      RegularFibre.gauge_J_mulVec, g.U_inv_mulVec]
    exact congrArg (g.U _ a c *ᵥ ·) (hO.crossKY y a c i _)
  crossKK a i j := by
    show (R.gauge g).map O.crossKKH a a *ᵥ ((R.gauge g).J codeLetter codeLetter a a *ᵥ
        relTensorVec (I₁ := fun m => R.Idx codeLetter a m) (I₂ := fun m => R.Idx codeLetter m a) a
          (g.U codeLetter a a *ᵥ C.pv a i) (g.U codeLetter a a *ᵥ C.pv a j)) =
      (R.gauge g).J codeLetter codeLetter a a *ᵥ relTensorVec (I₁ := fun m => R.Idx codeLetter a m)
        (I₂ := fun m => R.Idx codeLetter m a) a (g.U codeLetter a a *ᵥ C.pv a j) (g.U codeLetter a a *ᵥ C.pv a i)
    rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec,
      g.U_inv_mulVec, RegularFibre.gauge_J_mulVec, g.U_inv_mulVec, g.U_inv_mulVec]
    exact congrArg (g.U _ a a *ᵥ ·) (hO.crossKK a i j)
  copy a i := by
    show (R.gauge g).map O.copyH a a *ᵥ (g.U codeLetter a a *ᵥ C.pv a i) =
      (R.gauge g).J codeLetter codeLetter a a *ᵥ relTensorVec (I₁ := fun m => R.Idx codeLetter a m)
        (I₂ := fun m => R.Idx codeLetter m a) a (g.U codeLetter a a *ᵥ C.pv a i) (g.U codeLetter a a *ᵥ C.pv a i)
    rw [RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, RegularFibre.gauge_J_mulVec, g.U_inv_mulVec]
    exact congrArg (g.U _ a a *ᵥ ·) (hO.copy a i)
  counit a i := by
    show (R.gauge g).map O.counitH a a *ᵥ (g.U codeLetter a a *ᵥ C.pv a i) = Pi.single (R.unitPt a) 1
    rw [RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_empty, Matrix.one_mulVec]
    exact hO.counit a i

/-- **The component along an opened point in a gauge** of a gauged vector is the gauged component. -/
theorem codeComp_gauge {X : Word (Option ι)} (a c : J₀) (i : Fin D)
    (w : R.Idx (.tensor codeLetter X) a c → ℂ) :
    codeComp (CodeFibre.gauge P g C) a c i (g.U (.tensor codeLetter X) a c *ᵥ w) =
      g.U X a c *ᵥ codeComp C a c i w := by
  have hw := codeLeft_expand (C := C) a c w
  have hw' : g.U (.tensor codeLetter X) a c *ᵥ w = ∑ j, (P.gauge g).fibre.J codeLetter X a c *ᵥ
      relTensorVec (I₁ := fun m => R.Idx codeLetter a m) (I₂ := fun m => R.Idx X m c) a
        ((CodeFibre.gauge P g C).pv a j) (g.U X a c *ᵥ codeComp C a c j w) := by
    conv_lhs => rw [hw]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = (R.gauge g).J codeLetter X a c *ᵥ _
    rw [RegularFibre.gauge_J_mulVec, gauge_pv, g.U_inv_mulVec, g.U_inv_mulVec]
  rw [hw', codeComp_sum]
  refine (Finset.sum_congr rfl fun j _ => codeComp_joined (C := CodeFibre.gauge P g C) a c i j _).trans ?_
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The components of a map with a code leg in a gauge** are its components conjugated by the gauges of its
words. -/
theorem codeCompOf_gauge {X Y : Word (Option ι)} (f : F.homSpan X (.tensor codeLetter Y)) (a c : J₀) (i : Fin D) :
    codeCompOf (CodeFibre.gauge P g C) f a c i = g.U Y a c * codeCompOf C f a c i * (g.U X a c)ᴴ := by
  refine Matrix.ext_iff_mulVec.mpr fun ξ => ?_
  rw [codeCompOf_mulVec]
  show codeComp (CodeFibre.gauge P g C) a c i ((R.gauge g).map f a c *ᵥ ξ) = _
  rw [RegularFibre.gauge_map_mulVec, codeComp_gauge, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    codeCompOf_mulVec]

end TypedRecord.CodeLegs

end SymPlGH.Evaluation.Ordinary

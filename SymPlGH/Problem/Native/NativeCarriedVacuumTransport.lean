module

public import SymPlGH.Problem.Native.NativeCurrentVacuumTransport
public import SymPlGH.Problem.Native.NativeCurrentMarkedVacuum
public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates

/-!
# Transport the marked atom of a saturated carrier

The whole two-rail restriction sends one carried chart to the
other. Reading one output row identifies the vacuum, and the
isometry then forces all other current components to vanish.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount

/-- The two exact carried reads yield the vacuum law on every
input of the old word. Here the output current and the actual
restriction of the two-rail cable are supplied. -/
theorem carriedCurrent_transportVacuum
    (root : Atom) (V W : Matrix I I ℂ)
    (vUnit : V *ᵥ (1 : I → ℂ) = 1) (wUnit : W *ᵥ (1 : I → ℂ) = 1)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0)
    (h : I → I → Matrix X X ℂ)
    (rows : ∀ z, ∑ i, h z i = 1) (cols : ∀ j, ∑ w, h w j = 1)
    (T : Matrix (Atom × X) (X × Atom) ℂ) (isometry : Tᴴ*T=1)
    (z : I)
    (actual : ∀ w,
      (∑ g, C.carriedAtomProbeChart W root (z,w) g •
        T.submatrix (fun x => (g,x)) (fun y => (y,root))) =
      (∑ i, ∑ j, C.carriedAtomProbeChart V root (i,j) root • (h w j * h z i))) :
    T * cornerRegisterEmbedding (sourceVacuum (X := X) root) =
      cornerRegisterEmbedding (targetVacuum (X := X) root) := by
  let c := (C.codeAtomLength root)⁻¹
  let M : Matrix I I ℂ := Matrix.of fun i j => C.carriedAtomProbeChart V root (i,j) root
  let N (g : Atom) : Matrix I I ℂ := Matrix.of fun i j => C.carriedAtomProbeChart W root (i,j) g
  have vRow (i : I) : ∑ j, M i j = c := by
    simpa only [M, Matrix.of_apply, ite_true] using C.carriedCurrent_rowSum root V vUnit line root i
  have wRow (g : Atom) : ∑ w, N g z w = if g = root then c else 0 :=
    C.carriedCurrent_rowSum root W wUnit line g z
  let block (g : Atom) := T.submatrix (fun x => (g,x)) (fun y => (y,root))
  have marked := currentCable_onVacuumBlock h rows cols M c (inv_ne_zero (C.atomChartLength_live root))
    vRow N root z wRow block actual
  apply currentTransport_vacuum T root root isometry
  intro x y
  simpa only [block, Matrix.submatrix_apply, Matrix.one_apply] using
    congrArg (fun B : Matrix X X ℂ => B x y) marked

end SymPlGH.TwoSorted.NativeUniformCodeModel

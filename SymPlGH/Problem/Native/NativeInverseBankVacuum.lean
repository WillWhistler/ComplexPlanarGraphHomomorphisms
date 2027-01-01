module

public import SymPlGH.Problem.Native.NativeBasedCurrentInverse
public import SymPlGH.Problem.Native.NativeOwnerBankEntry

/-!
# The marked cap of an occupied current

The inverse lies in the same bank. Changing to its selected
chart fixes the vacuum column, so its trace functional is the
genuine adjoint of the original placed vacuum. The cap's
coefficient is in the original exact field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed

/-- The distinguished matrix in the normalized occupied
chart of a selected current. -/
def vacuumMatrix (x : D.Label) : Matrix I I ℂ :=
  Matrix.of fun i j => C.carriedAtomProbeChart x.selected.representative D.root (i,j) D.root

private theorem unnormalizedPhysicalAtomChart_numbered (V : Matrix I I ℂ) (g : Atom) (p : I × I) :
    C.unnormalizedPhysicalAtomChart V D.root (pins p) g =
      C.codeAtomLength D.root * C.carriedAtomProbeChart V D.root p g := by
  let M := C.carriedAtomProbeChart V D.root
  let α := C.codeAtomLength D.root
  let B := physicalPinChart pins
  have read : (B * (α • M)).submatrix pins id = α • M := by
    rw [Matrix.submatrix_mul _ _ pins id id Function.bijective_id, physicalPinChart_read,
      Matrix.submatrix_id_id, Matrix.one_mul]
  exact congrArg (fun X : Matrix (I × I) Atom ℂ => X p g) read

/-- The inverse bank label and the original genuine vacuum
cap, with their normalized and exact-field reads. -/
structure InverseBankVacuum
    (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (x : D.Label) (source : Source) where
  realized : NativeBasedCurrentPlacement C D.root D.classes
  representative : realized.representative = x.selected.representativeᴴ
  inverse : D.Label
  label : inverse = ActualCurrentBank.label realized
  entry : D.PlacedBankEntry probe inverse source
  inverseVacuum : D.vacuumMatrix inverse = (D.vacuumMatrix x)ᴴ
  traceRead : ∀ X : Matrix I I ℂ, (D.vacuumMatrix inverse * X).trace =
    ∑ p : I × I, star (D.vacuumMatrix x p.1 p.2) * X p.1 p.2
  cap : MarkedRectangularOperator R host Fin.elim0 0 0
  capScale : P.field.Kˣ
  capRead : ∀ y z, embed (cap.table y z) = embed (capScale : P.field.K) *
    star (C.unnormalizedPhysicalAtomChart x.selected.representative D.root z D.root)
  traceCapRead : ∀ p : I × I, embed (cap.table Fin.elim0 (pins p)) = embed (capScale : P.field.K) *
    C.unnormalizedPhysicalAtomChart inverse.selected.representative D.root (pins p.swap) D.root

variable [Nonempty I]

/-- The actual inverse sits in the fixed source-one bank.
The cap is the literal marked adjoint of the original vacuum
placement, and both reads use the same encoded multiplier. -/
theorem exists_inverseBankVacuum
    (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (x : D.Label) (source : Source) :
    Nonempty (D.InverseBankVacuum probe x source) := by
  let M := x.selected
  have line : A D.root *ᵥ (1 : I → ℂ) = 1 := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost D.root line M
  have rootFixed := C.basedCurrent_atomPermutation_fixedRoot D.line M p atoms
  obtain ⟨V,representative⟩ := C.exists_nativeBasedCurrentInverse D.control D.finiteHost M p atoms
  let label := ActualCurrentBank.label V
  let N := label.selected
  let J := C.carriedAtomProbeChart V.representative D.root
  let K := C.carriedAtomProbeChart N.representative D.root
  let U := Kᴴ * J
  have same : V.occupiedRange = N.occupiedRange := (ActualCurrentBank.selected_range label).symm
  obtain ⟨chart,_,_,_,diagonal,fixed,_⟩ := V.chartChange_sameRange N line same
  change K * U = J at chart
  have uRoot : U.col D.root = Pi.single D.root 1 := by
    funext g
    by_cases same : g = D.root
    · subst g
      simpa only [Matrix.col_apply, Pi.single_eq_same] using fixed
    · have absent : (Pi.single D.root 1 : Atom → ℂ) g = 0 := by simp [same]
      exact (diagonal g D.root same).trans absent.symm
  have kRoot : K.col D.root = J.col D.root := by
    have equal := congrArg (fun X : Matrix (I × I) Atom ℂ => X.col D.root) chart
    rw [Matrix.col_mul_eq_mulVec_col, uRoot, Matrix.mulVec_single_one] at equal
    exact equal
  have vac : D.vacuumMatrix label = (D.vacuumMatrix x)ᴴ := by
    ext i j
    have eq := congrFun kRoot (i,j)
    change C.carriedAtomProbeChart N.representative D.root (i,j) D.root =
      C.carriedAtomProbeChart V.representative D.root (i,j) D.root at eq
    change C.carriedAtomProbeChart N.representative D.root (i,j) D.root =
      star (C.carriedAtomProbeChart M.representative D.root (j,i) D.root)
    have raw := C.carriedAtomProbeChart_inverseEntry D.root M.representative M.iso p atoms i j D.root
    rw [rootFixed] at raw
    exact eq.trans (by simpa only [representative] using raw)
  have traceRead (X : Matrix I I ℂ) :
      (D.vacuumMatrix label * X).trace = ∑ p : I × I, star (D.vacuumMatrix x p.1 p.2) * X p.1 p.2 := by
    rw [vac]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  obtain ⟨G,s,read⟩ := C.exists_markedBankVacuum D.control D.typed D.line M
  let cap := G.adjoint D.control.mirror
  let scale := Units.map D.control.conjugate.toMonoidHom s
  have capRead (y : Fin 0 → Fin l ⊕ Fin r) (z : Fin 2 → Fin l ⊕ Fin r) :
      embed (cap.table y z) = embed (scale : P.field.K) *
        star (C.unnormalizedPhysicalAtomChart M.representative D.root z D.root) := by
    have mate := G.table_map_adjoint D.control.mirror embed D.control.edge D.control.left D.control.right
    have atEntry := congrArg (fun X : Matrix (Fin 0 → Fin l ⊕ Fin r) (Fin 2 → Fin l ⊕ Fin r) ℂ => X y z) mate
    change embed (cap.table y z) = star (embed (G.table z y)) at atEntry
    rw [atEntry, read, star_mul]
    change _ = embed (D.control.conjugate (s : P.field.K)) * _
    rw [D.control.compatible]
    exact mul_comm _ _
  refine ⟨{
    realized := V
    representative := representative
    inverse := label
    label := rfl
    entry := D.placedBankEntry probe label source
    inverseVacuum := vac
    traceRead := traceRead
    cap := cap
    capScale := scale
    capRead := capRead
    traceCapRead := ?_ }⟩
  intro ⟨i,j⟩
  rw [capRead, unnormalizedPhysicalAtomChart_numbered, unnormalizedPhysicalAtomChart_numbered, star_mul,
    show star (C.codeAtomLength D.root) = C.codeAtomLength D.root from Complex.conj_ofReal _]
  have entry := congrArg (fun X : Matrix I I ℂ => X j i) vac
  change C.carriedAtomProbeChart N.representative D.root (j,i) D.root =
    star (C.carriedAtomProbeChart M.representative D.root (i,j) D.root) at entry
  let value := star (C.carriedAtomProbeChart M.representative D.root (i,j) D.root)
  let length := C.codeAtomLength D.root
  exact congrArg (embed (scale : P.field.K) * ·)
    ((mul_comm value length).trans (congrArg (length * ·) entry.symm))

end SymPlGH.TwoSorted.NativeBankShoreData

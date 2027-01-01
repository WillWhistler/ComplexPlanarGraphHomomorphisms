module

public import SymPlGH.Evaluation.Frames.SlotResolutionAlgebraic
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Frames.CompressedPassage
public import SymPlGH.Core.AlgebraicMatrixEntries
public import SymPlGH.Core.SubfieldMatrixEntries

/-!
# Algebraic entries of the frame of a code family

For a code family with algebraic crossings and a slot resolution with algebraic coordinates `ι`,
every piece of the compressed frame has algebraic entries: the fused self-passage and its coherent
exchanges, the slot automorphisms `α_g = ιᴴ Jᴴ ρ(g) J ι`, the fused slot points
`P ρ(swap) (units ⊗ 1) p` and the compressed slot images, and, for a carrier with algebraic
passages, the cable of its passages and the compressed passage `(1 ⊗ ιᴴ) c (ι ⊗ 1)`. The last two
hold in any conjugation-closed subfield of `ℂ` (`framePassage_mem`, `compPass_mem`), the algebraic
numbers being one (`SymPlGH.FieldEntries.algebraicSubfield`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.AlgEntries
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))

include alg

/-- The entries of the fused two-port exchange are algebraic. -/
theorem fR_algebraic : ∀ u v, IsAlgebraic ℚ (F.fR u v) := fun _ _ =>
  F.fusedCross_algebraic alg _ _

/-- The entries of the frame permutation action `fρ m π` are algebraic numbers. -/
theorem fρ_algebraic (m : ℕ) (π : Equiv.Perm (Fin (m + 2))) :
    ∀ u v, IsAlgebraic ℚ (F.fρ m π u v) := fun u v =>
  physicalExchangeRepresentation_algebraic _ _ _ (F.fR_algebraic alg) π u v

omit alg in
/-- The entries of the sector matrix of a sort word are algebraic numbers. -/
theorem sectorMat_algebraic {N : ℕ} (sort : Fin N → σ) :
    ∀ v x, IsAlgebraic ℚ (F.sectorMat sort v x) := fun v x => by
  rw [sectorMat, of_apply]
  exact indicator _

/-- The entries of the slot exchanges are algebraic. -/
theorem slotExchange_algebraic {n : ℕ} (sort : Fin (n + 2) → σ) (g : SlotPerm (F.slotCount sort)) :
    ∀ x y, IsAlgebraic ℚ (F.slotExchange sort g x y) :=
  mul (mul (conjTranspose (F.sectorMat_algebraic sort)) (F.fρ_algebraic alg n _))
    (F.sectorMat_algebraic sort)

/-- If the slot resolution has algebraic coordinates, then the entries of its slot-permutation
    action `α g` are algebraic. -/
theorem alpha_algebraic {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) (g : SlotPerm (F.slotCount sort)) :
    ∀ i j, IsAlgebraic ℚ (R.α g i j) := by
  rw [R.α_def g]
  exact mul (mul (conjTranspose hι) (F.slotExchange_algebraic alg sort g)) hι

/-- The entries of the fused slot point are algebraic numbers. -/
theorem fusedSlotPoint_algebraic {n : ℕ} (c : F.Pt) (i : Fin (n + 2)) :
    ∀ u v, IsAlgebraic ℚ (F.fusedSlotPoint c i u v) := by
  have hP : ∀ u v, IsAlgebraic ℚ ((F.fQ n) u v) := F.fQ_algebraic alg n
  have hρ := F.fρ_algebraic alg n
  have hcable : ∀ u v, IsAlgebraic ℚ ((horizontalCableMatrix (cableUnitMatrix (C := F.Pt) (n + 1))
      (1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ)) u v) := by
    unfold horizontalCableMatrix
    refine submatrix (kronecker (fun _ _ => ?_) one) _ _
    rw [cableUnitMatrix, of_apply]
    exact isAlgebraic_one
  have hp : ∀ u v, IsAlgebraic ℚ ((oneWireBasisPoint (fun _ : Fin 1 => c)) u v) := fun u v => by
    rw [oneWireBasisPoint, of_apply]
    exact indicator _
  exact mul (mul hP (mul (hρ _) hcable)) hp

/-- If the slot resolution has algebraic coordinates, then the entries of the compressed slot image
    are algebraic. -/
theorem compSlotImage_algebraic {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) (c : F.Pt) (i : Fin (n + 2)) :
    ∀ t u, IsAlgebraic ℚ (F.compSlotImage sort R c i t u) :=
  mul (conjTranspose hι) (mul (conjTranspose (F.sectorMat_algebraic sort))
    (F.fusedSlotPoint_algebraic alg c i))

omit alg in
/-- **The cable of the passages of a carrier has its entries in a subfield** when the passages have. -/
theorem framePassage_mem (S : Subfield ℂ) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {N : ℕ}
    (sort : Fin N → σ) (hP : ∀ s u v, (P.pass s) u v ∈ S) : ∀ u v, F.framePassage P sort u v ∈ S := fun u v => by
  change (List.ofFn fun i => passageBlock (P.pass (sort i)) (u.2 i) (v.1 i)).prod u.1 v.2 ∈ S
  refine SymPlGH.FieldEntries.list_prod _ ?_ _ _
  intro M hM
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
  exact fun a b => hP _ _ _

omit alg in
/-- **The compressed passage `(1 ⊗ ιᴴ) c (ι ⊗ 1)` has its entries in a conjugation-closed subfield** when the passages
of the carrier and the coordinates have. -/
theorem compPass_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S) {Y : Type} [Fintype Y]
    [DecidableEq Y] (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ)
    (hι : ∀ x i, ι x i ∈ S) (hP : ∀ s u v, (P.pass s) u v ∈ S) : ∀ u v, F.compPass P sort ι u v ∈ S :=
  SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.kronecker SymPlGH.FieldEntries.one
    (SymPlGH.FieldEntries.conjTranspose hS hι)) (F.framePassage_mem S P sort hP))
    (SymPlGH.FieldEntries.kronecker hι SymPlGH.FieldEntries.one)

omit alg in
/-- If the coordinates and the carrier passage are algebraic, then so are the entries of the
    compressed passage. -/
theorem compPass_algebraic {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {N : ℕ}
    (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) (hι : ∀ x i, IsAlgebraic ℚ (ι x i))
    (hP : ∀ s u v, IsAlgebraic ℚ ((P.pass s) u v)) :
    ∀ u v, IsAlgebraic ℚ (F.compPass P sort ι u v) := fun u v =>
  SymPlGH.FieldEntries.mem_algebraicSubfield.mp (F.compPass_mem _ SymPlGH.FieldEntries.starClosed_algebraicSubfield P
    sort ι (fun x i => SymPlGH.FieldEntries.mem_algebraicSubfield.mpr (hι x i))
    (fun s a b => SymPlGH.FieldEntries.mem_algebraicSubfield.mpr (hP s a b)) u v)

end SymPlGH.Evaluation.Frames.CodeFamily

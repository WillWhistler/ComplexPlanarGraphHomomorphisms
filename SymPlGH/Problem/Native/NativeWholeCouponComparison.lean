module

public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Problem.Native.NativeCurrentCouponTransport
public import SymPlGH.Problem.Native.NativeCarriedAtomProjector
public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates

/-!
# Transport a based current across a nonzero whole coupon

The coupon moves through both old-carrier rails. The two
output charts therefore have the same physical support.
Their ordered atom columns differ by a unitary diagonal
comparison and their placed projectors agree after scaling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {I X Y G : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype G] [DecidableEq G]

omit [DecidableEq X] [DecidableEq Y] [Fintype G] [DecidableEq G] in
/-- A coupon natural for the physical passage remains natural
for the two consecutive appearances of that passage. -/
theorem oldCarrierCable_natural
    (A : Matrix (I × X) (X × I) ℂ) (B : Matrix (I × Y) (Y × I) ℂ)
    (T : Matrix Y X ℂ) (natural : MatrixPassNatural A B T) :
    MatrixPassNatural (mixedProbePassage A (oppositeProbePassage A))
      (mixedProbePassage B (oppositeProbePassage B)) T := by
  have double {D : Type} (P : Matrix (I × D) (D × I) ℂ) :
      oppositeProbePassage (oppositeProbePassage P) = P := by
    ext ⟨i,d⟩ ⟨e,j⟩
    rfl
  have first :
      mixedProbePassage A (oppositeProbePassage A) = successiveCarrierPassage A A := by
    rw [mixedProbePassage, double, successiveCarrierPassage]
  have second :
      mixedProbePassage B (oppositeProbePassage B) = successiveCarrierPassage B B := by
    rw [mixedProbePassage, double, successiveCarrierPassage]
  rw [first, second]
  exact natural.successiveCarrier natural

/-- The nonzero old coupon identifies the original two physical
support projections. In the occupied coordinates the same
coupon is tensored with the explicit unitary chart comparison. -/
theorem wholeOldCarrier_couponComparison
    (A : Matrix (I × X) (X × I) ℂ) (B : Matrix (I × Y) (Y × I) ℂ)
    (T : Matrix Y X ℂ) (nonzero : T ≠ 0) (natural : MatrixPassNatural A B T)
    (J K₀ K₁ : Matrix (I × I) G ℂ)
    (kIso₀ : K₀ᴴ * K₀ = 1) (kIso₁ : K₁ᴴ * K₁ = 1)
    (β₀ : Matrix (G × X) (X × G) ℂ) (β₁ : Matrix (G × Y) (Y × G) ℂ)
    (betaCoiso : β₀ * β₀ᴴ = 1)
    (slide₀ : mixedProbePassage A (oppositeProbePassage A) * ((1 : Matrix X X ℂ) ⊗ₖ J) =
      (K₀ ⊗ₖ (1 : Matrix X X ℂ)) * β₀)
    (slide₁ : mixedProbePassage B (oppositeProbePassage B) * ((1 : Matrix Y Y ℂ) ⊗ₖ J) =
      (K₁ ⊗ₖ (1 : Matrix Y Y ℂ)) * β₁) :
    let U := K₁ᴴ * K₀
    K₀ * K₀ᴴ = K₁ * K₁ᴴ ∧ K₁ * U = K₀ ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      β₁ * (T ⊗ₖ (1 : Matrix G G ℂ)) = (U ⊗ₖ T) * β₀ := by
  intro U
  let C₀ := mixedProbePassage A (oppositeProbePassage A)
  let C₁ := mixedProbePassage B (oppositeProbePassage B)
  let IdH := (1 : Matrix (I × I) (I × I) ℂ)
  have whole : C₁ * (T ⊗ₖ IdH) = (IdH ⊗ₖ T) * C₀ :=
    oldCarrierCable_natural A B T natural
  have comparison : (K₀ ⊗ₖ T) * β₀ =
      (K₁ ⊗ₖ (1 : Matrix Y Y ℂ)) * (β₁ * (T ⊗ₖ (1 : Matrix G G ℂ))) := by
    calc
      _ = ((IdH ⊗ₖ T) * (K₀ ⊗ₖ (1 : Matrix X X ℂ))) * β₀ := by
        rw [← Matrix.mul_kronecker_mul, show IdH * K₀ = K₀ by simp [IdH], Matrix.mul_one]
      _ = ((IdH ⊗ₖ T) * C₀) * ((1 : Matrix X X ℂ) ⊗ₖ J) := by
        rw [Matrix.mul_assoc, ← slide₀, ← Matrix.mul_assoc]
      _ = C₁ * (T ⊗ₖ J) := by
        rw [← whole, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        simp [IdH]
      _ = _ := by
        rw [← Matrix.mul_assoc, ← slide₁, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]
  have supported : K₀ ⊗ₖ T = (K₁ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((β₁ * (T ⊗ₖ (1 : Matrix G G ℂ))) * β₀ᴴ) := by
    rw [← Matrix.mul_assoc, ← comparison, Matrix.mul_assoc, betaCoiso, Matrix.mul_one]
  have same := transportedCurrent_projection_eq K₀ K₁ kIso₀ kIso₁ T nonzero _ supported
  have changeChart : K₁ * U = K₀ := by
    rw [show U = K₁ᴴ * K₀ from rfl, ← Matrix.mul_assoc, ← same, Matrix.mul_assoc, kIso₀, Matrix.mul_one]
  have uIso : Uᴴ * U = 1 := by
    rw [show U = K₁ᴴ * K₀ from rfl, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc K₁ K₁ᴴ,
      ← same, Matrix.mul_assoc K₀ K₀ᴴ, kIso₀, Matrix.mul_one, kIso₀]
  have uCoiso : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl G)).mp uIso
  have cancel := congrArg ((K₁ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ·) comparison
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, kIso₁, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul] at cancel
  exact ⟨same, changeChart, uIso, uCoiso, cancel.symm⟩

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "D₀" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "η" => (1 : I → ℂ)
local notation "K" => physicalPinChart (physicalChannelNumbering colour)

/-- A chart-change on the same carried current preserves each
of its original atom lines and fixes the marked column. -/
theorem carriedCurrent_chartChange_atomReads
    (root : Atom) (line : D₀ root *ᵥ η = η)
    (V W : Matrix I I ℂ) (wIso : Wᴴ * W = 1)
    (vUnit : V *ᵥ η = η) (wUnit : W *ᵥ η = η)
    (U : Matrix Atom Atom ℂ)
    (chart : C.carriedAtomProbeChart W root * U = C.carriedAtomProbeChart V root) :
    (∀ a b, a ≠ b → U a b = 0) ∧ U root root = 1 ∧
      ∀ a, V * D₀ a = U a a • (W * D₀ a) := by
  let α := C.codeAtomLength root
  let K₀ := C.carriedAtomProbeChart V root
  let K₁ := C.carriedAtomProbeChart W root
  have read (b : Atom) : V * D₀ b = ∑ a, U a b • (W * D₀ a) := by
    ext i j
    have entry := congrArg (fun M : Matrix (I × I) Atom ℂ => M (i,j) b) chart
    change (K₁ * U) (i,j) b = K₀ (i,j) b at entry
    have lhs := congrFun (C.carriedAtomProbeChart_scaled V root b) (i,j)
    change (V * D₀ b) i j = α * K₀ (i,j) b at lhs
    rw [lhs, ← entry, Matrix.mul_apply, Finset.mul_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    have rhs := congrFun (C.carriedAtomProbeChart_scaled W root a) (i,j)
    change (W * D₀ a) i j = α * K₁ (i,j) a at rhs
    change α * (K₁ (i,j) a * U a b) = U a b * (W * D₀ a) i j
    rw [rhs]
    ac_rfl
  have selected (a b : Atom) : (V * D₀ b) * D₀ a = U a b • (W * D₀ a) := by
    rw [read b, Matrix.sum_mul, Finset.sum_eq_single a]
    · rw [Matrix.smul_mul, Matrix.mul_assoc, C.split.codeAtom_mul, ite_eq_left rfl]
    · intro k _ off
      rw [Matrix.smul_mul, Matrix.mul_assoc, C.split.codeAtom_mul, ite_eq_right off, Matrix.mul_zero, smul_zero]
    · simp
  have atoms (a : Atom) : V * D₀ a = U a a • (W * D₀ a) := by
    simpa only [Matrix.mul_assoc, C.split.codeAtom_mul, ite_true] using selected a a
  have diagonal (a b : Atom) (off : a ≠ b) : U a b = 0 := by
    have zero := selected a b
    rw [Matrix.mul_assoc, C.split.codeAtom_mul, ite_eq_right (Ne.symm off), Matrix.mul_zero] at zero
    have atomLive : D₀ a ≠ 0 := by
      intro dead
      have trace := C.split.codeAtom_trace a
      rw [dead, Matrix.trace_zero, C.oneMultiplicity, mul_one] at trace
      exact (Nat.cast_ne_zero.mpr (C.split.size_pos a).ne') trace.symm
    have live : W * D₀ a ≠ 0 := by
      intro h
      have empty := congrArg (Wᴴ * ·) h
      rw [← Matrix.mul_assoc, wIso, Matrix.one_mul, Matrix.mul_zero] at empty
      exact atomLive empty
    exact (smul_eq_zero.mp zero.symm).resolve_right live
  have fixed : U root root = 1 := by
    have action := congrArg (· *ᵥ η) (atoms root)
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, line, vUnit, wUnit] at action
    inhabit I
    have entry := congrFun action (default : I)
    simpa only [Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one] using entry.symm
  exact ⟨diagonal, fixed, atoms⟩

omit [Nonempty I] in
/-- Changing representatives of the same current leaves every
conjugated code atom fixed. Consequently the permutation used
by the current product is valid for either representative. -/
theorem carriedCurrent_chartChange_conjugates
    (V W : Matrix I I ℂ) (U : Matrix Atom Atom ℂ) (iso : Uᴴ * U = 1)
    (diagonal : ∀ a b, a ≠ b → U a b = 0)
    (atoms : ∀ a, V * D₀ a = U a a • (W * D₀ a)) (a : Atom) :
    V * D₀ a * Vᴴ = W * D₀ a * Wᴴ := by
  have norm : star (U a a) * U a a = 1 := by
    have read := congrArg (fun M : Matrix Atom Atom ℂ => M a a) iso
    rw [Matrix.mul_apply, Finset.sum_eq_single a] at read
    · simpa only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] using read
    · intro b _ off
      rw [diagonal b a off, mul_zero]
    · simp
  have project (Z : Matrix I I ℂ) :
      (Z * D₀ a) * (Z * D₀ a)ᴴ = Z * D₀ a * Zᴴ := by
    rw [Matrix.conjTranspose_mul, C.split.codeAtom_hermitian, ← Matrix.mul_assoc,
      Matrix.mul_assoc Z, C.split.codeAtom_mul, ite_eq_left rfl]
  have gram := congrArg (fun M : Matrix I I ℂ => M * Mᴴ) (atoms a)
  rw [project V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (U a a), norm, one_smul, project W] at gram
  exact gram

omit [Nonempty I] in
/-- Exact field tables of two placed projectors on the same
physical current agree after cross-multiplying their scalars. -/
theorem carriedCurrent_projectorTables_scaled
    (root : Atom) (V W : Matrix I I ℂ)
    (same : C.carriedAtomProbeChart V root * (C.carriedAtomProbeChart V root)ᴴ =
      C.carriedAtomProbeChart W root * (C.carriedAtomProbeChart W root)ᴴ)
    (Q₀ Q₁ : MarkedRectangularOperator R host host 0 0) (s₀ s₁ : P.field.K)
    (first : Q₀.table.map embed = embed s₀ •
      (C.physicalCarriedAtomChart V root * (C.physicalCarriedAtomChart V root)ᴴ))
    (second : Q₁.table.map embed = embed s₁ •
      (C.physicalCarriedAtomChart W root * (C.physicalCarriedAtomChart W root)ᴴ)) :
    s₁ • Q₀.table = s₀ • Q₁.table := by
  have physical : C.physicalCarriedAtomChart V root * (C.physicalCarriedAtomChart V root)ᴴ =
      C.physicalCarriedAtomChart W root * (C.physicalCarriedAtomChart W root)ᴴ := by
    simpa only [physicalCarriedAtomChart, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg (fun X : Matrix (I × I) (I × I) ℂ => K * X * Kᴴ) same
  apply Matrix.map_injective embed.injective
  change (s₁ • Q₀.table).map embed = (s₀ • Q₁.table).map embed
  rw [Matrix.map_smul' _ _ _ (map_mul embed), Matrix.map_smul' _ _ _ (map_mul embed),
    first, second, smul_smul, smul_smul, physical, mul_comm (embed s₁) (embed s₀)]

end SymPlGH.TwoSorted.NativeUniformCodeModel

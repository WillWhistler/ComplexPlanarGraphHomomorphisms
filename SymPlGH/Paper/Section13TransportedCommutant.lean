module

public import SymPlGH.Paper.Section13CableOfPassage
public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Core.SplitExpectationAtomEquiv
public import SymPlGH.Core.KrausChannelFixedPoints
public import SymPlGH.Core.RotatedGramChannel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transported commutant of a label code

Let `h` be a passage of a wire with colour set `I` through a wire `X`, and let
`T = successiveCablePassage h h` pass both legs of the matrices of the wire. Let `Π` be the projection
onto the commutant `𝒜` of the range of a split expectation of multiplicity one and one block size,
and let `Π'` be an orthogonal projection with `T (Π ⊗ 1) T^* = 1 ⊗ Π'` and the trace of `Π`.

This file proves, in the proof that the labels of a wire pass every wire the colours pass
(Section 13 of the paper):

* `transportedCommutant_algebra`: the range `𝒜'` of `Π'` is closed under adjoints and products,
  contains the identity matrix, its elements commute with the all-ones matrix (so they map the
  all-ones vector to a multiple of it), and `trace Π' = d`, the number of atoms of `𝒜`.
* `transportedCommutant_expectation`: if `Θ` is the map whose Choi operator is `Π'`, then
  `(n/d) Θ` is a normalized Gram channel, Hermitian and idempotent, fixing the identity matrix and
  the all-ones matrix. It fixes exactly the matrices commuting with the transposes of the columns of
  `Π'` and of their adjoints (`transported_fixed_iff`).
* `transportedCommutant_eq_of_le`: if `𝒜' ⊆ 𝒜` then `Π' = Π`.
* `transportedCommutant_eq_of_absorbs`: if the expectation `E` is equal to its transpose and
  `E ((n/d) Θ) = E`, then `Π' = Π`.

The Choi operator here is `adjacentChoiOperator`; with it, the map whose Choi operator is the
projection onto `𝒜'` has Kraus matrices spanning the transposes of `𝒜'`, which is why the
transpose of `E` enters the last statement.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.TransportedCommutant

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker ComplexOrder

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-! ### Slices of a passage of both legs -/

/-- The slice `S_{uv}(Y)` of `T`: apply `T` to `Y ⊗ e_v` and read the `e_u` component, a matrix of
the wire. -/
def entrySlice (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) (u v : X) (Y : Matrix I I ℂ) :
    Matrix I I ℂ :=
  Matrix.of fun x z => ∑ p : I × I, T (u, (x, z)) (p, v) * Y p.1 p.2

section Slices

variable (h : Matrix (X × I) (I × X) ℂ)

local notation "H" => passageBlock h

/-- The block sum `∑_{a,b} Y_{ab} h_{xa} h_{zb}`, an operator on `X`. -/
def blockSum (Y : Matrix I I ℂ) (x z : I) : Matrix X X ℂ :=
  ∑ a, ∑ b, Y a b • (H x a * H z b)

theorem entrySlice_successive (u v : X) (Y : Matrix I I ℂ) (x z : I) :
    entrySlice (successiveCablePassage h h) u v Y x z = blockSum h Y x z u v := by
  simp only [entrySlice, blockSum, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]
  rfl

variable {h} (blocks : CheckerboardBlockProjections h)
include blocks

theorem blockSum_mul_blockSum (Y Z : Matrix I I ℂ) (x m z : I) :
    blockSum h Y x m * blockSum h Z m z =
      ∑ a, ∑ b, ∑ e, (Y a b * Z b e) • (H x a * H m b * H z e) := by
  have term (a b c e : I) : (Y a b • (H x a * H m b)) * (Z c e • (H m c * H z e)) =
      (Y a b * Z c e) • (H x a * (H m b * H m c) * H z e) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.mul_assoc]
  unfold blockSum
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [term, blocks.rowProduct, ite_eq_left rfl]
  · intro c _ hcb
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [term, blocks.rowProduct, ite_eq_right (Ne.symm hcb), Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  · simp

theorem blockSum_mul (Y Z : Matrix I I ℂ) (x z : I) :
    blockSum h (Y * Z) x z = ∑ m, blockSum h Y x m * blockSum h Z m z := by
  simp only [blockSum_mul_blockSum blocks]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, blocks.columnSum, Matrix.mul_one]

theorem blockSum_conjTranspose (Y : Matrix I I ℂ) (x z : I) :
    (blockSum h Y x z)ᴴ = blockSum h Yᴴ z x := by
  simp only [blockSum, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (blocks.hermitian _ _).eq, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem blockSum_one (x z : I) :
    blockSum h (1 : Matrix I I ℂ) x z = if x = z then 1 else 0 := by
  have diagonal (a : I) : ∑ b, (1 : Matrix I I ℂ) a b • (H x a * H z b) = H x a * H z a := by
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb), zero_smul])
      (by simp), Matrix.one_apply_eq, one_smul]
  simp only [blockSum, diagonal, blocks.columnProduct]
  split_ifs with hxz
  · subst hxz
    exact blocks.rowSum x
  · simp

theorem blockSum_allOnes (x z : I) :
    blockSum h (Matrix.of fun _ _ => (1 : ℂ)) x z = 1 := by
  simp only [blockSum, Matrix.of_apply, one_smul, ← Finset.mul_sum, ← Finset.sum_mul, blocks.rowSum,
    Matrix.one_mul]

end Slices

/-! ### The slice laws for a passage of both legs -/

section SliceLaws

variable {h : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections h)
include blocks

local notation "T" => successiveCablePassage h h

/-- The slices respect the product of matrices: `S_{uv}(YZ) = ∑_w S_{uw}(Y) S_{wv}(Z)`. -/
theorem entrySlice_mul (u v : X) (Y Z : Matrix I I ℂ) :
    entrySlice T u v (Y * Z) = ∑ w, entrySlice T u w Y * entrySlice T w v Z := by
  ext x z
  simp only [entrySlice_successive, blockSum_mul blocks, Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

/-- The slices respect adjoints: `S_{uv}(Y)^* = S_{vu}(Y^*)`. -/
theorem entrySlice_conjTranspose (u v : X) (Y : Matrix I I ℂ) :
    (entrySlice T u v Y)ᴴ = entrySlice T v u Yᴴ := by
  ext x z
  rw [Matrix.conjTranspose_apply, entrySlice_successive, entrySlice_successive,
    ← blockSum_conjTranspose blocks, Matrix.conjTranspose_apply]

/-- The identity matrix passes: `S_{uv}(1) = [u = v] 1`. -/
theorem entrySlice_one (u v : X) :
    entrySlice T u v (1 : Matrix I I ℂ) = if u = v then 1 else 0 := by
  ext x z
  rw [entrySlice_successive, blockSum_one blocks]
  by_cases huv : u = v <;> by_cases hxz : x = z <;> simp [huv, hxz, Matrix.one_apply]

/-- The all-ones matrix passes: `S_{uv}(J) = [u = v] J`. -/
theorem entrySlice_allOnes (u v : X) :
    entrySlice T u v (Matrix.of fun _ _ => (1 : ℂ)) =
      if u = v then Matrix.of fun _ _ => (1 : ℂ) else 0 := by
  ext x z
  rw [entrySlice_successive, blockSum_allOnes blocks]
  by_cases huv : u = v <;> simp [huv, Matrix.one_apply]

end SliceLaws


/-! ### Vectors of `W ⊗ W ⊗ X` and the action of `T` -/

/-- A matrix of the wire from its entries. -/
def toMatrix (w : I × I → ℂ) : Matrix I I ℂ := Matrix.of fun i j => w (i, j)

theorem entries_toMatrix (w : I × I → ℂ) : entries (toMatrix w) = w := rfl

theorem toMatrix_entries (Y : Matrix I I ℂ) : toMatrix (entries Y) = Y := rfl

/-- The vector `∑_v R_v ⊗ e_v` of `W ⊗ W ⊗ X`. -/
def familyVec (R : X → Matrix I I ℂ) : (I × I) × X → ℂ := fun q => R q.2 q.1.1 q.1.2

/-- `Y` lies in the range of the projection `Q` of the matrices. -/
def InRange (Q : Matrix (I × I) (I × I) ℂ) (Y : Matrix I I ℂ) : Prop := Q *ᵥ entries Y = entries Y

theorem entries_add (Y Z : Matrix I I ℂ) : entries (Y + Z) = entries Y + entries Z := rfl

theorem entries_smul (c : ℂ) (Y : Matrix I I ℂ) : entries (c • Y) = c • entries Y := rfl

theorem entries_sum {ι : Type} (s : Finset ι) (M : ι → Matrix I I ℂ) :
    entries (∑ i ∈ s, M i) = ∑ i ∈ s, entries (M i) := by
  funext p
  simp only [entries, Matrix.sum_apply, Finset.sum_apply]

theorem InRange.zero (Q : Matrix (I × I) (I × I) ℂ) : InRange Q 0 := by
  unfold InRange
  rw [show entries (0 : Matrix I I ℂ) = (0 : I × I → ℂ) from rfl, Matrix.mulVec_zero]

theorem InRange.add {Q : Matrix (I × I) (I × I) ℂ} {Y Z : Matrix I I ℂ} (hY : InRange Q Y)
    (hZ : InRange Q Z) : InRange Q (Y + Z) := by
  unfold InRange at *
  rw [entries_add, Matrix.mulVec_add, hY, hZ]

theorem InRange.smul {Q : Matrix (I × I) (I × I) ℂ} {Y : Matrix I I ℂ} (c : ℂ) (hY : InRange Q Y) :
    InRange Q (c • Y) := by
  unfold InRange at *
  rw [entries_smul, Matrix.mulVec_smul, hY]

theorem InRange.sum {Q : Matrix (I × I) (I × I) ℂ} {ι : Type} (s : Finset ι) (M : ι → Matrix I I ℂ)
    (hM : ∀ i ∈ s, InRange Q (M i)) : InRange Q (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InRange.zero Q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

theorem entrySlice_zero (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) (u v : X) :
    entrySlice T u v 0 = 0 := by
  ext x z
  simp [entrySlice]

theorem mulVec_familyVec (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) (R : X → Matrix I I ℂ)
    (u : X) (o : I × I) :
    (T *ᵥ familyVec R) (u, o) = ∑ v, entrySlice T u v (R v) o.1 o.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, entrySlice, familyVec, Matrix.of_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

theorem kronecker_one_mulVec_familyVec (P : Matrix (I × I) (I × I) ℂ) (R : X → Matrix I I ℂ) :
    (P ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ familyVec R = familyVec fun v => toMatrix (P *ᵥ entries (R v)) := by
  funext ⟨p, v⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    familyVec, toMatrix, Matrix.of_apply, entries, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem one_kronecker_mulVec (Q : Matrix (I × I) (I × I) ℂ) (w : X × (I × I) → ℂ) (u : X) (o : I × I) :
    (((1 : Matrix X X ℂ) ⊗ₖ Q) *ᵥ w) (u, o) = (Q *ᵥ fun o' => w (u, o')) o := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single u (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    ite_eq_right (Ne.symm hb)) (by simp)]
  simp

theorem entrySlice_sum (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) (u v : X) {ι : Type}
    (s : Finset ι) (M : ι → Matrix I I ℂ) :
    entrySlice T u v (∑ i ∈ s, M i) = ∑ i ∈ s, entrySlice T u v (M i) := by
  ext x z
  simp only [entrySlice, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem entrySlice_smul (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) (u v : X) (c : ℂ)
    (Y : Matrix I I ℂ) : entrySlice T u v (c • Y) = c • entrySlice T u v Y := by
  ext x z
  simp only [entrySlice, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### The commutant of a code of multiplicity one -/

section Code

variable {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)
  (one : ∀ a, D.multiplicity a = 1)

local notation "P" => D.commutantChannel

include one in
theorem inRange_commutant_iff (Y : Matrix I I ℂ) :
    InRange P Y ↔ ∃ c : Fin D.blockCount → ℂ, Y = ∑ a, c a • D.codeAtom a := by
  constructor
  · exact D.coefficients_of_code_fixed one Y
  · rintro ⟨c, rfl⟩
    exact InRange.sum _ _ fun a _ => InRange.smul (c a) (D.commutantChannel_fixes_atom a)

include one in
theorem inRange_commutant_conjTranspose {Y : Matrix I I ℂ} (hY : InRange P Y) : InRange P Yᴴ := by
  obtain ⟨c, rfl⟩ := (inRange_commutant_iff D one Y).mp hY
  refine (inRange_commutant_iff D one _).mpr ⟨fun a => star (c a), ?_⟩
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (D.codeAtom_hermitian _).eq]

include one in
theorem inRange_commutant_mul {Y Z : Matrix I I ℂ} (hY : InRange P Y) (hZ : InRange P Z) :
    InRange P (Y * Z) := by
  obtain ⟨c, rfl⟩ := (inRange_commutant_iff D one Y).mp hY
  obtain ⟨e, rfl⟩ := (inRange_commutant_iff D one Z).mp hZ
  refine (inRange_commutant_iff D one _).mpr ⟨fun a => c a * e a, ?_⟩
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, D.codeAtom_mul,
    smul_ite, smul_zero, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Finset.sum_ite_eq', mul_comm]

theorem inRange_commutant_one : InRange P (1 : Matrix I I ℂ) := by
  have h := InRange.sum (Q := P) Finset.univ D.codeAtom fun a _ => D.commutantChannel_fixes_atom a
  rwa [D.codeAtom_sum] at h

include one in
theorem inRange_commutant_commute_allOnes (ones : E *ᵥ (fun _ => 1) = fun _ => 1)
    {Y : Matrix I I ℂ} (hY : InRange P Y) : Commute Y (Matrix.of fun _ _ => (1 : ℂ)) := by
  obtain ⟨c, rfl⟩ := (inRange_commutant_iff D one Y).mp hY
  refine (Commute.sum_left _ _ _ fun a _ => ((D.codeAtom_commutes_of_expectationFixed
    (Matrix.of fun _ _ => (1 : ℂ)) ones a).symm.smul_left (c a)))

theorem exists_root [Nonempty I] : Nonempty (Fin D.blockCount) := by
  by_contra empty
  rw [not_nonempty_iff] at empty
  have h := D.codeAtom_sum
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  obtain ⟨i⟩ := ‹Nonempty I›
  have := congrFun (congrFun h i) i
  simp at this

include one in
theorem trace_commutantChannel [Nonempty I] (uniform : ∀ a b, D.size a = D.size b) :
    Matrix.trace P = D.blockCount := by
  obtain ⟨root⟩ := exists_root D
  rw [← D.uniformAtomChart_projection root one fun a => uniform a root, Matrix.trace_mul_comm,
    D.uniformAtomChart_isometry root one fun a => uniform a root, Matrix.trace_one, Fintype.card_fin]

end Code

/-! ### The transported range -/

section Transport

variable {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)
  {h : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections h)
  {Q : Matrix (I × I) (I × I) ℂ}
  (transport : successiveCablePassage h h * (D.commutantChannel ⊗ₖ (1 : Matrix X X ℂ)) *
    (successiveCablePassage h h)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ Q)

local notation "P" => D.commutantChannel
local notation "T" => successiveCablePassage h h

include blocks transport

theorem transport_forward : T * (P ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ Q) * T := by
  obtain ⟨iso, -⟩ := CableOfPassage.successiveCable_unitary blocks
  rw [← transport, Matrix.mul_assoc _ Tᴴ T, iso, Matrix.mul_one]

theorem transport_backward : (P ⊗ₖ (1 : Matrix X X ℂ)) * Tᴴ = Tᴴ * ((1 : Matrix X X ℂ) ⊗ₖ Q) := by
  obtain ⟨iso, -⟩ := CableOfPassage.successiveCable_unitary blocks
  rw [← transport, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul]

/-- Slices of matrices of `𝒜` lie in `𝒜'`. -/
theorem inRange_entrySlice {Y : Matrix I I ℂ} (hY : InRange P Y) (u v : X) :
    InRange Q (entrySlice T u v Y) := by
  let R : X → Matrix I I ℂ := fun w => if w = v then Y else 0
  have fixed : (P ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ familyVec R = familyVec R := by
    rw [kronecker_one_mulVec_familyVec]
    congr 1
    funext w
    by_cases hw : w = v
    · simp only [R, hw, ↓reduceIte]
      exact congrArg toMatrix hY
    · simp only [R, hw, ↓reduceIte]
      exact congrArg toMatrix (InRange.zero P)
  have read (o : I × I) : (T *ᵥ familyVec R) (u, o) = entries (entrySlice T u v Y) o := by
    rw [mulVec_familyVec, Finset.sum_eq_single v]
    · simp [R, entries]
    · intro w _ hw
      simp [R, hw, entrySlice_zero]
    · simp
  have moved := congrArg (fun M => M *ᵥ familyVec R) (transport_forward D blocks transport)
  simp only [← Matrix.mulVec_mulVec, fixed] at moved
  funext o
  have := congrFun moved (u, o)
  rw [one_kronecker_mulVec, read] at this
  rw [this]
  exact congrArg (fun w => (Q *ᵥ w) o) (funext fun o' => (read o').symm)

/-- Every matrix of `𝒜'` is, at each `u`, a sum of slices of matrices of `𝒜`. -/
theorem exists_slice_family {Z : Matrix I I ℂ} (hZ : InRange Q Z) (u : X) :
    ∃ R : X → Matrix I I ℂ, (∀ v, InRange P (R v)) ∧
      ∀ u', ∑ v, entrySlice T u' v (R v) = if u' = u then Z else 0 := by
  obtain ⟨-, coiso⟩ := CableOfPassage.successiveCable_unitary blocks
  let w₀ : X × (I × I) → ℂ := fun q => if q.1 = u then entries Z q.2 else 0
  let y := Tᴴ *ᵥ w₀
  let R : X → Matrix I I ℂ := fun v => toMatrix fun p => y (p, v)
  have vec : familyVec R = y := rfl
  have fixed₀ : ((1 : Matrix X X ℂ) ⊗ₖ Q) *ᵥ w₀ = w₀ := by
    funext ⟨u', o⟩
    rw [one_kronecker_mulVec]
    by_cases hu : u' = u
    · simp only [w₀, hu, ↓reduceIte]
      exact congrFun hZ o
    · simp only [w₀, hu, ↓reduceIte]
      rw [show (fun _ : I × I => (0 : ℂ)) = 0 from rfl, Matrix.mulVec_zero]
      rfl
  have fixed : (P ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ y = y := by
    simp only [y, Matrix.mulVec_mulVec, transport_backward D blocks transport]
    rw [← Matrix.mulVec_mulVec, fixed₀]
  refine ⟨R, fun v => ?_, fun u' => ?_⟩
  · rw [← vec, kronecker_one_mulVec_familyVec] at fixed
    funext p
    exact congrFun fixed (p, v)
  · have back : T *ᵥ y = w₀ := by
      simp only [y, Matrix.mulVec_mulVec, coiso, Matrix.one_mulVec]
    ext x z
    have := congrFun back (u', (x, z))
    rw [← vec, mulVec_familyVec] at this
    rw [Matrix.sum_apply, this]
    by_cases hu : u' = u <;> simp [w₀, hu, entries]

variable (one : ∀ a, D.multiplicity a = 1)
include one

theorem transported_one [Nonempty X] : InRange Q (1 : Matrix I I ℂ) := by
  obtain ⟨u⟩ := ‹Nonempty X›
  have h := inRange_entrySlice D blocks transport (inRange_commutant_one D) u u
  rwa [entrySlice_one blocks, ite_eq_left rfl] at h

theorem transported_conjTranspose [Nonempty X] {Z : Matrix I I ℂ} (hZ : InRange Q Z) :
    InRange Q Zᴴ := by
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨R, hR, sum⟩ := exists_slice_family D blocks transport hZ u
  have read := sum u
  rw [ite_eq_left rfl] at read
  rw [← read, Matrix.conjTranspose_sum]
  refine InRange.sum _ _ fun v _ => ?_
  rw [entrySlice_conjTranspose blocks]
  exact inRange_entrySlice D blocks transport (inRange_commutant_conjTranspose D one (hR v)) v u

theorem transported_mul [Nonempty X] {Z Z' : Matrix I I ℂ} (hZ : InRange Q Z) (hZ' : InRange Q Z') :
    InRange Q (Z * Z') := by
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨R, hR, sum⟩ := exists_slice_family D blocks transport hZ u
  choose R' hR' sum' using fun θ : X => exists_slice_family D blocks transport hZ' θ
  have expand : Z * Z' = ∑ θ, ∑ v, entrySlice T u v (R θ * R' θ v) := by
    have read := sum u
    rw [ite_eq_left rfl] at read
    rw [← read, Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [entrySlice_mul blocks]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum']
    rw [Finset.sum_eq_single θ (fun w _ hw => by rw [ite_eq_right hw, Matrix.mul_zero]) (by simp), ite_eq_left rfl]
  rw [expand]
  exact InRange.sum _ _ fun θ _ => InRange.sum _ _ fun v _ =>
    inRange_entrySlice D blocks transport (inRange_commutant_mul D one (hR θ) (hR' θ v)) u v

theorem transported_commute_allOnes [Nonempty X] (ones : E *ᵥ (fun _ => 1) = fun _ => 1)
    {Z : Matrix I I ℂ} (hZ : InRange Q Z) : Commute Z (Matrix.of fun _ _ => (1 : ℂ)) := by
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨R, hR, sum⟩ := exists_slice_family D blocks transport hZ u
  have read := sum u
  rw [ite_eq_left rfl] at read
  rw [← read]
  refine Commute.sum_left _ _ _ fun v _ => ?_
  have c := (inRange_commutant_commute_allOnes D one ones (hR v)).eq
  have right := entrySlice_mul blocks u v (R v) (Matrix.of fun _ _ => (1 : ℂ))
  have left := entrySlice_mul blocks u v (Matrix.of fun _ _ => (1 : ℂ)) (R v)
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [entrySlice_allOnes blocks, ite_eq_right hw,
    Matrix.mul_zero]) (by simp), entrySlice_allOnes blocks, ite_eq_left rfl] at right
  rw [Finset.sum_eq_single u (fun w _ hw => by rw [entrySlice_allOnes blocks, ite_eq_right (Ne.symm hw),
    Matrix.zero_mul]) (by simp), entrySlice_allOnes blocks, ite_eq_left rfl] at left
  change _ * _ = _ * _
  rw [← right, ← left, c]

theorem mulVec_ones_of_commute {Z : Matrix I I ℂ} [Nonempty I]
    (c : Commute Z (Matrix.of fun _ _ => (1 : ℂ))) : ∃ t : ℂ, Z *ᵥ (fun _ => 1) = t • fun _ => 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨(Z *ᵥ fun _ => 1) i₀, ?_⟩
  funext x
  have hx := congrArg (fun M : Matrix I I ℂ => M x i₀) c.eq
  have h0 := congrArg (fun M : Matrix I I ℂ => M i₀ i₀) c.eq
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, one_mul] at hx h0
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [hx, ← h0]

/-- The normalized atom of the code: `(rank)^{-1/2}` times the minimal projection. -/
def normalizedAtom (root a : Fin D.blockCount) : Matrix I I ℂ :=
  (D.atomColumnLength root)⁻¹ • D.codeAtom a

omit blocks transport one in
theorem normalizedAtom_conjTranspose (root a : Fin D.blockCount) :
    (normalizedAtom D root a)ᴴ = normalizedAtom D root a := by
  have real : star (D.atomColumnLength root) = D.atomColumnLength root := Complex.conj_ofReal _
  rw [normalizedAtom, Matrix.conjTranspose_smul, star_inv₀, real, (D.codeAtom_hermitian a).eq]

omit blocks transport one in
theorem sum_normalizedAtom_mul (root : Fin D.blockCount) :
    ∑ a, normalizedAtom D root a * normalizedAtom D root a =
      ((D.size root : ℂ))⁻¹ • (1 : Matrix I I ℂ) := by
  have square : D.atomColumnLength root * D.atomColumnLength root = (D.size root : ℂ) := by
    change (Real.sqrt (D.size root : ℝ) : ℂ) * (Real.sqrt (D.size root : ℝ) : ℂ) = _
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [normalizedAtom, Matrix.smul_mul, Matrix.mul_smul, smul_smul, D.codeAtom_mul,
    ↓reduceIte]
  rw [← Finset.smul_sum, D.codeAtom_sum, ← mul_inv, square]

theorem transported_apply (root : Fin D.blockCount)
    (uniform : ∀ a, D.size a = D.size root) (u : X) (o o' : I × I) :
    Q o o' = ∑ a, ∑ v, entrySlice T u v (normalizedAtom D root a) o.1 o.2 *
      star (entrySlice T u v (normalizedAtom D root a) o'.1 o'.2) := by
  let B := D.uniformAtomChart root
  let M := T * (B ⊗ₖ (1 : Matrix X X ℂ))
  have entry (a : Fin D.blockCount) (v : X) (o : I × I) :
      M (u, o) (a, v) = entrySlice T u v (normalizedAtom D root a) o.1 o.2 := by
    simp only [M, B, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, entrySlice,
      Matrix.of_apply, normalizedAtom, SplitExpectationModel.uniformAtomChart,
      SplitExpectationModel.atomColumnMatrix, Matrix.smul_apply, smul_eq_mul]
  have factor : T * (P ⊗ₖ (1 : Matrix X X ℂ)) * Tᴴ = M * Mᴴ := by
    rw [← D.uniformAtomChart_projection root one uniform]
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B ⊗ₖ (1 : Matrix X X ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have read := congrFun (congrFun (transport.symm.trans factor) (u, o)) (u, o')
  simp only [kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at read
  rw [read, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, entry]

/-- The partial trace of `Π'` over the second leg is `1/s` times the identity. -/
theorem transported_partialTrace [Nonempty X] (root : Fin D.blockCount)
    (uniform : ∀ a, D.size a = D.size root) (x y : I) :
    ∑ z, Q (x, z) (y, z) = if x = y then ((D.size root : ℂ))⁻¹ else 0 := by
  obtain ⟨u⟩ := ‹Nonempty X›
  let S (a : Fin D.blockCount) (v : X) := entrySlice T u v (normalizedAtom D root a)
  have collapse : ∑ a, ∑ v, S a v * (S a v)ᴴ = ((D.size root : ℂ))⁻¹ • (1 : Matrix I I ℂ) := by
    have step (a : Fin D.blockCount) : ∑ v, S a v * (S a v)ᴴ =
        entrySlice T u u (normalizedAtom D root a * normalizedAtom D root a) := by
      simp only [S, entrySlice_conjTranspose blocks, normalizedAtom_conjTranspose,
        entrySlice_mul blocks]
    simp only [step]
    rw [← entrySlice_sum, sum_normalizedAtom_mul, entrySlice_smul, entrySlice_one blocks,
      ite_eq_left rfl]
  have := congrFun (congrFun collapse x) y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [← this]
  simp only [transported_apply D blocks transport one root uniform u, S]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

end Transport



/-! ### A projection onto a unital algebra closed under adjoints -/

section Algebra

variable {Q : Matrix (I × I) (I × I) ℂ}

/-- The column `z` of `Q`, read as a matrix of the wire. -/
def column (Q : Matrix (I × I) (I × I) ℂ) (z : I × I) : Matrix I I ℂ := Matrix.of fun x y => Q (x, y) z

variable (herm : Qᴴ = Q) (idem : Q * Q = Q)

include herm in
theorem projection_apply_symm (p q : I × I) : Q p q = star (Q q p) := by
  rw [← Matrix.conjTranspose_apply, herm]

include idem in
theorem column_inRange (z : I × I) : InRange Q (column Q z) := by
  funext p
  have := congrFun (congrFun idem p) z
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, column, entries, Matrix.of_apply] using this

theorem inRange_apply {Y : Matrix I I ℂ} (hY : InRange Q Y) (p : I × I) :
    ∑ r, Q p r * Y r.1 r.2 = Y p.1 p.2 :=
  congrFun hY p

/-- The reflected projection `Y ↦ (Q (Y^*))^*`, in entries. -/
def reflected (Q : Matrix (I × I) (I × I) ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => Q (q.2, q.1) (p.2, p.1)

include herm in
theorem reflected_mulVec (v : I × I → ℂ) (p : I × I) :
    (reflected Q *ᵥ v) p = star ((Q *ᵥ entries (toMatrix v)ᴴ) (p.2, p.1)) := by
  simp only [Matrix.mulVec, dotProduct, reflected, Matrix.of_apply, star_sum, star_mul',
    entries, toMatrix, Matrix.conjTranspose_apply, star_star]
  refine Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun q => ?_
  rw [projection_apply_symm herm]
  rfl

include herm idem in
/-- If the range of `Q` is closed under adjoints, `Q` commutes with `Y ↦ Y^*`:
`Q_{(c,e),(b,a)} = Q_{(a,b),(e,c)}`. -/
theorem reflected_eq (star_closed : ∀ Y, InRange Q Y → InRange Q Yᴴ) (a b c e : I) :
    Q (c, e) (b, a) = Q (a, b) (e, c) := by
  have rh : (reflected Q).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, reflected, Matrix.of_apply]
    exact (projection_apply_symm herm _ _).symm
  have ri : IsIdempotentElem (reflected Q) := by
    ext p q
    simp only [Matrix.mul_apply, reflected, Matrix.of_apply]
    have := congrFun (congrFun idem (q.2, q.1)) (p.2, p.1)
    rw [Matrix.mul_apply] at this
    rw [← this]
    refine Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun r => ?_
    rw [mul_comm]
    rfl
  have qh : Q.IsHermitian := herm
  have equal := eq_of_hermitianProjection_same_fixed (reflected Q) Q rh qh ri idem fun v => by
    constructor
    · intro hv
      have hY : InRange Q (toMatrix v)ᴴ := by
        funext p
        have := congrFun hv (p.2, p.1)
        rw [reflected_mulVec herm] at this
        have := congrArg star this
        rw [star_star] at this
        rw [this]
        rfl
      have := star_closed _ hY
      rwa [Matrix.conjTranspose_conjTranspose] at this
    · intro hv
      have hY := star_closed (toMatrix v) hv
      funext p
      rw [reflected_mulVec herm, hY]
      simp [entries, toMatrix]
  have := congrFun (congrFun equal (a, b)) (e, c)
  simpa only [reflected, Matrix.of_apply] using this

/-- The Kraus matrices `L_z = (column z)ᵀ` of the Choi inverse of `Q`. -/
abbrev krausOf (Q : Matrix (I × I) (I × I) ℂ) (z : I × I) : Matrix I I ℂ := adjacentKraus Q z

variable (mul_closed : ∀ Y Z, InRange Q Y → InRange Q Z → InRange Q (Y * Z))
  (star_closed : ∀ Y, InRange Q Y → InRange Q Yᴴ)

include idem mul_closed in
theorem krausOf_mul (w z : I × I) :
    krausOf Q w * krausOf Q z = ∑ r, (column Q z * column Q w) r.1 r.2 • krausOf Q r := by
  ext a b
  have closed := inRange_apply (mul_closed _ _ (column_inRange idem z) (column_inRange idem w)) (b, a)
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, adjacentKraus,
    Matrix.of_apply, column] at closed ⊢
  rw [Finset.sum_congr rfl fun j _ => mul_comm (Q (j, a) w) (Q (b, j) z), ← closed]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]

include idem mul_closed star_closed in
theorem krausOf_conjTranspose_mul (w z : I × I) :
    (krausOf Q w)ᴴ * krausOf Q z = ∑ r, (column Q z * (column Q w)ᴴ) r.1 r.2 • krausOf Q r := by
  ext a b
  have closed := inRange_apply (mul_closed _ _ (column_inRange idem z)
    (star_closed _ (column_inRange idem w))) (b, a)
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, adjacentKraus,
    Matrix.of_apply, column, Matrix.conjTranspose_apply] at closed ⊢
  rw [Finset.sum_congr rfl fun j _ => mul_comm (star (Q (a, j) w)) (Q (b, j) z), ← closed]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]

include herm idem mul_closed star_closed in
theorem column_coefficient_symm (w z r : I × I) :
    (column Q z * column Q w) r.1 r.2 = star ((column Q r * (column Q w)ᴴ) z.1 z.2) := by
  have left := inRange_apply (mul_closed _ _ (column_inRange idem z) (column_inRange idem w)) r
  have right := inRange_apply (mul_closed _ _ (column_inRange idem r)
    (star_closed _ (column_inRange idem w))) z
  rw [← left, ← right]
  simp only [Matrix.mul_apply, column, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', star_star, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p₂ _ => ?_
  rw [projection_apply_symm herm r (p₁, p₂), ← projection_apply_symm herm (p₁, m) z]
  ring

/-- The Kraus sum `∑_z L_z Y L_z^*`. -/
def krausSum (Q : Matrix (I × I) (I × I) ℂ) (Y : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ z, krausOf Q z * (Y * (krausOf Q z)ᴴ)

include herm idem mul_closed star_closed in
theorem krausOf_mul_krausSum (w : I × I) (Y : Matrix I I ℂ) :
    krausOf Q w * krausSum Q Y = krausSum Q Y * krausOf Q w := by
  have left : krausOf Q w * krausSum Q Y =
      ∑ z, ∑ r, (column Q z * column Q w) r.1 r.2 • (krausOf Q r * (Y * (krausOf Q z)ᴴ)) := by
    simp only [krausSum, Finset.mul_sum, ← Matrix.mul_assoc, krausOf_mul idem mul_closed,
      Finset.sum_mul, Matrix.smul_mul]
  have right : krausSum Q Y * krausOf Q w =
      ∑ z, ∑ r, star ((column Q z * (column Q w)ᴴ) r.1 r.2) • (krausOf Q z * (Y * (krausOf Q r)ᴴ)) := by
    simp only [krausSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    have adj : (krausOf Q z)ᴴ * krausOf Q w = ((krausOf Q w)ᴴ * krausOf Q z)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, adj, krausOf_conjTranspose_mul idem mul_closed star_closed,
      Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, Matrix.mul_sum, Matrix.mul_smul]
  rw [left, right, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => ?_
  rw [column_coefficient_symm herm idem mul_closed star_closed]

include herm idem mul_closed star_closed in
theorem krausOf_conjTranspose_mul_krausSum (w : I × I) (Y : Matrix I I ℂ) :
    (krausOf Q w)ᴴ * krausSum Q Y = krausSum Q Y * (krausOf Q w)ᴴ := by
  have adjoint : (krausSum Q Yᴴ)ᴴ = krausSum Q Y := by
    simp only [krausSum, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have := congrArg Matrix.conjTranspose (krausOf_mul_krausSum herm idem mul_closed star_closed w Yᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, adjoint] at this
  exact this.symm

include herm idem star_closed in
theorem adjointAdjacentFactor_gram :
    adjointAdjacentFactor Q * (adjointAdjacentFactor Q)ᴴ = Q := by
  ext ⟨a, b⟩ ⟨c, e⟩
  have square : Q * Qᴴ = Q := by rw [herm, idem]
  have := congrFun (congrFun square (e, c)) (b, a)
  rw [Matrix.mul_apply] at this
  simp only [Matrix.mul_apply, adjointAdjacentFactor, Matrix.conjTranspose_apply, Matrix.of_apply,
    starRingEnd_apply, star_star] at this ⊢
  rw [← reflected_eq herm idem star_closed a b e c, ← this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

include herm idem star_closed in
/-- The map whose Choi operator is `Q` is the Gram channel of `Q` itself. -/
theorem adjacentChoiOperator_normalizedGramChannel_self :
    adjacentChoiOperator (normalizedGramChannel Q 1) = Q := by
  rw [adjacentChoiOperator_normalizedGramChannel, adjointAdjacentFactor_gram herm idem star_closed,
    Nat.cast_one, inv_one, one_smul]

omit [DecidableEq I] in
theorem adjacentChoiOperator_injective {R R' : Matrix (I × I) (I × I) ℂ}
    (equal : adjacentChoiOperator R = adjacentChoiOperator R') : R = R' := by
  ext ⟨a, b⟩ ⟨c, e⟩
  exact congrFun (congrFun equal (b, e)) (a, c)

variable (s : ℕ)
  (partialTrace : ∀ x y, ∑ z, Q (x, z) (y, z) = if x = y then ((s : ℂ))⁻¹ else 0)

include herm idem star_closed partialTrace in
theorem sum_krausOf_mul_conjTranspose :
    ∑ z, krausOf Q z * (krausOf Q z)ᴴ = ((s : ℂ))⁻¹ • (1 : Matrix I I ℂ) := by
  have square : Q * Qᴴ = Q := by rw [herm, idem]
  ext x y
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have target : ∑ z, Q (y, z) (x, z) = if x = y then ((s : ℂ))⁻¹ else 0 := by
    rw [partialTrace]
    exact if_congr eq_comm rfl rfl
  rw [← target]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, adjacentKraus,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have := congrFun (congrFun square (w, x)) (w, y)
  rw [Matrix.mul_apply] at this
  simp only [Matrix.conjTranspose_apply] at this
  rw [this, reflected_eq herm idem star_closed y w w x]

include herm idem partialTrace in
theorem sum_conjTranspose_mul_krausOf :
    ∑ z, (krausOf Q z)ᴴ * krausOf Q z = ((s : ℂ))⁻¹ • (1 : Matrix I I ℂ) := by
  have square : Q * Qᴴ = Q := by rw [herm, idem]
  ext x y
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have target : ∑ z, Q (y, z) (x, z) = if x = y then ((s : ℂ))⁻¹ else 0 := by
    rw [partialTrace]
    exact if_congr eq_comm rfl rfl
  rw [← target]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, adjacentKraus,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have := congrFun (congrFun square (y, w)) (x, w)
  rw [Matrix.mul_apply] at this
  simp only [Matrix.conjTranspose_apply] at this
  rw [← this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq I] in
theorem adjacentKraus_smul (k : ℂ) (z : I × I) : adjacentKraus (k • Q) z = k • adjacentKraus Q z := by
  ext x y
  simp [adjacentKraus]

omit [DecidableEq I] in
theorem adjointAdjacentFactor_smul (k : ℂ) :
    adjointAdjacentFactor (k • Q) = star k • adjointAdjacentFactor Q := by
  ext p z
  simp [adjointAdjacentFactor]

omit [DecidableEq I] in
theorem adjacentChoiOperator_smul (k : ℂ) (R : Matrix (I × I) (I × I) ℂ) :
    adjacentChoiOperator (k • R) = k • adjacentChoiOperator R := by
  ext p q
  simp [adjacentChoiOperator]

/-- The scaled channel `s Θ`, in Gram form. -/
abbrev scaledChannel (Q : Matrix (I × I) (I × I) ℂ) (s : ℕ) : Matrix (I × I) (I × I) ℂ :=
  normalizedGramChannel ((s : ℂ) • Q) s

omit [DecidableEq I] in
theorem smul_normalizedGramChannel (hs : 0 < s) :
    (s : ℂ) • normalizedGramChannel Q 1 = scaledChannel Q s := by
  have live : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  unfold scaledChannel normalizedGramChannel
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, adjacentChoiOperator_smul,
    smul_smul, Nat.cast_one, inv_one, mul_one]
  congr 1
  rw [Complex.star_def, Complex.conj_natCast]
  field_simp

include herm idem star_closed partialTrace in
theorem scaledChannel_identity (hs : 0 < s) :
    scaledChannel Q s *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
  have live : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  apply normalizedGramChannel_identity _ hs
  simp only [adjacentKraus_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum, sum_krausOf_mul_conjTranspose herm idem star_closed s partialTrace,
    Complex.star_def, Complex.conj_natCast]
  congr 1
  field_simp

include herm idem partialTrace in
theorem scaledChannel_adjoint_identity (hs : 0 < s) :
    (scaledChannel Q s)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
  have live : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  apply normalizedGramChannel_adjoint_identity _ hs
  simp only [adjacentKraus_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum, sum_conjTranspose_mul_krausOf herm idem s partialTrace,
    Complex.star_def, Complex.conj_natCast]
  congr 1
  field_simp

include herm idem star_closed in
theorem scaledChannel_hermitian : (scaledChannel Q s).IsHermitian := by
  change (normalizedGramChannel _ _)ᴴ = _
  rw [normalizedGramChannel_adjoint, adjointAdjacentFactor_smul]
  unfold normalizedGramChannel
  congr 2
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    adjointAdjacentFactor_gram herm idem star_closed, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, herm, idem, star_star, mul_comm]

omit [DecidableEq I] in
theorem scaledChannel_mulVec (hs : 0 < s) (Y : Matrix I I ℂ) :
    scaledChannel Q s *ᵥ entries Y = entries ((s : ℂ) • krausSum Q Y) := by
  have live : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [scaledChannel, normalizedGramChannel_kraus]
  congr 1
  simp only [adjacentKraus_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum, krausSum, Complex.star_def, Complex.conj_natCast]
  congr 1
  field_simp

include herm idem star_closed partialTrace in
theorem scaledChannel_fixed_iff (hs : 0 < s) (Y : Matrix I I ℂ) :
    scaledChannel Q s *ᵥ entries Y = entries Y ↔
      ∀ z, Commute Y (krausOf Q z) ∧ Commute Y (krausOf Q z)ᴴ := by
  have live : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [normalizedGramChannel_fixed_iff_commutes_of_identities _ hs
    (scaledChannel_identity herm idem star_closed s partialTrace hs)
    (scaledChannel_adjoint_identity herm idem s partialTrace hs)]
  refine forall_congr' fun z => ?_
  rw [adjacentKraus_smul, Matrix.conjTranspose_smul]
  exact and_congr (Commute.smul_right_iff₀ live) (Commute.smul_right_iff₀ (star_ne_zero.mpr live))

include herm idem mul_closed star_closed partialTrace in
theorem scaledChannel_idempotent (hs : 0 < s) : IsIdempotentElem (scaledChannel Q s) := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec]
  have read : v = entries (toMatrix v) := rfl
  rw [read, scaledChannel_mulVec s hs]
  refine (scaledChannel_fixed_iff herm idem star_closed s partialTrace hs _).mpr fun z =>
    ⟨?_, ?_⟩
  · exact (show Commute (krausOf Q z) (krausSum Q (toMatrix v)) from
      krausOf_mul_krausSum herm idem mul_closed star_closed z _).symm.smul_left _
  · exact (show Commute (krausOf Q z)ᴴ (krausSum Q (toMatrix v)) from
      krausOf_conjTranspose_mul_krausSum herm idem mul_closed star_closed z _).symm.smul_left _

end Algebra

/-! ### The transported commutant -/

section Main

variable [Nonempty X] [Nonempty I] {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)
  (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a b, D.size a = D.size b)
  {h : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections h)
  {Q : Matrix (I × I) (I × I) ℂ} (projection : IsOrthProjection Q)
  (transport : successiveCablePassage h h * (D.commutantChannel ⊗ₖ (1 : Matrix X X ℂ)) *
    (successiveCablePassage h h)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ Q)

local notation "P" => D.commutantChannel
local notation "J" => (Matrix.of fun _ _ => (1 : ℂ) : Matrix I I ℂ)

include one uniform in
omit [Nonempty X] [Nonempty I] in
theorem card_eq_blockCount_mul_size (root : Fin D.blockCount) :
    (Fintype.card I : ℂ) = D.blockCount * D.size root := by
  have h1 := congrArg Matrix.trace D.codeAtom_sum
  rw [Matrix.trace_sum, Matrix.trace_one] at h1
  simp only [D.codeAtom_trace, one, mul_one, uniform _ root,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← h1]

include one uniform in
omit [Nonempty X] [Nonempty I] in
theorem card_div_blockCount (root : Fin D.blockCount) :
    (Fintype.card I : ℂ) / (D.blockCount : ℂ) = D.size root := by
  have live : (D.blockCount : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos root).ne'
  rw [card_eq_blockCount_mul_size D one uniform root]
  field_simp

include one uniform blocks transport in
/-- **The transported commutant is an algebra of the same dimension.** The range `𝒜'` of `Π'`
contains the identity matrix and is closed under adjoints and products; its elements commute with
the all-ones matrix, so that each maps the all-ones vector to a multiple of it; and `trace Π' = d`,
the number of atoms of the commutant `𝒜`. -/
theorem transportedCommutant_algebra (ones : E *ᵥ (fun _ => 1) = fun _ => 1)
    (trace : Q.trace = Matrix.trace P) :
    InRange Q (1 : Matrix I I ℂ) ∧ (∀ Y, InRange Q Y → InRange Q Yᴴ) ∧
      (∀ Y Z, InRange Q Y → InRange Q Z → InRange Q (Y * Z)) ∧
      (∀ Y, InRange Q Y → Commute Y J) ∧
      (∀ Y, InRange Q Y → ∃ t : ℂ, Y *ᵥ (fun _ => 1) = t • fun _ => 1) ∧
      Q.trace = D.blockCount :=
  ⟨transported_one D blocks transport one,
    fun _ hY => transported_conjTranspose D blocks transport one hY,
    fun _ _ hY hZ => transported_mul D blocks transport one hY hZ,
    fun _ hY => transported_commute_allOnes D blocks transport one ones hY,
    fun _ hY => mulVec_ones_of_commute D blocks transport one
      (transported_commute_allOnes D blocks transport one ones hY),
    trace.trans (trace_commutantChannel D one uniform)⟩

include one uniform blocks projection transport in
theorem transported_scaled_eq (Θ : Matrix (I × I) (I × I) ℂ) (choi : adjacentChoiOperator Θ = Q)
    (root : Fin D.blockCount) :
    ((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ = scaledChannel Q (D.size root) := by
  have star_closed := fun Y (hY : InRange Q Y) => transported_conjTranspose D blocks transport one hY
  have self : Θ = normalizedGramChannel Q 1 := adjacentChoiOperator_injective (by
    rw [choi, adjacentChoiOperator_normalizedGramChannel_self projection.hermitian projection.idempotent
      star_closed])
  rw [card_div_blockCount D one uniform root, self, smul_normalizedGramChannel _ (D.size_pos root)]

include one uniform blocks projection transport in
theorem transported_partialTrace_root (root : Fin D.blockCount) (x y : I) :
    ∑ z, Q (x, z) (y, z) = if x = y then ((D.size root : ℂ))⁻¹ else 0 :=
  transported_partialTrace D blocks transport one root (fun a => uniform a root) x y

include one uniform blocks projection transport in
theorem transported_fixed_iff (Θ : Matrix (I × I) (I × I) ℂ) (choi : adjacentChoiOperator Θ = Q)
    (Y : Matrix I I ℂ) :
    (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ) *ᵥ entries Y = entries Y ↔
      ∀ z, Commute Y (column Q z)ᵀ ∧ Commute Y ((column Q z)ᴴ)ᵀ := by
  obtain ⟨root⟩ := exists_root D
  rw [transported_scaled_eq D one uniform blocks projection transport Θ choi root,
    scaledChannel_fixed_iff projection.hermitian projection.idempotent
      (fun Y hY => transported_conjTranspose D blocks transport one hY) _
      (transported_partialTrace_root D one uniform blocks projection transport root)
      (D.size_pos root)]
  rfl

include one uniform blocks projection transport in
/-- **The map whose Choi operator is `Π'` is, after scaling, an expectation.** If
`adjacentChoiOperator Θ = Π'`, then `(n/d) Θ` is a normalized Gram channel, Hermitian and
idempotent, and it fixes the identity matrix and the all-ones matrix. -/
theorem transportedCommutant_expectation (ones : E *ᵥ (fun _ => 1) = fun _ => 1)
    (Θ : Matrix (I × I) (I × I) ℂ) (choi : adjacentChoiOperator Θ = Q) :
    (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ).IsHermitian ∧
      IsIdempotentElem (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ) ∧
      (∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
        0 < mass ∧ ((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ = normalizedGramChannel U mass) ∧
      (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ) *ᵥ entries (1 : Matrix I I ℂ) = entries 1 ∧
      (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  obtain ⟨root⟩ := exists_root D
  have herm := projection.hermitian
  have idem := projection.idempotent
  have star_closed := fun Y (hY : InRange Q Y) => transported_conjTranspose D blocks transport one hY
  have mul_closed := fun Y Z (hY : InRange Q Y) (hZ : InRange Q Z) =>
    transported_mul D blocks transport one hY hZ
  have trace2 := transported_partialTrace_root D one uniform blocks projection transport root
  have hs := D.size_pos root
  have fixed := transported_fixed_iff D one uniform blocks projection transport Θ choi
  rw [transported_scaled_eq D one uniform blocks projection transport Θ choi root] at fixed ⊢
  refine ⟨scaledChannel_hermitian herm idem star_closed _,
    scaledChannel_idempotent herm idem mul_closed star_closed _ trace2 hs,
    ⟨I × I, inferInstance, _, _, hs, rfl⟩,
    scaledChannel_identity herm idem star_closed _ trace2 hs, ?_⟩
  refine (fixed J).mpr fun z => ⟨?_, ?_⟩
  · have c := transported_commute_allOnes D blocks transport one ones (column_inRange idem z)
    have tJ : Jᵀ = J := rfl
    change _ * _ = _ * _
    rw [← tJ, ← Matrix.transpose_mul, ← Matrix.transpose_mul, c.eq]
  · have c := transported_commute_allOnes D blocks transport one ones
      (star_closed _ (column_inRange idem z))
    have tJ : Jᵀ = J := rfl
    change _ * _ = _ * _
    rw [← tJ, ← Matrix.transpose_mul, ← Matrix.transpose_mul, c.eq]

include one in
omit [Nonempty X] [Nonempty I] in
/-- **Equal dimensions.** If the range of `Π'` lies in the commutant `𝒜` and the traces agree,
then `Π' = Π`. -/
theorem transportedCommutant_eq_of_le (projection : IsOrthProjection Q) (trace : Q.trace = Matrix.trace P)
    (le : ∀ Y, InRange Q Y → InRange P Y) : Q = P := by
  have pq : P * Q = Q := by
    ext p z
    have := congrFun (le _ (column_inRange projection.idempotent z)) p
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, column, entries, Matrix.of_apply] using this
  have qp : Q * P = Q := by
    have := congrArg Matrix.conjTranspose pq
    rwa [Matrix.conjTranspose_mul, projection.hermitian, D.commutantChannel_hermitian.eq] at this
  have pp : P * P = P := D.commutantChannel_idempotent.eq
  have zero : ((P - Q)ᴴ * (P - Q)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, projection.hermitian, D.commutantChannel_hermitian.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, pp, pq, qp, projection.idempotent,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, trace]
    ring
  exact (sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp zero)).symm

include D in
omit [Nonempty X] [Nonempty I] in
theorem expectation_hermitian : E.IsHermitian := by
  rw [D.read]
  exact transportedGramChannel_hermitian _ _ _ (splitBlockKrausChannel_hermitian _ _)

include one in
omit [Nonempty X] [Nonempty I] in
/-- For an expectation equal to its transpose, the commutant is closed under transposition. -/
theorem inRange_commutant_transpose (transpose : Eᵀ = E) {Y : Matrix I I ℂ} (hY : InRange P Y) :
    InRange P Yᵀ := by
  have real (p q : I × I) : star (E p q) = E p q := by
    have hh := congrFun (congrFun (expectation_hermitian D).eq q) p
    have ht := congrFun (congrFun transpose q) p
    rw [Matrix.conjTranspose_apply] at hh
    rw [Matrix.transpose_apply] at ht
    rw [hh, ← ht]
  have conjFixed (Z : Matrix I I ℂ) (hZ : E *ᵥ entries Z = entries Z) :
      E *ᵥ entries (Z.map (starRingEnd ℂ)) = entries (Z.map (starRingEnd ℂ)) := by
    funext p
    have := congrArg star (congrFun hZ p)
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', real] at this
    simpa only [Matrix.mulVec, dotProduct, entries, Matrix.map_apply, starRingEnd_apply,
      mul_comm] using this
  have hstar := inRange_commutant_conjTranspose D one hY
  have key : InRange P ((Yᴴ).map (starRingEnd ℂ)) := by
    refine (D.commutantChannel_fixed_iff_commutes one _).mpr fun Z hZ => ?_
    have c := (D.commutantChannel_fixed_iff_commutes one _).mp hstar _ (conjFixed Z hZ)
    have := congrArg (fun M : Matrix I I ℂ => M.map (starRingEnd ℂ)) c.eq
    have zz : (Z.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Z := by
      ext i j
      simp
    simp only [Matrix.map_mul, zz] at this
    exact this
  have eq : (Yᴴ).map (starRingEnd ℂ) = Yᵀ := by
    ext i j
    simp
  rwa [eq] at key

include one uniform blocks projection transport in
/-- **The transported commutant is the commutant.** If the expectation `E` is equal to its
transpose and `E ((n/d) Θ) = E`, where `adjacentChoiOperator Θ = Π'`, then `Π' = Π`. -/
theorem transportedCommutant_eq_of_absorbs (trace : Q.trace = Matrix.trace P) (transpose : Eᵀ = E)
    (Θ : Matrix (I × I) (I × I) ℂ) (choi : adjacentChoiOperator Θ = Q)
    (absorbs : E * (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ) = E) : Q = P := by
  obtain ⟨root⟩ := exists_root D
  have star_closed := fun Y (hY : InRange Q Y) => transported_conjTranspose D blocks transport one hY
  have Fherm : (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ).IsHermitian := by
    rw [transported_scaled_eq D one uniform blocks projection transport Θ choi root]
    exact scaledChannel_hermitian projection.hermitian projection.idempotent star_closed _
  have back : ((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ * E = E := by
    have := congrArg Matrix.conjTranspose absorbs
    rwa [Matrix.conjTranspose_mul, Fherm.eq, (expectation_hermitian D).eq] at this
  have columns (z : I × I) : InRange P (column Q z) := by
    have tr : InRange P (column Q z)ᵀ := by
      refine (D.commutantChannel_fixed_iff_commutes one _).mpr fun Y hY => ?_
      have fixed : (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • Θ) *ᵥ entries Y = entries Y := by
        rw [← hY, Matrix.mulVec_mulVec, back]
      exact ((transported_fixed_iff D one uniform blocks projection transport Θ choi Y).mp fixed z).1
    simpa using inRange_commutant_transpose D one transpose tr
  refine transportedCommutant_eq_of_le D one projection trace fun Y hY => ?_
  have expand : Y = ∑ r, Y r.1 r.2 • column Q r := by
    ext x y
    have := congrFun hY (x, y)
    simp only [Matrix.mulVec, dotProduct, entries] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, column, Matrix.of_apply, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [expand]
  exact InRange.sum _ _ fun r _ => InRange.smul _ (columns r)

end Main

end SymPlGH.Paper.TransportedCommutant

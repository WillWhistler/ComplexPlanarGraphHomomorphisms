module

public import SymPlGH.Problem.Native.NativeBasedCurrentProduct

/-!
# The inverse of a native based current

The genuine adjoint of the original channel has the Kraus
matrices of the inverse unitary, in the permuted atom order.
Its occupied projector is placed on the original two sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "η" => (1 : I → ℂ)

/-- The inverse unitary carries each atom paired with the
original atom by the code permutation. -/
theorem inverseCurrent_atom (V : Matrix I I ℂ)
    (iso : Vᴴ * V = 1) (p : Equiv.Perm Atom)
    (atoms : ∀ a, V * A a * Vᴴ = A (p a)) (a : Atom) :
    (V * A a)ᴴ = Vᴴ * A (p a) := by
  rw [Matrix.conjTranspose_mul, (C.split.codeAtom_hermitian a).eq, ← atoms,
    ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ V, iso, Matrix.one_mul]

/-- The inverse channel is the original channel's genuine
adjoint, with its Kraus factors reindexed by the induced atom permutation. -/
theorem carriedCurrentChannel_adjoint (V : Matrix I I ℂ)
    (iso : Vᴴ * V = 1) (p : Equiv.Perm Atom)
    (atoms : ∀ a, V * A a * Vᴴ = A (p a)) :
    (C.carriedCurrentChannel V)ᴴ = C.carriedCurrentChannel Vᴴ := by
  let U := leftKrausFactor V (C.codeAtomMatrix.submatrix Prod.swap id)
  let K := leftKrausFactor Vᴴ (C.codeAtomMatrix.submatrix Prod.swap id)
  have columns : adjointAdjacentFactor U = K.submatrix id p := by
    ext ⟨i,j⟩ a
    exact congrArg (fun X : Matrix I I ℂ => X j i) (C.inverseCurrent_atom V iso p atoms a)
  have gram : adjointAdjacentFactor U * (adjointAdjacentFactor U)ᴴ = K * Kᴴ := by
    rw [columns, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ p _ p.bijective,
      Matrix.submatrix_id_id]
  change (normalizedGramChannel U 1)ᴴ = normalizedGramChannel K 1
  rw [normalizedGramChannel_adjoint]
  unfold normalizedGramChannel
  rw [gram]

/-- The raw inverse chart contains the adjoint of each
original column at the permuted atom. -/
theorem carriedAtomProbeChart_inverseEntry (root : Atom) (V : Matrix I I ℂ)
    (iso : Vᴴ * V = 1) (p : Equiv.Perm Atom)
    (atoms : ∀ a, V * A a * Vᴴ = A (p a)) (i j : I) (a : Atom) :
    C.carriedAtomProbeChart Vᴴ root (i,j) (p a) =
      star (C.carriedAtomProbeChart V root (j,i) a) := by
  let α := C.codeAtomLength root
  have real : star α = α := Complex.conj_ofReal _
  have entry : (Vᴴ * A (p a)) i j = star ((V * A a) j i) :=
    (congrArg (fun X : Matrix I I ℂ => X i j) (C.inverseCurrent_atom V iso p atoms a)).symm
  rw [C.carriedAtomProbeChart_entry, C.carriedAtomProbeChart_entry]
  change α⁻¹ * (Vᴴ * A (p a)) i j = star (α⁻¹ * (V * A a) j i)
  rw [entry, star_mul, star_inv₀, real, mul_comm]

variable [Nonempty I]

/-- Take the native channel's marked mate and recover the
actual projector of the inverse on the same shore. -/
theorem exists_nativeBasedCurrentInverse
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    {root : Atom} {classes : Setoid I}
    (M : NativeBasedCurrentPlacement C root classes)
    (p : Equiv.Perm Atom)
    (atoms : ∀ a, M.representative * A a * M.representativeᴴ = A (p a)) :
    ∃ inverse : NativeBasedCurrentPlacement C root classes, inverse.representative = M.representativeᴴ := by
  let V := M.representative
  let W := Vᴴ
  have iso : Wᴴ * W = 1 := by rw [show Wᴴ = V from Matrix.conjTranspose_conjTranspose _, M.coiso]
  have coiso : W * Wᴴ = 1 := by rw [show Wᴴ = V from Matrix.conjTranspose_conjTranspose _, M.iso]
  have unital : W *ᵥ η = η := by
    have read := congrArg (W *ᵥ ·) M.unit
    change W *ᵥ (V *ᵥ η) = W *ᵥ η at read
    rw [Matrix.mulVec_mulVec, show W * V = 1 from M.iso, Matrix.one_mulVec] at read
    exact read.symm
  let componentPermutation := M.componentPermutation.symm
  have components (i j : I) (off : Quotient.mk classes i ≠ componentPermutation (Quotient.mk classes j)) :
      W i j = 0 := by
    change star (M.representative j i) = 0
    rw [M.components j i (fun eq => off (((M.componentPermutation.symm_apply_eq).mpr eq).symm)), star_zero]
  have channel : NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel W) := by
    rw [← C.carriedCurrentChannel_adjoint V M.iso p atoms]
    exact M.channel.mate control.mirror control.conjugate control.compatible control.edge control.left control.right
  let U := leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)
  have native : NativeAnchoredChannel R host pins embed (normalizedGramChannel U 1) := channel
  obtain ⟨G,u,uLive,read⟩ := C.exists_nativeCarriedAtomProjector control.complete ‹Nonempty I› finite
    U Nat.one_pos native W iso coiso root (C.mem_carriedAtomKrausSpan W) control.mirror
    control.conjugate control.compatible control.edge control.left control.right
  exact ⟨⟨W,iso,coiso,unital,componentPermutation,components,channel,G,Units.mk0 u uLive,read⟩,rfl⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel

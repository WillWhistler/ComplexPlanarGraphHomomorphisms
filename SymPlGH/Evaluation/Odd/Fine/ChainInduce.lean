module

public import SymPlGH.Evaluation.Odd.Fine.ChainWire
public import SymPlGH.Evaluation.Odd.Fine.ColInduce

/-!
# The realization of the maps of openings along the extension of the reference
(Section 2)

See Section 2.

Let `ρ = chainStarAlgHom R' R`, `K = chainMat R' R`. A map `f` of the openings over the old reference
(a bimodule map) is induced to the openings over the extended reference, `realizeMat f = indMat K f`:
the left-linear map agreeing with `(K ⊗ 1) f` on the range of `K ⊗ 1` (`realizeMat_wire`). It is
right-linear for the elements `ρ(s)` of the old reference automatically
(`realizeMat_right_old`), and it is right-linear for all of the extended reference as soon as it is
right-linear for a set of elements generating the extended reference together with `ρ` of the old one
(`newNatural_of_generators`): the elements on which it is right-linear form a subalgebra.

The one hypothesis of the realization is this right linearity (`NewNatural`), the naturality of the map
for the passages of the new codes. Then `realizeExt f h` is a bimodule map over the extended reference
with `realizeExt f ∘ (K ⊗ 1) = (K ⊗ 1) ∘ f`; realization is multiplicative (`realizeMat_comp`), unital
(`realizeMat_id`), preserves adjoints (`realizeMat_adj`) and is injective (`realizeMat_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  {P : F.Carrier Y} {Q : F.Carrier Z} {T : F.Carrier W}

/-- The left action on the opening over the old reference is `t ⊗ₖ 1`. -/
theorem oldOpening_left (P : F.Carrier Y) (t : R.refAlg) :
    (oldOpening R P).left t = (t : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  change ((1 : Matrix (Fin k) (Fin k) ℂ)ᴴ * (t : Matrix (Fin k) (Fin k) ℂ) * 1) ⊗ₖ (1 : Matrix Y Y ℂ) = _
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The right action of the old reference on the opening, as a matrix. -/
abbrev oldRight (P : F.Carrier Y) (t : R.refAlg) : Matrix (Fin k × Y) (Fin k × Y) ℂ :=
  openedRight ((F.restrictSorts e).compMulOf old R.ι) R.unitCol
    ((F.restrictSorts e).compPass (Carrier.restrictSorts F e P) old R.ι) (t : Matrix (Fin k) (Fin k) ℂ)

/-- The right action of the extended reference on the opening, as a matrix. -/
abbrev extRight (P : F.Carrier Y) (t : R'.refAlg) : Matrix (Fin k' × Y) (Fin k' × Y) ℂ :=
  openedRight (F.compMulOf (extSort (e ∘ old) M new) R'.ι) R'.unitCol
    (F.compPass P (extSort (e ∘ old) M new) R'.ι) (t : Matrix (Fin k') (Fin k') ℂ)

/-- The right action on the opening over the old reference is the old right action. -/
theorem oldOpening_right (P : F.Carrier Y) (b : R.refAlgᵐᵒᵖ) :
    (oldOpening R P).right b = oldRight R P (unop b) := by
  change ((1 : Matrix (Fin k) (Fin k) ℂ)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * _ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ 1) = _
  simp only [conjTranspose_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- The matrix of a map of openings over the old reference. -/
abbrev fmat (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) : Matrix (Fin k × Z) (Fin k × Y) ℂ := f.mat
/-- The matrix of a map of old openings commutes with the old right actions. -/
theorem fmat_right (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) (s : R.refAlg) :
    fmat R f * oldRight R P s = oldRight R Q s * fmat R f := by
  have h := f.right_comm (op s)
  rw [oldOpening_right, oldOpening_right] at h
  exact h


/-- A map of openings over the old reference commutes with the left multiplications. -/
theorem leftLin_of_bimHom (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) :
    LeftLin ((F.restrictSorts e).compMulOf old R.ι) f.mat := by
  intro a
  have h := f.left_comm ⟨frobeniusLeftAction _ a, frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc⟩
  rwa [oldOpening_left, oldOpening_left] at h

/-- **The realization of a map of openings**: the induced map along `K`. -/
def realizeMat (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) :
    Matrix (Fin k' × Z) (Fin k' × Y) ℂ :=
  indMat (F.compMulOf (extSort (e ∘ old) M new) R'.ι) R.unitCol (chainMat R' R) (fmat R f)

include he in
/-- **`realize f ∘ (K ⊗ 1) = (K ⊗ 1) ∘ f`.** -/
theorem realizeMat_wire (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) :
    realizeMat R' R f * (chainMat R' R ⊗ₖ (1 : Matrix Y Y ℂ)) = (chainMat R' R ⊗ₖ (1 : Matrix Z Z ℂ)) * fmat R f :=
  indMat_wire R.specialDaggerFrobenius _ (chainMat_mul R' R he) (leftLin_of_bimHom R f)

/-- The realized matrix of a map of old openings is left-linear over the extended reference. -/
theorem leftLin_realizeMat (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) :
    LeftLin (F.compMulOf (extSort (e ∘ old) M new) R'.ι) (realizeMat R' R f) :=
  leftLin_indMat R'.specialDaggerFrobenius _ _

/-- The identity map of an opening over the old reference. -/
def bimId (P : F.Carrier Y) : Chains.BimHom (oldOpening R P) (oldOpening R P) :=
  ⟨1, fun _ => by rw [Matrix.one_mul, Matrix.mul_one], fun _ => by rw [Matrix.one_mul, Matrix.mul_one]⟩

include he in
/-- **Realization is faithful**, when no sort has more slots than labels in the extended frame. -/
theorem realizeMat_injective
    (hfull : ∀ a, Frames.slotCount (extSort (e ∘ old) M new) a ≤ Fintype.card (F.X a))
    {f g : Chains.BimHom (oldOpening R P) (oldOpening R Q)} (h : realizeMat R' R f = realizeMat R' R g) :
    f = g := by
  have := indMat_injective R.specialDaggerFrobenius (chainMat R' R) (chainMat_mul R' R he) _
    (F.chainCount_ne_zero (e ∘ old) M new hfull) (chainMat_iso R' R he) (leftLin_of_bimHom R f)
    (leftLin_of_bimHom R g) h
  cases f; cases g; cases this; rfl

end SymPlGH.Evaluation.Odd.Fine

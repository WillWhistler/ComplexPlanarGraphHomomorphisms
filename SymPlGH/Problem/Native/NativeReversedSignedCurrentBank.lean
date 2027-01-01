module

public import SymPlGH.Problem.Native.NativePaidSignedCurrentBank

/-!
# Traverse the chosen original word in either direction

The restricted cable determines the input support from its
output support. The finite bank therefore has a predecessor
for every output label. Its inverse placement is on the same
word with the same port order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {w : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R emb w p X}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)
  (W : NativePacketPassage A side colour)

local notation "Id" => (1 : Matrix X X ℂ)
local notation "J[" a
    "]" => C.carriedAtomProbeChart (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected a)) D.root

namespace NativeBankShoreData

/-- The fixed bank label is determined by its occupied projector
on the original two rails. -/
theorem label_eq_of_chartGram {a b : D.Label} (same : J[a]*J[a]ᴴ = J[b]*J[b]ᴴ) : a = b := by
  rw [← ActualCurrentBank.selected_label a,← ActualCurrentBank.selected_label b]
  apply (ActualCurrentBank.label_eq_iff _ _).mpr
  change LinearMap.range J[a].mulVecLin = LinearMap.range J[b].mulVecLin
  rw [← complexRowGram_range_eq J[a],← complexRowGram_range_eq J[b],same]

end NativeBankShoreData

namespace SignedBankCurrentCrossing

/-- The same whole cable conjugates the actual occupied input
projection to the output projection. -/
theorem projection_transport_of_slide {a b : D.Label}
    (transport : Matrix (Fin C.split.blockCount × X) (X × Fin C.split.blockCount) ℂ)
    (restricted : W.sameShoreEnd * (Id ⊗ₖ J[a]) = (J[b] ⊗ₖ Id) * transport)
    (cover : transport * transportᴴ = 1) :
    W.sameShoreEnd * (Id ⊗ₖ (J[a]*J[a]ᴴ))*W.sameShoreEndᴴ = (J[b]*J[b]ᴴ) ⊗ₖ Id := by
  let X₀ := Id ⊗ₖ J[a]
  let X₁ := J[b] ⊗ₖ Id
  have before : X₀*X₀ᴴ = Id ⊗ₖ (J[a]*J[a]ᴴ) := by
    unfold X₀
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have after : X₁*X₁ᴴ = (J[b]*J[b]ᴴ) ⊗ₖ Id := by
    unfold X₁
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have slide : W.sameShoreEnd * X₀ = X₁ * transport := restricted
  rw [← before,← after]
  calc
    _ = (W.sameShoreEnd*X₀)*(W.sameShoreEnd*X₀)ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = X₁*X₁ᴴ := by
      rw [slide,Matrix.conjTranspose_mul,Matrix.mul_assoc X₁,← Matrix.mul_assoc transport,cover,Matrix.one_mul]

/-- Read the occupied support equation of the exact bank restriction. -/
theorem projection_transport {a b : D.Label} (T : SignedBankCurrentCrossing D W a b) :
    W.sameShoreEnd * (Id ⊗ₖ (J[a]*J[a]ᴴ))*W.sameShoreEndᴴ = (J[b]*J[b]ᴴ) ⊗ₖ Id :=
  projection_transport_of_slide D W T.transport T.slide T.coiso

/-- The reverse transport of a named label has one underlying
input support. Both transports use the same old word. -/
theorem input_eq [Nonempty X] {a b c : D.Label}
    (T : SignedBankCurrentCrossing D W a c) (S : SignedBankCurrentCrossing D W b c) : a = b := by
  let F := W.sameShoreEnd
  have eq : F * (Id ⊗ₖ (J[a]*J[a]ᴴ))*Fᴴ = F * (Id ⊗ₖ (J[b]*J[b]ᴴ))*Fᴴ :=
    (T.projection_transport D W).trans (S.projection_transport D W).symm
  have before := congrArg (fun M => (Fᴴ * M) * F) eq
  have iso : Fᴴ*F = 1 := W.sameShoreEnd_unitary.1
  have cancel (p : Matrix (X × (I × I)) (X × (I × I)) ℂ) :
      (Fᴴ * (F*p*Fᴴ))*F = p := by
    rw [← Matrix.mul_assoc Fᴴ (F*p),← Matrix.mul_assoc Fᴴ F,iso,Matrix.one_mul,
      Matrix.mul_assoc,iso,Matrix.mul_one]
  rw [cancel,cancel] at before
  have projections : J[a]*J[a]ᴴ = J[b]*J[b]ᴴ := by
    let x : X := Classical.choice ‹Nonempty X›
    ext i j
    have atEntry := congrArg (fun (M : Matrix (X × (I × I)) (X × (I × I)) ℂ) => M (x,i) (x,j)) before
    simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul] using atEntry
  exact D.label_eq_of_chartGram projections

end SignedBankCurrentCrossing

namespace NativePacketPassage

variable [Nonempty I] [Nonempty X]

end NativePacketPassage
end SymPlGH.TwoSorted

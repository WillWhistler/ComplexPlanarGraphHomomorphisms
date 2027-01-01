module

public import SymPlGH.Evaluation.Ordinary.ClassExtraCodePass

/-!
# The odd extras of an ordinary sheet and their passage

See Section 17. The extras of the first opening of an
ordinary sheet are the normalised odd field states of the odd residues `r < h` with `W(r) ≠ 0`, the
split tilde and the left action tilde on `Xᵛ` of a reference odd residue (`OddExtra`, `oddExtraMat`).
The code passes all of them (`oddExtras_code_passes`): this is the field `code_passes` of the
extension of the first opening by the extras.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The odd extras**: the field states of the live odd residues, the split tilde and the left
action tilde on `Xᵛ`. -/
inductive OddExtra : Word Unit → Word Unit → Type
  | field (r : ℕ) (hr : Odd r) (hrh : r < L.period) (hW : ∃ a, liftMoment L a r ≠ 0) :
      OddExtra .empty pair
  | split : OddExtra pair (.tensor pair (.letter ()))
  | leftAct : OddExtra (.tensor (.letter ()) pair) pair

/-- The matrices of the odd extras, for the reference residue `r₀` and normalisation `c₀`. -/
def oddExtraMat (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ) :
    {X Y : Word Unit} → OddExtra L X Y → Mat (liftAlph L hdiag frt).dim X Y
  | _, _, .field r _ _ _ =>
    pairStateMat (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt)) (fieldT L r)
  | _, _, .split => splitTilde (triangleDataOfLift L hdiag) (liftPhi L r₀ c₀)
  | _, _, .leftAct => leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r₀ c₀)

/-- **The code passes every odd extra** (Lemma 17.7), in the form of the extension field. -/
theorem oddExtras_code_passes (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) {X Y : Word Unit} (g : OddExtra L X Y) :
    codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) Y *
        ((1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ) ⊗ₖ
          oddExtraMat L hdiag frt r₀ c₀ g) =
      (oddExtraMat L hdiag frt r₀ c₀ g ⊗ₖ
        (1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ)) *
        codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) X := by
  cases g with
  | field r hr hrh hW => exact fieldState_code_passes_lift L hdiag scale frt hr hrh hW
  | split => exact splitTilde_code_passes_lift L hdiag scale frt hr₀ hrh₀ hc₀ hW₀
  | leftAct => exact leftActDualTilde_code_passes_lift L hdiag scale frt hr₀ hrh₀ hc₀ hW₀

end SymPlGH.Evaluation.Ordinary

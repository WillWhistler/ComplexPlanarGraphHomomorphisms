module

public import SymPlGH.Evaluation.Ordinary.ClassLeftBend

/-!
# The code passes the odd extras on the first opening of an ordinary sheet

See Section 17. For a typed family on the code
alphabet whose pair passage is the cabled four-cycle and a code input with projection `P_K`, a map
the code passes satisfies the extension field `passK Y (1 ⊗ g) = (g ⊗ 1) passK X`
(`codePassK_of_codePasses`). On the first opening of an ordinary sheet (`liftTypedFamily`,
`liftCodeOpeningInput`) the code passes the split tilde and the left action tilde of every odd
residue `r < h` with `W(r) ≠ 0` (`splitTilde_code_passes_lift`, `leftActDualTilde_code_passes_lift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local notation "Ast" => (Word.letter () : Word Unit)

/-- **The extension field from `CodePasses`**: `passK Y (1 ⊗ g) = (g ⊗ 1) passK X`. -/
theorem codePassK_of_codePasses {n : ℕ} {D : TriangleData n}
    {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (Φ : TypedFamily (codeAlphabet D PK))
    (hc : ∀ W, Φ.passage.c pair W = crossing (codeAlphabet D PK) (codeCross D PK) pair W)
    (Kin : CodeOpeningInput Φ.passage) (hK : Kin.code = PK) {X Y : Word Unit}
    {g : Mat (codeAlphabet D PK).dim X Y} (hg : CodePasses D PK g) :
    codePassK Φ Kin Y *
        ((1 : Matrix (Index (codeAlphabet D PK).dim pair) (Index (codeAlphabet D PK).dim pair) ℂ) ⊗ₖ g) =
      (g ⊗ₖ (1 : Matrix (Index (codeAlphabet D PK).dim pair) (Index (codeAlphabet D PK).dim pair) ℂ)) *
        codePassK Φ Kin X := by
  rw [codePassK_eq, codePassK_eq, hc, hc, hK]
  exact (codePasses_iff D PK g).mp hg

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The code alphabet of an ordinary sheet. -/
abbrev liftAlph (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) : Alphabet Unit :=
  codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))

/-- The crossing of the pair is natural for every generated map of the code alphabet of an
ordinary sheet. -/
theorem lift_natR (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {Y Z : Word Unit}
    {g : Mat (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))).dim Y Z}
    (hg : g ∈ (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))).homSpan Y Z) :
    NaturalRight (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))))
      (codeCross (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))) pair g := by
  exact (naturalRight_iff _ _ pair g).mpr ((liftTypedFamily L hdiag scale frt).passage.natural_right pair hg)

/-- The passage of the code pair past the pair stays in the code. -/
theorem lift_natPK (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) :
    NaturalLeft (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))))
      (codeCross (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))))
      (X := pair) (X' := pair) (codePK (codeAtomsOf (liftCodeModel L frt)) :
        Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) pair := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  exact naturalLeft_of_letters _ _ _ (fun _ => code_naturalLeft (triangleDataOfLift L hdiag)
    (codePK (codeAtomsOf (liftCodeModel L frt))) (codePK_proj _) (codePK_cup _)
    (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt)).left) pair

/-- **(Lemma 17.7) for the split tilde on the first opening of an ordinary sheet.** -/
theorem splitTilde_code_passes_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt)
        (.tensor pair Ast) *
        ((1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ) ⊗ₖ
          (splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c) :
            Mat (liftAlph L hdiag frt).dim pair (.tensor pair Ast))) =
      ((splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c) :
          Mat (liftAlph L hdiag frt).dim pair (.tensor pair Ast)) ⊗ₖ
        (1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ)) *
        codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) pair :=
  codePassK_of_codePasses (liftTypedFamily L hdiag scale frt) (fun _ => rfl)
    (liftCodeOpeningInput L hdiag scale frt) rfl
    (splitTilde_codePasses_of (fun hg => lift_natR L hdiag scale frt hg)
      (codePK_proj (codeAtomsOf (liftCodeModel L frt))).idempotent (lift_natPK L hdiag scale frt)
      (splitBent_codePasses L hdiag scale frt hr hrh hc hW))

/-- **(Lemma 17.7) for the left action tilde on the first opening of an ordinary sheet.** -/
theorem leftActDualTilde_code_passes_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) pair *
        ((1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ) ⊗ₖ
          (leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c) :
            Mat (liftAlph L hdiag frt).dim (.tensor Ast pair) pair)) =
      ((leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c) :
          Mat (liftAlph L hdiag frt).dim (.tensor Ast pair) pair) ⊗ₖ
        (1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ)) *
        codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt)
          (.tensor Ast pair) :=
  codePassK_of_codePasses (liftTypedFamily L hdiag scale frt) (fun _ => rfl)
    (liftCodeOpeningInput L hdiag scale frt) rfl
    (leftActDualTilde_codePasses_of (fun hg => lift_natR L hdiag scale frt hg)
      (leftBent_codePasses L hdiag scale frt hr hrh hc hW))

end Lift

end SymPlGH.Evaluation.Ordinary

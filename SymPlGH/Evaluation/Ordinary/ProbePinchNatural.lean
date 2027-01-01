module

public import SymPlGH.Evaluation.Ordinary.ProbeNatural
public import SymPlGH.Evaluation.Ordinary.ClassExtraCodePass

/-!
# The aggregate probe is natural for the passage past every word

Lemmas 17.8 and 17.9: the aggregate probe `P_zero`
(the pinching by the code atoms) is an actual idempotent, natural for the passage of the pair past
one strand (`lift_pairCross_pinch`), hence past every word (`naturalLeft_of_letters`,
`pinch_natE`), and it passes every generated map (`pinch_hgen`). These are the three inputs of the
code-natural presentation of the values read at the aggregate probe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word Matrix
open scoped Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The aggregate probe is idempotent.** -/
theorem pinch_idem (frt : OrdinaryFRT M) :
    pinchChannel (liftAtoms L frt) * pinchChannel (liftAtoms L frt) = pinchChannel (liftAtoms L frt) :=
  (pinch_orth (liftAtoms L frt)).idempotent

/-- **The aggregate probe is natural for the passage of the pair past every word** (for Lemma 17.16). -/
theorem pinch_natE (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    (W : Word Unit) :
    NaturalLeft (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)))
      (codeCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) (X := pair) (X' := pair)
      (pinchChannel (liftAtoms L frt)) W :=
  naturalLeft_of_letters _ _ _ (fun _ => (naturalLeft_iff
    (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)))
    (codeCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) (X := pair) (X' := pair)
    (pinchChannel (liftAtoms L frt)) (.letter ())).mpr (lift_pairCross_pinch L hdiag scale frt)) W

/-- **The aggregate probe passes every generated map.** -/
theorem pinch_hgen (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {X Y : Word Unit}
    {g : Matrix (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Y)
      (cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) X) ℂ}
    (hg : g ∈ (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))).homSpan X Y) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt)) g :=
  projPasses_of_natural _ (lift_natR L hdiag scale frt hg)

end SymPlGH.Evaluation.Ordinary

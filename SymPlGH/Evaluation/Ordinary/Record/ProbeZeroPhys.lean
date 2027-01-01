module

public import SymPlGH.Evaluation.Ordinary.Record.ProbeZero
public import SymPlGH.Evaluation.Ordinary.Record.PinchAll
public import SymPlGH.Evaluation.Ordinary.Record.LineOddClosed
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural

/-!
# The zero case for the probe charge of the lines

See Section 17. On the physical palette of
an ordinary sheet, the field state of every line letter moves the aggregate probe by its transport
(`physLineState_moves`), whose restriction to the probe is the probe charge of the letter in `Γ_E`.
The aggregate probe is idempotent, natural for the passage past every word and passes every
generated map (`pinch_idem`, `pinch_natE`, `pinch_hgen`); so, once it passes the physical coupons of
the roles of correct parity other than the blocks (`RolesPass` at the pinching), the values have a
probe-natural presentation, and every input whose consumed lines have nontrivial total probe charge
has value zero (`hzero_probeCharge_of_roles`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The field state of a line letter moves the aggregate probe by its transport** (Lemma 17.8). -/
theorem physLineState_moves (ℓ : LineLetter N) :
    ProbeMoves (D := triangleDataOfLift Lf hdiag) (PK := codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (codeAtomsOf (liftCodeModel Lf frt)) (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)
      (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ) ⇑(lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ) := by
  have key : ∀ a' : CompiledLetter N, a' = CompiledLetter.ofLine ℓ →
      ProbeMoves (D := triangleDataOfLift Lf hdiag) (PK := codePK (codeAtomsOf (liftCodeModel Lf frt)))
        (codeAtomsOf (liftCodeModel Lf frt)) (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a')
        (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' ⟨0, Lf.order_pos⟩)
        ⇑(lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ) := by
    rintro a' rfl
    have h := probeMoves_of_laws (D := triangleDataOfLift Lf hdiag) (PK := codePK (liftAtoms Lf frt))
      (C := liftAtoms Lf frt) (fun a => transpose_mem_code (liftCodeModel Lf frt) a)
      (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word
      (σ := (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state)
      (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).2 (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
    exact h
  exact key _ ((compiledLetterIdx N).symm_apply_apply _)

/-- The commutative group `Γ_E` of the probe charges of the lines. -/
abbrev lineProbeCommGroup : CommGroup (lineProbeGroup Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀) :=
  probeCommGroup _ (lineProbeCharge_commute Lf hdiag scale frt hr₀ hrh₀ hW₀
    (oddProbeTransportsCommute_lift Lf hdiag scale frt hr₀ hrh₀ hW₀))

/-- **The zero case of the value identity for the probe charge of the lines** (Lemma 17.9):
given the passing of the physical coupons of the roles of correct parity other
than the blocks by the aggregate probe, every input whose consumed lines have nontrivial total
probe charge has value zero. -/
theorem hzero_probeCharge_of_roles (hN : 0 < N) (hNe : Even N) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
    (hroles : RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (pinchChannel (liftAtoms Lf frt))) :
    letI := lineProbeCommGroup P Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀
    ∀ G', chargeOf (lineProbeChargeOf Lf hdiag scale frt hr₀ hrh₀ hW₀) (consumedLines hN (code G').2.1) ≠ 1 →
      value P G'.val.val = 0 := by
  let _ := lineProbeCommGroup P Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀
  exact hzero_of_probePresentation P P.field.complexEmbedding hN code
    (lineProbeGroup Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀).subtype Subtype.val_injective
    (lineProbeChargeOf Lf hdiag scale frt hr₀ hrh₀ hW₀) (T := lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physLineState_moves P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (fun ℓ _ hX => probeTransport_mem (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
      (liftAtoms_transpose Lf frt) hX)
    (fun ℓ x => rfl)
    (fun G => pinchPresentation P Lf hdiag scale frt hr₀ hrh₀ hW₀ hN hNe hper code hcode
      (pinch_hgen Lf hdiag scale frt) (pinch_idem Lf frt) (pinch_natE Lf hdiag scale frt) hroles G)

end SymPlGH.Evaluation.Ordinary.TypedRecord

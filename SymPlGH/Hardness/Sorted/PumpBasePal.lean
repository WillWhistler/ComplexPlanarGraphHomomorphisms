module

public import SymPlGH.Hardness.Sorted.PumpBaseData
public import SymPlGH.Hardness.Sorted.PumpBaseAccess

/-!
# (Section 28): base access of the pump palette

See Section 28. For the lift of a
nonhard sorted edge with its paid fixed pump, drawings of the threaded atom
and of its conjugate mirror, and a tied binary frame on the frame of the
tied-free binaries of the pump palette, the drawn data of the pump palette
(`PumpCtor.drawnBaseData_pumpPal`) give base access of the pump palette for
the tie group of the frame (`baseAccess_pumpPal`), once the cube has at
least one bit.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement SymPlGH.GHStatement Channel Pump SymPlGH.Hardness.Ordinary
open SymPlGH.HolantNetwork PlanarHom.Complexity.MixedCode SymPlGH.Assembly SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open ThreadPumpAtom ThreadClauseProof
open scoped BigOperators Classical ComplexConjugate

/-- **Base access of the pump palette** (for Theorem 28.1) for the tie
group of a tied binary frame on the frame of its tied-free binaries. -/
theorem baseAccess_pumpPal :
    ∀ {e : ℕ} (F : ExactFieldPresentation) (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e)
      (F₀ : ExactFieldPresentation) (old : F₀.K →+* F.K) (l r q : ℕ) (B : Fin l → Fin r → F₀.K)
      (D : TwinPhaseCompletionData F₀ l r q q) (κ : F₀.K) (w : Fin 2 → ℕ) (k : ℕ)
      (lab : Fin q ≃ Lab k e × Fin a)
      (Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)))
      (d : ℕ) (cube : Fin d ≃ Cube e) (blk : Fin k)
      (_hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
      (_hK : (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)).IsHadamard)
      (_hfix : RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)))
      (_tors : ∀ i j, D.core i j ^ D.period = 1) (S : D.PaidQuotientPump 0) (i₀ : Fin q)
      (_hpos : 0 < S.real_table i₀ i₀)
      (_hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ),
      (∀ z, F.complexEmbedding (old z) = F₀.complexEmbedding z) → κ ≠ 0 →
      (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y)) →
      (∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s) →
      (∀ s, w s ≠ 0) → ¬ IsTuringHard (EdgeProblem.sorted F₀ B).member.2 →
      AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk T →
      AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk (Cycles.mirrorT T) →
      ∀ {G : Type} [Fintype G] (group : Fin e → G) (frame : TiedBinaryFrame group F.K),
        frame.matrices = Cycles.frameZero F (pumpPal a ρ T) → 0 < e →
        Cycles.BaseAccess (EdgeProblem.sorted F₀ B).member.2 group F (pumpPal a ρ T) cube := by
  intro e F a ρ T F₀ old l r q B D κ w k lab Rc d cube blk hρ hK hfix tors S i₀ hpos hcube hold hκ
    scaled hwid hw notHard hdr hdrm G _ group frame hframe he
  exact baseAccess_of_atomData group F cube he
    (drawnBaseData_pumpPal F a ρ T F₀ old l r q B D κ w k lab Rc d cube blk hρ hK hfix tors S i₀ hpos
      hcube hold hκ scaled hwid hw notHard hdr hdrm group frame hframe)

end SymPlGH.Hardness.Sorted.PumpCtor

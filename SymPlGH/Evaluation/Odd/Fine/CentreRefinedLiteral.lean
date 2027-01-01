module

public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedCut
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCut
public import SymPlGH.Evaluation.Odd.Fine.HostLoopReading
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCrossed

/-!
# The vacuum passes the loops literally at the refined reference (Lemma 15.17)

See Lemma 15.17.

At a cut `A : CentreRefinedCut R`:

* `CentreRefinedCut.CopyPassLiteral`: the flat host cable acts on `b ⊗ a`, `b` in the vacuum and `a` in the range of
  the loop projection of the whole host, as the balanced flip, `c (b ⊗ a) = Pb (a ⊗ b)`, `Pb = Eb Ebᴴ`.
* `CentreRefinedCut.vec_comm`, `loop_vac_comm`, `CentreRefinedCut.loopAlg_commutes`: then every element of the loop
  algebra commutes with the vacuum. The range of the loop projection is crossed-central
  (`CutVacuumCentre.hostFlat_crossed_vec`), and crossed centrality with a literal passage is literal commutation
  (`leftAction_comm_of_crossed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection
  SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k}

namespace CentreRefinedCut

variable (A : CentreRefinedCut R)

/-- **The matching-cut algebra of the host at the refined reference** (Lemma 15.17). -/
abbrev cutAlg : MatchingCutAlgebra :=
  hostMatchingCut A.Ks.host A.hostLaws A.hostStd

/-- **The loop algebra of the host at the refined reference** (Lemma 15.17). -/
abbrev loopAlg : StarSubalgebra ℂ (Matrix A.Ks.host.H.bo.bim.ι A.Ks.host.H.bo.bim.ι ℂ) :=
  hostLoopAlgebra A.W.hostLoopProj A.hostLaws A.hostStd

/-- **The vacuum passes the loops literally** (Lemma 15.17): the flat host cable acts on `b ⊗ a`, for `b` in
the vacuum and `a` in the range of the loop projection of the whole host, as the balanced flip `Pb (a ⊗ b)`. -/
def CopyPassLiteral : Prop :=
  ∀ b a : Matrix A.Ks.hostObj.bo.bim.ι Unit ℂ, mat (BalObj.hom A.W.V.e) * b = b →
    mat (BalObj.hom A.W.whole.loopProjH) * a = a →
      hostFlatCable A.Cr * (b ⊗ₖ a) = cutFlatBal A.Ks * (a ⊗ₖ b)

/-- The flat vacuum projection is the flat grade-`0` projection of the host. -/
theorem vac_flat_eq : mat (BalObj.hom A.W.V.e) = hostFlatProj A.Ks.host 0 := by
  rw [A.W.e_proj_zero]
  rfl

variable {A}

/-- On vectors: a vacuum vector and a vector of the loop range commute when the vacuum passes the loops literally. -/
theorem vec_comm (h : A.CopyPassLiteral) {b a : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ}
    (hb : hostFlatProj A.Ks.host 0 * b = b) (ha : A.W.hostLoopProj.flat * a = a) :
    frobeniusLeftAction (hostFlatMul A.Ks.host) b * a = frobeniusLeftAction (hostFlatMul A.Ks.host) a * b := by
  have hb' := hb
  rw [← A.vac_flat_eq] at hb'
  exact leftAction_comm_of_crossed (cutFlatMul A.Ks) (hostFlatCable A.Cr) (cutFlatBal A.Ks) cutFlatMul_bal
    (A.W.hostFlat_crossed_vec hb' ha) (h b a hb' ha)

/-- **A vector of the loop range and a vacuum vector commute as left multiplications** when the vacuum passes the
loops literally. -/
theorem loop_vac_comm (h : A.CopyPassLiteral) {a b : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ}
    (ha : A.W.hostLoopProj.flat * a = a) (hb : hostFlatProj A.Ks.host 0 * b = b) :
    frobeniusLeftAction (hostFlatMul A.Ks.host) a * frobeniusLeftAction (hostFlatMul A.Ks.host) b =
      frobeniusLeftAction (hostFlatMul A.Ks.host) b * frobeniusLeftAction (hostFlatMul A.Ks.host) a := by
  have laws := hostFlat_laws A.Ks.host A.hostLaws
  exact (leftAction_leftAction laws a b).symm.trans
    ((congrArg (frobeniusLeftAction (hostFlatMul A.Ks.host)) (vec_comm h hb ha).symm).trans
      (leftAction_leftAction laws b a))

/-- **The loop algebra commutes with the vacuum** when the vacuum passes the loops literally (Lemma 15.17):
every element of the loop algebra commutes with the matching-cut algebra. -/
theorem loopAlg_commutes (h : A.CopyPassLiteral) :
    ∀ x ∈ A.loopAlg, A.cutAlg.Commutes x := by
  intro x hx c hc
  obtain ⟨a, ha, rfl⟩ := (mem_hostLoopAlgebra A.W.hostLoopProj A.hostLaws A.hostStd x).mp hx
  obtain ⟨b, hb, rfl⟩ := (GradedFrobenius.mem_part _).mp hc
  exact loop_vac_comm h ha hb

end CentreRefinedCut

end SymPlGH.Evaluation.Odd.Fine

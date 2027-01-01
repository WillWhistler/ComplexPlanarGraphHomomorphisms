module

public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCut
public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Odd.Fine.BalRead

/-!
# The cut at a reference refined by the bundled centre code (Lemma 15.17)

See Lemma 15.17.

A reference refined by the bundled centre code is a special dagger Frobenius matrix algebra `(m', η')` in the standard
form, with a column chain `chain` from an old reference into it (`RefChain`, Lemma 15.17), a corner `V'` of its
regular algebra (a copy of the refined reference), and the opened letters at that corner. At it:

* `CentreRefinedCut`: the two opened strands `Ks` with their crossings `Cr`, the vacuum with its centre projection
  `W`, the Frobenius laws and the standard form of the host, and the opened centre copies `copy i`, states of the host;
* `CentreRefinedCut.graded`: **the host read flat, with the position grades**, a graded standard Frobenius algebra
  (`hostFlatGraded`);
* `CentreRefinedCut.copyVec`, `CentreRefinedCut.centreFlat`: the flat copy vectors `mat ψ_i · 1` and the flat centre
  projection `mat (e ≫ Z)` of the vacuum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair

attribute [local instance] StrandComponent.positionGroup

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}

/-- **The cut at a reference refined by the bundled centre code** (Lemma 15.17): the refined
reference `(m', η')` with the chain of the old reference `R` into it, a corner `V'` of the refined reference, the
opened letters there, the two opened strands with their crossings, the vacuum with its centre projection, the laws
and the standard form of the host, and the opened copies of the centre, states of the host. -/
structure CentreRefinedCut (R : F.SlotResolution sort k) where
  /-- The dimension of the refined reference. -/
  k' : ℕ
  m' : Matrix (Fin k') (Fin k' × Fin k') ℂ
  η' : Matrix (Fin k') Unit ℂ
  /-- The column chain of the old reference into the refined one (Lemma 15.17). -/
  chain : RefChain R m' η'
  /-- The corner of the refined reference. -/
  r' : ℕ
  V' : Matrix (Fin k') (Fin r') ℂ
  hV : CornerData (regularAlg m' chain.laws) V'
  hp : V' * V'ᴴ ∈ regularAlg m' chain.laws
  hk : 0 < (cornerRefFrobenius hV).k
  /-- The opened letters at the corner. -/
  L : Type
  Dl : L → OpenedLetterData chain.laws chain.std hV hp
  /-- The two opened strands with the passage `τ`. -/
  Ks : CutStrands (balPositiveRead (openedLetters Dl) hk)
  Cr : CutCrossingsCore Ks
  W : CutVacuumCentre Cr
  hostLaws : Ks.host.FrobeniusLaws
  hostStd : Ks.host.FlatStandard
  /-- The number of copies of the centre (the slots of the sort of the centre). -/
  nc : ℕ
  /-- The opened copies of the centre, states of the host. -/
  copy : Fin nc → (𝟙_ (BalObj (openedLetters Dl)) ⟶ Ks.hostObj)

namespace CentreRefinedCut

variable {R : F.SlotResolution sort k} (A : CentreRefinedCut R)

/-- **The host at the refined reference read flat, with the position grades** (Lemma 15.17). -/
def graded : GradedFrobenius A.Ks.host.H.bo.bim.ι (A.Ks.KR.ι × A.Ks.KL.ι) :=
  hostFlatGraded A.Ks.host A.hostLaws A.hostStd

/-- The flat vector of the copy `i`: `mat ψ_i · 1`. -/
def copyVec (i : Fin A.nc) : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ :=
  mat (BalObj.hom (A.copy i)) * refOne (cornerRefFrobenius A.hV)

/-- The flat centre projection of the vacuum: `mat (e ≫ Z)`, `Z = sepMorW m η s` of the vacuum. -/
def centreFlat : Matrix A.Ks.host.H.bo.bim.ι A.Ks.host.H.bo.bim.ι ℂ :=
  mat (BalObj.hom (A.W.V.e ≫ sepMorW (BalObj.monoidalDagger (openedLetters A.Dl)) A.W.V.mul A.W.V.unit
    A.W.V.self))

theorem graded_P (g : A.Ks.KR.ι × A.Ks.KL.ι) : A.graded.P g = hostFlatProj A.Ks.host g := rfl

theorem graded_m : A.graded.m = hostFlatMul A.Ks.host := rfl

end CentreRefinedCut

end SymPlGH.Evaluation.Odd.Fine

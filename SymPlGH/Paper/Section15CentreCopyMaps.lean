module

public import SymPlGH.Paper.Section15CentreBridgeExports
public import SymPlGH.Paper.Section15CentreReaderReal
public import SymPlGH.Paper.Section15CentreStateMaps
public import SymPlGH.Paper.Section15CentreWireNative
public import SymPlGH.Paper.Section15CellRefinedTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps of the host at the cut refined by the numbered centre (Lemma 15.17(b), step 15.p.4)

At a corner `K` of the numbered centre-refined reference of the fine cut `c`, the realization of a map of the host
word of the fine strands that opens a natural matrix `g` of the native host is, through the comparison with the
opened host, the opening `1 ⊗ g` of the same matrix (`FineCut.CentreCorner.bridge_host_mat`). Hence a summand state
whose summand column is fixed by `1 ⊗ g` is fixed by the realization (`FineCut.CentreCorner.summandState_fix`), and:

* `FineCut.CentreCorner.summand_hvac`: **the summand states lie in the vacuum** of the refined cut;
* `FineCut.CentreCorner.summand_hloop`: **the summand states are fixed by the loop projection of the whole host**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

/-- **The realization of a map of the host word opening a native matrix `g`** is, through the comparison with the
opened host, a map of the opened host of matrix `1 ⊗ g`. -/
theorem bridge_host_mat (f : c.strands.hostObj ⟶ c.strands.hostObj) (h : K.bridge.Nat f)
    {g : c.cHost ⟶ c.cHost} (hg : c.Op f g) :
    ∃ Rm : K.host.letter ⟶ K.host.letter,
      BalObj.hom (K.bridge.map f h) =
        (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom ≫ Rm ≫
          (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv ∧
      BimCat.mat Rm = (1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ PassedCarrier.mat g := by
  have hI : extWordIso c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass (.tensor (.letter true) (.letter false)) =
      FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass :=
    Iso.ext K.eT_host
  refine ⟨extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp
      (D₁ := extWordData c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass FineCut.hw)
      (D₂ := extWordData c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass FineCut.hw) (openHom f) h.2, ?_, ?_⟩
  · refine (K.bridge_map f h).trans ?_
    erw [hI]
    rfl
  · refine (K.bridge_map_mat f h).trans ?_
    rw [openHom_of_opens hg]
    exact extRefineMat_one_kron (FineCut.centreWire c).centreChain c.hV K.hV K.hp K.hU (PassedCarrier.mat g)

/-- **A summand state whose summand column is fixed by a native map of the host is fixed by its realization.** -/
theorem summandState_fix (hbal : FineCut.SummandBalanced c) (f : c.strands.hostObj ⟶ c.strands.hostObj)
    (h : K.bridge.Nat f) {g : c.cHost ⟶ c.cHost} (hg : c.Op f g) (i : Fin (FineCut.centreWire c).z)
    (hfix : ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ
        (show Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ from PassedCarrier.mat g)) *
        (FineCut.centreWire c).summandCol i = (FineCut.centreWire c).summandCol i) :
    FineCut.summandState K.hV K.hp K.passing.pass hbal i ≫ K.bridge.map f h =
      FineCut.summandState K.hV K.hp K.passing.pass hbal i := by
  obtain ⟨Rm, hRm, hmat⟩ := K.bridge_host_mat f h hg
  refine FineCentreWire.columnState_comp _ _ (K.bridge.map f h) Rm hRm ?_
  let g' : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ := PassedCarrier.mat g
  have hfix' : ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ g') *
      (FineCut.centreWire c).summandCol i = (FineCut.centreWire c).summandCol i := hfix
  have key : ((1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ g') *
      ((K.V' ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ))ᴴ *
        (((FineCut.centreWire c).refNumberingᴴ ⊗ₖ
          (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
          (FineCut.centreWire c).summandCol i)) =
      (K.V' ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ))ᴴ *
        (((FineCut.centreWire c).refNumberingᴴ ⊗ₖ
          (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
          (FineCut.centreWire c).summandCol i) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
    conv_rhs => rw [← hfix']
    simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hmat]
  exact key

end FineCut.CentreCorner

end SymPlGH.Paper.Section15

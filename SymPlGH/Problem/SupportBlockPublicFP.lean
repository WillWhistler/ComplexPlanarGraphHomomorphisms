module

public import SymPlGH.Problem.SupportBlockAlgorithm
public import SymPlGH.Problem.ColourSubsetMeasure
public import SymPlGH.Problem.Planar.PlanarHomReverseFP
public import PlanarHom.MixedColorProblemEquivalence

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Public GH algorithms for numerical support blocks

Each fixed support component is indexed as a `Fin` colour subset over
the original exact number field. Public algorithms for those restricted
presentations feed the source support-block evaluator, which then gives
the public algorithm for the full matrix. The reverse hardness direction
requires orbit pinning and is stated separately from this FP closure.
-/

noncomputable section

namespace SymPlGH.GHStatement

open Classical
open PlanarHom.Complexity

abbrev SupportBlockPublicFP.SupportComponent {q : ℕ} (P : Presentation q) :=
  (PlanarHom.RootedRestriction.colorSupport
    P.interaction.table P.interaction.symmetric).ConnectedComponent
open SupportBlockPublicFP

/-- The colours of a support component, as a finset. -/
def supportBlockFinset {q : ℕ} (P : Presentation q)
    (c : SupportComponent P) : Finset (Fin q) :=
  Finset.univ.filter (fun i => i ∈ c.supp)

/-- A state lies in the support block of a component exactly when it lies in its support. -/
@[simp] theorem mem_supportBlockFinset {q : ℕ}
    (P : Presentation q) (c : SupportComponent P)
    (i : Fin q) :
    i ∈ supportBlockFinset P c ↔ i ∈ c.supp := by
  simp [supportBlockFinset]

/-- In a split support, every component omits the colours of any other
component. -/
theorem supportBlockFinset_ne_univ_of_other {q : ℕ}
    (P : Presentation q) (c d : SupportComponent P)
    (hneq : c ≠ d) :
    supportBlockFinset P c ≠ Finset.univ := by
  intro hall
  obtain ⟨colour, hcolour⟩ := d.nonempty_supp
  have hmem : colour ∈ c.supp :=
    (mem_supportBlockFinset P c colour).mp
      (by rw [hall]; simp)
  have hc := (SimpleGraph.ConnectedComponent.mem_supp_iff c colour).mp hmem
  have hd := (SimpleGraph.ConnectedComponent.mem_supp_iff d colour).mp hcolour
  exact hneq (hc.symm.trans hd)

/-- Each actual support block is a strict induction child whenever the
support contains a second component. -/
theorem supportBlock_twinMeasure_lt_of_other {q : ℕ}
    (P : Presentation q) (c d : SupportComponent P)
    (hneq : c ≠ d) :
    twinMeasure
        (P.restrictToFinset (supportBlockFinset P c)).interaction <
      twinMeasure P.interaction :=
  P.restrictToFinset_twinMeasure_lt
    (supportBlockFinset P c)
    (supportBlockFinset_ne_univ_of_other P c d hneq)

/-- The numbering of the colours of a support component. -/
noncomputable def supportBlockIndexEquiv {q : ℕ}
    (P : Presentation q) (c : SupportComponent P) :
    Fin (Fintype.card (SubsetColour q (supportBlockFinset P c))) ≃
      c.supp :=
  (subsetIndexEquiv (supportBlockFinset P c)).trans
    (Equiv.subtypeEquivRight
      (fun i => mem_supportBlockFinset P c i))

/-- The support block index equivalence is the subset colour embedding. -/
@[simp] theorem supportBlockIndexEquiv_val {q : ℕ}
    (P : Presentation q) (c : SupportComponent P)
    (i : Fin (Fintype.card
      (SubsetColour q (supportBlockFinset P c)))) :
    (supportBlockIndexEquiv P c i).val =
      subsetColourEmbedding (supportBlockFinset P c) i := rfl

/-- A public algorithm for one fixed support block supplies the exact
source evaluator for that block, using the same number-field basis. -/
theorem supportBlock_planarHom_inFP_of_public {q : ℕ}
    (P : Presentation q) (c : SupportComponent P)
    (hpublic : HasPolynomialTimeAlgorithm
      (P.restrictToFinset (supportBlockFinset P c))) :
    letI : DecidablePred (fun a : Fin q => a ∈ c.supp) :=
      Classical.decPred _;
    (MixedCode.evaluationProblem P.field.planarHomBasis
      (fun _ : Fin 1 => fun i j : c.supp =>
        P.interaction.table i.val j.val)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ : c.supp => 1)).InFP := by
  let : DecidablePred (fun a : Fin q => a ∈ c.supp) :=
    Classical.decPred _
  let Q := P.restrictToFinset (supportBlockFinset P c)
  let e := supportBlockIndexEquiv P c
  have hsource := planarHomMixed_inFP_of_public Q hpublic
  have heq := MixedCode.evaluationProblem_color_equiv
    P.field.planarHomBasis e
    (fun _ : Fin 1 => fun i j : c.supp =>
      P.interaction.table i.val j.val)
    (fun u : Fin 0 => Fin.elim0 u)
    (fun _ : c.supp => 1)
  have hleft :
      (MixedCode.evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => fun i j =>
          P.interaction.table (e i).val (e j).val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)).InFP := by
    change
      (MixedCode.evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => fun i j =>
          P.interaction.table (e i).val (e j).val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)).InFP at hsource
    exact hsource
  have heq' :
      MixedCode.evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => fun i j =>
          P.interaction.table (e i).val (e j).val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1) =
      MixedCode.evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => fun i j : c.supp =>
          P.interaction.table i.val j.val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ : c.supp => 1) := by
    have hU :
        (fun l : Fin 0 => fun i : Fin
          (Fintype.card (SubsetColour q (supportBlockFinset P c))) =>
            (Fin.elim0 l : c.supp → P.field.K) (e i)) =
        (fun l : Fin 0 =>
          (Fin.elim0 l : Fin
            (Fintype.card (SubsetColour q (supportBlockFinset P c))) →
              P.field.K)) := by
      funext l
      exact Fin.elim0 l
    simpa only [hU] using heq
  rw [heq'] at hleft
  exact hleft

/-- The FP direction of support-block descent now consumes public GH
algorithms for the actual fixed-field submatrices. -/
theorem supportBlocks_hasPolynomialTimeAlgorithm_of_public
    {q : ℕ} (P : Presentation q)
    (hblocks : ∀ c : SupportComponent P,
      HasPolynomialTimeAlgorithm
        (P.restrictToFinset (supportBlockFinset P c))) :
    HasPolynomialTimeAlgorithm P := by
  apply supportBlocks_hasPolynomialTimeAlgorithm P
  intro c
  let : DecidablePred (fun a : Fin q => a ∈ c.supp) :=
    Classical.decPred _
  exact supportBlock_planarHom_inFP_of_public P c (hblocks c)

end SymPlGH.GHStatement

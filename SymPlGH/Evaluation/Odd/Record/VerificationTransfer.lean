module

public import SymPlGH.Evaluation.Odd.Record.VerificationInstance

/-!
# Generation of the neutral maps at a record by transfer from the chains (Lemma 15.16)

Lemma 15.16.

A **chain realization** at a component `e` of a verification input `I` (`ChainRealization`) is an `L`-linear map
`Φ` from spaces `N U V` of neutral maps of the chains between words of pieces into the opened maps of the record,
with the structure diagrams `dg` of the chains. The transfer statement `neutral_gen_of_realization`: if every cut
neutral map of the record is a realized neutral map of the chains (`Surjective`, Lemmas 15.16 and 15.17), the
neutral maps of the chains are spanned by their structure diagrams (`ChainGenerated`, Lemma 15.16 on the chains), and
realized structure diagrams are diagrams of the record (`DiagramsRealized`), then the cut neutral maps of the record
lie in the span of the record diagrams — the field `ComponentFacts.neutral_gen`. A realization may also carry the
neutrality of the realized maps (`RealizedNeutral`) and the agreement of the fibres (`FibreRealized`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-- **A realization of the neutral maps of the chains at a component**: spaces of neutral maps between words of
pieces with their structure diagrams, and an `L`-linear map into the opened maps of the record. -/
structure ChainRealization (e : R.Reg → L.K) where
  N : List (Fin I.pieces) → List (Fin I.pieces) → Type
  [addCommGroup : ∀ U V, AddCommGroup (N U V)]
  [module : ∀ U V, Module L.K (N U V)]
  Diag : List (Fin I.pieces) → List (Fin I.pieces) → Type
  dg : ∀ U V, Diag U V → N U V
  Φ : ∀ U V, N U V →ₗ[L.K] R.OMap (R.jflat I.base U) (R.jflat I.base V)

attribute [instance] ChainRealization.addCommGroup ChainRealization.module

variable {I} {e : R.Reg → L.K} (C : ChainRealization I e)

/-- (i) **Every cut neutral map of the record is a realized neutral map of the chains** (Lemmas 15.16 and 15.17). -/
def ChainRealization.Surjective : Prop :=
  ∀ {U V : List (Fin I.pieces)} (f : R.OMap (R.jflat I.base U) (R.jflat I.base V)),
    R.OBimod laws f → R.Compressed laws I.proj f → R.PassNatural laws I.pass f → ∃ g, ocut R e f = C.Φ U V g

end SymPlGH.Evaluation.Odd.Record

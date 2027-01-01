module

public import SymPlGH.Problem.Marked.MarkedSubstitutionOccurrences
public import SymPlGH.Problem.Marked.MarkedBodyResidueRead
public import PlanarHom.TwoTerminalFamilyInsertDegree
public import Mathlib.Data.Nat.ModEq
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Residue-certified marked sample payment

The source ledger counts the ordinary edges and keeps all original
mark rows. An ordinary template contributes one incidence at each
terminal. A chord template contributes zero modulo the terminal's
shore order. Each private word has the residue of its template degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open PlanarHom.TypedBipartiteContext (crossPolicy)
open PlanarHom.GraphDegreeMachines (degree degree_sum degree_toMultiGraph)
open SymPlGH.Reduction.Exact
open scoped BigOperators Classical Matrix

set_option backward.isDefEq.respectTransparency false

variable {l r : ℕ} {P : Presentation l r}

private abbrev fields (P : Presentation l r) := P.leftFields.length + P.rightFields.length

/-- Ordinary edges retain one degree at each incidence. Neutral chords
have terminal degrees divisible by the corresponding shore order. -/
structure ResidueMarkedTemplate (R : ResiduePalette P) (ordinary : Bool)
    (t : Template) (tag : ℕ → Fin 2) : Prop where
  typing : MarkedTemplateTyping (fun _ : Fin 1 => crossPolicy) (MarkedBodyPolicy P) t tag
  boundary : t.boundary = 2
  terminal : ∀ b : Bool,
    let period := if tag (if b then 1 else 0) = 1 then R.rightOrder else R.leftOrder
    (t.edgeGadget boundary typing.valid).degree (.inl b) ≡ (if ordinary then 1 else 0) [MOD period]
  privateLaw : ∀ v : Fin t.privateCount,
    let j := t.boundary+v.val
    markedBodyGrade R t.code j ≡
      (t.edgeGadget boundary typing.valid).degree (.inr v) [MOD markedBodyOrder R t.code j]

end SymPlGH.TwoSorted

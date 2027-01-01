module

public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch

/-!
# Interpolation of a neutral chord in a marked context

Only occurrences of the selected chord are thickened. All original
binary edges, field words, and chord endpoint pairs stay in place.
An input certificate on those data is therefore preserved in every
positive-power interpolation sample.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.ProductCompatibility
open PlanarHom.ProductInterpolationPreparationMachines
open PlanarHom.PreparedRecoveryCorrectness
open PlanarHom.GraphInterpolationQueries
open SymPlGH.Reduction.Exact

/-- Remove a virtual chord from the degree ledger, keeping the old
occurrence order and every original mark. -/
def eraseBinaryLabel (g : MixedCode) (selected : ℕ) : MixedCode :=
  { g with edges := g.edges.filter fun e => !(decide (e.2.2 = selected)) }

/-- The placed pairs of the virtual chord, without multiplicities. -/
def binaryLabelEndpoints (g : MixedCode) (selected : ℕ) : Set (ℕ × ℕ) :=
  {p | (p.1, p.2, selected) ∈ g.edges}

/-- Erasing a label after replicating it is erasing it directly. -/
theorem eraseBinaryLabel_parallelLabel (g : MixedCode) (selected copies : ℕ) :
    (g.parallelLabel selected copies).eraseBinaryLabel selected = g.eraseBinaryLabel selected := by
  have edges : ∀ rows : List (ℕ × (ℕ × ℕ)),
      (repeatSelected (fun e => decide (e.2.2 = selected)) copies rows).filter
        (fun e => !(decide (e.2.2 = selected))) = rows.filter (fun e => !(decide (e.2.2 = selected))) := by
    intro rows
    induction rows with
    | nil => rfl
    | cons e rows ih =>
        by_cases h : e.2.2 = selected <;>
          simp [repeatSelected_cons, h, ih]
  cases g with
  | mk v e u =>
    simpa only [eraseBinaryLabel, parallelLabel, MixedCode.mk.injEq, true_and, and_true] using edges e

/-- Replicating a label does not change its endpoints. -/
theorem binaryLabelEndpoints_parallelLabel (g : MixedCode) (selected copies : ℕ) (positive : 0 < copies) :
    (g.parallelLabel selected copies).binaryLabelEndpoints selected = g.binaryLabelEndpoints selected := by
  ext p
  change (p.1, p.2, selected) ∈ repeatSelected (fun e => decide (e.2.2 = selected)) copies g.edges ↔
    (p.1, p.2, selected) ∈ g.edges
  refine ⟨repeatSelected_mem _ _ _, ?_⟩
  intro h
  unfold repeatSelected
  exact List.mem_flatMap.mpr ⟨_, h, by simp [List.mem_replicate, positive.ne']⟩

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q dimension binaryTypes unaryTypes domainTypes : ℕ}

/-- The marked chord code is valid for the binary and unary types. -/
def MarkedChordValid (B : Fin binaryTypes → Fin domainTypes → Fin domainTypes → Prop)
    (T : Fin unaryTypes → Fin domainTypes → Prop) (selected : ℕ)
    (context : MixedCode → Set (ℕ × ℕ) → Prop) (g : MixedCode) : Prop :=
  EncodedGraph B T g ∧ context (g.eraseBinaryLabel selected) (g.binaryLabelEndpoints selected)

/-- Parallel composition of valid marked chords is valid. -/
theorem MarkedChordValid.parallel
    {B : Fin binaryTypes → Fin domainTypes → Fin domainTypes → Prop}
    {T : Fin unaryTypes → Fin domainTypes → Prop} {selected : ℕ}
    {context : MixedCode → Set (ℕ × ℕ) → Prop} {g : MixedCode}
    (valid : MarkedChordValid B T selected context g) {copies : ℕ} (positive : 0 < copies) :
    MarkedChordValid B T selected context (g.parallelLabel selected copies) := by
  refine ⟨valid.1.parallelLabel B T selected copies, ?_⟩
  rw [eraseBinaryLabel_parallelLabel, binaryLabelEndpoints_parallelLabel g selected copies positive]
  exact valid.2

end PlanarHom.Complexity.MixedCode

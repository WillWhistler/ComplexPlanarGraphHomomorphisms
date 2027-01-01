module

public import SymPlGH.Paper.Section42ExactPowerSpan
public import SymPlGH.Decision.Even.Bound.Cyclotomic
public import SymPlGH.Decision.Even.CertCyc

/-!
# The lines of the neutral tables from a reading that is right on the entries (Section 42.2)

The gadgets with two left terminals of neutral currents lie on the lines of the neutral tables (`NeutralLines`) for
every complex reading `e` of the field of the cyclic datum that agrees with the reading of the datum on its entries:
the block and the fields. The value of a gadget is a sum of products of entries, so the two readings then agree on
every gadget value.

* `tensor_eq_of_entries`: the two readings agree on the tensor of every gadget.
* `neutralLines_of_entries`: `NeutralLines` from the agreement on the entries.
* `markTables_le_powerSpan_of_entries`: the gadget tables at the marks lie in the span of the powers, from the
  agreement on the entries.
* `markTables_le_powerSpan_cycAt`: the same at the cyclic datum of the candidate data, at its complex embedding, the
  replica colours read at any number of colours equal to the order of the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open SymPlGH.Decision.Arithmetic SymPlGH.Decision.Even.Cert PlanarCounting.Statement

section Entries

variable {q₀ period : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {D₀ : FramedProductData Po Ro}
  (Cy : FramedCyclicPresentation D₀ period) (e : Cy.field.K →+* ℂ)

/-- **A reading right on the entries**: `e` agrees with the reading of the datum on the image of every entry of the
block and of the fields of its presentation. -/
def RightOnEntries : Prop :=
  (∀ x y, e (Cy.embed (D₀.presentation.block x y)) = D₀.presentation.field.complexEmbedding
    (D₀.presentation.block x y)) ∧
  (∀ μ x, e (Cy.embed (D₀.presentation.leftFields.get μ x)) =
    D₀.presentation.field.complexEmbedding (D₀.presentation.leftFields.get μ x)) ∧
  (∀ μ y, e (Cy.embed (D₀.presentation.rightFields.get μ y)) =
    D₀.presentation.field.complexEmbedding (D₀.presentation.rightFields.get μ y))

variable {Cy e}

/-- **The two readings agree on every gadget tensor** when they agree on the entries. -/
theorem tensor_eq_of_entries (he : RightOnEntries Cy e) {n : ℕ} {word : Fin n → Bool}
    (G : ResidueBoundaryGadget D₀.residuePalette word) (colour : Fin n → Fin q₀ ⊕ Fin q₀) :
    e (Cy.embed (G.tensor colour)) = D₀.presentation.field.complexEmbedding (G.tensor colour) := by
  let S : Subsemiring D₀.presentation.field.K :=
    (RingHom.eqLocus (e.comp Cy.embed.toRingHom) D₀.presentation.field.complexEmbedding).toSubsemiring
  have h := SymPlGH.Decision.Even.Bound.tensor_mem S (fun x y => he.1 x y) (fun μ x => he.2.1 μ x)
    (fun μ y => he.2.2 μ y) G colour
  exact h

/-- **`NeutralLines` from a reading right on the entries.** -/
theorem neutralLines_of_entries (he : RightOnEntries Cy e) : NeutralLines Cy e := by
  intro w G hw hcur g hg
  obtain rfl : w = fun _ => false := funext hw
  obtain ⟨f, hf, κ, hκf⟩ := SymPlGH.Paper.Section42.exists_neutral_line Cy G hcur
  have hread : ∀ z, (g z : ℂ) = e κ * e (f z) := fun z => by
    rw [hg z.1 z.2, ← tensor_eq_of_entries he G, hκf, map_mul]
  by_cases h0 : e κ = 0
  · left
    funext z
    apply Subtype.ext
    rw [hread z, h0, zero_mul]
    rfl
  · right
    refine ⟨f, hf, (e κ)⁻¹, inv_ne_zero h0, fun z => ?_⟩
    rw [hread z, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

variable (hpos : ∀ i, sortedLam i ≠ 0) (hcop : ∀ i, (sortedLam i).Coprime Cy.tagPeriod)

include hcop in
/-- **The gadget tables at the marks lie in the span of the powers** (Section 42.2), for a complex reading of the
field of the cyclic datum that is right on the entries: the tables from one mark to one mark, from two marks to the
empty cut, and the latter with the marks exchanged. -/
theorem markTables_le_powerSpan_of_entries (he : RightOnEntries Cy e) :
    Submodule.span ℂ (Set.range (markLegTable (D₀.replicaBy (Cy.rootDigits sortedLam hpos)) (replicaColour rfl))) ≤
        powerSpan Cy e ∧
      Submodule.span ℂ (Set.range (twoMarksInTable (D₀.replicaBy (Cy.rootDigits sortedLam hpos))
        (replicaColour rfl))) ≤ powerSpan Cy e ∧
      Submodule.span ℂ (Set.range fun H => (twoMarksInTable (D₀.replicaBy (Cy.rootDigits sortedLam hpos))
        (replicaColour rfl) H)ᵀ) ≤ powerSpan Cy e :=
  ⟨markLegSpan_le_powerSpan Cy e hpos hcop (neutralLines_of_entries he),
    twoMarksInSpan_le_powerSpan Cy e hpos hcop (neutralLines_of_entries he),
    twoMarksInSpan_transpose_le_powerSpan Cy e hpos hcop (neutralLines_of_entries he)⟩

end Entries

/-- **The gadget tables at the marks lie in the span of the powers at the cyclic datum of the candidate data**, at its
complex embedding (Section 42.2): the tables of the replica of the datum from one mark to one mark, from two marks to
the empty cut and the latter with the marks exchanged, read at replica colours of `k = n` colours. -/
theorem markTables_le_powerSpan_cycAt {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    (P : SymPlGH.Decision.Branch.PrimaryData F B) (hpos : ∀ i, sortedLam i ≠ 0)
    (hcop : ∀ i, (sortedLam i).Coprime P.cyclic.tagPeriod) {k : ℕ} (hn : P.n = k) (hq' : k ^ 4 = P.n ^ 4) :
    Submodule.span ℂ (Set.range (markLegTable (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos))
        (replicaColour hq'))) ⊔
      Submodule.span ℂ (Set.range (twoMarksInTable (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos))
        (replicaColour hq'))) ⊔
      Submodule.span ℂ (Set.range fun H => (twoMarksInTable (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos))
        (replicaColour hq') H)ᵀ) ≤
      powerSpan (Cert.cycAt P hn).2.2.2 (Cert.cycAt P hn).2.2.2.field.complexEmbedding := by
  subst hn
  obtain ⟨h1, h2, h3⟩ := markTables_le_powerSpan_of_entries (Cy := P.cyclic) (e := P.cyclic.field.complexEmbedding)
    hpos hcop ⟨fun x y => complexEmbedding_embed P.cyclic _, fun μ x => complexEmbedding_embed P.cyclic _,
      fun μ y => complexEmbedding_embed P.cyclic _⟩
  exact sup_le (sup_le h1 h2) h3

end SymPlGH.Decision.Even.Exist

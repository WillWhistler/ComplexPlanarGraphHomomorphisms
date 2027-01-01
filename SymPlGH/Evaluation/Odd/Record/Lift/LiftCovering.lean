module

public import SymPlGH.Evaluation.Odd.Record.ExtendedTensors
public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLaws
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLift

/-!
# The exact-field reading covering extra algebraic numbers

Section 15 (preamble), Lemma 13.19. The exact field in which the record
datum is read can be chosen to contain also finitely many further algebraic numbers, with the section
of the complex embedding covering them (`exists_lift_covering`). With the entries of the images of the
points at the slots and of the reader projections added, the readers of the lifted datum are the opened
readers of these read back (`exists_lift_laws_opensAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ComplexRecordData

variable (C : ComplexRecordData)

/-- **An exact field containing the entries and finitely many further algebraic numbers**, with a
section of the complex embedding on both. -/
theorem exists_lift_covering (F : ExactFieldPresentation) (S : Finset ℂ)
    (alg : ∀ z ∈ C.entries ∪ S, IsAlgebraic ℚ z) :
    ∃ (L : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] L.K) (f : ℂ → L.K) (conj : L.K →+* L.K),
      (∀ x, L.complexEmbedding (φ x) = F.complexEmbedding x) ∧
      (∀ z ∈ C.entries ∪ S, L.complexEmbedding (f z) = z) ∧
      ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x) := by
  classical
  have root : ∀ z : ↥(C.entries ∪ S), ∃ r : PlanarCounting.Statement.Qbar,
      SymPlGH.Bridge.qbarComplexEmbedding r = z := fun z =>
    SymPlGH.Statement.qbarEmbed_surjective_on_algebraic _ z (alg z z.2)
  choose r hr using root
  obtain ⟨G, φ, cj, -, hφ, hcj, -, hextra⟩ :=
    F.exists_conjugateFieldWithImaginaryUnit (Finset.univ.image r)
  have reach : ∀ z ∈ C.entries ∪ S, ∃ a : G.K, G.complexEmbedding a = z := by
    intro z hz
    obtain ⟨a, ha⟩ := hextra (r ⟨z, hz⟩) (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩)
    refine ⟨a, ?_⟩
    change SymPlGH.Bridge.qbarComplexEmbedding (G.intoQbar a) = z
    rw [ha, hr]
  refine ⟨G, φ, fun z => if h : ∃ a : G.K, G.complexEmbedding a = z then h.choose else 0, cj,
    fun x => ?_, fun z hz => ?_, fun x => by rw [hcj, starRingEnd_apply]⟩
  · change SymPlGH.Bridge.qbarComplexEmbedding (G.intoQbar (φ x)) =
      SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar x)
    rw [hφ]
  · have h := reach z hz
    simp only [h, ↓reduceDIte]
    exact h.choose_spec

end ComplexRecordData

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Paper.Section14CompositeLemmaConcrete
public import SymPlGH.Paper.Section14DiscLinkedDefs
public import SymPlGH.Paper.Section14RecordPlusValueLegsS

/-!
# Lemma 14.55(b): Lemma 14.43 at the legs of the discs (Section 14.10)

Along the run of the construction at the matrix of the datum, read with the legs of the discs of each record
(`Record.discLeg`: a selection at the outputs read forwards, a reader at the starts of the runs of the discs, the
standard legs elsewhere), every face whose node is closed, with its scalars taken out once, has a disc with the
properties of Lemma 14.43. The legs depend on the record; the bounds do not: they are `ℓ + 2 + ℓ` with
`ℓ := concreteLegBound X`, fixed by the datum before the input and the record are chosen.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **Lemma 14.43 at the legs of the discs, with the bounds of the datum** (Lemma 14.55(b)): in every record `r` of the
run, read with the legs `Record.discLeg` of `r`, the content of every face whose node is closed, with its scalars taken
out once, has a disc of the family with the properties of Lemma 14.43, its constructions (C1) bounded by
`ℓ + 2 + ℓ` and `ℓ + 2 + ℓ` at `ℓ := concreteLegBound X`. -/
theorem Section14ConcreteParts.compositeLemma_discLeg_bound {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (m : ℕ) :
    ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      ∀ f ∈ r.faces, (nodeValue (recordKit X Cp.tagPeriod) r f.2.2).tgt = [] → r.ScalarsOnce f.2.2 m →
        ∃ Δ, Record.discAt (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
            (recordKit X Cp.tagPeriod) r f.2.2 = some Δ ∧
          Record.CompositeLemma (concreteCat X) (recordKit X Cp.tagPeriod) m r f.2.2
            (concreteLegBound X + 2 + concreteLegBound X) (concreteLegBound X + 2 + concreteLegBound X) Δ := by
  intro x r hr f hf htgt hsc
  set leg := Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
  have hleg : LegsRead (concreteCat X) r.program leg := legsRead_stdLegS _ _
  obtain ⟨hD, hR, hBB⟩ := Section14ConcreteParts.bodiesBounded_legBound leg W H
  have hH := Record.discHyps_run H (SymPlGH.Paper.Section14Record.detachedReads X) m
    (fun x' => Record.detachedShapes_run H x') x r hr leg hleg
  obtain ⟨Δ, hΔ⟩ := ((Section14ConcreteParts.discs H (SymPlGH.Paper.Section14Record.detachedReads X) m x r hr leg
    hleg).2.2) f hf
  obtain ⟨its, hl, -⟩ := hH.run.contentItems f hf
  have hj : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  have hsrc : (nodeValue (recordKit X Cp.tagPeriod) r f.2.2).src = [] := by
    obtain ⟨S', T', hl', hws, -, -⟩ := hH.value.typed f.2.2 hj
    rw [hl] at hl'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hl')
    rw [← hws]; rfl
  exact ⟨Δ, hΔ, Record.compositeLemma hH.value hH.noColour (Section14RecordKit.route_rotLaws X Cp.tagPeriod)
    (Section14ConcreteParts.sourcesBounded H leg x r hr) hD (hBB x r hr) hR hj hsrc htgt hsc hΔ⟩

/-- **Lemma 14.43 at the legs of the discs, at every disc** (Lemma 14.55(b)): the disc of every closed face, read with
the legs `Record.discLeg` of its record, has the properties of Lemma 14.43 with the bounds of the datum. -/
theorem Section14ConcreteParts.compositeLemma_discLeg_of_discAt {W : RouteWireSystem X}
    (H : Section14ConcreteParts X Cp W) (m : ℕ) :
    ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      ∀ f ∈ r.faces, (nodeValue (recordKit X Cp.tagPeriod) r f.2.2).tgt = [] → r.ScalarsOnce f.2.2 m →
        ∀ Δ, Record.discAt (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
            (recordKit X Cp.tagPeriod) r f.2.2 = some Δ →
          Record.CompositeLemma (concreteCat X) (recordKit X Cp.tagPeriod) m r f.2.2
            (concreteLegBound X + 2 + concreteLegBound X) (concreteLegBound X + 2 + concreteLegBound X) Δ := by
  intro x r hr f hf htgt hsc Δ hΔ
  obtain ⟨Δ', hΔ', hC⟩ := Section14ConcreteParts.compositeLemma_discLeg_bound H m x r hr f hf htgt hsc
  rw [hΔ] at hΔ'
  cases hΔ'
  exact hC

/-- **Lemma 14.43 at the legs of the discs** (Lemma 14.55(b)): there are bounds `D`, `B`, which depend on the datum
only, such that in every record `r` of the run, read with the legs `Record.discLeg` of `r`, the content of every face
whose node is closed, with its scalars taken out once, has a disc of the family with the properties of Lemma 14.43,
its constructions (C1) bounded by `D` and `B`. -/
theorem Section14ConcreteParts.compositeLemma_discLeg {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (m : ℕ) :
    ∃ Dn Bn, ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      ∀ f ∈ r.faces, (nodeValue (recordKit X Cp.tagPeriod) r f.2.2).tgt = [] → r.ScalarsOnce f.2.2 m →
        ∃ Δ, Record.discAt (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
            (recordKit X Cp.tagPeriod) r f.2.2 = some Δ ∧
          Record.CompositeLemma (concreteCat X) (recordKit X Cp.tagPeriod) m r f.2.2 Dn Bn Δ :=
  ⟨_, _, Section14ConcreteParts.compositeLemma_discLeg_bound H m⟩

end Route

end SymPlGH.Paper.Section14Composite

module

public import SymPlGH.Paper.Section14CompositeLemma
public import SymPlGH.Paper.Section14CompositeDiscsConcrete
public import SymPlGH.Paper.Section14CompositeBodiesConcrete
public import SymPlGH.Paper.Section14RecordAssemblyFinalSources
public import SymPlGH.Paper.Section14CompositeRotationRoute

/-!
# Lemma 14.43 at the matrix of the datum (Section 14.10, Step 5, the composite)

Along the run of the construction at the matrix of the datum, every record that has the properties of a final record
has, at the content of every face whose node is closed with its scalars taken out once, a disc with the properties of
Lemma 14.43 (`Section14ConcreteParts.compositeLemma`): the disc exists (`recordRun_discAt`), the sources of the nodes
with discs are bounded ports (`Section14ConcreteParts.sourcesBounded`) and the constructions (C1) are bounded, by bounds
that depend on the datum only (`Section14ConcreteParts.bodiesBounded`).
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

/-- **Lemma 14.43 at the matrix of the datum, for a reading of the legs** (Section 14.10, Step 5): for every reading of
the legs that reads every leg of every program as the identity, there are bounds `D`, `B`, which depend on the datum only, such that in every
record of the run the content of every face whose node is closed, with its scalars taken out once, has a disc of the
family with the properties of Lemma 14.43, its constructions (C1) bounded by `D` and `B`. -/
theorem Section14ConcreteParts.compositeLemma_leg {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (m : ℕ)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    (hleg : ∀ ws, LegsRead (concreteCat X) ws leg) :
    ∃ Dn Bn, ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      ∀ f ∈ r.faces, (nodeValue (recordKit X Cp.tagPeriod) r f.2.2).tgt = [] → r.ScalarsOnce f.2.2 m →
        ∃ Δ, Record.discAt (concreteCat X) leg (recordKit X Cp.tagPeriod) r f.2.2 = some Δ ∧
          Record.CompositeLemma (concreteCat X) (recordKit X Cp.tagPeriod) m r f.2.2 Dn Bn Δ := by
  obtain ⟨d, ℓ, k, hD, hR, hBB⟩ := Section14ConcreteParts.bodiesBounded leg W H
  refine ⟨d + ℓ, k + ℓ, fun x r hr f hf htgt hsc => ?_⟩
  set S := H.concrete
  have hH := Record.discHyps_run H (SymPlGH.Paper.Section14Record.detachedReads X) m (fun x' => Record.detachedShapes_run H x')
    x r hr leg (hleg r.program)
  obtain ⟨Δ, hΔ⟩ := ((Section14ConcreteParts.discs H (SymPlGH.Paper.Section14Record.detachedReads X) m x r hr leg
    (hleg r.program)).2.2) f hf
  obtain ⟨its, hl, -⟩ := hH.run.contentItems f hf
  have hj : f.2.2 < r.exprs.length := Record.exprLegs_lt hl
  have hsrc : (nodeValue (recordKit X Cp.tagPeriod) r f.2.2).src = [] := by
    obtain ⟨S', T', hl', hws, -, -⟩ := hH.value.typed f.2.2 hj
    rw [hl] at hl'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hl')
    rw [← hws]; rfl
  exact ⟨Δ, hΔ, Record.compositeLemma hH.value hH.noColour (Section14RecordKit.route_rotLaws X Cp.tagPeriod)
    (Section14ConcreteParts.sourcesBounded H leg x r hr) hD (hBB x r hr) hR hj hsrc htgt hsc hΔ⟩

/-- **Lemma 14.43 at the matrix of the datum** (Section 14.10, Step 5): there are bounds `D`, `B`, which depend on the
datum only, such that in every record of the run the content of every face whose node is closed, with its scalars
taken out once, has a disc of the family with the properties of Lemma 14.43, its constructions (C1) bounded by `D` and
`B`; the legs are read by the readers of their letters. -/
theorem Section14ConcreteParts.compositeLemma_core {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (m : ℕ) :
    ∃ Dn Bn, ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      ∀ f ∈ r.faces, (nodeValue (recordKit X Cp.tagPeriod) r f.2.2).tgt = [] → r.ScalarsOnce f.2.2 m →
        ∃ Δ, Record.discAt (concreteCat X)
            (fun _ _ _ a => CExpr.read ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a))
            (recordKit X Cp.tagPeriod) r f.2.2 = some Δ ∧
          Record.CompositeLemma (concreteCat X) (recordKit X Cp.tagPeriod) m r f.2.2 Dn Bn Δ :=
  Section14ConcreteParts.compositeLemma_leg H m _ fun _ _ _ _ a _ => cden_read a

end Route

end SymPlGH.Paper.Section14Composite

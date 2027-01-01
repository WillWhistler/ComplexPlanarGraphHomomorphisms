module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireRootCut
public import SymPlGH.Evaluation.Odd.Record.AvailableRootBelow
public import SymPlGH.Evaluation.Odd.Record.AvailableSupportField
public import SymPlGH.Evaluation.Odd.Record.LiveChartTransport
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# Minimal available projections and the scalar tests at the datum of the fused datum with the wire

See Section 15.

At the datum of the fused datum with the wire of a shore, an element is available when its complex reading is a
central idempotent that is zero or actual for the ranges of the frame (`rangeFrameAct`). Available elements are
central idempotents closed under products (`Placement.bendAvail_centralIdem`, `Placement.bendAvail_prod`). An element of
the field whose complex reading is zero or actual has its left multiplication on finitely many rays
(`powers_of_actual_unit` with `rangeFrameAct_finite`), so a Gram that is zero or actual is a nonzero multiple of an
available projection (`Placement.bendWire_gram_avail`, by `unit_gram_available_of_pow` and `rangeFrameAct_smul`).

Hence: below the bent Gram of a nonzero reader `V` lies a minimal available `e` below which no nonzero
central idempotent kills `V` (`Placement.bendWire_minimalAvail_of_bend`, the input `hsupp` of
`transport_from_one_live_chart`), and at a minimal available `k` the passed trace of a projection reader `V = V k`
whose cap Gram is zero or actual is a multiple of `L_k` (`Placement.bendWire_passedTrace_eq_smul`, the inputs `hg`,
`hg'`). All Grams here are uncut by the reading corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd
open PlanarCounting.Statement (ExactFieldPresentation)

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement

variable (Np : N.Placement) {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Ib_Wb_etc_bent Notation.Rwb_lawsb Notation.ActB

/-- **The available elements of the datum with the wire** (Section 15): complex reading a central idempotent, zero or
actual for the ranges of the frame. -/
def bendAvail (z : (Rwb).Reg → X.L.K) : Prop :=
  ComplexRecordData.AvailableProj (C := X.complexData) ActB (fun a => X.L.complexEmbedding (z a))

/-- The complex embedding of a product in the bent wire datum is the product of the complex data. -/
theorem bendWire_emb_prod (z z' : (Rwb).Reg → X.L.K) (i : (Rwb).Reg) :
    X.L.complexEmbedding ((Rwb).prod z z' i) =
      X.complexData.prod (fun a => X.L.complexEmbedding (z a)) (fun a => X.L.complexEmbedding (z' a)) i := by
  kernel_exact ComplexRecordData.emb_prod X.complexData X.L X.f X.conj X.hf z z' i

/-- An element of the bent wire datum is central iff its complex embedding is central in the complex data. -/
theorem bendWire_isCentral_iff (z : (Rwb).Reg → X.L.K) :
    (Rwb).IsCentral z ↔ X.complexData.IsCentral (fun a => X.L.complexEmbedding (z a)) := by
  kernel_exact ComplexRecordData.isCentral_iff X.complexData X.L X.f X.conj X.hf z

variable {Np xfer roots C conj keep R' X E}

/-- **Available elements are central idempotents.** -/
theorem bendAvail_centralIdem {z : (Rwb).Reg → X.L.K} (hz : bendAvail R' Np xfer roots C conj keep X E z) :
    (Rwb).IsCentral z ∧ (Rwb).prod z z = z := by
  refine ⟨(bendWire_isCentral_iff R' X E z).2 hz.1, ?_⟩
  funext i
  apply X.L.complexEmbedding.injective
  exact (bendWire_emb_prod R' X E z z i).trans (congrFun hz.2.1 i)

/-- **The product of two available elements is available** (Section 15). -/
theorem bendAvail_prod {z z' : (Rwb).Reg → X.L.K}
    (hz : bendAvail R' Np xfer roots C conj keep X E z) (hz' : bendAvail R' Np xfer roots C conj keep X E z') :
    bendAvail R' Np xfer roots C conj keep X E ((Rwb).prod z z') := by
  have hprod := (Np.familyRanges xfer roots C conj keep).rangeFrameAct_prod Cd R'
    (local_emptyWire xfer S.charts roots C conj keep)
  have hp : ∀ a b, ActB a → ActB b → X.complexData.prod a b = 0 ∨ ActB (X.complexData.prod a b) :=
    fun a b ha hb => hprod a b ha hb
  have hassoc : ∀ a b c : Fin X.complexData.rdim → ℂ,
      X.complexData.prod (X.complexData.prod a b) c = X.complexData.prod a (X.complexData.prod b c) := by
    kernel_exact ComplexRecordData.prod_assoc X.claws.to_reference_laws
  have h := ComplexRecordData.availableProj_prod_of_assoc (C := X.complexData)
    (Act := ActB) hassoc hp hz hz'
  have e : (fun a => X.L.complexEmbedding ((Rwb).prod z z' a)) =
      X.complexData.prod (fun a => X.L.complexEmbedding (z a)) (fun a => X.L.complexEmbedding (z' a)) :=
    funext fun i => bendWire_emb_prod R' X E z z' i
  exact (congrArg (ComplexRecordData.AvailableProj (C := X.complexData)
    (ActB)) e).mpr h

/-- **A Gram that is zero or actual is a nonzero multiple of an available element** (Section 15): finite rays for its
left multiplication, and its normalized idempotent multiple available. -/
theorem bendWire_gram_avail (finite : C.HasFiniteRawType)
    {w : List (Fin (Rwb).letters)} {f : (Rwb).OMap [] w} (hf : (Rwb).OBimod (lawsb) f)
    (hact : (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb)) f) a)) = 0 ∨
      ActB (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb)) f) a))) :
    ∃ p, bendAvail R' Np xfer roots C conj keep X E p ∧ ∃ δ : X.L.K, δ ≠ 0 ∧
      (Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb)) f) = δ • p := by
  set z := (Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb)) f) with hzdef
  have hz : z = 0 ∨ ActB (fun a => X.L.complexEmbedding (z a)) := by
    rcases hact with h0 | h1
    · exact Or.inl (funext fun i => X.L.complexEmbedding.injective ((congrFun h0 i).trans (map_zero _).symm))
    · exact Or.inr h1
  have hprod : ∀ x y : (Rwb).Reg → X.L.K, ActB (fun i => X.L.complexEmbedding (x i)) →
      ActB (fun i => X.L.complexEmbedding (y i)) →
      (Rwb).prod x y = 0 ∨ ActB (fun i => X.L.complexEmbedding ((Rwb).prod x y i)) := by
    intro x y hx hy
    have e : (fun i => X.L.complexEmbedding ((Rwb).prod x y i)) =
        X.complexData.prod (fun a => X.L.complexEmbedding (x a)) (fun a => X.L.complexEmbedding (y a)) :=
      funext fun i => bendWire_emb_prod R' X E x y i
    have hp : X.complexData.prod (fun a => X.L.complexEmbedding (x a)) (fun a => X.L.complexEmbedding (y a)) = 0 ∨
        ActB (X.complexData.prod (fun a => X.L.complexEmbedding (x a)) (fun a => X.L.complexEmbedding (y a))) :=
      (Np.familyRanges xfer roots C conj keep).rangeFrameAct_prod Cd R'
        (local_emptyWire xfer S.charts roots C conj keep) _ _ hx hy
    rcases hp with h0 | h1
    · exact Or.inl (funext fun i => X.L.complexEmbedding.injective
        (((congrFun e i).trans (congrFun h0 i)).trans (map_zero _).symm))
    · exact Or.inr ((congrArg (fun w => ActB w) e).mpr h1)
  obtain ⟨n, m, hnm, a, hpow⟩ := RecordDatum.powers_of_actual_unit (lawsb)
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct_finite Cd R' finite) hprod hz
  refine RecordDatum.unit_gram_available_of_pow hf rfl (fun d hd hdc hdd => ?_) hnm hpow
  refine ⟨(bendWire_isCentral_iff R' X E _).1 hdc, ?_, ?_⟩
  · funext i
    exact (bendWire_emb_prod R' X E _ _ i).symm.trans (congrArg X.L.complexEmbedding (congrFun hdd i))
  · rcases hz with h0 | h1
    · refine Or.inl (funext fun i => ?_)
      show X.L.complexEmbedding ((d • z) i) = 0
      rw [h0, smul_zero]
      exact map_zero _
    · right
      have e : (fun a => X.L.complexEmbedding ((d • z) a)) =
          X.L.complexEmbedding d • (fun a => X.L.complexEmbedding (z a)) := by
        funext i
        exact map_mul _ _ _
      have hne : X.L.complexEmbedding d ≠ 0 := (map_ne_zero _).2 hd
      exact (congrArg (fun w => ActB w) e).mpr
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct_smul Cd R' _ _ hne h1)

/-- **A minimal available projection below the bent Gram of a nonzero reader, with the kill law**
(Lemma 15.17): the input `hsupp` of the transport from one live chart. -/
theorem bendWire_minimalAvail_of_bend (finite : C.HasFiniteRawType) (snake : (Rwb).Snake)
    {b : Fin (Rwb).letters} {V : (Rwb).OMap [b] [b]} (hV : (Rwb).OBimod (lawsb) V) (hx : V ≠ 0)
    (hact : (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb))
        (RecordDatum.letterBend (lawsb) b V)) a)) = 0 ∨
      ActB (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb))
        (RecordDatum.letterBend (lawsb) b V)) a))) :
    ∃ e, RecordDatum.MinimalAvail (Rwb) (bendAvail R' Np xfer roots C conj keep X E) e ∧
      ∀ y, (Rwb).IsCentral y → (Rwb).prod y y = y → (Rwb).prod y e = y → RecordDatum.ocut (Rwb) y V = 0 → y = 0 := by
  obtain ⟨p, hp, δ, -, hg⟩ := bendWire_gram_avail finite (RecordDatum.obimod_bent hV) hact
  obtain ⟨e, he, -, hk⟩ := RecordDatum.minimalAvail_of_bend (laws := lawsb)
    (fun z hz => bendAvail_centralIdem hz) snake hV hx hp hg
  exact ⟨e, he, hk⟩

/-- **The scalar test at a minimal available projection** (Section 15): for a self-adjoint
idempotent bimodule reader `V = V k`, `k` minimal available, whose cap Gram is zero or actual, the passed trace of `V`
is a multiple of `L_k`. -/
theorem bendWire_passedTrace_eq_smul (finite : C.HasFiniteRawType) (hs : (Rwb).Snake)
    (hb : (Rwb).StandardBends) {k : (Rwb).Reg → X.L.K}
    (hk : RecordDatum.MinimalAvail (Rwb) (bendAvail R' Np xfer roots C conj keep X E) k)
    {b : Fin (Rwb).letters} {V : (Rwb).OMap [b] [b]} (hV : (Rwb).OBimod (lawsb) V)
    (hVi : RecordDatum.ocomp (lawsb) V V = V) (hVa : RecordDatum.oadj (lawsb) V = V)
    (hVk : RecordDatum.rcut (lawsb) k V = V)
    (hact : (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb))
        (RecordDatum.oadj (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocap (lawsb) b)
          (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rwb).dual b]) V)))) a)) = 0 ∨
      ActB (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb))
        (RecordDatum.oadj (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocap (lawsb) b)
          (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rwb).dual b]) V)))) a))) :
    ∃ μ : (Ib).L.K, (Rwb).passedTrace (lawsb) V = μ • (Rwb).leftMul k := by
  have hcap : (Rwb).OBimod (lawsb) (RecordDatum.oadj (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocap (lawsb) b)
      (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rwb).dual b]) V))) :=
    RecordDatum.obimod_oadj (lawsb) (RecordDatum.obimod_ocomp (RecordDatum.obimod_ocap (lawsb) b)
      (RecordDatum.obimod_otensor (RecordDatum.obimod_oid (lawsb) _) hV))
  obtain ⟨μ, hμ⟩ := RecordDatum.scalar_leftMul_of_avail_gram (lawsb) (fun z hz => bendAvail_centralIdem hz)
    (fun x y hx hy => bendAvail_prod hx hy) hk (bendWire_gram_avail finite hcap hact)
  have hkc := (bendAvail_centralIdem hk.1).1
  refine ⟨μ, ?_⟩
  have h := RecordDatum.passedTrace_right_cut hs hb hV hkc
  rw [hVk, RecordDatum.passedTrace_eq_leftMul_gram (lawsb) hs hb hV hVi hVa, hμ] at h
  rw [RecordDatum.passedTrace_eq_leftMul_gram (lawsb) hs hb hV hVi hVa]
  exact h

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record

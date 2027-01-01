module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentAdjoinFrame
public import SymPlGH.Evaluation.Odd.Record.RealizedGramAct
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireAvailSupport
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireMemberCut
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Grams of realized states of the datum with the wire are actual

Section 13, Lemma 15.17 and Theorem 15.20.

At the member frame placement of the bend datum, read at the datum with the wire of the bend datum of the fused inputs,
the Gram of a state realized by a member is zero or actual for the ranges of the frame
(`Placement.bendAdjoin_gram_act_of_realized`): the frame unit is a member (`CodeRanges.fullUnit_mem`) with compression
the unit of the datum (`CodeRanges.adjoinWire_unitTie`), so `LinePlacement.gram_frameAct_of_realized` applies, and the
actual elements at the placement are those of its frame chart (`LinePlacement.frameAct_iff_stateAct`).
-/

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

open scoped Notation.Ib_Wb_etc_bent Notation.Rwb_lawsb Notation.ActB Notation.WFPB_3

/-- **The Gram of a realized state is zero or actual** at the datum with the wire (Section 15). -/
theorem bendAdjoin_gram_act_of_realized {w : List (Fin (Rwb).letters)} {f : (Rwb).OMap [] w}
    (h : (WFPB).ORealized R'.ι (lawsb) f) :
    (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb)) f) a)) = 0 ∨
      ActB (fun a => X.L.complexEmbedding ((Rwb).gramValue (atUnit ((Rwb).regAlgebra (lawsb)) f) a)) := by
  have hu := (Np.familyRanges xfer roots C conj keep).fullUnit_mem (local_emptyWire xfer S.charts roots C conj keep) Cd
  have hg := (WFPB).gram_frameAct_of_realized (lawsb) R'.iso (fun h => local_adjoint C conj keep h)
    (fun t => Cd.fullUnit t ()) (CodeRanges.adjoinWire_unitTie Cd R' X E false) hu
    (atUnit ((Rwb).regAlgebra (lawsb)) f) h
  rcases hg with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (((WFPB).frameAct_iff_stateAct R'.ι _).1 h1)

variable (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hP : (WFPB).RootPieces R'.ι (lawsb))

include rd in
/-- **The cut of the empty word by an actual element is realized** at the datum with the wire. -/
theorem bendAdjoin_realized_ocut_oid {z : (Rwb).Reg → X.L.K} (hz : ActB (fun a => X.L.complexEmbedding (z a))) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocut (Rwb) z (RecordDatum.oid (lawsb) [])) :=
  LinePlacement.ORealized.ocut_oid (WFPB) R'.ι (lawsb)
    (Np.bendWire_realized_leftMul_of_act R' xfer roots C conj keep X E rd false z hz)

include rd hP in
/-- **The right cut of a realized map by an actual element is realized.** -/
theorem bendAdjoin_realized_rcut {u v : List (Fin (Rwb).letters)} {f : (Rwb).OMap u v}
    (hf : (WFPB).ORealized R'.ι (lawsb) f) {k : (Rwb).Reg → X.L.K}
    (hk : ActB (fun a => X.L.complexEmbedding (k a))) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.rcut (lawsb) k f) :=
  LinePlacement.ORealized.ocast _ _ (LinePlacement.ORealized.otensor hP R'.iso (fun h => local_adjoint C conj keep h)
    hf (bendAdjoin_realized_ocut_oid R' Np xfer roots C conj keep X E rd hk))

include rd hP in
/-- **The left cut of a realized left linear map by an actual central element is realized.** -/
theorem bendAdjoin_realized_ocut {u v : List (Fin (Rwb).letters)} {f : (Rwb).OMap u v} (hfl : (Rwb).LeftLinear f)
    (hf : (WFPB).ORealized R'.ι (lawsb) f) {e : (Rwb).Reg → X.L.K} (hec : (Rwb).IsCentral e)
    (he : ActB (fun a => X.L.complexEmbedding (e a))) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocut (Rwb) e f) := by
  have h := LinePlacement.ORealized.otensor hP R'.iso (fun h => local_adjoint C conj keep h)
    (bendAdjoin_realized_ocut_oid R' Np xfer roots C conj keep X E rd he) hf
  rw [RecordDatum.otensor_ocut_left (lawsb) hec, RecordDatum.oid_nil_otensor (lawsb) f hfl] at h
  exact h

variable (hcup : ∀ b, (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocup (lawsb) b))
  (hcap : ∀ b, (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocap (lawsb) b))

include rd hP hcup in
/-- **The support of a live right cut of a realized reader** (Lemma 15.17): for a realized
bimodule reader `Θ` and an actual central `k` with `Θ k ≠ 0`, a minimal available `e` lies below the bent Gram of
`Θ k` and no nonzero central idempotent below `e` kills `Θ k`: the input `hsupp` of the transport from one live
chart. -/
theorem bendAdjoin_transport_support (finite : C.HasFiniteRawType) (snake : (Rwb).Snake) {b : Fin (Rwb).letters}
    {Θ : (Rwb).OMap [b] [b]} (hΘb : (Rwb).OBimod (lawsb) Θ) (hΘ : (WFPB).ORealized R'.ι (lawsb) Θ)
    {k : (Rwb).Reg → X.L.K} (hkc : (Rwb).IsCentral k) (hk : ActB (fun a => X.L.complexEmbedding (k a)))
    (hx : RecordDatum.rcut (lawsb) k Θ ≠ 0) :
    ∃ e, RecordDatum.MinimalAvail (Rwb) (bendAvail R' Np xfer roots C conj keep X E) e ∧
      ∀ y, (Rwb).IsCentral y → (Rwb).prod y y = y → (Rwb).prod y e = y →
        RecordDatum.ocut (Rwb) y (RecordDatum.rcut (lawsb) k Θ) = 0 → y = 0 := by
  have hVb := RecordDatum.obimod_rcut hkc hΘb
  have hVr := bendAdjoin_realized_rcut R' Np xfer roots C conj keep X E rd hP hΘ hk
  have hB : (WFPB).ORealized R'.ι (lawsb) (RecordDatum.letterBend (lawsb) b (RecordDatum.rcut (lawsb) k Θ)) :=
    LinePlacement.ORealized.ocomp (LinePlacement.ORealized.otensor hP R'.iso (fun h => local_adjoint C conj keep h)
      hVr (LinePlacement.ORealized.oid _)) (hcup b)
  exact bendWire_minimalAvail_of_bend finite snake hVb hx
    (bendAdjoin_gram_act_of_realized R' Np xfer roots C conj keep X E hB)

include rd hP hcap in
/-- **The scalar tests of the transport from one live chart** (Section 15): for a realized
self-adjoint idempotent bimodule reader `Θ`, a minimal available `k` and an available `e`, the passed traces of `Θ k`
and `e (Θ k)` are multiples of `L_k`: the inputs `hg`, `hg'`. -/
theorem bendAdjoin_transport_scalars (finite : C.HasFiniteRawType) (hs : (Rwb).Snake) (hb : (Rwb).StandardBends)
    {b : Fin (Rwb).letters} {Θ : (Rwb).OMap [b] [b]} (hΘb : (Rwb).OBimod (lawsb) Θ)
    (hΘi : RecordDatum.ocomp (lawsb) Θ Θ = Θ) (hΘa : RecordDatum.oadj (lawsb) Θ = Θ)
    (hΘ : (WFPB).ORealized R'.ι (lawsb) Θ) {k : (Rwb).Reg → X.L.K}
    (hk : RecordDatum.MinimalAvail (Rwb) (bendAvail R' Np xfer roots C conj keep X E) k)
    {e : (Rwb).Reg → X.L.K} (heA : bendAvail R' Np xfer roots C conj keep X E e) :
    (∃ β : (Ib).L.K, (Rwb).passedTrace (lawsb) (RecordDatum.rcut (lawsb) k Θ) = β • (Rwb).leftMul k) ∧
      ∃ μ : (Ib).L.K, (Rwb).passedTrace (lawsb) (RecordDatum.ocut (Rwb) e (RecordDatum.rcut (lawsb) k Θ)) =
        μ • (Rwb).leftMul k := by
  obtain ⟨hkc, hkk⟩ := bendAvail_centralIdem hk.1
  obtain ⟨hec, hee⟩ := bendAvail_centralIdem heA
  have hkA : ActB (fun a => X.L.complexEmbedding (k a)) := hk.1.2.2.resolve_left fun h =>
    hk.2.1 (funext fun i => X.L.complexEmbedding.injective ((congrFun h i).trans (map_zero _).symm))
  -- the right cut
  have hVb := RecordDatum.obimod_rcut hkc hΘb
  have hVi := RecordDatum.rcut_idem_of_idem hΘb hΘi hkc hkk
  have hVa : RecordDatum.oadj (lawsb) (RecordDatum.rcut (lawsb) k Θ) = RecordDatum.rcut (lawsb) k Θ := by
    rw [RecordDatum.oadj_rcut hkc _ hΘb.2.2, RecordDatum.star_eq_of_centralIdem (lawsb) hkc hkk, hΘa]
  have hVk : RecordDatum.rcut (lawsb) k (RecordDatum.rcut (lawsb) k Θ) = RecordDatum.rcut (lawsb) k Θ := by
    rw [RecordDatum.rcut_rcut hkc hkc, hkk]
  have hVr := bendAdjoin_realized_rcut R' Np xfer roots C conj keep X E rd hP hΘ hkA
  have hcapr : ∀ {W : (Rwb).OMap [b] [b]}, (WFPB).ORealized R'.ι (lawsb) W →
      (WFPB).ORealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocap (lawsb) b)
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rwb).dual b]) W))) := fun hW =>
    LinePlacement.ORealized.oadj R'.iso (fun h => local_adjoint C conj keep h)
      (LinePlacement.ORealized.ocomp (hcap b) (LinePlacement.ORealized.otensor hP R'.iso
        (fun h => local_adjoint C conj keep h) (LinePlacement.ORealized.oid _) hW))
  refine ⟨bendWire_passedTrace_eq_smul finite hs hb hk hVb hVi hVa hVk
    (bendAdjoin_gram_act_of_realized R' Np xfer roots C conj keep X E (hcapr hVr)), ?_⟩
  -- the left cut of the right cut
  by_cases he0 : (fun a => X.L.complexEmbedding (e a)) = 0
  · have hz : e = 0 := funext fun i => X.L.complexEmbedding.injective ((congrFun he0 i).trans (map_zero _).symm)
    subst hz
    refine ⟨0, ?_⟩
    have h0 : RecordDatum.ocut (Rwb) (0 : (Rwb).Reg → X.L.K) (RecordDatum.rcut (lawsb) k Θ) = 0 :=
      ocut_zero_left _
    have hz' : atUnit ((Rwb).regAlgebra (lawsb)) (0 : (Rwb).OMap [b] [b]) = 0 := by
      ext p q
      simp [atUnit]
    rw [h0, zero_smul]
    ext i j
    simp [RecordDatum.passedTrace, hz']
  have heAct : ActB (fun a => X.L.complexEmbedding (e a)) := heA.2.2.resolve_left he0
  have hUb := RecordDatum.obimod_ocut hec hVb
  have hWi := RecordDatum.ocut_idem_of_idem hVb hVi hec hee
  have hWa : RecordDatum.oadj (lawsb) (RecordDatum.ocut (Rwb) e (RecordDatum.rcut (lawsb) k Θ)) =
      RecordDatum.ocut (Rwb) e (RecordDatum.rcut (lawsb) k Θ) := by
    rw [RecordDatum.oadj_ocut (lawsb) hec _ hVb.2.1, RecordDatum.star_eq_of_centralIdem (lawsb) hec hee, hVa]
  have hWk : RecordDatum.rcut (lawsb) k (RecordDatum.ocut (Rwb) e (RecordDatum.rcut (lawsb) k Θ)) =
      RecordDatum.ocut (Rwb) e (RecordDatum.rcut (lawsb) k Θ) :=
    (RecordDatum.rcut_ocut (lawsb) hec k _).trans (congrArg (RecordDatum.ocut (Rwb) e) hVk)
  have hWr := bendAdjoin_realized_ocut R' Np xfer roots C conj keep X E rd hP hVb.1 hVr hec heAct
  exact bendWire_passedTrace_eq_smul finite hs hb hk hUb hWi hWa hWk
    (bendAdjoin_gram_act_of_realized R' Np xfer roots C conj keep X E (hcapr hWr))

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record

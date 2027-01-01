module

public import SymPlGH.Paper.Section15PieceSupports
public import SymPlGH.Paper.Section15PieceEnds
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCounts
public import SymPlGH.Evaluation.Odd.Record.OneSlotCharts
public import SymPlGH.Evaluation.Odd.Record.LiveChartTransport

/-!
# Lemma 15.17(b) and Lemma 15.69: the end projections of a piece are realisable, and the partial traces

The two partial traces of a piece `Θ` (the closures of `Θ` by the cups of its two legs, the Grams of its two bends)
are `d` times its two end projections, and these are realisable central projections.

* `leftSupport_eq`, `rightSupport_eq_of_passedTrace`: a central idempotent fixing `Θ` at one end and below which no
  nonzero central idempotent kills `Θ` there is unique: it is the end projection.
* `pieceSupports_eq_of_grams`: if the Grams of the two bends of `Θ` are `β P` and `β Q`, `β ≠ 0`, with central
  idempotents `P`, `Q`, then `P` and `Q` are the two end projections of `Θ`.
* `exists_slotPieceEnds`: **at a cell of the bend datum**, with the dimension counts `d_B` of the readers of the slots,
  every slot piece and every dual piece `Θ_p` has its two end projections `sp'`, `sp` among the realisable (available)
  central projections, and the closures of `Θ_p` by the cups of its two legs are `d_B sp'` and `d_B sp`.

Paper: Lemma 15.17(b); Lemma 15.69.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

section Abstract

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The left end projection is unique**: two central idempotents that fix `Θ` on the left and below which no
nonzero central idempotent kills `Θ` on the left are equal. -/
theorem leftSupport_eq (laws : R.Laws) {u v : List (Fin R.letters)} {Θ : R.OMap u v} {P P' : R.Reg → L.K}
    (hPc : R.IsCentral P) (hPP : R.prod P P = P) (hP'c : R.IsCentral P') (hP'P' : R.prod P' P' = P')
    (hfix : R.ocut P Θ = Θ) (hfaith : ∀ y, R.IsCentral y → R.prod y y = y → R.prod y P = y → R.ocut y Θ = 0 → y = 0)
    (hfix' : R.ocut P' Θ = Θ)
    (hfaith' : ∀ y, R.IsCentral y → R.prod y y = y → R.prod y P' = y → R.ocut y Θ = 0 → y = 0) : P = P' := by
  have key : ∀ {A B : R.Reg → L.K}, R.IsCentral A → R.prod A A = A → R.IsCentral B → R.prod B B = B →
      R.ocut B Θ = Θ →
      (∀ y, R.IsCentral y → R.prod y y = y → R.prod y A = y → R.ocut y Θ = 0 → y = 0) → R.prod A B = A := by
    intro A B hAc hAA hBc hBB hBfix hAf
    have hABc : R.IsCentral (R.prod A B) := R.isCentral_prod laws hAc hBc
    have hAAB : R.prod A (R.prod A B) = R.prod A B := by rw [← R.prod_assoc laws, hAA]
    have hABA : R.prod (R.prod A B) A = R.prod A B := by
      rw [R.prod_comm_of_central hABc, hAAB]
    have hBAB : R.prod B (R.prod A B) = R.prod A B := by
      rw [← R.prod_assoc laws, R.prod_comm_of_central hBc A, R.prod_assoc laws, hBB]
    have hABAB : R.prod (R.prod A B) (R.prod A B) = R.prod A B := by
      rw [R.prod_assoc laws, hBAB, hAAB]
    have hyc : R.IsCentral (A - R.prod A B) := R.isCentral_sub hAc hABc
    have hyy : R.prod (A - R.prod A B) (A - R.prod A B) = A - R.prod A B := by
      rw [R.prod_sub_left', R.prod_sub_right', R.prod_sub_right', hAA, hAAB, hABA, hABAB, sub_self, sub_zero]
    have hyA : R.prod (A - R.prod A B) A = A - R.prod A B := by rw [R.prod_sub_left', hAA, hABA]
    have hy0 : R.ocut (A - R.prod A B) Θ = 0 := by
      rw [ocut_sub_left', ← ocut_ocut laws, hBfix, sub_self]
    exact (sub_eq_zero.mp (hAf _ hyc hyy hyA hy0)).symm
  have h1 := key hPc hPP hP'c hP'P' hfix' hfaith
  have h2 := key hP'c hP'P' hPc hPP hfix hfaith'
  rw [← h1, R.prod_comm_of_central hPc, h2]

/-- **The right end projection is the support of the passed partial trace**: if the passed partial trace of a
self-adjoint idempotent bimodule map `Θ` on a letter is `β L_Q`, `β ≠ 0`, for a central idempotent `Q`, then every
central idempotent `sp` fixing `Θ` on the right, below which no nonzero central idempotent kills `Θ` on the right, is
`Q`. -/
theorem rightSupport_eq_of_passedTrace (hs : R.Snake) (hb : R.StandardBends) {c : Fin R.letters}
    {Θ : R.OMap [c] [c]} (hΘ : R.OBimod laws Θ) (hi : ocomp laws Θ Θ = Θ) (ha : oadj laws Θ = Θ)
    {Q : R.Reg → L.K} (hQc : R.IsCentral Q) (hQQ : R.prod Q Q = Q) {β : L.K} (hβ : β ≠ 0)
    (hg : R.passedTrace laws Θ = β • R.leftMul Q) {sp : R.Reg → L.K} (hsc : R.IsCentral sp)
    (hss : R.prod sp sp = sp) (hfix : rcut laws sp Θ = Θ)
    (hfaith : ∀ y, R.IsCentral y → R.prod y y = y → R.prod y sp = y → rcut laws y Θ = 0 → y = 0) : sp = Q := by
  have hL : ∀ {x y : R.Reg → L.K}, R.leftMul x = R.leftMul y → x = y := fun {x y} h => by
    rw [← leftMul_mulVec_unit laws x, h, leftMul_mulVec_unit laws y]
  -- `Q ≤ sp`
  have h1 : R.prod sp Q = Q := by
    have e := passedTrace_right_cut hs hb hΘ hsc
    rw [hfix, hg, Matrix.mul_smul, leftMul_mul_leftMul laws] at e
    exact (hL (smul_right_injective _ hβ e)).symm
  -- `sp ≤ Q`
  have hspQc : R.IsCentral (R.prod sp Q) := R.isCentral_prod laws hsc hQc
  have hyc : R.IsCentral (sp - R.prod sp Q) := R.isCentral_sub hsc hspQc
  have hss' : R.prod sp (R.prod sp Q) = R.prod sp Q := by rw [← R.prod_assoc laws, hss]
  have hspQsp : R.prod (R.prod sp Q) sp = R.prod sp Q := by rw [R.prod_comm_of_central hspQc, hss']
  have hQsQ : R.prod (R.prod sp Q) (R.prod sp Q) = R.prod sp Q := by rw [h1, hQQ]
  have hyy : R.prod (sp - R.prod sp Q) (sp - R.prod sp Q) = sp - R.prod sp Q := by
    rw [R.prod_sub_left', R.prod_sub_right', R.prod_sub_right', hss, hss', hspQsp, hQsQ, sub_self, sub_zero]
  have hysp : R.prod (sp - R.prod sp Q) sp = sp - R.prod sp Q := by rw [R.prod_sub_left', hss, hspQsp]
  have hyQ : R.prod (sp - R.prod sp Q) Q = 0 := by
    rw [R.prod_sub_left', R.prod_assoc laws, hQQ, sub_self]
  have hy0 : rcut laws (sp - R.prod sp Q) Θ = 0 := by
    by_contra hne
    apply passedTrace_ne_of_proj (obimod_rcut hyc hΘ) (rcut_idem_of_idem hΘ hi hyc hyy)
      (by rw [oadj_rcut hyc _ hΘ.2.2, star_eq_of_centralIdem laws hyc hyy, ha]) hne
    rw [passedTrace_right_cut hs hb hΘ hyc, hg, Matrix.mul_smul, leftMul_mul_leftMul laws, hyQ]
    have : R.leftMul (0 : R.Reg → L.K) = 0 := by
      have h := leftMul_smul (R := R) (0 : L.K) (0 : R.Reg → L.K)
      rw [zero_smul, zero_smul] at h
      exact h
    rw [this, smul_zero]
  have h2 : sp = R.prod sp Q := sub_eq_zero.mp (hfaith _ hyc hyy hysp hy0)
  rw [h2, h1]

/-- **The end projections are the supports of the Grams of the two bends** (Lemma 15.17(b)): if the Gram of the bend
of `Θ` is `β P` and that of the adjoint of its left bend `cap (1 ⊗ Θ)` is `β Q`, `β ≠ 0`, with central idempotents
`P`, `Q`, then the two end projections `sp'`, `sp` of `Θ` are `P` and `Q`. -/
theorem pieceSupports_eq_of_grams {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hs : R.Snake) (hb : R.StandardBends) {c : Fin R.letters} {Θ : R.OMap [c] [c]} (hΘ : R.OBimod laws Θ)
    (hi : ocomp laws Θ Θ = Θ) (ha : oadj laws Θ = Θ) {sp' sp : R.Reg → L.K} (hS : PieceSupports laws Av Θ sp' sp)
    {P Q : R.Reg → L.K} (hP : R.IsCentralIdem P) (hQ : R.IsCentralIdem Q) {β : L.K} (hβ : β ≠ 0)
    (hgP : R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws c Θ)) = β • P)
    (hgQ : R.gramValue (atUnit (R.regAlgebra laws)
      (oadj laws (ocomp laws (ocap laws c) (otensor laws (oid laws [R.dual c]) Θ)))) = β • Q) :
    sp' = P ∧ sp = Q := by
  obtain ⟨hl1, hl2⟩ := leftSupport_of_bendGram hs hΘ hP.1 hP.2 hβ hgP
  obtain ⟨hsc', hss'⟩ := hAv sp' hS.left_avail
  obtain ⟨hsc, hss⟩ := hAv sp hS.right_avail
  refine ⟨leftSupport_eq laws hsc' hss' hP.1 hP.2 hS.left_fix hS.left_faithful hl1 hl2, ?_⟩
  have hg : R.passedTrace laws Θ = β • R.leftMul Q := by
    rw [passedTrace_eq_leftMul_gram laws hs hb hΘ hi ha, hgQ, leftMul_smul]
  exact rightSupport_eq_of_passedTrace hs hb hΘ hi ha hQ.1 hQ.2 hβ hg hsc hss hS.right_fix hS.right_faithful

/-- The Gram of the bend of a map cast along an equation of letters is the Gram of the bend of the map. -/
theorem gramValue_letterBend_cast {b b' : Fin R.letters} (h : b' = b) (Θ : R.OMap [b] [b]) :
    R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws b'
      (ocast R (congrArg (fun x => [x]) h).symm (congrArg (fun x => [x]) h).symm Θ))) =
      R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws b Θ)) := by
  subst h
  rfl

/-- The Gram of the adjoint of the left bend of a cast map is that of the map. -/
theorem gramValue_oadj_cap_cast {b b' : Fin R.letters} (h : b' = b) (Θ : R.OMap [b] [b]) :
    R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (ocomp laws (ocap laws b')
      (otensor laws (oid laws [R.dual b'])
        (ocast R (congrArg (fun x => [x]) h).symm (congrArg (fun x => [x]) h).symm Θ))))) =
      R.gramValue (atUnit (R.regAlgebra laws)
        (oadj laws (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ)))) := by
  subst h
  rfl

end Abstract

section Bent

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open RecordDatum.WholeLifts RNatCell

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys (E).srt (E).rs (E).readerL (E).readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWireSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWire_lawsSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

set_option hygiene false in
local notation "baseW" => (wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

set_option hygiene false in
local notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

set_option hygiene false in
local notation "WFPB" => Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false


/-- **The end projections of a slot piece are realisable, and the partial traces are `d_B` times them** (Lemma
15.17(b), Lemma 15.69) at a cell of the bend datum: with the dimension counts `d_B` of the readers of the slots
(`FusedSlotCountsAt`), every slot piece and every dual piece `Θ_p` has its two end projections `sp'` (left) and `sp`
(right) among the available projections (`PieceSupports`), and the closures of `Θ_p` by the cups of its two legs, the
Grams of its two bends, are `d_B sp'` and `d_B sp`. -/
theorem exists_slotPieceEnds (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {dB : ℕ} (hdB : 0 < dB) (hc : FusedSlotCountsAt dB X E)
    (p : Fin (Ib).datum.slotMatePieces) :
    ∃ sp' sp, PieceSupports (lawsb) (AvB) (rdW p) sp' sp ∧
      (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (pieceCup (lawsb) (rdW) p)) = (dB : (Ib).L.K) • sp' ∧
      (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (oadj (lawsb) (pieceCap (lawsb) (rdW) p))) =
        (dB : (Ib).L.K) • sp := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hsI := X.fusedBend_snakeSys (E).srt (E).rs (E).readerL
  have hbI := X.fusedBend_standardBendsSys (E).srt (E).rs (E).readerL
  have hpI := X.fusedBend_pivotalBends'Sys (E).srt (E).rs (E).readerL
  have hposI : ∀ a, 0 < (Ib).datum.readerCount a := (E).readerCount_pos hk'
  have hsnake : (Rb).Snake := adjoinWire_snake hsI (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends hbI (hWb)
  have hrdb : (Rb).OBimod (lawsb) (rdW p) := obimod_wireSmReader (Ib).laws (hWb) p
  have hri : ocomp (lawsb) (rdW p) (rdW p) = rdW p := wireSmReader_idem (Ib).laws (hWb) hsI p
  have hra : oadj (lawsb) (rdW p) = rdW p := wireSmReader_adj (Ib).laws (hWb) hsI hbI p
  have : CharZero (Ib).L.K := algebraRat.charZero (Ib).L.K
  have hβ : (dB : (Ib).L.K) ≠ 0 := Nat.cast_ne_zero.mpr hdB.ne'
  obtain ⟨Pa, Qa, hPa, hQa, hgP, hgQ⟩ := fusedReaderGramsAt_of_counts hsI hbI hpI hposI hc p
  have hgP' : (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (pieceCup (lawsb) (rdW) p)) =
      (dB : (Ib).L.K) • (show (Rb).Reg → (Ib).L.K from Pa) := by
    rw [show pieceCup (lawsb) (rdW) p = adjoinWireMap (Wb) [] _ (pieceCup (Ib).laws ((Ib).datum.smReader (Ib).laws) p)
      from pieceCup_adjoinWire_map (Ib).laws (Wb) (hWb) _ p]
    exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb)
      (WholeLifts.obimod_pieceCup (fun a => (Ib).datum.obimod_smReader (Ib).laws a) p)).trans hgP
  have hgQ' : (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (oadj (lawsb) (pieceCap (lawsb) (rdW) p))) =
      (dB : (Ib).L.K) • (show (Rb).Reg → (Ib).L.K from Qa) := by
    have hκ := WholeLifts.obimod_pieceCap (fun a => (Ib).datum.obimod_smReader (Ib).laws a) p
    rw [show pieceCap (lawsb) (rdW) p = adjoinWireMap (Wb) _ [] (pieceCap (Ib).laws ((Ib).datum.smReader (Ib).laws) p)
      from pieceCap_adjoinWire_map (Ib).laws (Wb) (hWb) _ p]
    erw [← adjoinWire_map_oadj (Ib).laws (hWb)]
    exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb) (obimod_oadj (Ib).laws hκ)).trans hgQ
  obtain ⟨sp', sp, hS⟩ := exists_slotPieceSupports rd hδ hav hsupp p
  obtain ⟨e1, e2⟩ := pieceSupports_eq_of_grams (fun z hz => FrobNewCodes.Placement.bendAvail_centralIdem hz)
    hsnake hbends hrdb hri hra hS hPa hQa hβ hgP' hgQ'
  subst e1
  subst e2
  exact ⟨sp', sp, hS, hgP', hgQ'⟩

/-- **The end projections of the counts are realisable** (Lemma 15.17(b), Lemma 15.69) at a cell of the bend
datum: with the dimension counts `d_B` of the readers of the slots, the central idempotents `P`, `Q` of the counts of
the reader of a slot (`tr (z Θ) = d_B tr (L_P L_z)`, `tr (Θ z) = d_B tr (L_Q L_z)` for every central `z`), the two
partial traces of the piece divided by `d_B`, are its left and right end projections, and they are realisable
(available). -/
theorem slotCounts_ends_realisable (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {dB : ℕ} (hdB : 0 < dB) (a : Fin (Ib).datum.letters)
    (i : Fin ((Ib).datum.readerCount a)) {Pa Qa : (Ib).datum.Reg → (Ib).L.K} (hPa : (Ib).datum.IsCentralIdem Pa)
    (hQa : (Ib).datum.IsCentralIdem Qa)
    (htrP : ∀ z, (Ib).datum.IsCentral z →
      Matrix.trace (atUnit ((Ib).datum.regAlgebra (Ib).laws) (ocut (Ib).datum z (oreader (Ib).laws a i))) =
        (dB : (Ib).L.K) * Matrix.trace ((Ib).datum.leftMul Pa * (Ib).datum.leftMul z))
    (htrQ : ∀ z, (Ib).datum.IsCentral z →
      Matrix.trace (atUnit ((Ib).datum.regAlgebra (Ib).laws) (rcut (Ib).laws z (oreader (Ib).laws a i))) =
        (dB : (Ib).L.K) * Matrix.trace ((Ib).datum.leftMul Qa * (Ib).datum.leftMul z)) :
    PieceSupports (lawsb) (AvB) (rdW ((Ib).datum.smPieceAt a (some i))) Pa Qa := by
  have hsI := X.fusedBend_snakeSys (E).srt (E).rs (E).readerL
  have hbI := X.fusedBend_standardBendsSys (E).srt (E).rs (E).readerL
  have hsnake : (Rb).Snake := adjoinWire_snake hsI (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends hbI (hWb)
  set p := (Ib).datum.smPieceAt a (some i) with hpdef
  have hrdb : (Rb).OBimod (lawsb) (rdW p) := obimod_wireSmReader (Ib).laws (hWb) p
  have hri : ocomp (lawsb) (rdW p) (rdW p) = rdW p := wireSmReader_idem (Ib).laws (hWb) hsI p
  have hra : oadj (lawsb) (rdW p) = rdW p := wireSmReader_adj (Ib).laws (hWb) hsI hbI p
  have : CharZero (Ib).L.K := algebraRat.charZero (Ib).L.K
  have hβ : (dB : (Ib).L.K) ≠ 0 := Nat.cast_ne_zero.mpr hdB.ne'
  have hΘ := obimod_oreader (Ib).laws a i
  have hΘi : ocomp (Ib).laws (oreader (Ib).laws a i) (oreader (Ib).laws a i) = oreader (Ib).laws a i := by
    rw [oreader_mul (Ib).laws, ite_eq_left rfl]
  have hΘs : oadj (Ib).laws (oreader (Ib).laws a i) = oreader (Ib).laws a i := oadj_oreader (Ib).laws a i
  have hgP0 := gramValue_letterBend_eq_of_traces (Ib).laws hsI hbI hΘ hΘi hΘs hPa.1 (dB : (Ib).L.K) htrP
  have hgQ0 := gramValue_oadj_pieceCap_eq_of_rtraces (Ib).laws hsI hbI hΘ hΘi hΘs hQa.1 (dB : (Ib).L.K) htrQ
  have hgP1 : (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
      (pieceCup (Ib).laws ((Ib).datum.smReader (Ib).laws) p)) = (dB : (Ib).L.K) • Pa := by
    show (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
      (letterBend (Ib).laws _ ((Ib).datum.smReader (Ib).laws p))) = _
    rw [hpdef, (Ib).datum.smReader_pieceAt (Ib).laws a i, gramValue_letterBend_cast ((Ib).datum.smBase_pieceAt a (some i))]
    exact hgP0
  have hgQ1 : (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
      (oadj (Ib).laws (pieceCap (Ib).laws ((Ib).datum.smReader (Ib).laws) p))) = (dB : (Ib).L.K) • Qa := by
    show (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
      (oadj (Ib).laws (ocomp (Ib).laws (ocap (Ib).laws _) (otensor (Ib).laws (oid (Ib).laws [_])
        ((Ib).datum.smReader (Ib).laws p))))) = _
    rw [hpdef, (Ib).datum.smReader_pieceAt (Ib).laws a i, gramValue_oadj_cap_cast ((Ib).datum.smBase_pieceAt a (some i))]
    exact hgQ0
  have hgP' : (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (pieceCup (lawsb) (rdW) p)) =
      (dB : (Ib).L.K) • (show (Rb).Reg → (Ib).L.K from Pa) := by
    rw [show pieceCup (lawsb) (rdW) p = adjoinWireMap (Wb) [] _ (pieceCup (Ib).laws ((Ib).datum.smReader (Ib).laws) p)
      from pieceCup_adjoinWire_map (Ib).laws (Wb) (hWb) _ p]
    exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb)
      (WholeLifts.obimod_pieceCup (fun a => (Ib).datum.obimod_smReader (Ib).laws a) p)).trans hgP1
  have hgQ' : (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (oadj (lawsb) (pieceCap (lawsb) (rdW) p))) =
      (dB : (Ib).L.K) • (show (Rb).Reg → (Ib).L.K from Qa) := by
    have hκ := WholeLifts.obimod_pieceCap (fun a => (Ib).datum.obimod_smReader (Ib).laws a) p
    rw [show pieceCap (lawsb) (rdW) p = adjoinWireMap (Wb) _ [] (pieceCap (Ib).laws ((Ib).datum.smReader (Ib).laws) p)
      from pieceCap_adjoinWire_map (Ib).laws (Wb) (hWb) _ p]
    erw [← adjoinWire_map_oadj (Ib).laws (hWb)]
    exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb) (obimod_oadj (Ib).laws hκ)).trans hgQ1
  obtain ⟨sp', sp, hS⟩ := exists_slotPieceSupports rd hδ hav hsupp p
  obtain ⟨e1, e2⟩ := pieceSupports_eq_of_grams (fun z hz => FrobNewCodes.Placement.bendAvail_centralIdem hz)
    hsnake hbends hrdb hri hra hS hPa hQa hβ hgP' hgQ'
  rw [← e1, ← e2]
  exact hS

end Bent

end SymPlGH.Paper.Section15

module

public import SymPlGH.Paper.Section42ExactContain
public import SymPlGH.Paper.Section42ExactConj
public import SymPlGH.Paper.SharpCounts.Final

/-!
# Theorem 42.2: the certificate of the even case is exact

At a passing certificate of the even case whose sentence has a witness with lists in the native spaces of a native
class, if the readings of the native maps of the mark leg lie in the span of the powers at the complex embedding of
the cyclic datum (`NativePowers`), and the entry of the certificate that stands for `ζ` is `ζ` itself, then the
certified space of the witness is the span of the powers (`slotCertifiedSpace_eq_of_witness`): it lies in that span by
the native readings, and it contains the span of the powers at the conjugate embedding by the containment of
Theorem 42.1 run at the complex embedding.

* `sortedEven_cert_exact`: **Theorem 42.2, exactness**: at a code of the sorted even branch denoting a sheet of finite
  type, the certificate of the list of Theorem 42.2 has a true sentence at matrices whose certified space is the span
  of the powers `pw(f)` of the neutral tables `f` of the cyclic datum of the candidate data.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.Even.Exist
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug Key fillA)

/-- **The containment at the cyclic datum, at a given embedding, for any layout equal to that of the shape.** -/
theorem containAt_cycAt_of_eq {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B) (hm : CertMatches w P)
    {lay : EvenLayout} (hlay : Cert.layOf s = lay)
    (hok : Cert.LayOK s lay) (hq : lay.q ^ 4 = lay.kd lay.mk) (hn : P.n = lay.q)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s lay).Lits L A)
    (hex : (evenAug s lay).Extra A) (ha : (evenAug s lay).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s lay) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d)
    (ι : (Cert.cycAt P hn).2.2.2.field.K →+* ℂ)
    (hZ : ∀ (x : (Cert.cycAt P hn).2.2.2.field.K) (j : ℕ),
        (Cert.cycAt P hn).2.2.2.field.complexEmbedding x = zetaTwo P.t ^ j →
          ι x = (evenAug s lay).mat A (Cert.entRolesOf s).zslot 0 0 ^ j) :
    ContainAt s lay hok hq (Cert.cycAt P hn).2.2.2 A ha h hP hE ((starRingEnd ℂ).comp ι) := by
  subst hlay
  exact containAt_cycAt hb hd hS hw hv P hm hok hq hn A hlits hex ha hD hl hs h hP hE ι hZ

/-- **The certified space of a witness is the span of the powers** (Theorem 42.2, exactness): at a passing
certificate whose sentence has a witness with lists in the native spaces of a native class whose readings at the mark
leg lie in the span of the powers at the complex embedding of the cyclic datum, and whose entry for `ζ` is `ζ`, the
certified space of the witness is the span of the powers. -/
theorem slotCertifiedSpace_eq_of_witness {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B) (hm : CertMatches w P)
    {lay : EvenLayout} (hlay : Cert.layOf s = lay) (hn : P.n = lay.q)
    {sz : ELtr → ℕ} {N : NClass sz} {nN : ℕ} {A : ℕ → FM} {v : Key → ℕ → FM} {a : ℕ → ℕ → ℂ}
    (hI : IntervalLaws s lay A N nN) (hvN : VecsIn N s lay nN v) {L : List ℝ}
    (hlits : (evenAug s lay).Lits L (fillA s lay A v a)) (hex : (evenAug s lay).Extra (fillA s lay A v a))
    (ha : (evenAug s lay).ActionChecks (fillA s lay A v a)) (hs : ScalarRef (evenAug s lay) (fillA s lay A v a))
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hNP : NativePowers N lay
      (Cert.powerSpan (Cert.cycAt P hn).2.2.2 (Cert.cycAt P hn).2.2.2.field.complexEmbedding))
    (hz : (evenAug s lay).mat (fillA s lay A v a) (Cert.entRolesOf s).zslot 0 0 = zetaTwo P.t) :
    Cert.slotCertifiedSpace ha hs hI.ok hI.replica hl =
      Cert.powerSpan (Cert.cycAt P hn).2.2.2 (Cert.cycAt P hn).2.2.2.field.complexEmbedding := by
  have h := Shape.slotModel_evenFlat ha hs hI.ok.nsym
  have hle := slotCertifiedSpace_le_of_nativePowers hI hvN ha hs hD hl hNP
  have hZ : ∀ (x : (Cert.cycAt P hn).2.2.2.field.K) (j : ℕ),
      (Cert.cycAt P hn).2.2.2.field.complexEmbedding x = zetaTwo P.t ^ j →
        (Cert.cycAt P hn).2.2.2.field.complexEmbedding x =
          (evenAug s lay).mat (fillA s lay A v a) (Cert.entRolesOf s).zslot 0 0 ^ j := fun x j hx => by
    rw [hz]; exact hx
  have hC := containAt_cycAt_of_eq hb hd hS hw hv P hm hlay hI.ok hI.replica hn (fillA s lay A v a) hlits hex ha hD
    hl hs h hl.unitary hl.isometric _ hZ
  have hge := powerSpan_le_of_containAt (L := L) hI.ok hI.replica hex ha hD hl hs _ hC
  have hcop : ∀ i, (sortedLam i).Coprime (Cert.cycAt P hn).2.2.2.tagPeriod :=
    sortedLam_coprime (Cert.coprime_three_cycAt P hn)
  exact Cert.eq_powerSpan_of_conj_le hcop _ hle hge

/-- **Theorem 42.2, exactness** (the certificate is exact): at a code of the sorted even branch denoting a sheet of
finite type, the certificate of the list of Theorem 42.2 (parts of code at most `evenBoundSharp c` with the itemised
bounds, at a candidate of Lemma 45.1(b) passing its check, which describes the candidate data `P`) passes the even
checks, and its sentence is true at matrices whose certified space is equal to the span of the powers `pw(f)` of the
neutral tables `f` of the cyclic datum of `P` (the values of the connected gadgets of `W` with two distinct left
terminals whose degrees are multiples of the period), at the complex embedding of the datum. -/
theorem sortedEven_cert_exact {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    (L : List ℝ) (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hf : (SymPlGH.Assembly.EdgeProblem.sorted F B).FRT) :
    ∃ (D : EvenParts) (w : PrimCert) (d : CycCode) (P : Branch.PrimaryData F B), CertMatches w P ∧
      Encodable.encode D ≤ Bound.evenBoundSharp c ∧ w ∈ primCands c ∧ primaryCertFull c w = true ∧
      cycOf c w = some d ∧ Itemised D w ∧ Cert.evenValid Cert.moreQ c (some d) (D.shape Cert.moreQ c (some d)) = true ∧
      ∃ (lay : EvenLayout) (_ : Cert.layOf (D.shape Cert.moreQ c (some d)) = lay) (hn : P.n = lay.q)
        (sz : ELtr → ℕ) (N : NClass sz) (nN : ℕ) (A : ℕ → FM)
        (hI : IntervalLaws (D.shape Cert.moreQ c (some d)) lay A N nN) (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ)
        (_ : (evenAug (D.shape Cert.moreQ c (some d)) lay).Lits L (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
        (_ : (evenAug (D.shape Cert.moreQ c (some d)) lay).Extra (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
        (ha : (evenAug (D.shape Cert.moreQ c (some d)) lay).ActionChecks
          (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
        (hs : ScalarRef (evenAug (D.shape Cert.moreQ c (some d)) lay)
          (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
        (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt),
        (Shape.slotModel ha).slotDt.Matches ∧
        ((evenAug (D.shape Cert.moreQ c (some d)) (Cert.layOf (D.shape Cert.moreQ c (some d)))).compileV []).Holds
          (SymPlGH.Decision.RealTest.envOf L) ∧
        Cert.slotCertifiedSpace ha hs hI.ok hI.replica hl =
          Cert.powerSpan (Cert.cycAt P hn).2.2.2 (Cert.cycAt P hn).2.2.2.field.complexEmbedding := by
  obtain ⟨w, hw, hp, hmom, hlaws⟩ :=
    canonicalCyclic_hasFiniteRawType_exact hd hS hf (SymPlGH.Decision.Bounded.sorted_of_branch (.inr hb))
  have hp1 : primaryCert c w = true := by
    simp only [primaryCertFull, Bool.and_eq_true] at hp
    exact hp.1
  obtain ⟨h, hbf⟩ := primaryCert_data hd hS hp1
  have hm := certMatches_buildData hd hS hp h hbf
  obtain ⟨Fr, FO, hFN, FC, hNU, hB, hV, hval, Fam, Mi, hn, hNP, hQr⟩ :=
    exists_frame_of_primary_counts grade_one_junctions closingPadsDrop c hm hmom (primaryCert_twoPow hp1)
      (hlaws h hbf).2
  have hbound : Encodable.encode Fr.parts ≤ Bound.evenBoundSharp c :=
    Bound.encode_parts_le_evenBoundSharp hw rfl FO hFN FC
  obtain ⟨hlay, A, hW, hz⟩ := hQr L
  obtain ⟨hI, v, a, hvN, -, hlits, hex, hs, ha, -, hD, hl, -⟩ := hW
  have hv : Cert.evenValid Cert.moreQ c (cycOf c w)
      (Fr.parts.shape Cert.moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments))) = true :=
    (hval L).1
  have hEq := slotCertifiedSpace_eq_of_witness hb hd hS hp hv _ hm hlay hn hI hvN hlits hex ha hs hD hl hNP (hz v a)
  refine ⟨Fr.parts, w, cycData w.couponExponent w.period w.t w.n w.cExp w.moments, buildData hbf, hm, hbound, hw, hp,
    rfl, itemised_parts (primaryCert_twoPow hp1).1 hFN FC hNU hB hV, (hval L).1, Fr.parts.lay, hlay, hn, _, _, _, A,
    hI, v, a, hlits, hex, ha, hs, hl, hD, ?_, hEq⟩
  with_reducible exact (hval L).2

end SymPlGH.Decision.Even.Open

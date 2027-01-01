module

public import SymPlGH.Paper.Section42ExactContain
public import SymPlGH.Paper.Section42PowerSpanEmbeddings
/-!
# Theorem 42.1, the second assertion: the certified space contains the powers

Let `D` be a twinned Hadamard matrix of the bipartite kind with candidate data of the even case
(a code of the sorted even branch denoting a sheet, a passing primary certificate describing the
candidate data `P`), and let a valid shape of a certificate of the even case have a true
sentence, read in the slot model of its matrices. Then the certified space contains the power
`pw(f)` of the value `f` of every connected gadget of `𝒲` with two distinct left terminals whose
degrees are multiples of the period `ℓ = 2^t`, read in `ℂ` through the complex embedding of the field
of the candidate data (`certifiedSpace_contains_powers`).

The containment holds at an embedding of the field into `ℂ` that the sentence determines; the span of
the powers is the same at every embedding (`Paper.Section42.paperPowerSpan_eq_of_embeddings`).

The first assertion of the theorem, finite type, is the soundness of the even branch
(`evenSpecQ_soundBP` with `evenMovesAt_moreQ`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-- **Theorem 42.1, the second assertion** (containment). At a code of the sorted even branch
denoting a sheet, with a passing primary certificate that describes the candidate data `P` and a
valid shape `s` of a certificate of the even case, the matrices `A` of a true sentence of the
shape have a certified space that contains the span of the powers `pw(f)` of the values `f` of the
connected gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of the period
`ℓ = 2^t`, read in `ℂ` through the complex embedding of the field of the cyclic datum. -/
theorem certifiedSpace_contains_powers {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B)
    (hm : CertMatches w P)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) :
    Cert.paperPowerSpan (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2
        (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.field.complexEmbedding (2 ^ P.t) ≤
      Cert.slotCertifiedSpace ha hs (Cert.evenValid_struct hv).1 (Cert.evenValid_struct hv).2.2.1 hl := by
  have hok := (Cert.evenValid_struct hv).1
  have hq := (Cert.evenValid_struct hv).2.2.1
  have hn := Cert.layOf_q_eq hv hm
  obtain ⟨e, he⟩ := Cert.powerSpan_le_slotCertifiedSpace hok hq
    (Cert.containAt_of_movesAt Cert.moreQ evenMovesAt_moreQ c F B s w hb hd hS hw hv P hm hok hq hn)
    hlits hex ha hD hl hs
  rw [SymPlGH.Paper.Section42.paperPowerSpan_eq_of_embeddings _ _ e, ← Cert.powerSpan_cycAt_eq_paper P hn e]
  exact he

end SymPlGH.Decision.Even.Open

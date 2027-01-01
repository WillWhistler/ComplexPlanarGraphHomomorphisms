module

public import SymPlGH.Paper.Section42ContainmentPowers

/-!
# Theorem 42.1, the second assertion, as printed

The containment of Theorem 42.1 asks only for a valid shape of a certificate of the even case with a true sentence.
The reference of the slot model is `ℂ` for every valid shape: the layout of a valid shape has `kdim = 1` and its
actions of the reference are literal identities (`Cert.evenValid_struct`), so the literals make the reference scalar
(`Cert.scalarRef_of_lits`).

* `lemma_42_1_printed`: **Theorem 42.1, containment**, for matrices with the literals, the further identities, the
  action checks, the matching and the listed checks of the sentence;
* `lemma_42_1_printed_of_sentence`: **Theorem 42.1, containment**, from a true sentence of the shape: matrices that
  make it true have a certified space containing the powers.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.RealTest
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-- **The reference of the slot model of a valid shape is `ℂ`** (Theorem 42.1): a valid shape has `kdim = 1` and
literal identity actions of the reference. -/
theorem scalarRef_of_valid {c : SheetCode} {s : Shape} {cc : Option CycCode} (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A) :
    ScalarRef (evenAug s (Cert.layOf s)) A :=
  Cert.scalarRef_of_lits (Cert.evenValid_struct hv).1.kdim (Cert.evenValid_struct hv).2.1 hlits

/-- **Theorem 42.1, the second assertion** (containment), as printed. At a code of the sorted even branch denoting a
sheet, with a passing primary certificate that describes the candidate data `P` and a valid shape `s` of a certificate
of the even case, matrices `A` making the sentence of the shape true (its literals, further identities, action
checks, matching and listed checks) have a certified space that contains the span of the powers `pw(f)` of the values
`f` of the connected gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of the period
`ℓ = 2^t`, read in `ℂ` through the complex embedding of the field of the cyclic datum. -/
theorem lemma_42_1_printed {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B)
    (hm : CertMatches w P)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) :
    Cert.paperPowerSpan (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2
        (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.field.complexEmbedding (2 ^ P.t) ≤
      Cert.slotCertifiedSpace ha (scalarRef_of_valid hv A hlits) (Cert.evenValid_struct hv).1
        (Cert.evenValid_struct hv).2.2.1 hl :=
  certifiedSpace_contains_powers hb hd hS hw hv P hm A hlits hex ha hD hl (scalarRef_of_valid hv A hlits)

/-- **Theorem 42.1, the second assertion** (containment), from a true sentence: if the sentence of the valid shape
`s` holds, there are matrices `A` making it true, and their certified space contains the span of the powers `pw(f)`
of the values `f` of the connected gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of the
period `ℓ = 2^t`, read in `ℂ` through the complex embedding of the field of the cyclic datum. -/
theorem lemma_42_1_printed_of_sentence {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B)
    (hm : CertMatches w P) {L : List ℝ}
    (hh : ((evenAug s (Cert.layOf s)).compileV []).Holds (envOf L)) :
    ∃ (A : ℕ → FM) (hlits : (evenAug s (Cert.layOf s)).Lits L A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
      (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt),
      (evenAug s (Cert.layOf s)).Extra A ∧ (Shape.slotModel ha).slotDt.Matches ∧
      Cert.paperPowerSpan (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2
          (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.field.complexEmbedding (2 ^ P.t) ≤
        Cert.slotCertifiedSpace ha (scalarRef_of_valid hv A hlits) (Cert.evenValid_struct hv).1
          (Cert.evenValid_struct hv).2.2.1 hl := by
  obtain ⟨A, -, hlits, hex, ha, -, hD, hl, -⟩ := Shape.listed_slot_of_compileV _ [] L hh
  exact ⟨A, hlits, ha, hl, hex, hD, lemma_42_1_printed hb hd hS hw hv P hm A hlits hex ha hD hl⟩

end SymPlGH.Decision.Even.Open

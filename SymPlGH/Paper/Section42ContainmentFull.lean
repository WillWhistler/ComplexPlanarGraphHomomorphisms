module

public import SymPlGH.Paper.Section42ContainmentFullPrinted

/-!
# Theorem 42.1 in full

`theorem_42_1_printed_of_sentence_full`: if a valid shape of a certificate of the even case has a true
sentence, the matrix has finite type; matrices making the sentence true exist; and for all matrices that
make the sentence true, the certified space contains the power `pw(f)` of the value `f` of every
connected gadget of `𝒲` with two left terminals whose degrees are multiples of the period.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.RealTest
open SymPlGH.Decision.Replica
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug paperTable)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

/-- **Theorem 42.1 (containment, even case), in full.** Let `H` be the twinned Hadamard matrix of the
bipartite kind denoted by a code `c` of the sorted even branch, with candidate data `P` of the even case
described by a passing primary certificate `w`. If a valid shape `s` of a certificate of the even case
has a true sentence (true at the numbers `L` described by `c`), then `H` has finite type; there are
matrices `A` that make the sentence true (its literals, further identities, action checks, matching and
listed checks); and for all matrices `A` that make it true, the certified space contains the power
`pw(f)` of the value `f` of every connected gadget of `𝒲` with two left terminals whose degrees are
multiples of the period `ℓ = 2^t`, the value read in `ℚ(ζ_h)`. -/
theorem theorem_42_1_printed_of_sentence_full {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B)
    (hm : CertMatches w P) {L : List ℝ} (hL : Described c (.sorted F B) L)
    (hh : ((evenAug s (Cert.layOf s)).compileV []).Holds (envOf L)) :
    (SymPlGH.Assembly.EdgeProblem.sorted F B).FRT ∧
    (∃ (A : ℕ → FM) (_hlits : (evenAug s (Cert.layOf s)).Lits L A)
      (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
      (_hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt),
      (evenAug s (Cert.layOf s)).Extra A ∧ (Shape.slotModel ha).slotDt.Matches) ∧
    ∀ (A : ℕ → FM) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
      (_hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
      (_hD : (Shape.slotModel ha).slotDt.Matches)
      (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt),
        ∀ (G : ResidueBoundaryGadget (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.1.residuePalette
            (fun _ : Fin 2 => false)), G.GraphConnected → G.UnmarkedTerminals →
          (∀ i, 2 ^ P.t ∣ boundaryVertexDegree G.input.graph.val (G.ports i)) →
          ∀ T : Matrix (Fin 4 → Fin (Cert.layOf s).q) (Fin 4 → Fin (Cert.layOf s).q) ℂ,
            zipL 4 T = mixedReplica (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.tagPeriod sortedLam
              (paperTable (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2
                (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.field.complexEmbedding G) →
            T ∈ Cert.slotCertifiedSpace ha (scalarRef_of_valid hv A hlits) (Cert.evenValid_struct hv).1
              (Cert.evenValid_struct hv).2.2.1 hl := by
  obtain ⟨hF, A, hlits, ha, hl, hex, hD, -⟩ :=
    theorem_42_1_printed_of_sentence_core hb hd hS hw hv P hm hL hh
  exact ⟨hF, ⟨A, hlits, ha, hl, hex, hD⟩, fun A hlits hex ha hD hl =>
    (theorem_42_1_printed hb hd hS hw hv P hm hL hh A hlits hex ha hD hl).2⟩

/-- **Theorem 42.1 (containment, even case).** The printed statement: `theorem_42_1_printed_of_sentence_full`. -/
alias theorem_42_1_printed_of_sentence := theorem_42_1_printed_of_sentence_full

end SymPlGH.Decision.Even.Open

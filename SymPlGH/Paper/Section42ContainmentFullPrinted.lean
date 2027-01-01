module

public import SymPlGH.Paper.Section42PowerSpanPrinted

/-!
# Theorem 42.1 (containment, even case), both assertions, as printed

Let `H` be a twinned Hadamard matrix of the bipartite kind with candidate data of the even case: a code `c` of the
sorted even branch denoting a sheet `H`, with a passing primary certificate that describes the candidate data `P`.
If a valid shape `s` of a certificate of the even case has a true sentence (true at the numbers described by `c`),
then

* `H` has finite type, and
* the certified space contains the power `pw(f)` of the value `f` of every connected gadget of `𝒲` with two left
  terminals whose degrees are multiples of the period `ℓ = 2^t`.

The value `f` of a gadget of `𝒲` is read in `ℚ(ζ_h)` (`h` the tag period of the cyclic datum): the weights of `𝒲` are
`h`-th roots of unity or zero, so every value of a gadget, read in `ℂ`, lies in `ℚ(ζ_h)` (`paperTable`), and
`pw(f)` is its mixed replica. In particular the values of all the gadgets of the statement have this normalisation,
so the span of the powers is the full span of the statement (`paperPowerSpan_eq_span_tables`). As in Section 6, a
gadget has distinct terminals and a terminal carries no weight.

* `theorem_42_1_printed`: **Theorem 42.1**, at matrices that make the sentence true;
* `theorem_42_1_printed_of_sentence`: **Theorem 42.1**, from a true sentence.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Replica SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted SymPlGH.Paper.Section42
open SymPlGH.Decision.ReplicaDatum
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

variable {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}

/-- **The value of a gadget of `𝒲` at two left colours, read in `ℚ(ζ_h)`** through a complex reading `e` of the field
of the cyclic datum. -/
def paperTable (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ)
    (G : ResidueBoundaryGadget Dp.residuePalette (fun _ : Fin 2 => false)) :
    Fin q × Fin q → cycField Cy.tagPeriod :=
  fun p => fieldTensor (e.comp Cy.embed.toRingHom) Cy.rootsAt G ![.inl p.1, .inl p.2]

theorem coe_paperTable (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ)
    (G : ResidueBoundaryGadget Dp.residuePalette (fun _ : Fin 2 => false)) (p : Fin q × Fin q) :
    (paperTable Cy e G p : ℂ) = e (Cy.embed (G.tensor ![.inl p.1, .inl p.2])) := rfl

/-- **Every value of a gadget of the statement has its cyclotomic normalisation**: read in `ℂ`, it is the table
`paperTable` over `ℚ(ζ_h)` (with `κ = 1`). -/
theorem exists_cyclotomic_normalisation (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ)
    (per : ℕ) {f : Fin q × Fin q → Dp.presentation.field.K} (hf : f ∈ paperTwoPortTables Dp per) :
    ∃ g : Fin q × Fin q → cycField Cy.tagPeriod, ∀ z, e (Cy.embed (f z)) = 1 * (g z : ℂ) := by
  obtain ⟨G, -, -, -, rfl⟩ := hf
  exact ⟨paperTable Cy e G, fun z => by rw [one_mul, coe_paperTable]⟩

/-- **The power of the value of a gadget of the statement lies in the span of the powers.** -/
theorem mem_paperPowerSpan (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ) (per : ℕ)
    (G : ResidueBoundaryGadget Dp.residuePalette (fun _ : Fin 2 => false)) (hc : G.GraphConnected)
    (hu : G.UnmarkedTerminals) (hd : ∀ i, per ∣ boundaryVertexDegree G.input.graph.val (G.ports i))
    (T : Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ)
    (hT : zipL 4 T = mixedReplica Cy.tagPeriod sortedLam (paperTable Cy e G)) :
    T ∈ paperPowerSpan Cy e per :=
  Submodule.subset_span ⟨_, ⟨G, hc, hu, hd, rfl⟩, paperTable Cy e G, 1, one_ne_zero,
    fun z => by rw [one_mul, coe_paperTable], hT⟩

/-- **The span of the powers is the span of the powers `pw(f)` of the values `f` of all the gadgets of the
statement**, each read in `ℚ(ζ_h)`. -/
theorem paperPowerSpan_eq_span_tables (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ)
    (per : ℕ) :
    paperPowerSpan Cy e per = Submodule.span ℂ {T | ∃ G : ResidueBoundaryGadget Dp.residuePalette
      (fun _ : Fin 2 => false), G.GraphConnected ∧ G.UnmarkedTerminals ∧
        (∀ i, per ∣ boundaryVertexDegree G.input.graph.val (G.ports i)) ∧
        zipL 4 T = mixedReplica Cy.tagPeriod sortedLam (paperTable Cy e G)} := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro T ⟨f, ⟨G, hc, hu, hd, rfl⟩, g, κ, hκ, hg, hT⟩
    -- `g = κ⁻¹ • paperTable`, so `pw(g)` is a multiple of `pw(paperTable)`
    have hgz : ∀ z, (g z : ℂ) = κ⁻¹ * (paperTable Cy e G z : ℂ) := fun z => by
      rw [coe_paperTable, hg z, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    by_cases h0 : ∀ z, paperTable Cy e G z = 0
    · have hg0 : ∀ z, g z = 0 := fun z => Subtype.ext (by
        rw [hgz z, h0 z]; simp)
      have hT0 : T = 0 := by
        apply zipL_injective 4
        rw [hT, map_zero]
        funext w
        simp [mixedReplica_apply, hg0]
      rw [hT0]
      exact Submodule.zero_mem _
    push Not at h0
    obtain ⟨μ, hμ⟩ := exists_mul_of_proportional (g := paperTable Cy e G) (g' := g) (κ := 1) (κ' := κ) hκ
      (fun z => by rw [one_mul, coe_paperTable]; exact hg z) h0
    let T₀ : Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ := Matrix.of fun m m' =>
      mixedReplica Cy.tagPeriod sortedLam (paperTable Cy e G) fun i => (m i, m' i)
    have hT₀ : zipL 4 T₀ = mixedReplica Cy.tagPeriod sortedLam (paperTable Cy e G) := by
      funext w; rfl
    have hmem : T₀ ∈ Submodule.span ℂ {T | ∃ G : ResidueBoundaryGadget Dp.residuePalette
        (fun _ : Fin 2 => false), G.GraphConnected ∧ G.UnmarkedTerminals ∧
          (∀ i, per ∣ boundaryVertexDegree G.input.graph.val (G.ports i)) ∧
          zipL 4 T = mixedReplica Cy.tagPeriod sortedLam (paperTable Cy e G)} :=
      Submodule.subset_span ⟨G, hc, hu, hd, hT₀⟩
    have : T = (∏ i, ((cycTwist Cy.tagPeriod (sortedLam i) μ : cycField Cy.tagPeriod) : ℂ)) • T₀ := by
      apply zipL_injective 4
      rw [hT, map_smul, hT₀]
      have hgμ : g = fun z => μ * paperTable Cy e G z := funext hμ
      rw [hgμ, mixedReplica_mul_left]
    rw [this]
    exact Submodule.smul_mem _ _ hmem
  · refine Submodule.span_le.2 ?_
    rintro T ⟨G, hc, hu, hd, hT⟩
    exact mem_paperPowerSpan Cy e per G hc hu hd T hT

end SymPlGH.Decision.Even.Cert

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.RealTest
open SymPlGH.Decision.Replica
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug paperTable)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

/-- **The first assertion of Theorem 42.1**: a valid shape of a certificate of the even case whose sentence is true at
the numbers described by the code gives finite type. -/
theorem frt_of_valid_sentence {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B) {L : List ℝ}
    (hL : Described c (.sorted F B) L) (hh : ((evenAug s (Cert.layOf s)).compileV []).Holds (envOf L)) :
    (SymPlGH.Assembly.EdgeProblem.sorted F B).FRT :=
  Cert.evenSpecQ_soundBP (κ := 0) (fun _ => Cert.evenSpecQ 0) rfl evenMovesAt_moreQ c _ (s, w) L hb hd hS ⟨P⟩ hL
    (by show (primaryCertFull c w && Cert.evenValid Cert.moreQ c (cycOf c w) s) = true; rw [hw, hv]; rfl) hh

/-- **Theorem 42.1** (containment, even case), both assertions, as printed. Let `H` be the twinned Hadamard matrix of
the bipartite kind denoted by a code `c` of the sorted even branch, with candidate data `P` of the even case described
by a passing primary certificate `w`. Let a valid shape `s` of a certificate of the even case have a true sentence
(true at the numbers `L` described by `c`), and let matrices `A` make it true (its literals, further identities,
action checks, matching and listed checks). Then `H` has finite type; and the certified space contains the power
`pw(f)` of the value `f` of every connected gadget of `𝒲` with two left terminals whose degrees are multiples of the
period `ℓ = 2^t`, the value read in `ℚ(ζ_h)` through the complex embedding of the field of the cyclic datum. -/
theorem theorem_42_1_printed {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B)
    (hm : CertMatches w P) {L : List ℝ} (hL : Described c (.sorted F B) L)
    (hh : ((evenAug s (Cert.layOf s)).compileV []).Holds (envOf L))
    (A : ℕ → FM) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) :
    (SymPlGH.Assembly.EdgeProblem.sorted F B).FRT ∧
    ∀ (G : ResidueBoundaryGadget (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.1.residuePalette
        (fun _ : Fin 2 => false)), G.GraphConnected → G.UnmarkedTerminals →
      (∀ i, 2 ^ P.t ∣ boundaryVertexDegree G.input.graph.val (G.ports i)) →
      ∀ T : Matrix (Fin 4 → Fin (Cert.layOf s).q) (Fin 4 → Fin (Cert.layOf s).q) ℂ,
        zipL 4 T = mixedReplica (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.tagPeriod sortedLam
          (paperTable (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2
            (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.field.complexEmbedding G) →
        T ∈ Cert.slotCertifiedSpace ha (scalarRef_of_valid hv A hlits) (Cert.evenValid_struct hv).1
          (Cert.evenValid_struct hv).2.2.1 hl :=
  ⟨frt_of_valid_sentence hb hd hS hw hv P hL hh, fun G hc hu hdeg T hT =>
    lemma_42_1_printed hb hd hS hw hv P hm A hlits hex ha hD hl
      (Cert.mem_paperPowerSpan _ _ _ G hc hu hdeg T hT)⟩

/-- **Theorem 42.1** (containment, even case), both assertions, from a true sentence: if the sentence of the valid
shape `s` is true at the numbers `L` described by the code, then `H` has finite type, and there are matrices `A`
making the sentence true whose certified space contains the power `pw(f)` of the value `f` of every connected gadget
of `𝒲` with two left terminals whose degrees are multiples of the period `ℓ = 2^t`. -/
theorem theorem_42_1_printed_of_sentence_core {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B)
    (hm : CertMatches w P) {L : List ℝ} (hL : Described c (.sorted F B) L)
    (hh : ((evenAug s (Cert.layOf s)).compileV []).Holds (envOf L)) :
    (SymPlGH.Assembly.EdgeProblem.sorted F B).FRT ∧
    ∃ (A : ℕ → FM) (hlits : (evenAug s (Cert.layOf s)).Lits L A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
      (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt),
      (evenAug s (Cert.layOf s)).Extra A ∧ (Shape.slotModel ha).slotDt.Matches ∧
      ∀ (G : ResidueBoundaryGadget (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.1.residuePalette
          (fun _ : Fin 2 => false)), G.GraphConnected → G.UnmarkedTerminals →
        (∀ i, 2 ^ P.t ∣ boundaryVertexDegree G.input.graph.val (G.ports i)) →
        ∀ T : Matrix (Fin 4 → Fin (Cert.layOf s).q) (Fin 4 → Fin (Cert.layOf s).q) ℂ,
          zipL 4 T = mixedReplica (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.tagPeriod sortedLam
            (paperTable (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2
              (Cert.cycAt P (Cert.layOf_q_eq hv hm)).2.2.2.field.complexEmbedding G) →
          T ∈ Cert.slotCertifiedSpace ha (scalarRef_of_valid hv A hlits) (Cert.evenValid_struct hv).1
            (Cert.evenValid_struct hv).2.2.1 hl := by
  obtain ⟨A, hlits, ha, hl, hex, hD, -⟩ := lemma_42_1_printed_of_sentence hb hd hS hw hv P hm hh
  exact ⟨frt_of_valid_sentence hb hd hS hw hv P hL hh, A, hlits, ha, hl, hex, hD,
    (theorem_42_1_printed hb hd hS hw hv P hm hL hh A hlits hex ha hD hl).2⟩

end SymPlGH.Decision.Even.Open

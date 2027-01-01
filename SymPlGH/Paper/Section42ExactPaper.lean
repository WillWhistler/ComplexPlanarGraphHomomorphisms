module

public import SymPlGH.Paper.Section42Exact
public import SymPlGH.Paper.Section42ExactNeutral

/-!
# Theorem 42.2, exactness, with the gadgets of the paper

The span of the powers of the neutral tables of a cyclic datum (`powerSpan`) is the span of the powers `pw(f)` of the
values `f` of the connected gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of `ℓ`
(`paperPowerSpan`, `powerSpan_eq_paperPowerSpan`): every neutral table is a nonzero multiple of such a value and every
such value is a multiple of a neutral table (`exists_paper_line`, `exists_neutral_line`), and `pw` carries lines to
lines.

* `sortedEven_cert_exact_paper`: **Theorem 42.2, exactness**: the certificate of the list of Theorem 42.2 has a true
  sentence at matrices whose certified space is equal to the span of the powers `pw(f)` of the values `f` of the
  connected gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of `ℓ = 2^t`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Replica SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted SymPlGH.Paper.Section42
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

variable {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}

/-- **The powers of the values of the gadgets of the paper**: the span of the tensors whose reading is the mixed
replica `pw(g)` of a table `g` over `ℚ(ζ_h)` with `f = κ g`, `κ ≠ 0`, for the value `f` of a connected gadget of `𝒲`
with two distinct left terminals whose degrees are multiples of `per`. -/
def paperPowerSpan (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ) (per : ℕ) :
    Submodule ℂ (Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ) :=
  Submodule.span ℂ {T | ∃ f ∈ paperTwoPortTables Dp per, ∃ (g : Fin q × Fin q → cycField Cy.tagPeriod) (κ : ℂ),
    κ ≠ 0 ∧ (∀ z, e (Cy.embed (f z)) = κ * (g z : ℂ)) ∧ zipL 4 T = mixedReplica Cy.tagPeriod sortedLam g}

/-- **The powers of the neutral tables are the powers of the values of the gadgets of the paper.** -/
theorem powerSpan_eq_paperPowerSpan (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ)
    (per : ℕ) (hl : Dp.leftFramedOrder ∣ per) (hper : per ∣ Cy.tagPeriod)
    (hLe : Dp.leftFramedOrder ∣ entryPeriod) (hRe : Dp.rightFramedOrder ∣ entryPeriod) :
    powerSpan Cy e = paperPowerSpan Cy e per := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro T ⟨f₀, hf₀, g, κ, hκ, hg, hT⟩
    obtain ⟨f, hf, κ₁, hκ₁, h₁⟩ := exists_paper_line Cy per hper hLe hRe f₀ hf₀
    have he₁ : e κ₁ ≠ 0 := (map_ne_zero e).2 hκ₁
    refine Submodule.subset_span ⟨f, hf, g, (e κ₁)⁻¹ * κ, mul_ne_zero (inv_ne_zero he₁) hκ, fun z => ?_, hT⟩
    have h := congrArg e (h₁ z)
    rw [map_mul, hg z] at h
    rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ he₁, one_mul]
  · refine Submodule.span_le.2 ?_
    rintro T ⟨f, ⟨G, -, bare, deg, rfl⟩, g, κ, hκ, hg, hT⟩
    obtain ⟨g₁, hg₁, κ₂, h₂'⟩ := exists_neutral_line Cy G
      (fun i => portCurrent_fst_eq_zero G bare i (hl.trans (deg i)))
    let g₀ : Fin q × Fin q → Cy.field.K := g₁
    have hg₀ : g₀ ∈ Cy.leftNeutralTables := hg₁
    have h₂ : ∀ p, Cy.embed (G.tensor ![.inl p.1, .inl p.2]) = κ₂ * g₀ p := h₂'
    by_cases h0 : κ₂ = 0
    · have hg0 : ∀ z, g z = 0 := by
        intro z
        apply Subtype.ext
        have h := hg z
        rw [h₂ z, h0, zero_mul, map_zero] at h
        rw [ZeroMemClass.coe_zero]
        exact (mul_eq_zero.1 h.symm).resolve_left hκ
      have hT0 : T = 0 := by
        apply zipL_injective 4
        rw [hT, map_zero]
        funext w
        simp [mixedReplica_apply, hg0]
      rw [hT0]
      exact Submodule.zero_mem _
    · have he₂ : e κ₂ ≠ 0 := (map_ne_zero e).2 h0
      refine Submodule.subset_span ⟨g₀, hg₀, g, (e κ₂)⁻¹ * κ, mul_ne_zero (inv_ne_zero he₂) hκ, fun z => ?_, hT⟩
      have h := hg z
      rw [h₂ z, map_mul] at h
      rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ he₂, one_mul]

/-- **At the cyclic datum of the candidate data, the powers of the neutral tables are the powers of the values of the
gadgets of the paper with degrees multiples of `ℓ = 2^t`.** -/
theorem powerSpan_cycAt_eq_paper {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (P : SymPlGH.Decision.Branch.PrimaryData F B) {k : ℕ} (hn : P.n = k)
    (e : (cycAt P hn).2.2.2.field.K →+* ℂ) :
    powerSpan (cycAt P hn).2.2.2 e = paperPowerSpan (cycAt P hn).2.2.2 e (2 ^ P.t) := by
  have hT := cycAt_tagPeriod P hn
  subst hn
  have hl : P.frame.leftFramedOrder ∣ 2 ^ P.t := by
    have h := SymPlGH.Decision.Branch.frameLeft_order (P := P)
    change P.frame.residuePalette.leftOrder ∣ 2 ^ P.t
    rw [h]; exact Nat.gcd_dvd_right _ _
  have hr : P.frame.rightFramedOrder ∣ 2 ^ P.t := by
    have h := SymPlGH.Decision.Branch.frameRight_order (P := P)
    change P.frame.residuePalette.rightOrder ∣ 2 ^ P.t
    rw [h]; exact Nat.gcd_dvd_right _ _
  have hper : 2 ^ P.t ∣ (cycAt P rfl).2.2.2.tagPeriod := by
    rw [hT]; exact Nat.pow_dvd_pow 2 (Nat.le_succ _)
  exact powerSpan_eq_paperPowerSpan _ e (2 ^ P.t) hl hper hl hr

end SymPlGH.Decision.Even.Cert

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.Even.Exist
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug Key fillA)

/-- **Theorem 42.2, exactness**: at a code of the sorted even branch denoting a sheet of finite type, the certificate of
the list of Theorem 42.2 (parts of code at most `evenBoundSharp c` with the itemised bounds, at a candidate of
Lemma 45.1(b) passing its check, which describes the candidate data `P`) passes the even checks, and its sentence is
true at matrices whose certified space is equal to the span of the powers `pw(f)` of the values `f` of the connected
gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of `ℓ = 2^t`: the certificate is exact. -/
theorem sortedEven_cert_exact_paper {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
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
          Cert.paperPowerSpan (Cert.cycAt P hn).2.2.2 (Cert.cycAt P hn).2.2.2.field.complexEmbedding (2 ^ P.t) := by
  obtain ⟨D, w, d, P, hm, h1, h2, h3, h4, h5, h6, lay, hlay, hn, sz, N, nN, A, hI, v, a, hli, hex, ha, hs, hl, hD,
    hH, hEq⟩ := sortedEven_cert_exact L hb hd hS hf
  refine ⟨D, w, d, P, hm, h1, h2, h3, h4, h5, h6, lay, hlay, hn, sz, N, nN, A, hI, v, a, hli, hex, ha, hs, hl, hD,
    ?_, hEq.trans (Cert.powerSpan_cycAt_eq_paper P hn _)⟩
  with_reducible exact hH

end SymPlGH.Decision.Even.Open

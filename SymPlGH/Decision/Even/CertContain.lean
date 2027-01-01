module

public import SymPlGH.Decision.Even.CertCyc
public import SymPlGH.Decision.Even.Contain

/-!
# The containment of a passing even certificate from the end terms of the open reduction

Theorem 42.1 (the open identities implement the selected moves, and at the end only one or two marked trees
remain, joined to old content), with nonzero
names and only the identity maps `b`, and Lemma 43.2 (the word lemma). In the slot model of a passing
certificate:

* the generated maps of the certificate lie in the encoded family `Hfam` (the word lemma,
  `generated_mem_Hfam_of_listed`);
* no map `b` goes from a name to `R₀` (`evenValid_bmaps`);
* every block of a decomposition has target `R₀` or a name, and the decomposition of a name has no
  summand `R₀` (`evenValid_names`).

These are the hypotheses of `contain_of_endTerms`, so the containment `EvenContain` follows from the
open reduction written as a sum of end terms (`EvenMoves`, `evenContain_of_moves`). At the cyclic datum
of Theorem 11.1 this gives `EvenContainAt` from `EvenMovesAt` (`containAt_of_movesAt`), and soundness of the
branch from the open moves alone (`evenSpecB_soundBP_of_movesAt`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even SymPlGH.Decision.Replica
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Assembly SymPlGH.TwoSorted
open PlanarCounting.Statement SymPlGH.Decision.Arithmetic

/-- **The open reduction of Theorem 42.1 as a sum of end terms**, in the slot model of a certificate whose
matrices carry the listed constants and the further identities: through some embedding of the field of the cyclic
datum into `ℂ`, the reading of every neutral table of the datum is a nonzero multiple of a table `g` with values in
`ℚ(ζ_h)`, `h` the tag period, and a nonzero multiple of the mixed replica of `g` at the digit exponents `(1,1,1,3)`
is a finite sum of end terms (`IsEndTerm`: a two-mark tree closed by two generated region maps, or two one-mark
trees joined by one generated region map) of the pieces of the certificate, with the generators of the
certificate. -/
def EvenMoves (s : Shape) (lay : EvenLayout) (hok : LayOK s lay) (hq : lay.q ^ 4 = lay.kd lay.mk)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) : Prop :=
  ∀ (A : ℕ → FM) {L : List ℝ} (_hlits : (evenAug s lay).Lits L A) (_hex : (evenAug s lay).Extra A)
    (ha : (evenAug s lay).ActionChecks A) (_hD : (Shape.slotModel ha).slotDt.Matches)
    (_hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) (_hs : ScalarRef (evenAug s lay) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d),
    ∃ e : Cy.field.K →+* ℂ, ∀ f ∈ Cy.leftNeutralTables,
      ∃ (g : Fin lay.q × Fin lay.q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ),
          (∀ t ∈ terms, IsEndTerm h (Shape.slotModel ha).slotDt.P (Shape.slotModel ha).slotDt.E hP hE
            (Shape.slotModel ha).slotDt.G (tensorOf (Shape.slotModel ha) _ h hP hE lay)
            (mkOf (Shape.slotModel ha) _ h hP hE hok)
            (markEquiv (Shape.slotModel ha) _ h hP hE lay (mkOf (Shape.slotModel ha) _ h hP hE hok) hq) t) ∧
          zipL 4 terms.sum = c • mixedReplica Cy.tagPeriod sortedLam g

/-- If two lists are related entrywise, every member of the first is related to some member of the
    second. -/
alias exists_of_forall₂ := SymPlGH.Decision.Compile.Bal.Model.exists_rel_of_forall₂

/-- **The containment from the open moves** (Theorem 42.1): at a certificate whose names and maps `b` pass
the checks of Section 42, the open reduction as a sum of end terms gives the containment. -/
theorem evenContain_of_moves {s : Shape} {lay : EvenLayout} (hok : LayOK s lay)
    (hq : lay.q ^ 4 = lay.kd lay.mk) (hnr : lay.nN ≤ s.nrem)
    (htgt : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ lay.nN) (h0 : ∀ l < lay.nN, ∀ x ∈ s.eblk 0 l, x.1 ≠ 0)
    (hbm : ∀ b ∈ s.bmaps, b.1 = 0 ∨ b.2.1 ≠ 0)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod)
    (moves : EvenMoves s lay hok hq Cy) : EvenContain s lay hok hq Cy := by
  intro A L hlits hex ha hD hl hs h hP hE
  obtain ⟨e, hmv⟩ := moves A hlits hex ha hD hl hs h hP hE
  refine ⟨e, ?_⟩
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  -- the names are the remainders below `nN`
  let nm : (evenAug s lay).Rem → Prop := fun k => k.val < lay.nN
  have htg : ∀ i l, ∀ x ∈ (Shape.slotModel ha).slotDt.E.blocks i l, ∀ k, x.1 = some k → nm k := by
    intro i l x hx k hk
    obtain ⟨y, hy, hxy, -⟩ := exists_of_forall₂ (hD.blocks i l) x hx
    have hle := htgt _ _ y hy
    rw [hk] at hxy
    simp only [nm]
    unfold Shape.odec at hxy
    split_ifs at hxy with h1 h2
    · cases hxy
      show y.1 - 1 < lay.nN
      omega
  have hE0 : ∀ k : (evenAug s lay).Rem, nm k →
      ∀ p ∈ encodings (Shape.slotModel ha).slotDt.P (Shape.slotModel ha).slotDt.E (wordOf (Λ := (evenAug s lay).Sym)
        (some k)), p.1 ≠ none := by
    intro k hk p hp
    have hval : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ s.nrem := fun c l x hx => (htgt c l x hx).trans hnr
    obtain ⟨t, ht', htp, -⟩ := exists_of_forall₂
      (forall₂_odec (Shape.slotModel ha).slotDt hD hl.slots ht hok.nsym hok.kdim hval k) p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht'
    have hx0 := h0 k.val hk x hx
    intro hnone
    rw [hnone] at htp
    exact hx0 htp
  have hb : ∀ k : (evenAug s lay).Rem, IsEmpty ((Shape.slotModel ha).slotDt.bs.idx (some k) none) := by
    intro k
    refine ⟨fun x => ?_⟩
    obtain ⟨b, hb, h1, h2, -⟩ := hD.bs_to x
    rcases hbm b hb with h3 | h3
    · simp [Shape.ocode] at h1; omega
    · exact h3 (by simpa [Shape.ocode] using h2)
  exact contain_of_endTerms h (Shape.slotModel ha).slotDt.P (Shape.slotModel ha).slotDt.E hP hE
    (Shape.slotModel ha).slotDt.G (tensorOf (Shape.slotModel ha) _ h hP hE lay)
    (mkOf (Shape.slotModel ha) _ h hP hE hok) (Shape.slotModel ha).slotDt.sym (Shape.slotModel ha).slotDt.bs
    (fun hf => Model.generated_mem_Hfam_of_listed hD hl hf) hb htg hE0 Cy e sortedLam
    (markEquiv (Shape.slotModel ha) _ h hP hE lay (mkOf (Shape.slotModel ha) _ h hP hE hok) hq) hmv

variable (more : MoreIds)

/-- **The open moves of Theorem 42.1 at the cyclic datum of Theorem 11.1**, at every passing certificate. -/
def EvenMovesAt : Prop :=
  ∀ (c : SheetCode) {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) (s : Shape) (w : PrimCert),
    branchOf c = Compile.Bal.Branch.sortedEven → Denotes c (.sorted F B) → (EdgeProblem.sorted F B).IsSheet →
    primaryCertFull c w = true → evenValid more c (cycOf c w) s = true →
    ∀ (P : PrimaryData F B), CertMatches w P → ∀ (hok : LayOK s (layOf s))
      (hq : (layOf s).q ^ 4 = (layOf s).kd (layOf s).mk) (hn : P.n = (layOf s).q),
      EvenMoves s (layOf s) hok hq (cycAt P hn).2.2.2

/-- The open moves of a passing certificate give its containment. -/
theorem containAt_of_movesAt (h : EvenMovesAt more) : EvenContainAt more := by
  intro c l r F B s w hb hd hS hw hv P hm hok hq hn
  obtain ⟨hnr, htgt, h0⟩ := evenValid_names hv
  exact evenContain_of_moves hok hq hnr htgt h0 (evenValid_bmaps hv) _ (h c F B s w hb hd hS hw hv P hm hok hq hn)

/-- **Soundness of the even branch in the bounded form from the open moves** (for Theorem 42.1). -/
theorem evenSpecB_soundBP_of_movesAt
    (hmore : Computable fun x : SheetCode × Option CycCode × Shape × EvenLayout => more x.1 x.2.1 x.2.2.1 x.2.2.2)
    {κ : ℕ} (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedEven = evenSpecB more hmore κ) (h : EvenMovesAt more) :
    BranchSoundBP spec Compile.Bal.Branch.sortedEven :=
  evenSpecB_soundBP_of_containAt more hmore spec he (containAt_of_movesAt more h)

end SymPlGH.Decision.Even.Cert

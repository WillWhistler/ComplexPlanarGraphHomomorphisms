module

public import SymPlGH.Decision.Even.Open.EvenMovesAt
public import SymPlGH.Paper.Section42ExactWitness

/-!
# The containment of Theorem 42.1 at a given embedding

The containment of a certificate of the even case (Theorem 42.1) holds through some embedding of the field of the
cyclic datum into `ℂ`; this file follows that embedding through the steps of its proof. From the seed of the open
reduction at an embedding `e` (`seed_reduction_law`) the open reduction holds at `e` (`openReductionAt_of_seed`); the
moves of the even branch then hold at the complex conjugate of `e` (`movesAt_of_reductionsAt`,
`movesAt_of_openReductionAt`, `movesAt_of_openReductionAt_zero`), and the containment holds at the same embedding
(`containAt_of_movesAt`). Read at a fixed embedding, the certified space of a true sentence then contains the powers
(`powerSpan_le_of_containAt`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Replica SymPlGH.TwoSorted
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open PlanarCounting.Statement

/-! ### The open reduction at an embedding -/

/-- **The open reduction at the embedding `e`**: the reading by `e` of every neutral table is a nonzero multiple of a
table `g` over `ℚ(ζ_N)`, and a nonzero multiple of the mixed replica of `g` is a finite sum of end terms. -/
def OpenReductionAt (K : StrandKit) (S : SymPlGH.Decision.Even.PlaneMaps K.dim ℂ) {q entryPeriod : ℕ}
    {Pr : Presentation q q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) {d : ℕ} (lam : Fin d → ℕ) (σ : (Fin d → Fin q) ≃ Fin K.q)
    (e : Cy.field.K →+* ℂ) : Prop :=
  ∀ f ∈ Cy.leftNeutralTables,
    ∃ (g : Fin q × Fin q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (EndTerm K S),
        zipL d (Matrix.of fun x y => (terms.map fun t => t.value K (σ x).val (σ y).val).sum) =
          c • mixedReplica Cy.tagPeriod lam g

/-- **The open reduction from the seed, at the embedding of the seed** (Theorem 42.1, the containment). -/
theorem openReductionAt_of_seed (Kt : OpenKit) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hq : (Kt.q : ℂ) ≠ 0)
    (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop) (htr : OpenTransitions Kt Inv)
    (hend : ∀ {D : Type} [Fintype D] [DecidableEq D] [IsEmpty D] (st : OState D), Inv st → st.EndRep Kt PM)
    {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) {d : ℕ} (lam : Fin d → ℕ)
    (σ : (Fin d → Fin q) ≃ Fin (Kt.strand false).q) (e : Cy.field.K →+* ℂ)
    (he : ∀ f ∈ Cy.leftNeutralTables,
      ∃ (g : Fin q × Fin q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (sts : List (OState D)) (b : ℕ),
          (∀ s ∈ sts, Inv s) ∧ (∀ s ∈ sts, s.blacks.length = b) ∧
          zipL d (Matrix.of fun x y => (sts.map fun s => s.value Kt (σ x).val (σ y).val).sum) =
            c • mixedReplica Cy.tagPeriod lam g) :
    OpenReductionAt (Kt.strand false) PM Cy lam σ e := by
  intro f hf
  obtain ⟨g, κ, hκ, hg, c, hc, D, _, _, sts, b, hinv, hb, hz⟩ := he f hf
  have hrep : ∀ s ∈ sts, s.EndRep Kt PM := fun s hs => endRep_of_transitions Kt PM Inv htr hend s (hinv s hs)
  obtain ⟨terms, hterms⟩ := endRep_sum Kt PM b sts hrep hb
  refine ⟨g, κ, hκ, hg, (Kt.q : ℂ) ^ b * c, mul_ne_zero (pow_ne_zero b hq) hc, terms, ?_⟩
  have hM : (Matrix.of fun x y => (terms.map fun t => t.value (Kt.strand false) (σ x).val (σ y).val).sum) =
      ((Kt.q : ℂ) ^ b) • Matrix.of fun x y => (sts.map fun s => s.value Kt (σ x).val (σ y).val).sum := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hterms _ _ (σ x).isLt (σ y).isLt, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]
  rw [hM, map_smul, hz, smul_smul]

/-! ### The moves at an embedding -/

/-- **The moves of the even branch at the embedding `e`**, at the matrices `A`: the reading by `e` of every neutral
table is a nonzero multiple of a table `g` over `ℚ(ζ_N)`, and a nonzero multiple of the mixed replica of `g` is a
finite sum of end terms of the pieces of the certificate. -/
def MovesAt (s : Shape) (lay : EvenLayout) (hok : Cert.LayOK s lay) (hq : lay.q ^ 4 = lay.kd lay.mk)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) (A : ℕ → FM) (ha : (evenAug s lay).ActionChecks A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d) (e : Cy.field.K →+* ℂ) : Prop :=
  ∀ f ∈ Cy.leftNeutralTables,
    ∃ (g : Fin lay.q × Fin lay.q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ),
        (∀ t ∈ terms, IsEndTerm h (Shape.slotModel ha).slotDt.P (Shape.slotModel ha).slotDt.E hP hE
          (Shape.slotModel ha).slotDt.G (Cert.tensorOf (Shape.slotModel ha) _ h hP hE lay)
          (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok)
          (Cert.markEquiv (Shape.slotModel ha) _ h hP hE lay (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq) t) ∧
        zipL 4 terms.sum = c • mixedReplica Cy.tagPeriod sortedLam g

/-- **The moves from an open reduction, at the conjugate embedding** (Theorem 42.1, the containment): an open
reduction at `e` over plane maps read by generated maps gives the moves at the complex conjugate of `e`. -/
theorem movesAt_of_reductionsAt {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hok : Cert.LayOK s (Cert.layOf s))
    (hq : (Cert.layOf s).q ^ 4 = (Cert.layOf s).kd (Cert.layOf s).mk)
    {entryPeriod : ℕ} {Pr : Presentation (Cert.layOf s).q (Cert.layOf s).q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) (h3 : Nat.Coprime 3 Cy.tagPeriod)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d)
    (ow : Letter → Spaces.Word ((evenAug s (Cert.layOf s)).Sym ⊕ (evenAug s (Cert.layOf s)).Rem))
    (S : SymPlGH.Decision.Even.PlaneMaps (Cert.rolesOf s).dim ℂ)
    (hrem : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → ∀ o : (evenAug s (Cert.layOf s)).Rem,
      o.val = (Cert.pRolesOf s).rem a → ow a = wordRem s (Cert.layOf s) o)
    (hS : ∀ w g, S.mem w g → LGenState (Shape.slotModel ha) (Shape.slotModel ha).slotDt (Cert.rolesOf s).dim ow w g)
    (e : Cy.field.K →+* ℂ)
    (hred : OpenReductionAt (kitL s (Cert.layOf s) A (Cert.rolesOf s)) S Cy sortedLam
      (Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
        (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq) e) :
    MovesAt s (Cert.layOf s) hok hq Cy A ha h hP hE ((starRingEnd ℂ).comp e) := by
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hvP := Cert.evenValid_moreP_of_moreG hvG
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP hvP))
  have hPc := Cert.pcLaws_of_moreP hvP hlits hex
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  have hB : Cert.BlocksGenerated (Shape.slotModel ha).slotDt :=
    Cert.blocksGenerated_of (s := evenAug s (Cert.layOf s)) (M := Shape.slotModel ha) hok.nsym hD
      ((blocksGenB_evenAug s (Cert.layOf s)).trans (Cert.blocksGenB_of_moreT hvT hex))
  have hRok := rolesOK_decLetters (rolesOK_of_moreT hvT hex)
  intro f hf
  obtain ⟨g, κ, hκ, hg, c₀, hc₀, terms, hterms⟩ := hred f hf
  let σ := Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
    (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq
  refine ⟨fun z => cycConj Cy.tagPeriod (g z), star κ, star_ne_zero.2 hκ, fun z => ?_, star c₀, star_ne_zero.2 hc₀,
    terms.map fun t => Matrix.of fun x y =>
    star (t.value (kitL s (Cert.layOf s) A (Cert.rolesOf s))
      (((Cert.numOf (Shape.slotModel ha) _ h hP hE (Cert.layOf s)).pn
        (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok)).idx (σ x))
      (((Cert.numOf (Shape.slotModel ha) _ h hP hE (Cert.layOf s)).pn
        (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok)).idx (σ y))), fun τ hτ => ?_, ?_⟩
  · show (starRingEnd ℂ) (e (f z)) = star κ * ((cycConj Cy.tagPeriod (g z) : cycField Cy.tagPeriod) : ℂ)
    rw [hg z, map_mul, coe_cycConj Cy.tag_period_positive]
    rfl
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hτ
    exact isEndTerm_of_endTerm ht hB hPc σ hrem hRok hS t
  · funext w
    have e1 : ∀ T : Matrix (Fin 4 → Fin (Cert.layOf s).q) (Fin 4 → Fin (Cert.layOf s).q) ℂ,
        zipL 4 T w = T (fun i => (w i).1) (fun i => (w i).2) := fun T => rfl
    have h1 := congrFun hterms w
    rw [e1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := congrArg star h1
    rw [star_list_sum, List.map_map, star_mul', star_mixedReplica Cy.tag_period_positive (sortedLam_coprime h3)]
      at h2
    rw [e1, list_sum_matrix_apply, List.map_map, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ h2
    rfl

/-- **The moves at a certificate with remainders, at the conjugate embedding.** -/
theorem movesAt_of_openReductionAt {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hok : Cert.LayOK s (Cert.layOf s))
    (hq : (Cert.layOf s).q ^ 4 = (Cert.layOf s).kd (Cert.layOf s).mk) (hpos : 0 < s.nrem)
    {entryPeriod : ℕ} {Pr : Presentation (Cert.layOf s).q (Cert.layOf s).q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) (h3 : Nat.Coprime 3 Cy.tagPeriod)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d) (e : Cy.field.K →+* ℂ)
    (hred : OpenReductionAt (kitL s (Cert.layOf s) A (Cert.rolesOf s)) (planeOf hv hlits hex ha hD hl hs hok hpos) Cy
      sortedLam (Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
        (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq) e) :
    MovesAt s (Cert.layOf s) hok hq Cy A ha h hP hE ((starRingEnd ℂ).comp e) := by
  have hPc := Cert.pcLaws_of_moreP (Cert.evenValid_moreP_of_moreG (Cert.evenValid_moreG_of_moreQ hv)) hlits hex
  refine movesAt_of_reductionsAt hv hok hq Cy h3 A hlits hex ha hD hs h hP hE
    (fun a => .letter (.inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)))
    (planeOf hv hlits hex ha hD hl hs hok hpos) (fun a ha' o ho => ?_) (fun _ _ hm => GenState.lgen hm) e hred
  exact congrArg (fun o => Spaces.Word.letter (Sum.inr o))
    (Fin.ext ((certRemF_val (hPc.rem a.1 ha' a.2).1).trans ho.symm))

/-- **The moves at a certificate without remainders, at the conjugate embedding.** -/
theorem movesAt_of_openReductionAt_zero {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hok : Cert.LayOK s (Cert.layOf s))
    (hq : (Cert.layOf s).q ^ 4 = (Cert.layOf s).kd (Cert.layOf s).mk) (h0 : s.nrem = 0)
    {entryPeriod : ℕ} {Pr : Presentation (Cert.layOf s).q (Cert.layOf s).q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) (h3 : Nat.Coprime 3 Cy.tagPeriod)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d) (e : Cy.field.K →+* ℂ)
    (hred : OpenReductionAt (kitL s (Cert.layOf s) A (Cert.rolesOf s)) (planeZero hv hlits hex ha hs hok h0) Cy
      sortedLam (Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
        (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq) e) :
    MovesAt s (Cert.layOf s) hok hq Cy A ha h hP hE ((starRingEnd ℂ).comp e) := by
  have hnil := letters_nil_of_nrem hv hlits hex h0
  exact movesAt_of_reductionsAt hv hok hq Cy h3 A hlits hex ha hD hs h hP hE (fun _ => .empty)
    (planeZero hv hlits hex ha hs hok h0) (fun a ha' => absurd ha' (by rw [hnil]; exact Nat.not_lt_zero _))
    (fun _ _ hm => LGenState.of_scalar (Shape.slotModel ha).slotDt (Shape.slotModel_trivFlat ha hs hok.nsym)
      (dim_zero_of_nrem hv hlits hex h0) hm) e hred

/-! ### The containment at an embedding -/

/-- **The containment at the embedding `e`**, at the matrices `A`: the reading by `e` of every neutral table is a
nonzero multiple of a table `g` over `ℚ(ζ_N)`, and a nonzero multiple of the mixed replica of `g` is a finite sum of
end readings of the names of the slot model. -/
def ContainAt (s : Shape) (lay : EvenLayout) (hok : Cert.LayOK s lay) (hq : lay.q ^ 4 = lay.kd lay.mk)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) (A : ℕ → FM) (ha : (evenAug s lay).ActionChecks A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d) (e : Cy.field.K →+* ℂ) : Prop :=
  ∀ f ∈ Cy.leftNeutralTables,
    ∃ (g : Fin lay.q × Fin lay.q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ),
        (∀ t ∈ terms, EndReading (Cert.namesOf (Shape.slotModel ha) _ h hP hE)
          ((jointFrame (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok)).comapMarks
            (Cert.markEquiv (Shape.slotModel ha) _ h hP hE lay (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq))
          (jointRules (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) (Cert.tensorOf (Shape.slotModel ha) _ h hP hE lay)
            (Cert.namesOf (Shape.slotModel ha) _ h hP hE)) t) ∧
        zipL 4 terms.sum = c • mixedReplica Cy.tagPeriod sortedLam g

/-- **The containment from the moves, at the embedding of the moves** (Theorem 42.1, the containment). -/
theorem containAt_of_movesAt {s : Shape} {lay : EvenLayout} (hok : Cert.LayOK s lay)
    (hq : lay.q ^ 4 = lay.kd lay.mk) (hnr : lay.nN ≤ s.nrem)
    (htgt : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ lay.nN) (h0 : ∀ l < lay.nN, ∀ x ∈ s.eblk 0 l, x.1 ≠ 0)
    (hbm : ∀ b ∈ s.bmaps, b.1 = 0 ∨ b.2.1 ≠ 0)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) (A : ℕ → FM) {L : List ℝ}
    (hl₀ : (evenAug s lay).Lits L A) (hex : (evenAug s lay).Extra A)
    (ha : (evenAug s lay).ActionChecks A) (hD : (Shape.slotModel ha).slotDt.Matches)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) (hs : ScalarRef (evenAug s lay) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d) (e : Cy.field.K →+* ℂ)
    (hmv : MovesAt s lay hok hq Cy A ha h hP hE e) : ContainAt s lay hok hq Cy A ha h hP hE e := by
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  let nm : (evenAug s lay).Rem → Prop := fun k => k.val < lay.nN
  have htg : ∀ i l, ∀ x ∈ (Shape.slotModel ha).slotDt.E.blocks i l, ∀ k, x.1 = some k → nm k := by
    intro i l x hx k hk
    obtain ⟨y, hy, hxy, -⟩ := Cert.exists_of_forall₂ (hD.blocks i l) x hx
    have hle := htgt _ _ y hy
    rw [hk] at hxy
    simp only [nm]
    unfold Shape.odec at hxy
    split_ifs at hxy with h1 h2
    · cases hxy
      show y.1 - 1 < lay.nN
      omega
  have hE0 : ∀ k : (evenAug s lay).Rem, nm k →
      ∀ p ∈ SymPlGH.Decision.Spaces.Words.encodings (Shape.slotModel ha).slotDt.P (Shape.slotModel ha).slotDt.E
        (wordOf (Λ := (evenAug s lay).Sym) (some k)), p.1 ≠ none := by
    intro k hk p hp
    have hval : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ s.nrem := fun c l x hx => (htgt c l x hx).trans hnr
    obtain ⟨t, ht', htp, -⟩ := Cert.exists_of_forall₂
      (Cert.forall₂_odec (Shape.slotModel ha).slotDt hD hl.slots ht hok.nsym hok.kdim hval k) p hp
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
    (Shape.slotModel ha).slotDt.G (Cert.tensorOf (Shape.slotModel ha) _ h hP hE lay)
    (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) (Shape.slotModel ha).slotDt.sym (Shape.slotModel ha).slotDt.bs
    (fun hf => Model.generated_mem_Hfam_of_listed hD hl hf) hb htg hE0 Cy e sortedLam
    (Cert.markEquiv (Shape.slotModel ha) _ h hP hE lay (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq) hmv

/-- **The certified space contains the powers, at the embedding of the containment.** -/
theorem powerSpan_le_of_containAt {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (hok : Cert.LayOK s lay)
    (hq : lay.q ^ 4 = lay.kd lay.mk)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    {Cy : FramedCyclicPresentation Dp entryPeriod} {L : List ℝ} (hex : (evenAug s lay).Extra A)
    (ha : (evenAug s lay).ActionChecks A) (hD : (Shape.slotModel ha).slotDt.Matches)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) (hs : ScalarRef (evenAug s lay) A)
    (e : Cy.field.K →+* ℂ)
    (he : ContainAt s lay hok hq Cy A ha (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric e) :
    Cert.powerSpan Cy e ≤ Cert.slotCertifiedSpace ha hs hok hq hl := by
  have h := Shape.slotModel_evenFlat ha hs hok.nsym
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  refine Submodule.span_le.2 ?_
  rintro T ⟨f, hf, g', κ', hκ', hg', hT⟩
  obtain ⟨g, κ, hκ, hg, c, hc, terms, hterms, hsum⟩ := he f hf
  have hL := Cert.hL_of_flatClosure
    (Cert.flatClosureOf (Shape.slotModel ha) _ h hl.unitary hl.isometric hok hD hl.slots ht hex)
  have hmem : terms.sum ∈ Cert.slotCertifiedSpace ha hs hok hq hl :=
    requiredTLL_le_certifiedSpace _ hL (sum_endReadings_mem terms hterms)
  show T ∈ Cert.slotCertifiedSpace ha hs hok hq hl
  by_cases hz : ∃ z, g z ≠ 0
  · obtain ⟨μ, hμ⟩ := Cert.exists_mul_of_proportional hκ' (fun z => (hg z).symm.trans (hg' z)) hz
    have hrep : mixedReplica Cy.tagPeriod sortedLam g' =
        (∏ i, ((cycTwist Cy.tagPeriod (sortedLam i) μ : cycField Cy.tagPeriod) : ℂ)) •
          mixedReplica Cy.tagPeriod sortedLam g := by
      rw [← mixedReplica_mul_left]
      congr 1
      funext z
      exact hμ z
    have hT' : T = ((∏ i, ((cycTwist Cy.tagPeriod (sortedLam i) μ : cycField Cy.tagPeriod) : ℂ)) * c⁻¹) •
        terms.sum := by
      apply Cert.zipL_injective 4
      rw [hT, hrep, map_smul, hsum, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    rw [hT']
    exact Submodule.smul_mem _ _ hmem
  · push_neg at hz
    have hg'0 : ∀ z, g' z = 0 := by
      intro z
      apply Subtype.ext
      have e1 := (hg z).symm.trans (hg' z)
      rw [hz z, ZeroMemClass.coe_zero, mul_zero] at e1
      exact (mul_eq_zero.1 e1.symm).resolve_left hκ'
    have hT0 : T = 0 := by
      apply Cert.zipL_injective 4
      rw [hT, map_zero]
      funext w
      simp [mixedReplica_apply, hg'0]
    rw [hT0]
    exact Submodule.zero_mem _

/-! ### The containment at the cyclic datum, with the twisted embedding -/

/-- **The containment at the cyclic datum of the candidate data, at a given embedding** (Theorem 42.1): at a passing
certificate, at the matrices of a true sentence, the containment holds at the complex conjugate of every embedding `ι`
that sends every element read as `ζ^j` to the `j`-th power of the entry of the certificate that stands for `ζ`. -/
theorem containAt_cycAt {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    {s : Shape} {w : PrimCert}
    (hb : branchOf c = Compile.Bal.Branch.sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet) (hw : primaryCertFull c w = true)
    (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true) (P : Branch.PrimaryData F B) (hm : CertMatches w P)
    (hok : Cert.LayOK s (Cert.layOf s)) (hq : (Cert.layOf s).q ^ 4 = (Cert.layOf s).kd (Cert.layOf s).mk)
    (hn : P.n = (Cert.layOf s).q)
    (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
    (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
    (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
    (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d)
    (ι : (Cert.cycAt P hn).2.2.2.field.K →+* ℂ)
    (hZ : ∀ (a : (Cert.cycAt P hn).2.2.2.field.K) (j : ℕ),
        (Cert.cycAt P hn).2.2.2.field.complexEmbedding a = zetaTwo P.t ^ j →
          ι a = (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ j) :
    ContainAt s (Cert.layOf s) hok hq (Cert.cycAt P hn).2.2.2 A ha h hP hE ((starRingEnd ℂ).comp ι) := by
  have hv' : Cert.evenValid Cert.moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)) s =
      true := hv
  obtain ⟨hnr, htgt, h0⟩ := Cert.evenValid_names hv
  have hKL := kitLaws_of_cert (evenValid_moreT_of_moreQ' hv) hlits hex
  rcases Nat.eq_zero_or_pos s.nrem with hz | hpos
  · have hseed := seed_reduction_at hb hd hS hw rfl hv' P hm seedMapsAt hlits hex _
      (couponsPlane_zero hv' hlits hex ha hs hok hz)
      (OpenInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) (planeZero hv hlits hex ha hs hok hz)) (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) hn _
      (fun a i => digits_symm_val hq a i) ι hZ
    have hred := openReductionAt_of_seed _ _ hKL.q_ne _ (movesZero hv hlits hex ha hs hok hz)
      (fun st hst => st.endRep_of_marks hst.inv hst.marks hst.roots) _ _ _ ι hseed
    exact containAt_of_movesAt hok hq hnr htgt h0 (Cert.evenValid_bmaps hv) _ A hlits hex ha hD hl hs h hP hE _
      (movesAt_of_openReductionAt_zero hv hok hq hz _ (Cert.coprime_three_cycAt P hn) A hlits hex ha hD hs h hP hE
        ι hred)
  · have hseed := seed_reduction_at hb hd hS hw rfl hv' P hm seedMapsAt hlits hex _
      (couponsPlane_cert hv' hlits hex ha hD hl hs hok hpos)
      (OpenInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) (planeOf hv hlits hex ha hD hl hs hok hpos))
      (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) hn _
      (fun a i => digits_symm_val hq a i) ι hZ
    have hred := openReductionAt_of_seed _ _ hKL.q_ne _ (movesCert hv hlits hex ha hD hl hs hok hpos)
      (fun st hst => st.endRep_of_marks hst.inv hst.marks hst.roots) _ _ _ ι hseed
    exact containAt_of_movesAt hok hq hnr htgt h0 (Cert.evenValid_bmaps hv) _ A hlits hex ha hD hl hs h hP hE _
      (movesAt_of_openReductionAt hv hok hq hpos _ (Cert.coprime_three_cycAt P hn) A hlits hex ha hD hl hs h hP hE
        ι hred)

end SymPlGH.Decision.Even.Open

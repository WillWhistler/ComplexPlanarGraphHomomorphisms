module

public import SymPlGH.Hardness.Sorted.PumpOnePaid
public import SymPlGH.Hardness.Sorted.PumpOneClosure
public import SymPlGH.Hardness.Sorted.PumpAssemble
public import SymPlGH.Hardness.Sorted.Necessity

/-!
# The weighted cube at one block, from the actual pump

See Section 28 and Lemma 29.9: the union is a
Zariski-closed cone, its preimage under compression at the fixed block
`l` is closed, and it contains every actual tensor at the neutral two-row
boundary; so by conic membership it contains `R`.

For a nonhard sorted sheet with an actual pump `t` (an exact table at two
row marks of degree `h` whose image is a multiple of a real pump):

* the fixed pump `R = Π(Y^{∘l})` of the normalized class-level reading
  `Y` of `t` is the weighted cube `δ (I_k ⊗ ⊗ W(ρ_t) ⊗ J_a)`, with the
  ratio cube of Section 28 for the core `H` of the dephased data and
  algebraic `ρ_t`, and it is the label of a paid native language
  (`exists_paidFixedCube_of_actualPump`);
* `R` lies in the polynomial closure of the class-level readings of the
  exact tables (`piMat_mem_closure_actualSet`), through the iterated plane
  annuli of `t^{∘l}`;
* every member of that set whose compression at the fixed block is
  nonzero carries a threaded tensor in a class with the hypotheses of Theorem 27.1,
  given the per-gadget statement of Theorems 28.6 and 29.2
  (`ThreadClause`), since that property is invariant under nonzero
  scalars (`threadedInClass_smul`).

`actualPumpBlockReduction_of` proves `ActualPumpBlockReduction` from
`ThreadClause`, and `sortedNoPump_of_actualBlocks` derives `SortedNoPump`
from it (Corollary 29.8 and Lemma 29.9, `not_cube_of_onPumpLines`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open Channel PumpOne
open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted
open scoped ComplexConjugate

/-- **The weighted cube and the threading identities at one block, from the actual pump**: a
weighted cube with algebraic parameters in the polynomial closure of a
set of tables each of whose compressions at one block, when nonzero,
carries a threaded tensor in a class with the Cycles hypotheses. -/
def ActualPumpBlockReduction : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y)),
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 → HasActualSortedPump F B P.period →
    ∃ (k e a : ℕ) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (lab : ι ≃ Lab k e × Fin a)
      (blk : Fin k) (ρ : Fin e → ℝ) (A : Set (ι × ι → ℂ)) (κ' : ℂ),
      0 < e ∧ 0 < a ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) ∧ κ' ≠ 0 ∧
      (fun p : ι × ι => κ' * cubeR lab ρ p.1 p.2) ∈ SymPlGH.polynomialClosure A ∧
      ∀ Gt ∈ A, blockComp lab blk Gt ≠ 0 →
        ThreadedInClass fun x y => blockComp lab blk Gt (x, y)

/-- **The per-gadget statement of Thread and Lemma 29.5** (Lemma 29.5): at the dephased data of a lift of a nonhard
sorted sheet, for a ratio cube of the core and a block, the class-level
reading `G` of every exact table at two row marks of degree `h` (connected,
distinct terminals) whose compression at the block is nonzero, on a cube
with at least one bit, carries a
threaded tensor in a class with the Cycles hypotheses. The ratio cube is
the one of the paid fixed pump `S = δ (I_k ⊗ ⊗ W(ρ_t) ⊗ J_a)` of Section 28,
whose label is the bit edge of the palette of Theorem 28.6. -/
def ThreadClause : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 →
    D.period = P.period → D.couponExponent = P.period →
    D.leftClass = P.rowClass → D.rightClass = P.colClass →
    (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) →
    (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) →
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
    ∀ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k), 0 < e →
      (∀ i, 0 < ρ i ∧ ρ i < 1) → (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) →
      RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
      RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
      ∀ (S : D.PaidQuotientPump 0) (i₀ : Fin P.order), 0 < S.real_table i₀ i₀ →
      S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ →
      ∀ t ∈ sortedExactTables (Matrix.of B) P.period, ∀ G : Fin P.order × Fin P.order → ℂ,
        (∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y)) →
        blockComp lab blk G ≠ 0 → ThreadedInClass fun x y => blockComp lab blk G (x, y)

/-- The block data of a gadget is invariant under nonzero scalars. -/
theorem threadedInClass_smul {e : ℕ} {Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ}
    (h : ThreadedInClass Gl) {s : ℂ} (hs : s ≠ 0) :
    ThreadedInClass fun x y => s * Gl x y := by
  obtain ⟨w, c, T, m, grp, C, hw, hc, hT, hnz, hC, hI⟩ := h
  refine ⟨w, c / s, T, m, grp, C, hw, div_ne_zero hc hs, hT, hnz, hC, ?_⟩
  rcases hI with hI | hI
  · exact Or.inl ⟨hI.zero, fun x y => by rw [hI.pure_zero]; field_simp,
      fun x y => by rw [hI.pure_one]; field_simp⟩
  · exact Or.inr ⟨hI.zero, fun x y => by rw [hI.pure_zero]; field_simp,
      fun x y => by rw [hI.pure_one]; field_simp⟩

/-- **The cube form of the fixed pump at one block from the actual pump**, given the per-gadget
statement of Theorems 28.6 and 29.2. -/
theorem actualPumpBlockReduction_of (thread : ThreadClause) : ActualPumpBlockReduction := by
  intro l r F B P notHard hpump
  obtain ⟨t, ht, N, c, hc, hN, hread⟩ := hpump
  obtain ⟨D, κ, hκ, hper, hcoup, hleft, hright, scaled, gauge, Y, c₀, hc₀, hY, hH, n, k, e, a,
    lab, ρ, δ, hδ, he, hρ, halg, hcube, ⟨hR⟩, hfix, S, i₀, -, -, hpos, hcubeS⟩ :=
    exists_paidFixedCube_of_actualPump F B P notHard ht hc hN hread
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  let H : Matrix (Fin P.order) (Fin P.order) ℂ := Matrix.of fun i j => F.complexEmbedding (D.core i j)
  -- `Φ` at the dephased core is `Φ` at the core of the lift
  have hHphi : phi H = phi P.core := by
    obtain ⟨ρg, σg, hρg, hσg, hg⟩ := gauge
    have e1 : H = Matrix.of fun i j => ρg i * P.core i j * σg j := by
      ext i j; simp [H, hg]
    rw [e1]
    refine phi_gauge _ _ _ (fun i => ?_) (fun i => ?_)
    · have := star_mul_self_of_torsion P.period_pos (hρg i)
      rwa [RCLike.star_def] at this
    · have := star_mul_self_of_torsion P.period_pos (hσg i)
      rwa [RCLike.star_def] at this
  obtain ⟨⟨blk, x₀⟩, w₀⟩ := lab ⟨0, P.order_pos⟩
  refine ⟨k, e, a, Fin P.order, inferInstance, inferInstance, lab, blk, ρ,
    actualSet F.complexEmbedding P, (δ : ℂ), he, Fin.pos w₀, hρ, halg,
    by exact_mod_cast hδ.ne', ?_, ?_⟩
  · -- the cube is in the polynomial closure of the actual tables
    have hmem := piMat_mem_closure_actualSet F.complexEmbedding P ht hc₀
      (Y.map ((↑) : ℝ → ℂ)) (fun x y => hY x y) H hH hHphi n
    have epow : (Matrix.of fun a b => (Y.map ((↑) : ℝ → ℂ)) a b ^ (n + 1)) =
        (hpow Y (n + 1)).map ((↑) : ℝ → ℂ) := by
      ext a b; simp [hpow]
    rw [epow] at hmem
    convert hmem using 1
    funext p
    have := congrFun (congrFun hcube p.1) p.2
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact this.symm
  · -- every member with nonzero compression is threaded
    rintro Gt ⟨t', ht', c', hG⟩ hnz
    have rowOnto : Function.Surjective P.rowClass := fun a => by
      have : 0 < Fintype.card {x // P.rowClass x = a} := P.row_card a ▸ P.rowSize_pos
      obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
      exact ⟨x, hx⟩
    have hc' : c' ≠ 0 := by
      rintro rfl
      apply hnz
      have hzero : Gt = 0 := by
        funext p
        obtain ⟨x, hx⟩ := rowOnto p.1
        obtain ⟨y, hy⟩ := rowOnto p.2
        have := hG x y
        rw [zero_mul, hx, hy] at this
        simpa using this
      rw [hzero, map_zero]
    let G' : Fin P.order × Fin P.order → ℂ := c'⁻¹ • Gt
    have hG' : ∀ x y, F.complexEmbedding (t' x y) = G' (P.rowClass x, P.rowClass y) := by
      intro x y
      simp only [G', Pi.smul_apply, smul_eq_mul, hG x y]
      field_simp
    have hGt : Gt = c' • G' := by
      simp only [G', smul_smul, mul_inv_cancel₀ hc', one_smul]
    have hnz' : blockComp lab blk G' ≠ 0 := by
      intro h0; apply hnz; rw [hGt, map_smul, h0, smul_zero]
    have key := thread F B P D κ hκ hper hcoup hleft hright scaled gauge notHard k e a lab ρ blk he
      hρ halg hR hfix S i₀ hpos hcubeS t' ht' G' hG' hnz'
    have := threadedInClass_smul key hc'
    convert this using 2 with x y
    rw [hGt, map_smul]
    rfl

/-- **Sorted necessity's pump exclusion** from the cube form of the fixed pump at one block
from the actual pump (Corollary 29.8 and Lemma 29.9). -/
theorem sortedNoPump_of_actualBlocks (h : ActualPumpBlockReduction) : SortedNoPump := by
  intro l r F B P notHard hpump
  obtain ⟨k, e, a, ι, _, _, lab, blk, ρ, A, κ', he, ha, hρ, -, hκ', hR, hA⟩ :=
    h F B P notHard hpump
  refine not_cube_of_onPumpLines lab blk he ha hρ (fun G hG => ?_) hκ' hR
  by_cases h0 : blockComp lab blk G = 0
  · rw [h0]
    exact Or.inr (Or.inr fun _ _ _ => rfl)
  · exact onPumpLines_of_class he (hA G hG h0)

/-- **Sorted necessity's pump exclusion** from the per-gadget statement of
Theorems 28.6 and 29.2. -/
theorem sortedNoPump_of_threadClause (thread : ThreadClause) : SortedNoPump :=
  sortedNoPump_of_actualBlocks (actualPumpBlockReduction_of thread)

end SymPlGH.Hardness.Sorted

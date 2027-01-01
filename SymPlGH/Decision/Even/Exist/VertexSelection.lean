module

public import SymPlGH.Decision.Even.Exist.CertFrameExists
public import SymPlGH.Even.Direct.Seed.SeedNormalStates

/-!
# The vertex coupons and the laws of `ζ` of the construction

Theorem 42.1, test 1 (every nonzero replicated placement `f` is included with its residue `k`, with
one vertex coupon for each such pair `(f, j)` with `2j ≡ k`), with Section 14 (the normalized vertex states) and
Theorem 11.1 (the edge `ζ^{cExp}`).

* `exists_vsel`: when every listed field pair of the cyclic datum with a nonzero pattern is, up to a nonzero scalar,
  the replicated field of a mark of the framed datum with the same residue, the legal placements of these marks at
  every grade `j` with `2j ≡ k` are normalized vertex states of the entrance (`EntranceCoupons.VertexStates`), and they
  give the vertex coupons of the construction with their scales: the choice `vsel` of `exists_cert_of_data`.
* `zetaLaws_hadM`: the Hadamard slot of the table satisfies the laws of `ζ` when the block of the datum reads the
  powers of `z` at the sums of the edge exponents at the digits.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open scoped BigOperators
open SymPlGH.Decision.Arithmetic (sortedWeight)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

namespace Construction

/-- **The vertex coupons of the construction** (Theorem 42.1 and Section 14): when every listed field pair of
the cyclic datum `d` with a nonzero pattern is, up to a nonzero scalar `κ`, the replicated field of a mark of
the framed datum with the residue of the pair, there are vertex coupons for every such pair and every grade
`g` with `2g ≡ k`, each a normalized vertex state of the entrance of grade `g` whose scaled field is the
replicated pattern. -/
theorem exists_vsel (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field)
    (hVS : ent.VertexStates (framedFieldsOf D) (framedLegal D)) {d : CycCode} {q₀ : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hord : ∀ sh, framedOrder D sh = d.2.1)
    (hcorr : ∀ sh, ∀ p < (shorePairs d sh).length, patZero ((shorePairs d sh).getD p (0, [])).2 = false →
      ∃ (k : ℕ) (κ : ℂ), κ ≠ 0 ∧ framedGrade D sh k % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1 ∧
        (∃ a < q, (replicaPat q₀ ((shorePairs d sh).getD p (0, [])).2 a).isSome) ∧
        ∀ a < q, D.presentation.field.complexEmbedding (((framedFieldsOf D sh).getD k fun _ => 0) a) =
          κ * (replicaPat q₀ ((shorePairs d sh).getD p (0, [])).2 a).elim 0 fun e => z ^ e) :
    ∃ vsel : Bool → List (ℕ × ℕ × ℕ × ℂ),
      (∀ sh, ∀ e ∈ vsel sh, 1 ≤ e.1 ∧ e.1 ≤ ent.N ∧ e.2.1 < (shorePairs d sh).length ∧
        e.2.2.1 < ent.fieldCount sh ∧ ent.grade sh e.2.2.1 = e.1 ∧ (∃ a < q, field sh e.2.2.1 a ≠ 0) ∧
        ∀ a < q, e.2.2.2 * E.K.complexEmbedding (E.ι (ent.vconst sh e.2.2.1)) *
          E.K.complexEmbedding (E.ι (field sh e.2.2.1 a)) =
            (replicaPat q₀ ((shorePairs d sh).getD e.2.1 (0, [])).2 a).elim 0 fun e => z ^ e) ∧
      (∀ sh, ∀ p < (shorePairs d sh).length, patZero ((shorePairs d sh).getD p (0, [])).2 = false →
        ∀ g, 1 ≤ g → g ≤ ent.N → 2 * g % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1 →
          ∃ e ∈ vsel sh, e.2.1 = p ∧ e.1 = g) ∧
      ∀ sh, (vsel sh).length ≤ (shorePairs d sh).length * ent.N := by
  classical
  -- the condition of a pair and a grade
  let cond : Bool → ℕ → ℕ → Prop := fun sh p g =>
    p < (shorePairs d sh).length ∧ patZero ((shorePairs d sh).getD p (0, [])).2 = false ∧ 1 ≤ g ∧ g ≤ ent.N ∧
      2 * g % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1
  have key : ∀ sh p g, ∃ (nv : ℕ) (vμ : ℂ), cond sh p g → nv < ent.fieldCount sh ∧ ent.grade sh nv = g ∧
      (∃ a < q, field sh nv a ≠ 0) ∧
      ∀ a < q, vμ * E.K.complexEmbedding (E.ι (ent.vconst sh nv)) * E.K.complexEmbedding (E.ι (field sh nv a)) =
        (replicaPat q₀ ((shorePairs d sh).getD p (0, [])).2 a).elim 0 fun e => z ^ e := by
    intro sh p g
    by_cases hc : cond sh p g
    · obtain ⟨hp, hpz, h1, hg, hres⟩ := hc
      obtain ⟨k, κ, hκ, hgk, ⟨a₀, ha₀, hsome⟩, hval⟩ := hcorr sh p hp hpz
      -- the field of the mark is not zero at a₀
      have hf₀ : ((framedFieldsOf D sh).getD k fun _ => 0) a₀ ≠ 0 := by
        intro h0
        have h := hval a₀ ha₀
        rw [h0, map_zero] at h
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hsome
        rw [he] at h
        simp only [Option.elim] at h
        exact mul_ne_zero hκ (pow_ne_zero e hz) h.symm
      have hlegal : framedLegal D sh [k] g := by
        refine ⟨h1, ?_, ⟨a₀, ha₀, by simpa using hf₀⟩⟩
        rw [hord sh]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        exact (Nat.ModEq.trans hgk hres.symm)
      obtain ⟨nv, hnv, hgr, lam, hlam, hprod⟩ := hVS sh [k] g hlegal
      have hlamC : D.presentation.field.complexEmbedding lam ≠ 0 := (map_ne_zero _).mpr hlam
      have hcC : D.presentation.field.complexEmbedding (ent.vconst sh nv) ≠ 0 := (map_ne_zero _).mpr (ent.vconst_ne sh nv)
      have hfield : ∀ a < q, D.presentation.field.complexEmbedding (field sh nv a) =
          (D.presentation.field.complexEmbedding lam)⁻¹ *
            D.presentation.field.complexEmbedding (((framedFieldsOf D sh).getD k fun _ => 0) a) := by
        intro a ha
        have h := hprod a ha
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
        rw [h, map_mul]
        field_simp
      refine ⟨nv, D.presentation.field.complexEmbedding lam / (κ * D.presentation.field.complexEmbedding
        (ent.vconst sh nv)), fun _ => ⟨hnv, ?_, ⟨a₀, ha₀, fun h0 => ?_⟩, fun a ha => ?_⟩⟩
      · rw [hgr]
        unfold gradeOf
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have h := hfield a₀ ha₀
        rw [h0, map_zero] at h
        exact (mul_ne_zero (inv_ne_zero hlamC) ((map_ne_zero _).mpr hf₀)) h.symm
      · rw [E.ι_emb, E.ι_emb, hfield a ha, hval a ha]
        field_simp
    · exact ⟨0, 0, fun h => absurd h hc⟩
  choose nvF vμF hnvF using key
  let vsel : Bool → List (ℕ × ℕ × ℕ × ℂ) := fun sh =>
    (List.range (shorePairs d sh).length).flatMap fun p => (List.range ent.N).filterMap fun g' =>
      if cond sh p (g' + 1) then some (g' + 1, p, nvF sh p (g' + 1), vμF sh p (g' + 1)) else none
  have hmem : ∀ sh e, e ∈ vsel sh ↔ ∃ p g, cond sh p g ∧ e = (g, p, nvF sh p g, vμF sh p g) := by
    intro sh e
    simp only [vsel, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, g', hg', he⟩
      by_cases hc : cond sh p (g' + 1)
      · rw [ite_eq_left hc] at he
        exact ⟨p, g' + 1, hc, (Option.some.inj he).symm⟩
      · rw [ite_eq_right hc] at he
        cases he
    · rintro ⟨p, g, hc, rfl⟩
      refine ⟨p, hc.1, g - 1, by have := hc.2.2.2.1; have := hc.2.2.1; omega, ?_⟩
      have hg : g - 1 + 1 = g := by have := hc.2.2.1; omega
      rw [hg, ite_eq_left hc]
  refine ⟨vsel, fun sh e he => ?_, fun sh p hp hpz g h1 hg hres => ?_, fun sh => ?_⟩
  · obtain ⟨p, g, hc, rfl⟩ := (hmem sh e).1 he
    obtain ⟨hnv, hgr, hne, hlink⟩ := hnvF sh p g hc
    exact ⟨hc.2.2.1, hc.2.2.2.1, hc.1, hnv, hgr, hne, hlink⟩
  · exact ⟨_, (hmem sh _).2 ⟨p, g, ⟨hp, hpz, h1, hg, hres⟩, rfl⟩, rfl, rfl⟩
  · simp only [vsel, List.length_flatMap]
    calc ((List.range (shorePairs d sh).length).map fun p => ((List.range ent.N).filterMap fun g' =>
          if cond sh p (g' + 1) then some (g' + 1, p, nvF sh p (g' + 1), vμF sh p (g' + 1)) else none).length).sum
        ≤ ((List.range (shorePairs d sh).length).map fun _ => ent.N).sum :=
          List.sum_le_sum fun p _ => (List.length_filterMap_le _ _).trans (by simp)
      _ = (shorePairs d sh).length * ent.N := by simp

/-- **The laws of `ζ` at the Hadamard slot** (Theorems 11.1 and 42.1): when the block of the datum reads `z` to
the sums of the edge exponents at the four digits in base `n` weighted by the digit exponents `(1,1,1,3)`, the
Hadamard slot of the table satisfies the laws of `ζ` at `z`. -/
theorem zetaLaws_hadM {t n : ℕ} {cExp : List (List ℕ)} {z : ℂ} (h0 : t = 0 → z = 1)
    (hp : 0 < t → z ^ 2 ^ (t - 1) = -1) (h2 : z ^ 2 ^ t = 1)
    (hblock : ∀ x y : Fin q, D.presentation.field.complexEmbedding (D.presentation.block x y) =
      z ^ ((List.range 4).map fun i => sortedWeight i * (cExp.getD (digit n x.val i) []).getD (digit n y.val i) 0).sum) :
    ZetaLaws t n q cExp z (CertFrame.hadM E) := by
  refine ⟨h0, hp, fun x y hx hy => ?_⟩
  have e1 : CertFrame.hadM E x y = D.presentation.field.complexEmbedding (D.presentation.block ⟨x, hx⟩ ⟨y, hy⟩) := by
    show E.K.complexEmbedding (natEntry E.H x y) = _
    rw [show natEntry E.H x y = E.H ⟨x, hx⟩ ⟨y, hy⟩ from natEntry_fin_fin (H := E.H) ⟨x, hx⟩ ⟨y, hy⟩]
    show E.K.complexEmbedding (E.ι (D.presentation.block ⟨x, hx⟩ ⟨y, hy⟩) ^ 1) = _
    rw [pow_one, E.ι_emb]
  rw [e1, hblock, hExp]
  conv_lhs => rw [← Nat.mod_add_div (List.sum _) (2 ^ t), pow_add, pow_mul, h2, one_pow, mul_one]

end Construction

end SymPlGH.Decision.Even.Exist

module

public import SymPlGH.Decision.Even.Exist.VertexSelection

/-!
# One vertex coupon per nonzero weight

The vertex coupons of the construction of the even certificate (`Construction.exists_vsel`), when the grades are at
most half the modulus of the degrees, as in Theorem 42.2 with `h = ℓ/2` grades: a listed field pair has at most one
grade `g ≤ h` with `2g ≡ k`, so the vertex coupons of a shore number at most the nonzero listed field pairs of the
shore (`Construction.exists_vsel_count`).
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

/-- **The vertex coupons of the construction**: when every listed field pair of the
cyclic datum `d` with a nonzero pattern is, up to a nonzero scalar `κ`, the replicated field of a mark of the framed
datum with the residue of the pair, there are vertex coupons for every such pair and every grade `g` with
`2g ≡ k`, each a normalized vertex state of the entrance of grade `g` whose scaled field is the replicated pattern. -/
theorem exists_vsel_count (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field)
    (hVS : ent.VertexStates (framedFieldsOf D) (framedLegal D)) {d : CycCode} {q₀ : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hord : ∀ sh, framedOrder D sh = d.2.1) (hN2 : 2 * ent.N ≤ d.2.1)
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
      ∀ sh, (vsel sh).length ≤ ((shorePairs d sh).filter fun e => !patZero e.2).length := by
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
    -- at most one grade per pair, and none at a zero pattern
    have hone : ∀ p, ((List.range ent.N).filterMap fun g' =>
        if cond sh p (g' + 1) then some (g' + 1, p, nvF sh p (g' + 1), vμF sh p (g' + 1)) else none).length ≤
          if patZero ((shorePairs d sh).getD p (0, [])).2 = false then 1 else 0 := by
      intro p
      have hlen : ((List.range ent.N).filterMap fun g' =>
          if cond sh p (g' + 1) then some (g' + 1, p, nvF sh p (g' + 1), vμF sh p (g' + 1)) else none).length =
          ((List.range ent.N).filter fun g' => decide (cond sh p (g' + 1))).length := by
        rw [← List.length_map (f := fun g' => (g' + 1, p, nvF sh p (g' + 1), vμF sh p (g' + 1))),
          ← List.filterMap_eq_map,
          List.filterMap_filter]
        congr 1
        refine List.filterMap_congr rfl fun g' _ => ?_
        by_cases hc : cond sh p (g' + 1) <;> simp [hc]
      rw [hlen]
      have hnd : ((List.range ent.N).filter fun g' => decide (cond sh p (g' + 1))).Nodup :=
        (List.nodup_range).filter _
      have hall : ∀ a ∈ (List.range ent.N).filter (fun g' => decide (cond sh p (g' + 1))),
          ∀ b ∈ (List.range ent.N).filter (fun g' => decide (cond sh p (g' + 1))), a = b := by
        intro a ha b hb
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha hb
        have e := ha.2.2.2.2.2.trans hb.2.2.2.2.2.symm
        have h1 : 2 * (a + 1) < d.2.1 ∨ 2 * (a + 1) = d.2.1 := by omega
        have h2 : 2 * (b + 1) < d.2.1 ∨ 2 * (b + 1) = d.2.1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e; omega
        · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at e; omega
        · rw [Nat.mod_eq_of_lt h2, h1, Nat.mod_self] at e; omega
        · omega
      split_ifs with hz
      · rcases hl : (List.range ent.N).filter (fun g' => decide (cond sh p (g' + 1))) with _ | ⟨a, _ | ⟨b, l⟩⟩
        · simp
        · simp
        · rw [hl] at hnd hall
          exact absurd (hall a (by simp) b (by simp)) fun h => (List.nodup_cons.1 hnd).1 (by rw [h]; simp)
      · rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g' _ hc
        exact hz (of_decide_eq_true hc).2.1
    calc ((List.range (shorePairs d sh).length).map fun p => ((List.range ent.N).filterMap fun g' =>
          if cond sh p (g' + 1) then some (g' + 1, p, nvF sh p (g' + 1), vμF sh p (g' + 1)) else none).length).sum
        ≤ ((List.range (shorePairs d sh).length).map fun p =>
            if patZero ((shorePairs d sh).getD p (0, [])).2 = false then 1 else 0).sum :=
          List.sum_le_sum fun p _ => hone p
      _ = ((shorePairs d sh).filter fun e => !patZero e.2).length := by
          generalize shorePairs d sh = L
          induction L using List.reverseRecOn with
          | nil => simp
          | append_singleton L e ih =>
            rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append,
              List.filter_append, List.length_append]
            have hm : ((List.range L.length).map fun p =>
                if patZero ((L ++ [e]).getD p (0, [])).2 = false then 1 else 0) =
                (List.range L.length).map fun p => if patZero (L.getD p (0, [])).2 = false then 1 else 0 :=
              List.map_congr_left fun p hp => by
                rw [List.getD_append _ _ _ _ (List.mem_range.1 hp)]
            rw [hm, ih]
            simp only [List.map_singleton, List.sum_singleton, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
              List.getD_cons_zero, List.filter_singleton]
            cases patZero e.2 <;> simp

end Construction

end SymPlGH.Decision.Even.Exist

module

public import SymPlGH.Decision.Compile.Bal.OddPal.Flat
public import SymPlGH.Decision.Branch.CycSatSpec

/-!
# The pair lists of the code's cyclic datum are closed under products

Theorem 11.1: on each shore the pairs `(j mod h₂, f_j)` are generated under addition of tags
and pointwise multiplication, including `(0,1)`. The saturation computed by the code is closed under
finite products, the empty product included (`pairsClosed_saturate`), so the pair lists of `cycOf` satisfy
`PairsClosed`, and the grade modulus divides `h = 2^{t+1}` (`cycOf_pairsClosed`, `cycOf_grade_dvd`). In a
closed list the conjugate of a listed field is listed (Section 44: a conjugate nonzero phase is its
`(h-1)`st power, with zero retained, and conjugate fields are listed): the `(h-1)`st power of a listed pair
`(j, f)` is a listed pair of tag `-j` with the conjugate field (`conj_of_pairsClosed`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Branch

/-- **A saturation is closed under finite products** (for Theorem 11.1). -/
theorem pairsClosed_saturate {ζ : ℂ} {G M n : ℕ} (hζ : ζ ^ M = 1) (hG : 0 < G) (hM : 0 < M)
    (gens : List (ℕ × Pat)) : PairsClosed ζ G n (saturate G M n gens) := by
  intro ps
  induction ps with
  | nil =>
    intro _
    refine ⟨(0, onePat n), ?_, by simp, fun x hx => by simp [patVal_onePat (ζ := ζ) hx]⟩
    rw [saturate_eq]
    exact subset_iterate G M n _ _ (one_mem_satInit n gens)
  | cons q ps ih =>
    intro hps
    obtain ⟨p, hp, htag, hval⟩ := ih fun r hr => hps r (List.mem_cons_of_mem _ hr)
    refine ⟨pairMul G M n q p, saturate_closed G M n hG hM gens q (hps q (List.mem_cons_self ..)) p hp, ?_,
      fun x hx => ?_⟩
    · simp only [pairMul, Nat.mod_mod, List.map_cons, List.sum_cons]
      rw [Nat.add_mod, htag, ← Nat.add_mod]
    · simp only [pairMul, List.map_cons, List.prod_cons]
      rw [patVal_patMul hζ _ _ hx, hval x hx]

/-- **The pair lists of the code's cyclic datum are closed under products.** -/
theorem cycOf_pairsClosed (c : SymPlGH.Decision.Run.SheetCode) (w : PrimCert) {cc : CycCode}
    (h : cycOf c w = some cc) :
    PairsClosed (zetaTwo cc.1) cc.2.1 cc.2.2.1 cc.2.2.2.2.1 ∧
      PairsClosed (zetaTwo cc.1) cc.2.1 cc.2.2.1 cc.2.2.2.2.2.1 := by
  simp only [cycOf, Option.some.injEq] at h
  subst h
  have hg : 0 < gradeMod w.couponExponent w.period w.t :=
    Nat.gcd_pos_of_pos_right _ (pow_pos (by norm_num) _)
  exact ⟨pairsClosed_saturate (zetaTwo_pow w.t) hg (pow_pos (by norm_num) _) _,
    pairsClosed_saturate (zetaTwo_pow w.t) hg (pow_pos (by norm_num) _) _⟩

/-- **The grade modulus of the code's cyclic datum divides `h = 2^{t+1}`.** -/
theorem cycOf_grade_dvd (c : SymPlGH.Decision.Run.SheetCode) (w : PrimCert) {cc : CycCode}
    (h : cycOf c w = some cc) : cc.2.1 ∣ 2 ^ (cc.1 + 1) := by
  simp only [cycOf, Option.some.injEq] at h
  subst h
  exact (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow 2 (Nat.le_succ _))

/-- The unit field of a closed pair list: a listed pair of tag `0` with conjugate replicated value `1`. -/
theorem unit_of_pairsClosed (cc : CycCode) {L : List (ℕ × Pat)}
    (hcl : PairsClosed (zetaTwo cc.1) cc.2.1 cc.2.2.1 L) :
    ∃ p ∈ L, p.1 % cc.2.1 = 0 ∧ ∀ a, repPatC cc (repDeg cc) p.2 a = 1 := by
  obtain ⟨p, hp, htag, hval⟩ := hcl [] (by simp)
  refine ⟨p, hp, by simpa using htag, fun a => ?_⟩
  simp only [repPatC, repPat]
  rw [Finset.prod_eq_one fun t _ => by
    rw [show patVal (zetaTwo cc.1) p.2 (a t) = 1 by simpa using hval (a t).val (a t).isLt, one_pow]]
  simp

/-- **A conjugate phase is its `(h-1)`st power** (Section 44): for `ζ = exp(2πi/2^t)` and `h = 2^{t+1}`,
`(ζ^e)^{h-1} = conj (ζ^e)`. -/
theorem zetaTwo_pow_pred (t e : ℕ) : (zetaTwo t ^ e) ^ (2 ^ (t + 1) - 1) = star (zetaTwo t ^ e) := by
  have hM : zetaTwo t ^ (2 ^ t) = 1 := zetaTwo_pow t
  have hpos : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hz : zetaTwo t ^ e ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    rw [h0, zero_pow hpos.ne'] at hM
    exact zero_ne_one hM
  have hr : e % 2 ^ t < 2 ^ t := Nat.mod_lt _ hpos
  rw [← zetaTwo_conj_pow]
  refine mul_right_cancel₀ hz ?_
  rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, zetaTwo_pow_rootOf, ← pow_add,
    ← pow_mod_of_pow_eq_one hM, Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod, Nat.sub_add_cancel hr.le, Nat.mod_self,
    pow_zero]

/-- **Conjugate fields are listed** (Section 44: a conjugate nonzero phase is its `(h-1)`st power, with zero
retained): in a pair list closed under products whose tags are read modulo a
divisor `g` of `h = 2^{t+1}`, the product of `h - 1` copies of a listed pair `(j, f)` is a listed pair of tag
`≡ -j` whose replicated field is the conjugate of that of `f`. -/
theorem conj_of_pairsClosed (cc : CycCode) (hgh : cc.2.1 ∣ 2 ^ (cc.1 + 1)) {L : List (ℕ × Pat)}
    (hcl : PairsClosed (zetaTwo cc.1) cc.2.1 cc.2.2.1 L) {p : ℕ × Pat} (hp : p ∈ L) :
    ∃ p' ∈ L, (p.1 + p'.1) % cc.2.1 = 0 ∧ repPat cc (repDeg cc) p'.2 = repPatC cc (repDeg cc) p.2 := by
  obtain ⟨p', hp', htag, hval⟩ := hcl (List.replicate (2 ^ (cc.1 + 1) - 1) p) fun r hr => by
    rw [List.eq_of_mem_replicate hr]
    exact hp
  refine ⟨p', hp', ?_, ?_⟩
  · rw [List.map_replicate, List.sum_replicate_nat] at htag
    have hsum : p.1 + (2 ^ (cc.1 + 1) - 1) * p.1 = 2 ^ (cc.1 + 1) * p.1 := by
      rw [Nat.add_comm, ← Nat.add_one_mul, Nat.sub_add_cancel Nat.one_le_two_pow]
    rw [Nat.add_mod, htag, Nat.add_mod_mod, Nat.mod_add_mod, hsum]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hgh _)
  · funext a
    simp only [repPatC, repPat, star_prod, star_pow]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hval _ (a q).isLt, List.map_replicate, List.prod_replicate]
    congr 1
    unfold patVal
    cases (p.2.getD (a q) none) with
    | none =>
      show (0 : ℂ) ^ (2 ^ (cc.1 + 1) - 1) = star 0
      have h1 : 1 ≤ 2 ^ cc.1 := Nat.one_le_two_pow
      rw [star_zero, zero_pow]
      rw [pow_succ]
      omega
    | some e => exact zetaTwo_pow_pred cc.1 e

/-- **The drawn tables lie in the tested span when every literal state on `V_{L,0} V_{L,0}` over the palette
does** (Theorem 41.3): the containment of Section 43 at the tested word gives `OddDrawnSpan` through
`oddDrawn_lit_of_side`, the conjugate fields of both shores being listed by closure (`conj_of_pairsClosed`). -/
theorem oddDrawnSpan_of_lit (cc : CycCode) [NeZero cc.2.2.1] {κ Λ : Type} {nL : Λ ⊕ κ → ℕ}
    {lt : OddSort (2 ^ (cc.1 + 1)) → Λ ⊕ κ}
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1))
    (hgh : cc.2.1 ∣ 2 ^ (cc.1 + 1)) (hclL : PairsClosed (zetaTwo cc.1) cc.2.1 cc.2.2.1 cc.2.2.2.2.1)
    (hclR : PairsClosed (zetaTwo cc.1) cc.2.1 cc.2.2.1 cc.2.2.2.2.2.1)
    (T : Set SymPlGH.Decision.Compile.FM)
    (hT : ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      SymPlGH.Decision.Diagram.LitF nL (OddBase cc lt) .empty (SymPlGH.Decision.Diagram.wT lt [eS, eS]) 0 2
        (fun y _ => t y) →
      SymPlGH.Decision.Diagram.flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈
        Submodule.span ℂ T) :
    OddDrawnSpan cc T := by
  have hconj : ∀ b : Bool, ∀ p ∈ (if b then cc.2.2.2.2.2.1 else cc.2.2.2.2.1),
      ∃ p' ∈ (if b then cc.2.2.2.2.2.1 else cc.2.2.2.2.1), (p.1 + p'.1) % cc.2.1 = 0 ∧
        repPat cc (repDeg cc) p'.2 = repPatC cc (repDeg cc) p.2 := by
    intro b p hp
    cases b
    · exact conj_of_pairsClosed cc hgh hclL hp
    · exact conj_of_pairsClosed cc hgh hclR hp
  intro V E0 _ _ _ Gr hD side wt hside hsrc hdst hwt hmark
  obtain ⟨Dr⟩ := hD
  exact hT _ (oddDrawn_lit_of_side cc hlt hgh Dr hside hsrc hdst wt hwt hmark (unit_of_pairsClosed cc hclL) hconj)

end SymPlGH.Decision.Compile.Bal.OddPal

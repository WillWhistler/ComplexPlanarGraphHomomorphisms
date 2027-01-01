module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotPairs

/-!
# A block spinor split on the reordered factor word

Theorem 15.22 (the density is, up to order and a positive
scalar, the product of pure pair densities on these pairs and of a pure density on the factors with
lines, and the density of a queer pair is an ordinary pure matrix pair times a fixed parity
projection of its two odd generators).

For a nonzero block spinor `ψ` with the pair claim, the transported and reordered vector `T ψ` is a
product of vectors on the pairs of slots and one vector `χ` on the rest of the word; the two factors
of a pair are both queer or both of matrix type, and for a queer pair `χ` is an eigenvector of
`i C C'` with eigenvalue of square one, `C`, `C'` the odd generators at the labelled slots of their
sites (`block_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)

variable {S : SiteAlphabet}

/-- A pair is an odd generator at position `k` exactly when it is odd and squares to one there. -/
theorem oddGen_iff {u : List (Fin S.types)} {k : ℕ} {f : Fin S.types} (h : u[k]? = some f)
    {y : ℕ → ℕ → ℂ} : OddGen u (k, y) ↔ SlotHom f 1 y ∧ sm f y * sm f y = 1 := by
  have hk : k < u.length := by
    by_contra hk; rw [List.getElem?_eq_none (by omega)] at h; simp at h
  have hf : u[k] = f := by rw [List.getElem?_eq_getElem hk] at h; exact Option.some.inj h
  constructor
  · rintro ⟨_, hy, hsq⟩
    simp only at hy hsq
    rw [hf] at hy hsq
    exact ⟨hy, hsq⟩
  · rintro ⟨hy, hsq⟩
    refine ⟨hk, ?_, ?_⟩ <;> simp only <;> rw [hf]
    · exact hy
    · exact hsq

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
  {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F) (w : List (Fin S.types))
  {partner : Slot F w → Slot F w}

/-- A position is even exactly when every spin of its letter is even. -/
theorem evenAt_iff {u : List (Fin S.types)} {k : ℕ} {f : Fin S.types} (h : u[k]? = some f) :
    EvenAt u k ↔ ∀ a, a < S.spin f → S.parity f a = 0 := by
  have hk : k < u.length := by
    by_contra hk; rw [List.getElem?_eq_none (by omega)] at h; simp at h
  have hf : u[k] = f := by rw [List.getElem?_eq_getElem hk] at h; exact Option.some.inj h
  constructor
  · rintro ⟨_, he⟩ a ha
    have := he ⟨a, by rw [hf]; exact ha⟩
    simp only at this
    rwa [hf] at this
  · intro he
    exact ⟨hk, fun a => by have := he a.val (by rw [← hf]; exact a.isLt); rwa [← hf] at this⟩

/-- The Clifford list at a slot has at most one element. -/
theorem Cg_length (s : Slot F w) : (Cg Z w partner s).length ≤ 1 := by
  unfold Cg; split_ifs <;> simp

/-- The generators of a queer slot are its odd generator. -/
theorem Cg_eq (s : Slot F w) (hq : Z.queer w[s.1] s.2 = true) :
    Cg Z w partner s = [(s.1.val, Z.odd w[s.1] s.2)] := by
  unfold Cg; rw [ite_of hq, restPos_idxOf]

/-- The Clifford list at a slot that is not queer is empty. -/
theorem Cg_nil (s : Slot F w) (hq : ¬ Z.queer w[s.1] s.2 = true) : Cg Z w partner s = [] := by
  unfold Cg; rw [ite_of_not hq]

/-- The odd generators of distinct queer slots anticommute. -/
theorem antiGen_slots (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) (r r' : Slot F w)
    (hr : Unlab (F w[r.1]) r.2 ∧ Z.queer w[r.1] r.2 = true)
    (hr' : Unlab (F w[r'.1]) r'.2 ∧ Z.queer w[r'.1] r'.2 = true) (hne : r ≠ r')
    {u : List (Fin Z.S'.types)} (hty : u[r.1.val]? = some (Z.factor w[r.1] Z.rslot)) :
    AntiGen u (r.1.val, Z.odd w[r.1] r.2) (r'.1.val, Z.odd w[r'.1] r'.2) := by
  intro hk heq
  obtain ⟨p, i⟩ := r
  obtain ⟨p', i'⟩ := r'
  simp only at heq hk hty hr hr' ⊢
  have hpp : p = p' := Fin.ext heq
  subst hpp
  have hii : i ≠ i' := fun h => hne (by rw [h])
  have hf : u[p.val] = Z.factor w[p] Z.rslot := by
    rw [List.getElem?_eq_getElem hk] at hty; exact Option.some.inj hty
  rw [hf]
  exact oddC_anticomm Z w[p] (hn p) hr' hii hr

set_option maxHeartbeats 1600000 in
/-- **The split of a block spinor.** -/
theorem block_split (hpart : PartnerInvolution partner)
    {ψ : SpinIdx S w → ℂ} (hψ : ψ ≠ 0) (hn : ∀ q : Fin w.length, 0 < S.spin w[q])
    (Pf : Slot F w → Matrix (SpinIdx S w) (SpinIdx S w) ℂ)
    (hPf : ∀ s : Slot F w, Unlab (F w[s.1]) s.2 →
      IsPairProjection F w s (partner s) (Pf s) ∧ Pf s *ᵥ ψ = ψ) :
    (∀ m : Fin (firsts Z w partner).length,
      Z.queer w[(firsts Z w partner)[m].1] (firsts Z w partner)[m].2 =
        Z.queer w[(partner (firsts Z w partner)[m]).1] (partner (firsts Z w partner)[m]).2) ∧
    ∃ (Φ : Fin (firsts Z w partner).length → ℕ → ℕ → ℂ)
      (χ : SpinIdx Z.S' (restW (firsts Z w partner).length (bword Z w partner)) → ℂ),
      (∀ a, (blockT Z (blockOrder Z w partner) w *ᵥ ψ) a =
        (∏ m : Fin (firsts Z w partner).length, Φ m ((idxList a).getD (2 * (m : ℕ)) 0)
          ((idxList a).getD (2 * (m : ℕ) + 1) 0)) *
            χ (restIdx (firsts Z w partner).length (bword Z w partner) a)) ∧
      ∀ (m : Fin (firsts Z w partner).length) (c c' : Gen), pairCs Z w partner m = [c, c'] →
        ∃ μ : ℂ, μ * μ = 1 ∧
          (Complex.I • (embedH (restW (firsts Z w partner).length (bword Z w partner)) c.1 1 c.2 *
            embedH (restW (firsts Z w partner).length (bword Z w partner)) c'.1 1 c'.2)) *ᵥ χ =
            μ • χ := by
  classical
  have hπ := blockOrder_perm Z w hpart
  obtain ⟨hT1, hT2⟩ := blockT_unitary Z hπ
  have hΨ : blockT Z (blockOrder Z w partner) w *ᵥ ψ ≠ 0 := by
    intro h; apply hψ
    have : ψ = (blockT Z (blockOrder Z w partner) w)ᴴ *ᵥ (blockT Z (blockOrder Z w partner) w *ᵥ ψ) := by
      rw [mulVec_mulVec, hT1, one_mulVec]
    rw [this, h, mulVec_zero]
  have hlen : 2 * (firsts Z w partner).length ≤ (bword Z w partner).length := by
    have h1 : (blockOrder Z w partner).length = (fw Z w).length := by
      rw [hπ.length_eq, List.length_range]
    have h2 : (blockOrder Z w partner).length =
        (pairPos Z w partner).length + (restPos Z w partner).length := List.length_append
    rw [length_relabelWord hπ, ← h1, h2, length_pairPos]; omega
  have hsite : ∀ s : Slot F w, Unlab (F w[s.1]) s.2 → Z.queer w[s.1] s.2 = true →
      OddGen (restW (firsts Z w partner).length (bword Z w partner)) (s.1.val, Z.odd w[s.1] s.2) := by
    intro s hu hq
    have hty := restW_bword Z w hpart s.1
    rw [restPos_idxOf] at hty
    rw [oddGen_iff hty]
    exact ⟨fun a b h => Z.odd_odd _ _ a b h, oddC_sq Z w[s.1] (hn s.1) ⟨hu, hq⟩⟩
  have hmem : ∀ m : Fin (firsts Z w partner).length,
      Unlab (F w[(firsts Z w partner)[m].1]) (firsts Z w partner)[m].2 :=
    fun m => ((mem_firsts Z w partner).mp (List.getElem_mem _)).1
  have hoddCg : ∀ s : Slot F w, Unlab (F w[s.1]) s.2 → ∀ c ∈ Cg Z w partner s,
      OddGen (restW (firsts Z w partner).length (bword Z w partner)) c := by
    intro s hu c hc
    by_cases hq : Z.queer w[s.1] s.2 = true
    · rw [Cg_eq Z w s hq, List.mem_singleton] at hc
      rw [hc]; exact hsite s hu hq
    · rw [Cg_nil Z w s hq] at hc; exact absurd hc List.not_mem_nil
  have hodd : ∀ m, ∀ c ∈ pairCs Z w partner m,
      OddGen (restW (firsts Z w partner).length (bword Z w partner)) c := by
    intro m c hc
    rcases List.mem_append.mp hc with h | h
    · exact hoddCg _ (hmem m) c h
    · exact hoddCg _ (hpart _ (hmem m)).1 c h
  have hshort : ∀ m, (pairCs Z w partner m).length ≤ 2 := by
    intro m; unfold pairCs; rw [List.length_append]
    have := Cg_length Z w (partner := partner) (firsts Z w partner)[m]
    have := Cg_length Z w (partner := partner) (partner (firsts Z w partner)[m])
    omega
  have hqueer : ∀ m : Fin (firsts Z w partner).length, ∀ c c', pairCs Z w partner m = [c, c'] →
      Z.queer w[(firsts Z w partner)[m].1] (firsts Z w partner)[m].2 = true ∧
      Z.queer w[(partner (firsts Z w partner)[m]).1] (partner (firsts Z w partner)[m]).2 = true ∧
      c = ((firsts Z w partner)[m].1.val, Z.odd w[(firsts Z w partner)[m].1] (firsts Z w partner)[m].2) ∧
      c' = ((partner (firsts Z w partner)[m]).1.val,
        Z.odd w[(partner (firsts Z w partner)[m]).1] (partner (firsts Z w partner)[m]).2) := by
    intro m c c' h
    have l := congrArg List.length h
    unfold pairCs at h l
    rw [List.length_append] at l
    have hl1 := Cg_length Z w (partner := partner) (firsts Z w partner)[m]
    have hl2 := Cg_length Z w (partner := partner) (partner (firsts Z w partner)[m])
    by_cases q1 : Z.queer w[(firsts Z w partner)[m].1] (firsts Z w partner)[m].2 = true
    · by_cases q2 : Z.queer w[(partner (firsts Z w partner)[m]).1] (partner (firsts Z w partner)[m]).2 = true
      · rw [Cg_eq Z w _ q1, Cg_eq Z w _ q2] at h
        simp only [List.singleton_append, List.cons.injEq, and_true] at h
        exact ⟨q1, q2, h.1.symm, h.2.symm⟩
      · exfalso; rw [Cg_nil Z w _ q2, List.length_nil] at l
        simp only [List.length_cons, List.length_nil] at l; omega
    · exfalso; rw [Cg_nil Z w _ q1, List.length_nil] at l
      simp only [List.length_cons, List.length_nil] at l; omega
  have hq : ∀ (m : Fin (firsts Z w partner).length) c c', pairCs Z w partner m = [c, c'] →
      AntiGen (restW (firsts Z w partner).length (bword Z w partner)) c c' ∧
        EvenAt (bword Z w partner) (2 * (m : ℕ)) ∧ EvenAt (bword Z w partner) (2 * (m : ℕ) + 1) := by
    intro m c c' h
    obtain ⟨q1, q2, rfl, rfl⟩ := hqueer m c c' h
    obtain ⟨ht1, ht2⟩ := bword_pair Z w hpart m m.isLt
    have hs := hmem m
    have hs' := (hpart _ hs).1
    have hty := restW_bword Z w hpart (firsts Z w partner)[m].1
    rw [restPos_idxOf] at hty
    refine ⟨antiGen_slots Z w hn _ _ ⟨hs, q1⟩ ⟨hs', q2⟩ (hpart _ hs).2.1.symm hty, ?_, ?_⟩
    · rw [evenAt_iff ht1]
      exact Z.queer_even _ _ hs q1
    · rw [evenAt_iff ht2]
      exact Z.queer_even _ _ hs' q2
  obtain ⟨hl1, Φ, χ, hprod, -, hJ⟩ := peel_all (firsts Z w partner).length (bword Z w partner)
    (blockT Z (blockOrder Z w partner) w *ᵥ ψ) hΨ hlen
    (fun m => blockT Z (blockOrder Z w partner) w * Pf (firsts Z w partner)[m] *
      (blockT Z (blockOrder Z w partner) w)ᴴ) (pairCs Z w partner) [] hodd hshort hq
    (fun m => pairHyp_block Z w (hpart := hpart) m _ (hPf _ (hmem m)).1 (hPf _ (hmem m)).2) (by simp) (by simp)
  refine ⟨fun m => ?_, Φ, χ, hprod, hJ⟩
  have hl := hl1 m
  unfold pairCs at hl
  rw [List.length_append] at hl
  by_cases q1 : Z.queer w[(firsts Z w partner)[m].1] (firsts Z w partner)[m].2 = true <;>
    by_cases q2 : Z.queer w[(partner (firsts Z w partner)[m]).1] (partner (firsts Z w partner)[m]).2 = true
  · rw [q1, q2]
  · rw [Cg_eq Z w _ q1, Cg_nil Z w _ q2] at hl; simp at hl
  · rw [Cg_nil Z w _ q1, Cg_eq Z w _ q2] at hl; simp at hl
  · simp only [Bool.not_eq_true] at q1 q2; rw [q1, q2]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap

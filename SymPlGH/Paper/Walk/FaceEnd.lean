module

public import SymPlGH.Paper.Walk.Steps

/-!
# The walk on the plane map: the face at the end

The final inserted equality (`ThreadWalk.finalTie T b₋ d`) joins the last
row of the thread, after its last dart `b₋`, to the current row, after the
entering dart `d`. When the walk ends at `d₀` after passes before the first
step, the dotted dart of the first inserted equality at `x₁` does not follow
`d₀`: the corners of the passes lie between them on the face. These lemmas
read the face of the closed map in that case; the other cases are
`ThreadFace.omega_end_linked` and `ThreadFace.omega_end_separated`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadFace

variable {D : Type} [Fintype D] [DecidableEq D] {T : PermutationSystem D} {b0 d b1 w21 s2 : D}
  {Sh : List D}

/-- The common part of the end, for a final tie after any dart `d` whose
corner closes the short arc `Sh` (from the corner of `b₋` to the corner of
`d`): the long arc from `b₁` to `α b₋` avoids `Sh`, and the final tie closes
it through `ϖ_h` and the corner of `d`. -/
theorem end_path' (hinv : Function.Involutive T.right) (hbd : b0 ≠ d)
    (shChain : Sh.IsChain fun a b => phi T a = b) (shHead : Sh.head? = some (T.left b0))
    (shLast : Sh.getLast? = some (T.left d)) (shPrev : phi T (T.right b0) = T.left b0)
    (yc : phi T w21 = b1) (na1 : b1 ≠ T.left b0)
    (hb1F : (phi T).SameCycle (T.left d) b1) (hb1S : b1 ∉ Sh) (hwd : T.right w21 ≠ d) :
    ∃ n, (phi T ^ n) b1 = T.right b0 ∧ (∀ i ≤ n, (phi T ^ i) b1 ∉ Sh) ∧
      (∀ k ≤ n + 1, (phi (finalTie T b0 d) ^ k) (.inl w21) =
        if k = 0 then .inl w21 else .inl ((phi T ^ (k - 1)) b1)) ∧
      (phi (finalTie T b0 d) ^ (n + 2)) (.inl w21) = .inr (0, true) ∧
      (phi (finalTie T b0 d) ^ (n + 3)) (.inl w21) = .inl (T.left d) ∧
      ∀ k, 0 < k → k ≤ n + 1 → (phi (finalTie T b0 d) ^ k) (.inl w21) ≠ .inl w21 := by
  have hσdSh : T.left d ∈ Sh := List.mem_of_getLast? shLast
  have hσbd : (phi T).SameCycle (T.left b0) (T.left d) := chain_sameCycle shChain shHead hσdSh
  have hσb0Sh : T.left b0 ∈ Sh := by
    have := shHead
    cases Sh with
    | nil => simp at this
    | cons a l => simp at this; subst this; simp
  have hαdSh : T.right d ∈ Sh := by
    have hne : Sh.head? ≠ some (T.left d) := by
      rw [shHead]; intro e
      simp only [Option.some.injEq] at e
      exact hbd (T.left.injective e)
    obtain ⟨y, hy, e⟩ := chain_pred shChain hσdSh hne
    have e2 : phi T (T.right d) = T.left d := by
      simp only [phi, Equiv.Perm.mul_apply]; rw [hinv]
    rw [(phi T).injective (e.trans e2.symm)] at hy
    exact hy
  obtain ⟨n, hn, hoff⟩ := reach_before_arc shChain shHead shPrev (hσbd.trans hb1F).symm hb1S
  -- the first step `ϖ₂₁ → b₁`
  have hw1 : phi (finalTie T b0 d) (.inl w21) = .inl b1 := by
    rw [finalTie_phi_inl, yc]
    · intro e; apply na1; rw [← yc]; simp only [phi, Equiv.Perm.mul_apply]; rw [e]
    · exact hwd
  have hstep : ∀ k ≤ n, k < n → phi (finalTie T b0 d) (.inl ((phi T ^ k) b1)) =
      .inl ((phi T ^ (k + 1)) b1) := by
    intro k _ hk
    rw [finalTie_phi_inl, ← Equiv.Perm.mul_apply, ← pow_succ']
    · intro e
      apply hoff (k + 1) (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp only [phi, Equiv.Perm.mul_apply]; rw [e]; exact hσb0Sh
    · intro e
      apply hoff k hk.le
      rw [← hinv ((phi T ^ k) b1), e]; exact hαdSh
  have hpath : ∀ k ≤ n + 1, (phi (finalTie T b0 d) ^ k) (.inl w21) =
      if k = 0 then .inl w21 else .inl ((phi T ^ (k - 1)) b1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [hw1]
      · simp only [show k ≠ 0 by omega, ite_false, show k + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        have := hstep (k - 1) (by omega) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
  have h2 : (phi (finalTie T b0 d) ^ (n + 2)) (.inl w21) = .inr (0, true) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hpath (n + 1) le_rfl]
    simp only [show n + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, hn]
    exact finalTie_phi_b0 hinv hbd
  refine ⟨n, hn, hoff, hpath, h2, ?_, ?_⟩
  · rw [show n + 3 = (n + 2) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, h2]
    exact finalTie_phi_w hbd
  · intro k hk0 hk
    rw [hpath k hk]
    simp only [show k ≠ 0 by omega, ite_false, ne_eq, Sum.inl.injEq]
    intro e
    have hper : (phi T ^ k) b1 = b1 := by
      rw [show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, e, yc]
    have := pow_mod_of_periodic hper (n + 1)
    rw [pow_succ', Equiv.Perm.mul_apply, hn, shPrev] at this
    exact hoff ((n + 1) % k) (by have := Nat.mod_lt (n + 1) hk0; omega) (this ▸ hσb0Sh)


/-- **The end at `d₀` with passes before the first step**: the corner of the
first inserted equality at `x₁` (`ϖ₂₁`), the corner `b₁` of `r₀`, the corner
`s₂` of `x₂` and the corner `ϖ_h` of the last row of the thread lie in this
order on one face of the closed map. The corner of `d` reaches `ϖ₂₁` along
the corners of the passes (`k` steps of the face, none of them at `s₂`,
none across the edges of `b₋` or `d`). -/
theorem cyc4_separated_arc (hinv : Function.Involutive T.right) (hbd : b0 ≠ d)
    (shChain : Sh.IsChain fun a b => phi T a = b) (shHead : Sh.head? = some (T.left b0))
    (shLast : Sh.getLast? = some (T.left d)) (shPrev : phi T (T.right b0) = T.left b0)
    (yc : phi T w21 = b1) (na1 : b1 ≠ T.left b0) (onΩ : (phi T).SameCycle b1 s2)
    (hb1F : (phi T).SameCycle (T.left d) b1) (hb1S : b1 ∉ Sh) (hs2S : s2 ∉ Sh) (hwd : T.right w21 ≠ d)
    (d1 : b1 ≠ s2) (d2 : w21 ≠ s2) {k : ℕ} (hk : (phi T ^ k) (T.left d) = w21)
    (hP : ∀ j < k, (phi T ^ j) (T.left d) ≠ s2) :
    Cyc4 (phi (finalTie T b0 d)) ![.inl w21, .inl b1, .inl s2, .inr (0, true)] := by
  obtain ⟨n, hn, hoff, hpath, h2, _, hret⟩ :=
    end_path' hinv hbd shChain shHead shLast shPrev yc na1 hb1F hb1S hwd
  have hs2F : (phi T).SameCycle (T.left d) s2 := hb1F.trans onΩ
  have hσdSh : T.left d ∈ Sh := List.mem_of_getLast? shLast
  have hσbd : (phi T).SameCycle (T.left b0) (T.left d) := chain_sameCycle shChain shHead hσdSh
  obtain ⟨m, hm, hoffm⟩ := reach_before_arc shChain shHead shPrev (hσbd.trans hs2F).symm hs2S
  have hmn : m ≤ n := by
    by_contra hlt
    push Not at hlt
    have e : (phi T ^ (m - n)) s2 = b1 := by
      apply (phi T ^ n).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show n + (m - n) = m by omega, hm, hn]
    have hq : (phi T ^ (m - n - 1)) s2 = w21 := by
      apply (phi T).injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show m - n - 1 + 1 = m - n by omega, e, yc]
    by_cases hqk : k ≤ m - n - 1
    · have e2 : (phi T ^ (m - n - 1 - k)) s2 = T.left d := by
        apply (phi T ^ k).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show k + (m - n - 1 - k) = m - n - 1 by omega, hq, hk]
      exact hoffm (m - n - 1 - k) (by omega) (e2 ▸ hσdSh)
    · push Not at hqk
      have e2 : (phi T ^ (k - (m - n - 1))) (T.left d) = s2 := by
        apply (phi T ^ (m - n - 1)).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show m - n - 1 + (k - (m - n - 1)) = k by omega, hk, hq]
      rcases Nat.lt_or_ge (k - (m - n - 1)) k with h | h
      · exact hP _ h e2
      · have h0 : m - n - 1 = 0 := by omega
        rw [h0] at hq; simp at hq
        exact d2 hq.symm
  have hs2 : (phi T ^ (n - m)) b1 = s2 := by
    apply (phi T ^ m).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show m + (n - m) = n by omega, hn, hm]
  have hj : 1 ≤ n - m := by
    rcases Nat.eq_zero_or_pos (n - m) with h0 | h0
    · rw [h0] at hs2; exact absurd hs2 d1
    · exact h0
  refine ⟨1, n - m + 1, n + 2, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simpa using hpath 1 (by omega)
  · show (phi (finalTie T b0 d) ^ (n - m + 1)) (.inl w21) = .inl s2
    rw [hpath (n - m + 1) (by omega)]; simp [hs2]
  · exact h2
  · intro j hj0 hjn
    show (phi (finalTie T b0 d) ^ j) (.inl w21) ≠ .inl w21
    rcases Nat.lt_or_ge j (n + 2) with h | h
    · exact hret j hj0 (by omega)
    · have : j = n + 2 := by omega
      subst this; rw [h2]; simp

end SymPlGH.Paper.Walk

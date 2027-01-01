module

public import SymPlGH.Hardness.Ordinary.Channel.Split

/-!
# A failed channel is excluded at every good level

Section 33, by induction on
the order. A **channel model** is a class `Good` of symmetric complex
Hadamard matrices with unit diagonal (`Pl-GH^ev(H)` not `#P`-hard) such
that every good matrix carries a level (`ChannelLevel`: the available binaries
and the consequences of nonhardness) and the two factors of a split of a good
level are good (Lemma 33.6, the Turing equivalence of `Pl-GH^ev(H)` with the
pair).

**Theorem** (`bTwo_eq_one_of_good`): at every good matrix `B₂ ≡ 1`, i.e. the
triangle channel projects (Theorem 33.4). Proof: if `B₂ ≠ J`, take the stabilised
pair of T67 at a stable iterate. If its support is universal, the iterate is
entrywise positive and positive definite, and the universal case of the level
gives `B₂ ≡ 1`. Otherwise Lemma 33.6 splits `H = D_g (U ⊗ V) D_g` with good
factors of smaller order; by induction `B₂(U) ≡ 1 ≡ B₂(V)`, and `B₂(H)` is
their Kronecker product (Section 33).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical Kronecker

/-- **A channel model** (see the module docstring). -/
structure ChannelModel where
  Good : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι ℂ → Prop
  level : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}, Good H → ChannelLevel ι
  level_H : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (h : Good H),
    (level h).H = H
  split : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (h : Good H),
    ∀ S : SplitData (level h), @Good S.α S.fα S.dα S.U ∧ @Good S.β S.fβ S.dβ S.V
  universal : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (h : Good H),
    (level h).Universal

/-- `B₂` of a split is the product of the `B₂` of its factors. -/
theorem bTwo_split {ι : Type} [Fintype ι] [DecidableEq ι] {Lv : ChannelLevel ι}
    (S : SplitData Lv) (a b : ι) :
    bTwo Lv.H a b = @bTwo S.α S.fα S.U (S.φ a).1 (S.φ b).1 * @bTwo S.β S.fβ S.V (S.φ a).2 (S.φ b).2 := by
  have hg : ∀ y, star (S.g y) * S.g y = 1 := by
    intro y
    rcases mul_self_eq_one_iff.mp (S.g_sq y) with h | h <;> rw [h] <;> simp
  have eq : Lv.H = gauge 1 S.g ((S.U ⊗ₖ S.V).submatrix S.φ S.φ) := by
    ext y y'
    simp only [gauge, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, one_mul,
      S.formula y y']
    ring
  rw [eq, bTwo_gauge (by simp) hg, bTwo_submatrix, bTwo_kronecker]

/-- **(Theorem 33.4)**: the triangle channel projects at every good matrix. -/
theorem bTwo_eq_one_of_good (M : ChannelModel) :
    ∀ (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ},
      Fintype.card ι = n → M.Good H → ∀ a b, bTwo H a b = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ H hn hG
  set Lv := M.level hG
  rw [← M.level_H hG]
  by_contra fail
  obtain ⟨R, hR, stable⟩ := exists_stable Lv (stage_zero Lv fail)
  obtain ⟨P⟩ := stableDual_of_stable Lv hR stable
  obtain ⟨meet, join⟩ := meet_join_of_stable Lv hR P
  have := hR.nonempty
  obtain ⟨base⟩ := ‹Nonempty ι›
  by_cases htop : P.F = ⊤
  · -- the universal case
    obtain ⟨d, r, hd, -, -, -⟩ := hR.diag
    have pos : ∀ a b, 0 < R a b := fun a b =>
      (hR.nonneg a b).lt_of_ne (fun h => (P.supp a b).mpr (by rw [htop, Setoid.top_def]; trivial) h.symm)
    exact fail (M.universal hG hR.av hR.symm hR.posDef pos ⟨d, hd⟩)
  · -- the split
    have e0 : 0 < P.e := by
      rcases Nat.eq_zero_or_pos P.e with h0 | h0
      · have := P.size; rw [h0, mul_zero] at this; exact absurd this.symm Fintype.card_ne_zero
      · exact h0
    have two_e : 2 ≤ P.e := by
      by_contra hlt
      have e1 : P.e = 1 := by omega
      apply htop
      have bot : hadamardColumnDual Lv.H Lv.hadamard P.F = ⊥ := by
        refine le_antisymm (fun a b hab => ?_) bot_le
        rw [Setoid.bot_def]
        have mem : b ∈ matrixAverageClass (hadamardColumnDual Lv.H Lv.hadamard P.F) a :=
          (mem_matrixAverageClass _).mpr hab
        have self : a ∈ matrixAverageClass (hadamardColumnDual Lv.H Lv.hadamard P.F) a :=
          (mem_matrixAverageClass _).mpr (Setoid.refl' _ a)
        have card1 := P.wD a
        rw [e1] at card1
        exact (Finset.card_le_one.mp card1.le a self b mem)
      rw [bot, sup_bot_eq] at join
      exact join
    obtain ⟨S⟩ := splitData_of_pair_core Lv P.wF P.wD P.avF P.avD P.size P.dualDual meet P.two_le two_e
      base
    obtain ⟨gU, gV⟩ := M.split hG S
    have hU := ih _ (hn ▸ S.cardα) rfl gU
    have hV := ih _ (hn ▸ S.cardβ) rfl gV
    exact fail fun a b => by rw [bTwo_split S, hU, hV, one_mul]

end SymPlGH.Hardness.Ordinary.Channel

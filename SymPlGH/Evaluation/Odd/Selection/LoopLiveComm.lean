module

public import SymPlGH.Evaluation.Odd.Selection.LoopAlgebraBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The common live set and the commutation scalars of the loops (Lemma 15.17)

See Lemma 15.17.

For a loop algebra `L` over block units `Z` of a matching cut, with `L ∩ C_0` in the span of the block units, the loops
`L_{ag}` are lines spanned by the unitary loops `u_{ag}` (`loopUnit`), and `J_{ab}` is spanned by the pair units
`t^{ab}_g = u_{ag}ᵀ ⊗ u_{b,-g}` (`pairUnitL`).

* `pairCount a b`: the number of grades `g` with `L_{ag}` and `L_{b,-g}` both nonzero, the dimension of `J_{ab}`;
  `pairCount_self`: on the diagonal it is the number of live grades of `a`;
* `pairCount_le`, `pairCount_eq_of_weighted`: the count of a pair is at most the diagonal ones, and equals them when
  the counts are one scalar times positive weights of the two blocks (any normalisation of the Gram in the proof of
  Lemma 15.17);
* `hlive_of_pairCount`: **the live set is common to the blocks when the counts are those of the diagonal**
  (`|H_a ∩ H_b| = |H_a|`, the input `hlive` of `LoopSystem.ofLoopAlgebra`, Lemma 15.17);
* `pairUnit_comm_self`: **the pair units of a diagonal pair commute** (the diagonal ideals are group algebras);
* `pairCentre a b`: the live grades of `a` whose pair unit at `(a, b)` commutes with every pair unit there, the
  centre of `J_{ab}` in the loop basis; `pairCentre_self`: on the diagonal it is the whole live set;
* `hcomm_of_pairCentre`: **the commutation scalars multiply to one when the centres have the size of the diagonal
  ones** (every block of `J` has dimension one, Lemma 15.17): the input `hcomm` of `LoopSystem.ofLoopAlgebra`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S)

/-! ### The count of the pairs and the common live set -/

open Classical in
variable (Z L) in
/-- **The count of the pair `(a, b)`**: the grades `g` with `L_{ag}` and `L_{b,-g}` both nonzero. -/
def pairCount (a b : Fin Z.r) : ℕ :=
  (Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥ ∧ loopSpace Z L b (-g) ≠ ⊥).card

/-- A loop space is nonzero exactly when that of the opposite grade is. -/
theorem loopSpace_neg_ne_bot {a : Fin Z.r} {g : A.G} :
    loopSpace Z L a (-g) ≠ ⊥ ↔ loopSpace Z L a g ≠ ⊥ := by
  have key : ∀ g : A.G, loopSpace Z L a g ≠ ⊥ → loopSpace Z L a (-g) ≠ ⊥ := by
    intro g hg
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hg
    refine (Submodule.ne_bot_iff _).mpr ⟨xᴴ, loopSpace_star_mem hx, fun h => hx0 ?_⟩
    rw [← conjTranspose_conjTranspose x, h, conjTranspose_zero]
  refine ⟨fun h => ?_, key g⟩
  have := key (-g) h
  rwa [neg_neg] at this

open Classical in
/-- **On the diagonal the count is the number of live grades.** -/
theorem pairCount_self (a : Fin Z.r) :
    pairCount Z L a a = (Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥).card := by
  unfold pairCount
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, loopSpace_neg_ne_bot.mpr h⟩⟩

/-- **The live set is common to the blocks when every count is that of the diagonal** (Lemma 15.17). -/
theorem hlive_of_pairCount (hcount : ∀ a b, pairCount Z L a b = pairCount Z L a a) :
    ∀ a b g, loopSpace Z L a g ≠ ⊥ → loopSpace Z L b g ≠ ⊥ := by
  classical
  intro a b g hg
  by_contra hb
  have hsub : (Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥ ∧ loopSpace Z L b (-g) ≠ ⊥) ⊂
      (Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥) := by
    refine (Finset.ssubset_iff_of_subset (fun k hk => ?_)).mpr ⟨g, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hg
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _ h
      exact (loopSpace_neg_ne_bot.mp h) hb
  have hlt := Finset.card_lt_card hsub
  have e := hcount a b
  rw [pairCount_self] at e
  unfold pairCount at e
  omega


open Classical in
/-- The count of a pair is at most the counts of its two diagonals. -/
theorem pairCount_le (a b : Fin Z.r) :
    pairCount Z L a b ≤ pairCount Z L a a ∧ pairCount Z L a b ≤ pairCount Z L b b := by
  refine ⟨?_, ?_⟩
  · unfold pairCount
    refine Finset.card_le_card fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨hg.1, loopSpace_neg_ne_bot.mpr hg.1⟩
  · rw [pairCount_self]
    unfold pairCount
    have e : (Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥ ∧ loopSpace Z L b (-g) ≠ ⊥).card ≤
        (Finset.univ.filter fun g : A.G => loopSpace Z L b (-g) ≠ ⊥).card :=
      Finset.card_le_card fun g hg => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact hg.2
    refine e.trans (le_of_eq ?_)
    refine Finset.card_bij (fun g _ => -g) (fun g hg => ?_) (fun g _ h _ e => neg_injective e) (fun g hg => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact hg
    · refine ⟨-g, ?_, neg_neg g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rwa [neg_neg]

/-- **The counts are those of the diagonal when they are a scalar times positive weights of the two blocks** (the Gram
`v v^*` in the proof of Lemma 15.17 being one scalar, read with any positive normalisation `w_a w_b` of the pair
`(a, b)`). -/
theorem pairCount_eq_of_weighted {w : Fin Z.r → ℝ} (hw : ∀ a, 0 < w a) {ρ : ℝ}
    (hρ : ∀ a b, (pairCount Z L a b : ℝ) = ρ * w a * w b) (a b : Fin Z.r) :
    pairCount Z L a b = pairCount Z L a a := by
  have h1 := (pairCount_le (Z := Z) (L := L) a b).1
  have h2 := (pairCount_le (Z := Z) (L := L) a b).2
  have hab := hρ a b
  have haa := hρ a a
  have hbb := hρ b b
  have hsq : (pairCount Z L a b : ℝ) ^ 2 = (pairCount Z L a a : ℝ) * (pairCount Z L b b : ℝ) := by
    rw [hab, haa, hbb]; ring
  have r1 : (pairCount Z L a b : ℝ) ≤ pairCount Z L a a := by exact_mod_cast h1
  have r2 : (pairCount Z L a b : ℝ) ≤ pairCount Z L b b := by exact_mod_cast h2
  have n0 : (0 : ℝ) ≤ pairCount Z L a b := Nat.cast_nonneg _
  have key : (pairCount Z L a b : ℝ) = pairCount Z L a a := by
    by_contra hne
    have lt : (pairCount Z L a b : ℝ) < pairCount Z L a a := lt_of_le_of_ne r1 hne
    have hb0 : (0 : ℝ) ≤ pairCount Z L b b := Nat.cast_nonneg _
    have : (pairCount Z L a b : ℝ) ^ 2 < (pairCount Z L a a : ℝ) * (pairCount Z L b b : ℝ) ∨
        (pairCount Z L b b : ℝ) = 0 := by
      rcases eq_or_lt_of_le hb0 with h | h
      · exact Or.inr h.symm
      · left
        calc (pairCount Z L a b : ℝ) ^ 2 = pairCount Z L a b * pairCount Z L a b := sq _
          _ ≤ pairCount Z L a b * pairCount Z L b b := mul_le_mul_of_nonneg_left r2 n0
          _ < pairCount Z L a a * pairCount Z L b b := mul_lt_mul_of_pos_right lt h
    rcases this with h | h
    · exact absurd hsq (ne_of_lt h)
    · have hz : (pairCount Z L a b : ℝ) = 0 := le_antisymm (h ▸ r2) n0
      have hw' := hρ b b
      rw [h] at hw'
      have hρ0 : ρ = 0 := by
        have := mul_pos (hw b) (hw b)
        nlinarith
      have := hρ a a
      rw [hρ0, zero_mul, zero_mul] at this
      exact hne (by rw [hz, this])
  exact_mod_cast key

/-! ### The pair units and their commutation -/

variable (Z L) in
/-- **The pair unit** `t^{ab}_g = u_{ag}ᵀ ⊗ u_{b,-g}`. -/
def pairUnitL (a b : Fin Z.r) (g : A.G) : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ :=
  (loopUnit Z L hzero a g)ᵀ ⊗ₖ loopUnit Z L hzero b (-g)

/-- A live loop unit is nonzero. -/
theorem loopUnit_ne_zero {a : Fin Z.r} {g : A.G} (hne : loopSpace Z L a g ≠ ⊥) : loopUnit Z L hzero a g ≠ 0 := by
  intro h0
  have := (loopUnit_spec hzero hne).1
  rw [h0, conjTranspose_zero, Matrix.zero_mul] at this
  exact Z.ne_zero a this.symm

/-- The product of two live loop units is nonzero. -/
theorem loopUnit_mul_ne_zero {a : Fin Z.r} {g h : A.G} (hg : loopSpace Z L a g ≠ ⊥) (hh : loopSpace Z L a h ≠ ⊥) :
    loopUnit Z L hzero a g * loopUnit Z L hzero a h ≠ 0 := by
  intro h0
  have e : (loopUnit Z L hzero a h)ᴴ * ((loopUnit Z L hzero a g)ᴴ * (loopUnit Z L hzero a g *
      loopUnit Z L hzero a h)) = Z.p a := by
    rw [← Matrix.mul_assoc (loopUnit Z L hzero a g)ᴴ, (loopUnit_spec hzero hg).1, (loopUnit_mem hzero a h).2.2.1,
      (loopUnit_spec hzero hh).1]
  rw [h0, Matrix.mul_zero, Matrix.mul_zero] at e
  exact Z.ne_zero a e.symm

/-- **Two live loop units commute up to a scalar** (Lemma 15.17: `L_{a,g+h}` is a line). -/
theorem loopUnit_comm_scalar {a : Fin Z.r} {g h : A.G} (hg : loopSpace Z L a g ≠ ⊥) (hh : loopSpace Z L a h ≠ ⊥) :
    ∃ β : ℂ, loopUnit Z L hzero a g * loopUnit Z L hzero a h =
      β • (loopUnit Z L hzero a h * loopUnit Z L hzero a g) := by
  have h1 : loopUnit Z L hzero a g * loopUnit Z L hzero a h ∈ loopSpace Z L a (g + h) :=
    loopSpace_mul_mem (loopUnit_mem hzero a g) (loopUnit_mem hzero a h)
  have h2 : loopUnit Z L hzero a h * loopUnit Z L hzero a g ∈ loopSpace Z L a (g + h) := by
    have := loopSpace_mul_mem (loopUnit_mem hzero a h) (loopUnit_mem hzero a g)
    rwa [add_comm] at this
  exact loopSpace_eq_smul hzero h2 (loopUnit_mul_ne_zero hzero hh hg) h1

theorem kronecker_ne_zero' {α β γ δ : Type} {X : Matrix α β ℂ} {Y : Matrix γ δ ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    X ⊗ₖ Y ≠ 0 := by
  intro h
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hc
    exact hX (Matrix.ext fun i j => by by_contra hne; exact hc ⟨i, j, hne⟩)
  obtain ⟨k, l, hkl⟩ : ∃ k l, Y k l ≠ 0 := by
    by_contra hc
    exact hY (Matrix.ext fun i j => by by_contra hne; exact hc ⟨i, j, hne⟩)
  have e := congrFun (congrFun h (i, k)) (j, l)
  rw [kronecker_apply, Matrix.zero_apply] at e
  exact mul_ne_zero hij hkl e

/-- A scalar fixing a nonzero matrix is one. -/
theorem smul_eq_self_iff {α β : Type} {X : Matrix α β ℂ} (hX : X ≠ 0) {c : ℂ} (h : c • X = X) : c = 1 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hc
    exact hX (Matrix.ext fun i j => by by_contra hne; exact hc ⟨i, j, hne⟩)
  have e := congrFun (congrFun h i) j
  rw [Matrix.smul_apply, smul_eq_mul] at e
  exact (mul_eq_right₀ hij).mp e

/-- **Commuting pair units give commutation scalars multiplying to one**: if `t^{ab}_g t^{ab}_h = t^{ab}_h t^{ab}_g`,
any nonzero loops `x ∈ L_{ag}`, `y ∈ L_{ah}`, `x' ∈ L_{b,-g}`, `y' ∈ L_{b,-h}` satisfy `x y = β y x`, `y' x' = β' x' y'`
with `β β' = 1`. -/
theorem comm_scalars_of_pairUnit_comm {a b : Fin Z.r} {g h : A.G} {x y x' y' : Matrix A.ι A.ι ℂ}
    (hx : x ∈ loopSpace Z L a g) (hy : y ∈ loopSpace Z L a h) (hx' : x' ∈ loopSpace Z L b (-g))
    (hy' : y' ∈ loopSpace Z L b (-h)) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx0' : x' ≠ 0) (hy0' : y' ≠ 0)
    (hc : pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h =
      pairUnitL Z L hzero a b h * pairUnitL Z L hzero a b g) :
    ∃ β β' : ℂ, x * y = β • (y * x) ∧ y' * x' = β' • (x' * y') ∧ β * β' = 1 := by
  have nb : ∀ {c : Fin Z.r} {k : A.G} {z : Matrix A.ι A.ι ℂ}, z ∈ loopSpace Z L c k → z ≠ 0 →
      loopSpace Z L c k ≠ ⊥ := fun hz hz0 => (Submodule.ne_bot_iff _).mpr ⟨_, hz, hz0⟩
  have hg := nb hx hx0
  have hh := nb hy hy0
  have hg' := nb hx' hx0'
  have hh' := nb hy' hy0'
  obtain ⟨s, rfl⟩ := loopSpace_eq_smul_loopUnit hzero hx
  obtain ⟨r, rfl⟩ := loopSpace_eq_smul_loopUnit hzero hy
  obtain ⟨s', rfl⟩ := loopSpace_eq_smul_loopUnit hzero hx'
  obtain ⟨r', rfl⟩ := loopSpace_eq_smul_loopUnit hzero hy'
  obtain ⟨β, hβ⟩ := loopUnit_comm_scalar hzero hg hh
  obtain ⟨β', hβ'⟩ := loopUnit_comm_scalar hzero hh' hg'
  refine ⟨β, β', ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hβ, smul_smul, smul_smul, smul_smul,
      smul_smul]
    ring_nf
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hβ', smul_smul, smul_smul, smul_smul,
      smul_smul]
    ring_nf
  · unfold pairUnitL at hc
    rw [MatchingCutAlgebra.pairOp_mul, MatchingCutAlgebra.pairOp_mul, hβ, hβ', transpose_smul,
      smul_kronecker, kronecker_smul, smul_smul] at hc
    have hX : (loopUnit Z L hzero a h * loopUnit Z L hzero a g)ᵀ ⊗ₖ
        (loopUnit Z L hzero b (-g) * loopUnit Z L hzero b (-h)) ≠ 0 := by
      refine kronecker_ne_zero' (fun h0 => ?_) (loopUnit_mul_ne_zero hzero hg' hh')
      exact loopUnit_mul_ne_zero hzero hh hg (by rw [← transpose_transpose (_ * _), h0, transpose_zero])
    exact smul_eq_self_iff hX hc.symm

/-- The loop unit of the opposite grade is a multiple of the adjoint loop unit. -/
theorem loopUnit_neg_eq {a : Fin Z.r} {g : A.G} (hg : loopSpace Z L a g ≠ ⊥) :
    ∃ c : ℂ, loopUnit Z L hzero a (-g) = c • (loopUnit Z L hzero a g)ᴴ := by
  have hmem : (loopUnit Z L hzero a g)ᴴ ∈ loopSpace Z L a (-g) := loopSpace_star_mem (loopUnit_mem hzero a g)
  have hne : (loopUnit Z L hzero a g)ᴴ ≠ 0 := fun h0 =>
    loopUnit_ne_zero hzero hg (by rw [← conjTranspose_conjTranspose (loopUnit Z L hzero a g), h0,
      conjTranspose_zero])
  exact loopSpace_eq_smul hzero hmem hne (loopUnit_mem hzero a (-g))

/-- The commutation scalar of two live loop units is unimodular. -/
theorem loopUnit_comm_scalar_norm {a : Fin Z.r} {g h : A.G} (hg : loopSpace Z L a g ≠ ⊥)
    (hh : loopSpace Z L a h ≠ ⊥) {β : ℂ}
    (hβ : loopUnit Z L hzero a g * loopUnit Z L hzero a h = β • (loopUnit Z L hzero a h * loopUnit Z L hzero a g)) :
    star β * β = 1 := by
  have hu := loopUnit_spec hzero hg
  have hw := loopUnit_spec hzero hh
  have pu : Z.p a * loopUnit Z L hzero a g = loopUnit Z L hzero a g := (loopUnit_mem hzero a g).2.2.1
  have pw : Z.p a * loopUnit Z L hzero a h = loopUnit Z L hzero a h := (loopUnit_mem hzero a h).2.2.1
  have hl : (loopUnit Z L hzero a g * loopUnit Z L hzero a h)ᴴ * (loopUnit Z L hzero a g * loopUnit Z L hzero a h) =
      Z.p a := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (loopUnit Z L hzero a g)ᴴ, hu.1, pw, hw.1]
  have hr : (loopUnit Z L hzero a h * loopUnit Z L hzero a g)ᴴ * (loopUnit Z L hzero a h * loopUnit Z L hzero a g) =
      Z.p a := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (loopUnit Z L hzero a h)ᴴ, hw.1, pu, hu.1]
  rw [hβ, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr] at hl
  exact smul_eq_self_iff (Z.ne_zero a) hl

/-- **The pair units of a diagonal pair commute** (Lemma 15.17: the diagonal components are group algebras). -/
theorem pairUnit_comm_self {a : Fin Z.r} {g h : A.G} (hg : loopSpace Z L a g ≠ ⊥) (hh : loopSpace Z L a h ≠ ⊥) :
    pairUnitL Z L hzero a a g * pairUnitL Z L hzero a a h =
      pairUnitL Z L hzero a a h * pairUnitL Z L hzero a a g := by
  obtain ⟨cg, hcg⟩ := loopUnit_neg_eq hzero hg
  obtain ⟨ch, hch⟩ := loopUnit_neg_eq hzero hh
  obtain ⟨β, hβ⟩ := loopUnit_comm_scalar hzero hg hh
  have hn := loopUnit_comm_scalar_norm hzero hg hh hβ
  have e1 : pairUnitL Z L hzero a a g * pairUnitL Z L hzero a a h = (cg * ch) •
      ((loopUnit Z L hzero a h * loopUnit Z L hzero a g)ᵀ ⊗ₖ
        (loopUnit Z L hzero a h * loopUnit Z L hzero a g)ᴴ) := by
    unfold pairUnitL
    rw [hcg, hch, kronecker_smul, kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, MatchingCutAlgebra.pairOp_mul,
      ← conjTranspose_mul, smul_smul]
  have e2 : pairUnitL Z L hzero a a h * pairUnitL Z L hzero a a g = (ch * cg) •
      ((loopUnit Z L hzero a g * loopUnit Z L hzero a h)ᵀ ⊗ₖ
        (loopUnit Z L hzero a g * loopUnit Z L hzero a h)ᴴ) := by
    unfold pairUnitL
    rw [hcg, hch, kronecker_smul, kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, MatchingCutAlgebra.pairOp_mul,
      ← conjTranspose_mul, smul_smul]
  rw [e1, e2, hβ, transpose_smul, conjTranspose_smul, smul_kronecker, kronecker_smul, smul_smul, smul_smul]
  congr 1
  linear_combination (-(cg * ch)) * hn

open Classical in
variable (Z L) in
/-- **The centre of `J_{ab}` in the loop basis**: the live grades of `a` whose pair unit commutes with every pair unit
of a live grade. -/
def pairCentre (a b : Fin Z.r) : Finset A.G :=
  Finset.univ.filter fun g => loopSpace Z L a g ≠ ⊥ ∧
    ∀ h, loopSpace Z L a h ≠ ⊥ → pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h =
      pairUnitL Z L hzero a b h * pairUnitL Z L hzero a b g

open Classical in
/-- **On the diagonal the centre is the whole live set.** -/
theorem pairCentre_self (a : Fin Z.r) :
    pairCentre Z L hzero a a = Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥ := by
  unfold pairCentre
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => pairUnit_comm_self hzero h hk⟩⟩

/-- **The commutation scalars multiply to one when every centre has the size of the diagonal one** (Lemma 15.17: every
block of `J` has dimension one): the input `hcomm` of `LoopSystem.ofLoopAlgebra`. -/
theorem hcomm_of_pairCentre (hcent : ∀ a b, (pairCentre Z L hzero a b).card = (pairCentre Z L hzero a a).card)
    {a b : Fin Z.r} {g h : A.G} {x y x' y' : Matrix A.ι A.ι ℂ}
    (hx : x ∈ loopSpace Z L a g) (hy : y ∈ loopSpace Z L a h) (hx' : x' ∈ loopSpace Z L b (-g))
    (hy' : y' ∈ loopSpace Z L b (-h)) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx0' : x' ≠ 0) (hy0' : y' ≠ 0) :
    ∃ β β' : ℂ, x * y = β • (y * x) ∧ y' * x' = β' • (x' * y') ∧ β * β' = 1 := by
  classical
  have nb : ∀ {c : Fin Z.r} {k : A.G} {z : Matrix A.ι A.ι ℂ}, z ∈ loopSpace Z L c k → z ≠ 0 →
      loopSpace Z L c k ≠ ⊥ := fun hz hz0 => (Submodule.ne_bot_iff _).mpr ⟨_, hz, hz0⟩
  have hsub : pairCentre Z L hzero a b ⊆ Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥ := by
    intro k hk
    unfold pairCentre at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1
  have heq : pairCentre Z L hzero a b = Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcent a b, pairCentre_self])
  have hgc : g ∈ pairCentre Z L hzero a b := by
    rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact nb hx hx0
  unfold pairCentre at hgc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgc
  exact comm_scalars_of_pairUnit_comm hzero hx hy hx' hy' hx0 hy0 hx0' hy0' (hgc.2 h (nb hy hy0))

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection

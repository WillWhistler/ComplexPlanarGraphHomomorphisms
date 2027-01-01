module

public import SymPlGH.Evaluation.Odd.Selection.LoopPairEigen
public import SymPlGH.Evaluation.Odd.Fine.HostLoopReading

/-!
# The grades with a loop at a summand form one group (Lemma 15.17(b))

Let `A` be the algebra of a matching cut, graded by the grades `A.G`, with block units `p_a` (the
summands of the grade-zero algebra, `CentralBlocks`), and let `L` be a star subalgebra of the
matrices containing the block units whose grade-zero part lies in their span (the algebra of the
loops). The loops of grade `g` at the summand `a` are `L_{ag} = p_a (L ∩ C_g) p_a`
(`LoopSystem.loopSpace`), and the grades permute the summands (`CentralBlocks.move`).

* `summandStabilizer`: the grades that fix a summand, a subgroup of the grades;
* `gradesWithLoop`: **the grades with a nonzero loop at a summand form a subgroup of the grades**;
* `gradesWithLoop_le_stabilizer`: **it lies in the stabiliser of the summand**;
* `pairCount_eq_card_inf`: the number of the pairs of loops of opposite grades over two summands
  `a`, `b` is the order of the intersection of their two groups; this is the eigenvalue, up to the
  normalisation of the pair units, of the Gram of the product of the pairs of loops over `(a, b)`;
* `gradesWithLoop_eq_of_pairCount`, `gradesWithLoop_eq_of_read_gram`: **the group is the same for
  every summand** as soon as that Gram has one eigenvalue, the counts being one number times
  positive weights of the two summands, or the Gram of the product read on the range of the pairs of
  loops acting on the unit of every pair of summands by one scalar;
* `hostGradesWithLoop`, `hostGradesWithLoop_le_stabilizer`, `hostGradesWithLoop_eq_of_pairCount`:
  the same for the loop algebra of the host, the left multiplications by the vectors fixed by the
  loop projection, over its block units.

Paper: Lemma 15.17(b) (the group of the grades with a loop at a summand of the grade-zero algebra),
Section 15.12, Step 4 (the grades with a loop form a subgroup of the stabiliser) and (5a) (the
Gram of the product of the pairs of loops; the groups are one group).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

section Abstract

variable {A : MatchingCutAlgebra}

/-- **The stabiliser of a summand**: the grades whose move fixes the block unit `p_a`. -/
def summandStabilizer (Z : CentralBlocks A) (a : Fin Z.r) : AddSubgroup A.G where
  carrier := {g | Z.move g a = a}
  zero_mem' := Z.move_zero a
  add_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [← Z.move_add, hh, hg]
  neg_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have e := Z.move_add (-g) g a
    rw [hg, neg_add_cancel, Z.move_zero] at e
    exact e

theorem mem_summandStabilizer {Z : CentralBlocks A} {a : Fin Z.r} {g : A.G} :
    g ∈ summandStabilizer Z a ↔ Z.move g a = a := Iff.rfl

variable {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) (hblock : ∀ a, Z.p a ∈ L)

/-- **The grades with a loop at a summand** `Γ_a = {g : L_{ag} ≠ 0}`, a subgroup of the grades: it
contains `0` (the block unit is a loop of grade zero), and it is closed under sums (the product of
the unitary loops of two grades is a nonzero loop of the sum) and under negation (the adjoint of a
loop is a loop of the opposite grade). -/
def gradesWithLoop (a : Fin Z.r) : AddSubgroup A.G where
  carrier := {g | LoopSystem.loopSpace Z L a g ≠ ⊥}
  zero_mem' := (Submodule.ne_bot_iff _).mpr
    ⟨Z.p a, LoopSystem.block_mem_loopSpace hblock a, Z.ne_zero a⟩
  add_mem' hg hh := LoopSystem.loopSpace_add_ne_bot hzero hg hh
  neg_mem' hg := LoopSystem.loopSpace_neg_ne_bot.mpr hg

theorem mem_gradesWithLoop {a : Fin Z.r} {g : A.G} :
    g ∈ gradesWithLoop hzero hblock a ↔ LoopSystem.loopSpace Z L a g ≠ ⊥ := Iff.rfl

/-- **The grades with a loop at a summand fix it** (`Γ_a ≤ Stab(a)`): a nonzero loop of grade `g`
at `p_a` carries `p_a` to `p_{g·a}` and is cut by `p_a` on both sides. -/
theorem gradesWithLoop_le_stabilizer (a : Fin Z.r) :
    gradesWithLoop hzero hblock a ≤ summandStabilizer Z a := by
  intro g hg
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hg
  by_contra hne
  have e1 : x * Z.p a = Z.p (Z.move g a) * x := by
    rw [(A.split g).mul_eq_theta_mul (Z.central a) hx.1, Z.theta_eq]
  apply hx0
  rw [← hx.2.2.2, e1, ← hx.2.2.1, ← Matrix.mul_assoc, Z.orth hne, Matrix.zero_mul]

open Classical in
/-- **The pairs of loops over two summands are counted by the intersection of their groups**: the
grades `g` with `L_{ag} ≠ 0` and `L_{b,-g} ≠ 0` are the elements of `Γ_a ⊓ Γ_b`. -/
theorem pairCount_eq_card_inf (a b : Fin Z.r) :
    LoopSystem.pairCount Z L a b =
      (Finset.univ.filter fun g => g ∈ gradesWithLoop hzero hblock a ⊓ gradesWithLoop hzero hblock b).card := by
  unfold LoopSystem.pairCount
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddSubgroup.mem_inf, mem_gradesWithLoop]
  rw [LoopSystem.loopSpace_neg_ne_bot]

/-- **The group of the grades with a loop is the same for every summand** when the Gram of the
product of the pairs of loops has one eigenvalue: the counts `|Γ_a ⊓ Γ_b|` of all pairs of
summands, the diagonal pairs included, are one number `ρ` times positive weights `w_a w_b` of the two
summands. -/
theorem gradesWithLoop_eq_of_pairCount {w : Fin Z.r → ℝ} (hw : ∀ a, 0 < w a) {ρ : ℝ}
    (hρ : ∀ a b, (LoopSystem.pairCount Z L a b : ℝ) = ρ * w a * w b) (a b : Fin Z.r) :
    gradesWithLoop hzero hblock a = gradesWithLoop hzero hblock b := by
  have h := LoopSystem.hlive_of_pairCount (Z := Z) (L := L)
    (fun a b => LoopSystem.pairCount_eq_of_weighted hw hρ a b)
  ext g
  exact ⟨h a b g, h b a g⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The group of the grades with a loop is the same for every summand** (the form of (5a)): let
`prod` be a product of vectors read isometrically and multiplicatively as matrices by `Φ`, let the
vectors `w_{ab,g}` read the pair units of the pairs of loops over `(a, b)`, with orthonormal
normalisations `n_{ab}`, and let `E` be the projection onto their span, the range of the pairs of
loops. If the Gram `prod (E ⊗ E) prod^*` acts on the unit `w_{ab,0}` of every pair of summands by one
scalar `ρ`, then `Γ_a = Γ_b` for all summands `a`, `b`. -/
theorem gradesWithLoop_eq_of_read_gram (prod : Matrix V (V × V) ℂ)
    (Φ : (V → ℂ) →ₗ[ℂ] Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)
    (hinner : ∀ u v : V → ℂ, ((Φ u)ᴴ * Φ v).trace = star u ⬝ᵥ v)
    (hmul : ∀ u v : V → ℂ, Φ (prod *ᵥ pairFun u v) = Φ u * Φ v)
    (w : Fin Z.r × Fin Z.r → A.G → (V → ℂ))
    (hw : ∀ ab, ∀ g ∈ LoopSystem.pairLive Z L ab.1 ab.2,
      Φ (w ab g) = LoopSystem.pairUnitL Z L hzero ab.1 ab.2 g)
    (n : Fin Z.r × Fin Z.r → ℂ) (hn : ∀ ab, star (n ab) * n ab * ((Z.p ab.1).trace * (Z.p ab.2).trace) = 1)
    (ρ : ℂ) (hρ : ∀ ab, prod *ᵥ ((∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ LoopSystem.pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ LoopSystem.pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0))) ⊗ₖ
        (∑ i : (Fin Z.r × Fin Z.r) × A.G,
          vecMulVec (if i.2 ∈ LoopSystem.pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0)
            (star (if i.2 ∈ LoopSystem.pairLive Z L i.1.1 i.1.2 then n i.1 • w i.1 i.2 else 0))) *ᵥ
          (prodᴴ *ᵥ w ab 0)) = ρ • w ab 0)
    (a b : Fin Z.r) :
    gradesWithLoop hzero hblock a = gradesWithLoop hzero hblock b := by
  have h := LoopSystem.hlive_of_read_gram hzero hblock prod Φ hinner hmul w hw n hn ρ hρ
  ext g
  exact ⟨h a b g, h b a g⟩

end Abstract

/-! ### The loop algebra of the host -/

section Host

open SymPlGH.Evaluation.Odd.Fine CategoryTheory MonoidalCategory SymPlGH.CopyPartition
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {Hs : GradedHost (BalObj.monoidalDagger Aw) Γ} (Lp : Hs.LoopProj) (laws : Hs.FrobeniusLaws)
  (hstd : Hs.FlatStandard)
  (hcent : ∀ x ∈ hostLoopAlgebra Lp laws hstd, x ∈ (hostMatchingCut Hs laws hstd).part 0 →
    (hostMatchingCut Hs laws hstd).Commutes x)
  (htheta : ∀ (g : Γ) (x : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ), x ∈ hostLoopAlgebra Lp laws hstd →
    x ∈ (hostMatchingCut Hs laws hstd).part 0 →
    ((hostMatchingCut Hs laws hstd).split g).theta x ∈ hostLoopAlgebra Lp laws hstd)

/-- **The grades with a loop at a summand of the host**: at a block unit of the loop algebra of the
host, the grades with a nonzero loop, a subgroup of the grades. -/
def hostGradesWithLoop (a : Fin (hostLoopBlocks Lp laws hstd hcent htheta).r) :
    AddSubgroup (hostMatchingCut Hs laws hstd).G :=
  gradesWithLoop (Z := hostLoopBlocks Lp laws hstd hcent htheta) (L := hostLoopAlgebra Lp laws hstd)
    (fun _ hx h0 => ⟨hx, h0⟩) (CentralBlocks.ofLoopAlgebra_p_mem _ hcent htheta) a

/-- **The grades with a loop at a summand of the host fix the summand.** -/
theorem hostGradesWithLoop_le_stabilizer (a : Fin (hostLoopBlocks Lp laws hstd hcent htheta).r) :
    hostGradesWithLoop Lp laws hstd hcent htheta a ≤
      summandStabilizer (hostLoopBlocks Lp laws hstd hcent htheta) a :=
  gradesWithLoop_le_stabilizer _ _ a

/-- **The group of the grades with a loop at a summand of the host is the same for every summand**
when the counts of the pairs of loops are one number times positive weights of the two summands. -/
theorem hostGradesWithLoop_eq_of_pairCount {w : Fin (hostLoopBlocks Lp laws hstd hcent htheta).r → ℝ}
    (hw : ∀ a, 0 < w a) {ρ : ℝ}
    (hρ : ∀ a b, (LoopSystem.pairCount (hostLoopBlocks Lp laws hstd hcent htheta)
      (hostLoopAlgebra Lp laws hstd) a b : ℝ) = ρ * w a * w b)
    (a b : Fin (hostLoopBlocks Lp laws hstd hcent htheta).r) :
    hostGradesWithLoop Lp laws hstd hcent htheta a = hostGradesWithLoop Lp laws hstd hcent htheta b :=
  gradesWithLoop_eq_of_pairCount _ _ hw hρ a b

end Host

end SymPlGH.Paper.Section15

module

public import SymPlGH.Evaluation.Frames.MergedFramePairTest

/-!
# The resolution read by code cups in a merged frame (Lemma 13.27 rule 3)

See Lemma 13.27: the entire list can be read using one variable at each slot; a leg on the first side
is taken to the second reference and merged there; and the product over all slots is zero for an impossible list
and the single projection for the specified permutation otherwise.

For a merged frame `MF`, the projections `π_gᴴ π_g` of the resolution (`resProj`) are orthogonal idempotents summing to
the identity (`resProj_mul`, `sum_resProj`), by the laws of the resolution alone. The pair test `test i j` of rule 3,
read by the code cups between the merge into the place `j` of a first frame and the left merge into the place `i` of
a second frame (`pairTest_eq`), is the sum of the projections of the slot permutations moving `i` to `j`
(`MergedFrame.pairTest'`, from the laws of the merges); so the pair
tests are commuting idempotents (`test_mul`, `test_comm`, `test_idem`), and for lists of places `a` (first frame)
and `b` (second frame) the code cups of the lists give the projections of the slot permutations moving `b` to `a`:

* `cups_rev`: with the merges of the lines `c` into `a` and the left merges of the lines `c'` into `b`, line `0` last;
* `cups_fwd`: with the forward products, line `0` first;
* `move_injective`, `sum_resProj_of_surjective`, `sum_resProj_of_not_exists`: when `b` covers all places, the sum is
  the single projection of the slot permutation moving `b` to `a`, or zero when there is none.

Nothing here asks the codes or `K` to be commutative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

namespace MergedFrame

/-- A sum over two lists of `W + 1` entries split at their first entries. -/
theorem sum_cons_pair {P M : Type} [Fintype P] [AddCommMonoid M] {W : ℕ}
    (f : (Fin (W + 1) → P) → (Fin (W + 1) → P) → M) :
    ∑ c, ∑ c', f c c' = ∑ c₀, ∑ c₀', ∑ ct, ∑ ct', f (Fin.cons c₀ ct) (Fin.cons c₀' ct') := by
  rw [← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  have inner : ∀ ct : Fin W → P, ∑ c', f ((Fin.consEquiv fun _ => P) (c₀, ct)) c' =
      ∑ c₀', ∑ ct', f (Fin.cons c₀ ct) (Fin.cons c₀' ct') := fun ct => by
    rw [← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type]
    rfl
  simp only [inner]
  exact Finset.sum_comm

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- **The projections of the resolution are orthogonal**: `π_gᴴ π_g π_hᴴ π_h = [g = h] π_gᴴ π_g`. -/
theorem resProj_mul (g h : SlotPerm slots) :
    MF.resProj g * MF.resProj h = if g = h then MF.resProj g else 0 := by
  unfold resProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (framePi MF.Fr.mul MF.Fr.α g), MF.Fr.pi_orth g h]
  split_ifs with hgh
  · subst hgh
    rw [Matrix.one_mul]
  · rw [Matrix.zero_mul, Matrix.mul_zero]

/-- **The projections of the resolution sum to the identity.** -/
theorem sum_resProj : ∑ g, MF.resProj g = 1 := MF.Fr.pi_complete

/-- **Products of sums of projections** are the sums over the common slot permutations. -/
theorem sum_resProj_mul_sum (p q : SlotPerm slots → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ g ∈ Finset.univ.filter p, MF.resProj g) * (∑ h ∈ Finset.univ.filter q, MF.resProj h) =
      ∑ g ∈ Finset.univ.filter (fun g => p g ∧ q g), MF.resProj g := by
  rw [Finset.sum_mul]
  have inner : ∀ g, MF.resProj g * ∑ h ∈ Finset.univ.filter q, MF.resProj h =
      if q g then MF.resProj g else 0 := by
    intro g
    rw [Finset.mul_sum]
    simp only [resProj_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [inner]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hp : p g <;> by_cases hq : q g <;> simp [hp, hq]

/-- **The pair test** of rule 3 at the place `i` of the second frame and the place `j` of the first: the projections
of the slot permutations moving `i` to `j`. -/
def test (i j : MF.Q) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  ∑ g ∈ Finset.univ.filter (fun g => MF.move g i = j), MF.resProj g

/-- **The code cups read the resolution, reverse products** (Lemma 13.27 rule 3): for lists of places `a` of the first
frame and `b` of the second, the code cups between the merges of the lines `c` into `a` and the left merges of the
lines `c'` into `b`, line `0` last, are the projections of the slot permutations moving `b` to `a`. -/
theorem cups_rev : ∀ {W : ℕ} (a b : Fin W → MF.Q),
    ∑ c : Fin W → MF.P, ∑ c' : Fin W → MF.P, (∏ w, MF.cup (c w) (c' w)) •
        (MF.merges.lineProd c a ⊗ₖ MF.leftRev c' b) =
      ∑ g ∈ Finset.univ.filter (fun g => ∀ w, MF.move g (b w) = a w), MF.resProj g
  | 0, a, b => by
    have hf : Finset.univ.filter (fun g : SlotPerm slots => ∀ w : Fin 0, MF.move g (b w) = a w) = Finset.univ :=
      Finset.filter_true_of_mem fun g _ w => w.elim0
    rw [hf, MF.sum_resProj]
    simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul, LineMerges.lineProd_zero,
      leftRev, Matrix.one_kronecker_one]
  | W + 1, a, b => by
    rw [sum_cons_pair]
    have hsplit : ∀ c₀ c₀' (ct ct' : Fin W → MF.P),
        (∏ w, MF.cup ((Fin.cons c₀ ct : Fin (W + 1) → MF.P) w) ((Fin.cons c₀' ct' : Fin (W + 1) → MF.P) w)) •
          (MF.merges.lineProd (Fin.cons c₀ ct : Fin (W + 1) → MF.P) a ⊗ₖ
            MF.leftRev (Fin.cons c₀' ct' : Fin (W + 1) → MF.P) b) =
        ((∏ w, MF.cup (ct w) (ct' w)) • (MF.merges.lineProd ct (Fin.tail a) ⊗ₖ MF.leftRev ct' (Fin.tail b))) *
          (MF.cup c₀ c₀' • (MF.z c₀ (a 0) ⊗ₖ MF.slotLeft c₀' (b 0))) := by
      intro c₀ c₀' ct ct'
      rw [Fin.prod_univ_succ, LineMerges.lineProd_succ]
      simp only [leftRev, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, merges_z_apply, Matrix.mul_kronecker_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [hsplit, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [cups_rev (Fin.tail a) (Fin.tail b), MF.pairTest' (b 0) (a 0), MF.sum_resProj_mul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun g _ => ?_) fun _ _ => rfl
    rw [Fin.forall_fin_succ]
    exact and_comm

/-- **The code cups read the resolution, forward products**: the merges of the lines `c` into `a` and the left merges
of the lines `c'` into `b`, line `0` first. -/
theorem cups_fwd : ∀ {W : ℕ} (a b : Fin W → MF.Q),
    ∑ c : Fin W → MF.P, ∑ c' : Fin W → MF.P, (∏ w, MF.cup (c w) (c' w)) • (MF.zFwd c a ⊗ₖ MF.leftFwd c' b) =
      ∑ g ∈ Finset.univ.filter (fun g => ∀ w, MF.move g (b w) = a w), MF.resProj g
  | 0, a, b => by
    have hf : Finset.univ.filter (fun g : SlotPerm slots => ∀ w : Fin 0, MF.move g (b w) = a w) = Finset.univ :=
      Finset.filter_true_of_mem fun g _ w => w.elim0
    rw [hf, MF.sum_resProj]
    simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul, zFwd, leftFwd,
      Matrix.one_kronecker_one]
  | W + 1, a, b => by
    rw [sum_cons_pair]
    have hsplit : ∀ c₀ c₀' (ct ct' : Fin W → MF.P),
        (∏ w, MF.cup ((Fin.cons c₀ ct : Fin (W + 1) → MF.P) w) ((Fin.cons c₀' ct' : Fin (W + 1) → MF.P) w)) •
          (MF.zFwd (Fin.cons c₀ ct : Fin (W + 1) → MF.P) a ⊗ₖ
            MF.leftFwd (Fin.cons c₀' ct' : Fin (W + 1) → MF.P) b) =
        (MF.cup c₀ c₀' • (MF.z c₀ (a 0) ⊗ₖ MF.slotLeft c₀' (b 0))) *
          ((∏ w, MF.cup (ct w) (ct' w)) • (MF.zFwd ct (Fin.tail a) ⊗ₖ MF.leftFwd ct' (Fin.tail b))) := by
      intro c₀ c₀' ct ct'
      rw [Fin.prod_univ_succ]
      simp only [zFwd, leftFwd, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, Matrix.mul_kronecker_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    simp only [hsplit, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [cups_fwd (Fin.tail a) (Fin.tail b), MF.pairTest' (b 0) (a 0), MF.sum_resProj_mul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun g _ => ?_) fun _ _ => rfl
    rw [Fin.forall_fin_succ]
    exact Iff.rfl

/-- **The slot permutations act faithfully on the places.** -/
theorem move_injective : Function.Injective MF.move := by
  intro g h hgh
  funext s
  refine Equiv.ext fun i => ?_
  have e := congrArg (fun f : Equiv.Perm MF.Q => f (MF.place s i)) hgh
  simp only [move_place] at e
  have e' : (⟨s, g s i⟩ : Σ s, Fin (slots s)) = ⟨s, h s i⟩ := MF.slotEquiv.symm.injective e
  exact eq_of_heq (Sigma.mk.inj_iff.1 e').2

/-- **When the second list covers all places**, the projections moving it to the first list are the single projection
of the slot permutation doing so. -/
theorem sum_resProj_of_surjective {W : ℕ} (a b : Fin W → MF.Q) (hb : Function.Surjective b) (g : SlotPerm slots)
    (hg : ∀ w, MF.move g (b w) = a w) :
    ∑ h ∈ Finset.univ.filter (fun h => ∀ w, MF.move h (b w) = a w), MF.resProj h = MF.resProj g := by
  have hs : Finset.univ.filter (fun h => ∀ w, MF.move h (b w) = a w) = {g} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hh
      apply MF.move_injective
      refine Equiv.ext fun q => ?_
      obtain ⟨w, rfl⟩ := hb q
      rw [hh w, hg w]
    · rintro rfl
      exact hg
  rw [hs, Finset.sum_singleton]

/-- **When no slot permutation moves the second list to the first**, the projections sum to zero. -/
theorem sum_resProj_of_not_exists {W : ℕ} (a b : Fin W → MF.Q) (h : ¬ ∃ g, ∀ w, MF.move g (b w) = a w) :
    ∑ g ∈ Finset.univ.filter (fun g => ∀ w, MF.move g (b w) = a w), MF.resProj g = 0 :=
  Finset.sum_eq_zero fun g hg => absurd ⟨g, (Finset.mem_filter.1 hg).2⟩ h

end MergedFrame

end SymPlGH.Evaluation.Frames

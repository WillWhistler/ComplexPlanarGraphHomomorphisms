module

public import SymPlGH.Structure.Sheet.Extension
public import SymPlGH.Structure.Grid.Ising

/-!
# A presentation read in an exact field

Corollary 4.6, Theorem 25.5 and Lemma 4.3. The forward reduction evaluates the
edge through the zero sheet and Ising sums with the parameters `κ_j` as
edge weights, so this Ising factorization must hold in an exact field. The
parameters need not lie in the field of the edge (a reduced presentation can
need a quadratic extension for `κ`), so the identity is read in an exact
field `L` containing the field of the edge and every datum of the
presentation (`GridPresentation.Exact`, `GridPresentation.exists_exact`).
The entry formula and the moment laws pass to `L` by injectivity of its
complex embedding. Since the gauges are roots of unity, the moment
character can be chosen periodic in the degree (`Exact.leftLaw_periodic`).

`Exact.gridForm` (ordinary mode) and `Exact.sortedGridForm` (sorted mode)
are the data `GridForm` and `SortedGridForm` of `Structure/Grid/Ising.lean`
over `L`, with the moment laws `Exact.gridForm_momentLaw` and
`Exact.sortedGridForm_momentLaw`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement
open scoped BigOperators

section Moments

variable {K : Type} [Field K] {n : ℕ} {C E : Type}

/-- The moment `∑_{x ∈ (a,s)} θ_x^d` over a field. -/
def exactMoment [DecidableEq C] (core : Fin n → C) (word : Fin n → E → Bool) (θ : Fin n → K)
    (a : C) (s : E → Bool) (d : ℕ) : K := by
  classical
  exact ∑ x, if core x = a ∧ word x = s then θ x ^ d else 0

/-- The sign character `(-1)^{b · s}` over a field. -/
def exactSign [Fintype E] (b s : E → Bool) : K :=
  ∏ j, if b j = true ∧ s j = true then -1 else 1

/-- Field maps commute with exact moments. -/
theorem map_exactMoment [DecidableEq C] (σ : K →+* ℂ) (core : Fin n → C)
    (word : Fin n → E → Bool) (θ : Fin n → K) (a : C) (s : E → Bool) (d : ℕ) :
    σ (exactMoment core word θ a s d) = labelMoment core word (fun x => σ (θ x)) a s d := by
  classical
  unfold exactMoment labelMoment
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Field maps commute with exact signs. -/
theorem map_exactSign [Fintype E] (σ : K →+* ℂ) (b s : E → Bool) :
    σ (exactSign b s) = wordSign b s := by
  unfold exactSign wordSign
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- With gauges of a common period, a moment law at every degree can be
chosen periodic in the degree. -/
theorem exists_periodic_law [DecidableEq C] [Fintype E] (core : Fin n → C)
    (word : Fin n → E → Bool) (θ : Fin n → K) (N : ℕ) (period : ∀ x, θ x ^ N = 1)
    (law : ∀ d, ∃ b : E → Bool, ∀ a s,
      exactMoment core word θ a s d = exactMoment core word θ a (fun _ => false) d * exactSign b s) :
    ∃ b : ℕ → E → Bool, (∀ d, b d = b (d % N)) ∧ ∀ d a s,
      exactMoment core word θ a s d =
        exactMoment core word θ a (fun _ => false) d * exactSign (b d) s := by
  classical
  choose b hb using law
  have reduce : ∀ a s d, exactMoment core word θ a s d = exactMoment core word θ a s (d % N) := by
    intro a s d
    unfold exactMoment
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact pow_eq_pow_mod d (period x)
    · rfl
  refine ⟨fun d => b (d % N), fun d => by simp only [Nat.mod_mod], fun d a s => ?_⟩
  rw [reduce a s d, reduce a _ d]
  exact hb (d % N) a s

end Moments

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

namespace GridPresentation

/-- The data of a presentation `G` in an exact field `L` containing the
field `F` of the edge, with compatible complex embeddings. -/
structure Exact (G : GridPresentation A) (F : ExactFieldPresentation) where
  L : ExactFieldPresentation
  ι : F.K →ₐ[ℚ] L.K
  compat : ∀ x, L.complexEmbedding (ι x) = F.complexEmbedding x
  scale : L.K
  leftPhase : Fin l → L.K
  rightPhase : Fin r → L.K
  core : G.Core → G.Core → L.K
  axis : G.Axis → L.K
  scale_read : L.complexEmbedding scale = G.scale
  leftPhase_read : ∀ x, L.complexEmbedding (leftPhase x) = G.leftPhase x
  rightPhase_read : ∀ y, L.complexEmbedding (rightPhase y) = G.rightPhase y
  core_read : ∀ a b, L.complexEmbedding (core a b) = G.core a b
  axis_read : ∀ j, L.complexEmbedding (axis j) = G.axis j

variable (G : GridPresentation A)

/-- Lemma 25.2: a presentation of the complex table of an exact table with
a row has its data in an exact field containing the field of the table. -/
theorem exists_exact (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (read : ∀ x y, A x y = F.complexEmbedding (B x y)) (x0 : Fin l) : Nonempty (G.Exact F) := by
  have algebraic : ∀ x y, IsAlgebraic ℚ (A x y) := fun x y => by
    rw [read]
    exact F.isAlgebraic_complexEmbedding _
  let v : Unit ⊕ Fin l ⊕ Fin r ⊕ (G.Core × G.Core) ⊕ G.Axis → ℂ :=
    Sum.elim (fun _ => G.scale) (Sum.elim G.leftPhase (Sum.elim G.rightPhase
      (Sum.elim (fun p => G.core p.1 p.2) G.axis)))
  have hv : ∀ i, IsAlgebraic ℚ (v i) := by
    rintro (_ | x | y | p | j)
    · exact G.isAlgebraic_scale algebraic x0
    · exact isAlgebraic_of_isOfFinOrder (G.leftPhase_torsion x)
    · exact isAlgebraic_of_isOfFinOrder (G.rightPhase_torsion y)
    · exact isAlgebraic_of_isOfFinOrder (G.core_torsion p.1 p.2)
    · exact G.isAlgebraic_axis algebraic x0 j
  obtain ⟨L, ι, w, compat, hw⟩ := F.exists_extension_of_isAlgebraic v hv
  exact ⟨{
    L := L
    ι := ι
    compat := compat
    scale := w (Sum.inl ())
    leftPhase := fun x => w (Sum.inr (Sum.inl x))
    rightPhase := fun y => w (Sum.inr (Sum.inr (Sum.inl y)))
    core := fun a b => w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b)))))
    axis := fun j => w (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
    scale_read := hw _
    leftPhase_read := fun x => hw _
    rightPhase_read := fun y => hw _
    core_read := fun a b => hw _
    axis_read := fun j => hw _ }⟩

namespace Exact

variable {G} {F : ExactFieldPresentation} (E : G.Exact F)

/-- The entry formula (Theorem 22.8) in `L`. -/
theorem entry (B : Fin l → Fin r → F.K) (read : ∀ x y, A x y = F.complexEmbedding (B x y))
    (x : Fin l) (y : Fin r) :
    E.ι (B x y) = E.scale * E.leftPhase x * E.rightPhase y *
      E.core (G.leftCore x) (G.rightCore y) *
      ∏ j, (if G.leftWord x j = G.rightWord y j then 1 else E.axis j) := by
  apply E.L.complexEmbedding_injective
  rw [E.compat, ← read, G.entry]
  simp only [map_mul, map_prod, E.scale_read, E.leftPhase_read, E.rightPhase_read, E.core_read]
  congr 1
  unfold wordFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [E.axis_read]

/-- The left moment law (Theorem 23.3) in `L`. -/
theorem leftLaw (d : ℕ) : ∃ b : G.Axis → Bool, ∀ a s,
    exactMoment G.leftCore G.leftWord E.leftPhase a s d =
      exactMoment G.leftCore G.leftWord E.leftPhase a (fun _ => false) d * exactSign b s := by
  obtain ⟨b, hb⟩ := G.leftMoment d
  refine ⟨b, fun a s => E.L.complexEmbedding_injective ?_⟩
  rw [map_mul, map_exactMoment, map_exactMoment, map_exactSign]
  simp only [E.leftPhase_read]
  exact hb a s

/-- The right moment law (Theorem 23.3) in `L`. -/
theorem rightLaw (d : ℕ) : ∃ b : G.Axis → Bool, ∀ a s,
    exactMoment G.rightCore G.rightWord E.rightPhase a s d =
      exactMoment G.rightCore G.rightWord E.rightPhase a (fun _ => false) d * exactSign b s := by
  obtain ⟨b, hb⟩ := G.rightMoment d
  refine ⟨b, fun a s => E.L.complexEmbedding_injective ?_⟩
  rw [map_mul, map_exactMoment, map_exactMoment, map_exactSign]
  simp only [E.rightPhase_read]
  exact hb a s

/-- A root of unity of `ℂ` read in `L` is a root of unity of `L`. -/
theorem pow_eq_one_of_read {z : E.L.K} {w : ℂ} (hz : E.L.complexEmbedding z = w) {N : ℕ}
    (hw : w ^ N = 1) : z ^ N = 1 :=
  E.L.complexEmbedding_injective (by rw [map_pow, hz, hw, map_one])

/-- A common period of all gauges. -/
theorem exists_period : ∃ N, 0 < N ∧ (∀ x, E.leftPhase x ^ N = 1) ∧ ∀ y, E.rightPhase y ^ N = 1 := by
  refine ⟨(∏ x, orderOf (G.leftPhase x)) * ∏ y, orderOf (G.rightPhase y), ?_, ?_, ?_⟩
  · refine Nat.mul_pos (Finset.prod_pos fun x _ => (G.leftPhase_torsion x).orderOf_pos)
      (Finset.prod_pos fun y _ => (G.rightPhase_torsion y).orderOf_pos)
  · intro x
    refine E.pow_eq_one_of_read (E.leftPhase_read x) ?_
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) _
  · intro y
    refine E.pow_eq_one_of_read (E.rightPhase_read y) ?_
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ y)) _

/-- Periodic characters for both moment laws, with one period. -/
theorem exists_periodic_laws : ∃ N, 0 < N ∧ ∃ left right : ℕ → G.Axis → Bool,
    (∀ d, left d = left (d % N)) ∧ (∀ d, right d = right (d % N)) ∧
    (∀ d a s, exactMoment G.leftCore G.leftWord E.leftPhase a s d =
      exactMoment G.leftCore G.leftWord E.leftPhase a (fun _ => false) d * exactSign (left d) s) ∧
    ∀ d a s, exactMoment G.rightCore G.rightWord E.rightPhase a s d =
      exactMoment G.rightCore G.rightWord E.rightPhase a (fun _ => false) d *
        exactSign (right d) s := by
  obtain ⟨N, positive, hl, hr⟩ := E.exists_period
  obtain ⟨left, pl, ll⟩ := exists_periodic_law _ _ _ N hl E.leftLaw
  obtain ⟨right, pr, lr⟩ := exists_periodic_law _ _ _ N hr E.rightLaw
  exact ⟨N, positive, left, right, pl, pr, ll, lr⟩

end Exact

end GridPresentation

/-! ## Coordinates on `Fin` -/

section Coordinates

variable {E : Type} [Fintype E]

/-- A Boolean word as a word on `Fin (card E)` with values in `Fin 2`. -/
def finWord (w : E → Bool) : Fin (Fintype.card E) → Fin 2 :=
  fun ν => if w ((Fintype.equivFin E).symm ν) then 1 else 0

/-- The inverse reading. -/
def boolWord (s : Fin (Fintype.card E) → Fin 2) : E → Bool :=
  fun j => decide (s (Fintype.equivFin E j) = 1)

/-- Converted words agree exactly when the words agree. -/
theorem finWord_eq_iff (w : E → Bool) (s : Fin (Fintype.card E) → Fin 2) :
    finWord w = s ↔ w = boolWord s := by
  constructor
  · rintro rfl
    funext j
    unfold boolWord finWord
    simp only [Equiv.symm_apply_apply]
    cases w j <;> simp
  · rintro rfl
    funext ν
    unfold boolWord finWord
    simp only [Equiv.apply_symm_apply]
    rcases Fin.exists_fin_two.mp ⟨s ν, rfl⟩ with h | h <;> rw [h] <;> simp

/-- The zero word converts to the all-false word. -/
theorem boolWord_zero : boolWord (0 : Fin (Fintype.card E) → Fin 2) = fun _ => false := by
  funext j
  simp [boolWord]

/-- The zero word converts to the all-false word. -/
theorem boolWord_of_zero (s : Fin (Fintype.card E) → Fin 2) (zero : ∀ ν, s ν = 0) :
    boolWord s = fun _ => false := by
  funext j
  simp [boolWord, zero]

/-- A Boolean word is zero exactly when all its letters are false. -/
theorem finWord_eq_zero_iff (w : E → Bool) : finWord w = 0 ↔ w = fun _ => false := by
  rw [finWord_eq_iff, boolWord_zero]

/-- The grid factor of converted words is the product of the disagreement factors. -/
theorem gridFactor_finWord {K : Type} [Field K] (κ : E → K) (w w' : E → Bool) :
    Grid.gridFactor (fun ν => κ ((Fintype.equivFin E).symm ν)) (finWord w) (finWord w') =
      ∏ j, (if w j = w' j then 1 else κ j) := by
  unfold Grid.gridFactor
  refine Fintype.prod_equiv (Fintype.equivFin E).symm _ _ fun ν => ?_
  unfold finWord
  congr 1
  apply propext
  cases w ((Fintype.equivFin E).symm ν) <;> cases w' ((Fintype.equivFin E).symm ν) <;> simp

/-- The sign character of converted words is the exact sign. -/
theorem signCharacter_boolWord {K : Type} [Field K] (b : E → Bool)
    (s : Fin (Fintype.card E) → Fin 2) :
    Grid.signCharacter (K := K) (fun ν => b ((Fintype.equivFin E).symm ν)) s =
      exactSign b (boolWord s) := by
  unfold Grid.signCharacter exactSign
  refine Fintype.prod_equiv (Fintype.equivFin E).symm _ _ fun ν => ?_
  unfold boolWord Grid.spin
  simp only [Equiv.apply_symm_apply]
  rcases Fin.exists_fin_two.mp ⟨s ν, rfl⟩ with h | h <;> rw [h] <;>
    by_cases hb : b ((Fintype.equivFin E).symm ν) = true <;> simp [hb]

end Coordinates

namespace GridPresentation.Exact

variable {G : GridPresentation A} {F : ExactFieldPresentation} (E : G.Exact F)

/-- A filtered moment as an exact moment. -/
theorem sum_filter_eq_exactMoment {n : ℕ} {C : Type} [DecidableEq C] (p : Fin n → Prop)
    {_ : DecidablePred p} (core : Fin n → C) (word : Fin n → G.Axis → Bool) (θ : Fin n → E.L.K)
    (a : C) (s : G.Axis → Bool) (d : ℕ) (hp : ∀ x, p x ↔ core x = a ∧ word x = s) :
    (∑ x ∈ Finset.univ.filter p, θ x ^ d) = exactMoment core word θ a s d := by
  classical
  unfold exactMoment
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hp x).mp h1) h2
  · exact absurd ((hp x).mpr h2) h1
  · rfl

/-- Converted coordinates agree exactly when the label and word agree. -/
theorem coordinates_iff {n : ℕ} (label : Fin n → G.Core) (word : Fin n → G.Axis → Bool)
    (a : Fin (Fintype.card G.Core)) (s : Fin (Fintype.card G.Axis) → Fin 2) (x : Fin n) :
    (Fintype.equivFin G.Core (label x) = a ∧ finWord (word x) = s) ↔
      (label x = (Fintype.equivFin G.Core).symm a ∧ word x = boolWord s) := by
  rw [finWord_eq_iff, Equiv.eq_symm_apply]

end GridPresentation.Exact

/-! ## Ordinary mode -/

section Ordinary

variable {q : ℕ} {A : Fin q → Fin q → ℂ} {G : GridPresentation A} {F : ExactFieldPresentation}

namespace GridPresentation.Exact

variable (E : G.Exact F)

/-- Theorem 22.8 in ordinary mode, over `L`. -/
def gridForm (B : Fin q → Fin q → F.K) (read : ∀ x y, A x y = F.complexEmbedding (B x y))
    (ordinary : G.IsOrdinary) : Grid.GridForm (fun x y => E.ι (B x y)) where
  classes := Fintype.card G.Core
  bits := Fintype.card G.Axis
  label x := Fintype.equivFin G.Core (G.leftCore x)
  word x := finWord (G.leftWord x)
  scale := E.scale
  phase := E.leftPhase
  core a b := E.core ((Fintype.equivFin G.Core).symm a) ((Fintype.equivFin G.Core).symm b)
  coupling ν := E.axis ((Fintype.equivFin G.Axis).symm ν)
  entry x y := by
    obtain ⟨hc, hw, hp, -⟩ := ordinary
    have phase : E.rightPhase y = E.leftPhase y := E.L.complexEmbedding_injective (by
      rw [E.rightPhase_read, E.leftPhase_read, congrFun hp y])
    rw [E.entry B read x y, gridFactor_finWord, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      hc, hw, phase]

/-- Theorem 23.3 in ordinary mode, over `L`, with the left characters. -/
theorem gridForm_momentLaw (B : Fin q → Fin q → F.K)
    (read : ∀ x y, A x y = F.complexEmbedding (B x y)) (ordinary : G.IsOrdinary)
    (left : ℕ → G.Axis → Bool)
    (law : ∀ d a s, exactMoment G.leftCore G.leftWord E.leftPhase a s d =
      exactMoment G.leftCore G.leftWord E.leftPhase a (fun _ => false) d *
        exactSign (left d) s) :
    (E.gridForm B read ordinary).MomentLaw
      (fun d ν => left d ((Fintype.equivFin G.Axis).symm ν)) := by
  intro d a s
  have read (s' : Fin (E.gridForm B read ordinary).bits → Fin 2) :
      (E.gridForm B read ordinary).moment a s' d =
        exactMoment G.leftCore G.leftWord E.leftPhase ((Fintype.equivFin G.Core).symm a)
          (boolWord s') d :=
    E.sum_filter_eq_exactMoment _ _ _ _ _ _ _ (fun x => coordinates_iff G.leftCore G.leftWord a s' x)
  rw [read, read]
  refine (law d _ _).trans (congrArg₂ (· * ·) ?_ (signCharacter_boolWord _ s).symm)
  exact congrArg (fun w => exactMoment _ _ _ _ w d) (boolWord_of_zero _ (fun _ => rfl)).symm

end GridPresentation.Exact

end Ordinary

/-! ## Sorted mode -/

namespace GridPresentation.Exact

variable {G : GridPresentation A} {F : ExactFieldPresentation} (E : G.Exact F)

/-- Theorems 22.8 and 23.3 in sorted mode, over `L`. -/
def sortedGridForm (B : Fin l → Fin r → F.K) (read : ∀ x y, A x y = F.complexEmbedding (B x y)) :
    Grid.SortedGridForm (fun x y => E.ι (B x y)) where
  classes := Fintype.card G.Core
  bits := Fintype.card G.Axis
  leftLabel x := Fintype.equivFin G.Core (G.leftCore x)
  rightLabel y := Fintype.equivFin G.Core (G.rightCore y)
  leftWord x := finWord (G.leftWord x)
  rightWord y := finWord (G.rightWord y)
  scale := E.scale
  leftPhase := E.leftPhase
  rightPhase := E.rightPhase
  core a b := E.core ((Fintype.equivFin G.Core).symm a) ((Fintype.equivFin G.Core).symm b)
  coupling ν := E.axis ((Fintype.equivFin G.Axis).symm ν)
  entry x y := by
    rw [E.entry B read x y, gridFactor_finWord, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Theorems 22.8 and 23.3 on both shores, over `L`. -/
theorem sortedGridForm_momentLaw (B : Fin l → Fin r → F.K)
    (read : ∀ x y, A x y = F.complexEmbedding (B x y)) (left right : ℕ → G.Axis → Bool)
    (leftLaw : ∀ d a s, exactMoment G.leftCore G.leftWord E.leftPhase a s d =
      exactMoment G.leftCore G.leftWord E.leftPhase a (fun _ => false) d *
        exactSign (left d) s)
    (rightLaw : ∀ d a s, exactMoment G.rightCore G.rightWord E.rightPhase a s d =
      exactMoment G.rightCore G.rightWord E.rightPhase a (fun _ => false) d *
        exactSign (right d) s) :
    (E.sortedGridForm B read).MomentLaw
      (fun d ν => left d ((Fintype.equivFin G.Axis).symm ν))
      (fun d ν => right d ((Fintype.equivFin G.Axis).symm ν)) := by
  constructor
  · intro d a s
    have read (s' : Fin (E.sortedGridForm B read).bits → Fin 2) :
        (E.sortedGridForm B read).leftMoment a s' d =
          exactMoment G.leftCore G.leftWord E.leftPhase ((Fintype.equivFin G.Core).symm a)
            (boolWord s') d :=
      E.sum_filter_eq_exactMoment _ _ _ _ _ _ _
        (fun x => coordinates_iff G.leftCore G.leftWord a s' x)
    rw [read, read]
    refine (leftLaw d _ _).trans (congrArg₂ (· * ·) ?_ (signCharacter_boolWord _ s).symm)
    exact congrArg (fun w => exactMoment _ _ _ _ w d) (boolWord_of_zero _ (fun _ => rfl)).symm
  · intro d a s
    have read (s' : Fin (E.sortedGridForm B read).bits → Fin 2) :
        (E.sortedGridForm B read).rightMoment a s' d =
          exactMoment G.rightCore G.rightWord E.rightPhase ((Fintype.equivFin G.Core).symm a)
            (boolWord s') d :=
      E.sum_filter_eq_exactMoment _ _ _ _ _ _ _
        (fun y => coordinates_iff G.rightCore G.rightWord a s' y)
    rw [read, read]
    refine (rightLaw d _ _).trans (congrArg₂ (· * ·) ?_ (signCharacter_boolWord _ s).symm)
    exact congrArg (fun w => exactMoment _ _ _ _ w d) (boolWord_of_zero _ (fun _ => rfl)).symm

end GridPresentation.Exact

end SymPlGH.Structure

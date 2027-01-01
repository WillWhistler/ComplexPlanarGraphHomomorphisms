module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotUniformClosure
public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj

/-!
# The slot exchanges carry the readings of one pair to those of another (Lemmas 13.27 and 15.16)

Lemmas 13.27 and 15.16.

* `slotReading_conj`: **`α_g ρ_j(x) α_gᴴ = ρ_(g j)(x)`**, the slot action moves the readings of the slots;
* `slotAlg_conj_uniform`: a member of the algebra of the readings of the two slots of a position pair `x₀`, conjugated
  by slot actions carrying `x₀` to the pair `c j`, is the evaluation of one polynomial at the readings of `c j`;
* `slotSpan_conj_uniform`: **the conjugates of a member of the span of the readings of `x₀` by slot actions carrying
  `x₀` to `c j` form a uniform family.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {F : CodeFamily Bool} (O : OuterOpening F)

/-- **The slot action moves the readings of the slots** (Lemma 13.27): `α_g ρ_j(x) α_gᴴ = ρ_(g j)(x)`. -/
theorem slotReading_conj (g : SlotPerm (F.slotCount O.sort)) (s : Bool) (j : Fin (F.slotCount O.sort s))
    (x : F.X s) :
    O.res.α g * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ (F.slotAt O.sort s j) t ()) *
        (O.res.α g)ᴴ =
      rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ (F.slotAt O.sort s (g s j)) t ()) := by
  have hu : (O.res.α g)ᴴᴴ * (O.res.α g)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact O.res.α_unitary g
  have hu' : (O.res.α g)ᴴ * (O.res.α g)ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact Fine.slotAct_adj_mul O.res g
  have hmul : (O.res.α g)ᴴ * O.mul = O.mul * ((O.res.α g)ᴴ ⊗ₖ (O.res.α g)ᴴ) :=
    Fine.adj_mul_of_mul (Fine.slotAct_adj_mul O.res g) (O.res.α_unitary g) (Fine.slotAct_mul_hom O.res g)
  have key := Fine.frobRight_conj hu hu' hmul (F.compSlotImage O.sort O.res ⟨s, x⟩ (F.slotAt O.sort s j))
  rw [conjTranspose_conjTranspose, O.res.compSlotImage_moves, CodeFamily.slotPerm_slotAt] at key
  exact key

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The two slots of a position pair, as a set of slots of each sort. -/
def pairSlotSet (x₀ : PositionPair F O) : ∀ s : Bool, Set (Fin (F.slotCount O.sort s))
  | false => {x₀.1}
  | true => {x₀.2}

/-- A slot action carrying the pair `x₀` to the pair `x`. -/
def CarriesPair (g : SlotPerm (F.slotCount O.sort)) (x₀ x : PositionPair F O) : Prop :=
  g false x₀.1 = x.1 ∧ g true x₀.2 = x.2

/-- The unitary conjugation by a slot action. -/
abbrev slotConj (g : SlotPerm (F.slotCount O.sort)) (a : Matrix (Fin O.k) (Fin O.k) ℂ) :
    Matrix (Fin O.k) (Fin O.k) ℂ :=
  O.res.α g * a * (O.res.α g)ᴴ

/-- Slot conjugation is multiplicative. -/
theorem slotConj_mul (g : SlotPerm (F.slotCount O.sort)) (a b : Matrix (Fin O.k) (Fin O.k) ℂ) :
    slotConj O g (a * b) = slotConj O g a * slotConj O g b := by
  have hu := Fine.slotAct_adj_mul O.res g
  calc O.res.α g * (a * b) * (O.res.α g)ᴴ = O.res.α g * a * ((O.res.α g)ᴴ * O.res.α g) * b * (O.res.α g)ᴴ := by
        rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

variable (J) in
/-- **A member of the algebra of the readings of the pair `x₀`, conjugated by slot actions carrying `x₀` to the pair
`c j`, is the evaluation of one polynomial at the readings of `c j`.** -/
theorem slotAlg_conj_uniform (x₀ : PositionPair F O) (j : J) {a : Matrix (Fin O.k) (Fin O.k) ℂ}
    (ha : a ∈ slotAlg O (pairSlotSet O x₀)) :
    ∃ p : FreeAlgebra ℂ (SlotGen F J), ∀ (c : J → PositionPair F O) (g : SlotPerm (F.slotCount O.sort)),
      CarriesPair O g x₀ (c j) → slotConj O g a = slotEval F O J c p := by
  let A : StarSubalgebra ℂ (Matrix (Fin O.k) (Fin O.k) ℂ) :=
    { carrier := {a | ∃ p : FreeAlgebra ℂ (SlotGen F J), ∀ (c : J → PositionPair F O)
        (g : SlotPerm (F.slotCount O.sort)), CarriesPair O g x₀ (c j) → slotConj O g a = slotEval F O J c p}
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨pa, hpa⟩ := ha
        obtain ⟨pb, hpb⟩ := hb
        exact ⟨pa * pb, fun c g hg => by rw [slotConj_mul, hpa c g hg, hpb c g hg, map_mul]⟩
      one_mem' := ⟨1, fun c g _ => by
        rw [map_one]; show O.res.α g * 1 * (O.res.α g)ᴴ = 1
        rw [Matrix.mul_one]; exact O.res.α_unitary g⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨pa, hpa⟩ := ha
        obtain ⟨pb, hpb⟩ := hb
        refine ⟨pa + pb, fun c g hg => ?_⟩
        rw [map_add, ← hpa c g hg, ← hpb c g hg]
        show O.res.α g * (a + b) * (O.res.α g)ᴴ = _
        rw [Matrix.mul_add, Matrix.add_mul]
      zero_mem' := ⟨0, fun c g _ => by
        rw [map_zero]; show O.res.α g * 0 * (O.res.α g)ᴴ = 0
        rw [Matrix.mul_zero, Matrix.zero_mul]⟩
      algebraMap_mem' := fun r => ⟨algebraMap ℂ _ r, fun c g _ => by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        show O.res.α g * (r • 1) * (O.res.α g)ᴴ = r • 1
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, O.res.α_unitary g]⟩
      star_mem' := fun {a} ha => by
        obtain ⟨pa, hpa⟩ := ha
        obtain ⟨pa', hpa'⟩ := slotEval_star F O J pa
        refine ⟨pa', fun c g hg => ?_⟩
        rw [← hpa', ← hpa c g hg]
        show O.res.α g * star a * (O.res.α g)ᴴ = star (O.res.α g * a * (O.res.α g)ᴴ)
        simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] }
  have hle : slotAlg O (pairSlotSet O x₀) ≤ A := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨s, l, y, hl, rfl⟩
    refine ⟨FreeAlgebra.ι ℂ ((j, ⟨s, y⟩), false), fun c g hg => ?_⟩
    simp only [slotEval, FreeAlgebra.lift_ι_apply, slotGenReading, Bool.cond_false]
    cases s
    · have hl' : l = x₀.1 := hl
      subst hl'
      refine (slotReading_conj O g false x₀.1 y).trans ?_
      rw [hg.1]
      rfl
    · have hl' : l = x₀.2 := hl
      subst hl'
      refine (slotReading_conj O g true x₀.2 y).trans ?_
      rw [hg.2]
      rfl
  exact hle ha

variable {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The conjugates of a member of the span of the readings of `x₀` by slot actions carrying `x₀` to the pairs `c j`
form a uniform family** (Lemma 13.27). -/
theorem slotSpan_conj_uniform (x₀ : PositionPair F O) (j : J)
    (gc : (J → PositionPair F O) → SlotPerm (F.slotCount O.sort))
    (hgc : ∀ c, CarriesPair O (gc c) x₀ (c j)) {X : Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ}
    (hX : X ∈ slotSpan O (pairSlotSet O x₀) Ya Yb) :
    (fun c => Fine.kronConj (O.res.α (gc c)) X) ∈ UniformSpan F O J Ya Yb := by
  induction hX using slotSpan_induction with
  | gen a ha M =>
    obtain ⟨p, hp⟩ := slotAlg_conj_uniform O J x₀ j ha
    have e : (fun c => Fine.kronConj (O.res.α (gc c)) (a ⊗ₖ M)) = fun c => slotEval F O J c p ⊗ₖ M := by
      funext c
      rw [← hp c (gc c) (hgc c)]
      unfold Fine.kronConj
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
    rw [e]; exact uniform_gen_mem _ _
  | zero =>
    have e : (fun c => Fine.kronConj (O.res.α (gc c)) (0 : Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ)) = 0 := by
      funext c; simp [Fine.kronConj]
    rw [e]; exact zero_mem _
  | add X₁ X₂ _ _ h₁ h₂ =>
    have e : (fun c => Fine.kronConj (O.res.α (gc c)) (X₁ + X₂)) =
        (fun c => Fine.kronConj (O.res.α (gc c)) X₁) + (fun c => Fine.kronConj (O.res.α (gc c)) X₂) := by
      funext c; simp [Fine.kronConj, Matrix.mul_add, Matrix.add_mul]
    rw [e]; exact add_mem h₁ h₂
  | smul r X _ h =>
    have e : (fun c => Fine.kronConj (O.res.α (gc c)) (r • X)) = r • (fun c => Fine.kronConj (O.res.α (gc c)) X) := by
      funext c; simp [Fine.kronConj, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]; exact Submodule.smul_mem _ r h

end SymPlGH.Evaluation.Odd

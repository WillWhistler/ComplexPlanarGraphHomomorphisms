module

public import SymPlGH.Evaluation.Ordinary.FermionJ0Fibre
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCups
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairShape
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cups on the fibre over the pairs

Lemma 17.16 (`J` is the composition map of the regular fibre preceded by `β ↦ I_(f^s) ⊗ β`; right tensoring a
fibre arrow `b → W ⊗ c` by `f` and using these identifications is unitary and compatible with composition);
Theorem 17.23 (the pure cup has entry `[J(a) = rev c]`).

The component of a cup on the fibre over the pairs between the coordinates of the first factor at `(l, m)` and those
of the second at `(m, l)` vanishes unless the two exponents agree; at the exponent `false` it is the component of the
cup on the regular fibre at the first labels (`pairCupComp_ff`), at the exponent `true` the component at the second
label of the middle pair, the second factor moved by the fermion (`pairCupComp_tt`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)

/-- A unitary preserves the scalar form of two vectors. -/
theorem sum_star_mulVec_unitary {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (U : Matrix α β ℂ)
    (hU : Uᴴ * U = 1) (x y : β → ℂ) : ∑ o, star ((U *ᵥ x) o) * (U *ᵥ y) o = ∑ q, star (x q) * y q :=
  calc ∑ o, star ((U *ᵥ x) o) * (U *ᵥ y) o = star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) := rfl
    _ = (star x ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ y) := by rw [star_mulVec]
    _ = star x ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ y)) := (dotProduct_mulVec (star x) Uᴴ (U *ᵥ y)).symm
    _ = ∑ q, star (x q) * y q := by rw [mulVec_mulVec, hU, one_mulVec]; rfl

/-- **An entry of the tensor structure of the fibre over the pairs**: the tensor structure of the regular fibre on the
joined coordinate of the first factor and the moved coordinate of the second. -/
theorem fermionJ_apply (X Y : Word L) (a c m : J₀) (u : Bool) (o : R.Idx (.tensor X Y) (a, false) (c, u))
    (s : Bool) (i : R.Idx X (a, false) (m, s)) (t : Bool) (j : R.Idx Y (m, false) (c, t)) :
    R.fermionJ X Y a c ⟨u, o⟩ ⟨m, (⟨s, i⟩, ⟨t, j⟩)⟩ =
      (R.J X Y (a, false) (c, u) *ᵥ relTensorVec (I₁ := fun bs => R.Idx X (a, false) bs)
        (I₂ := fun bs => R.Idx Y bs (c, u)) (m, s) (Pi.single i 1)
          (fun j' => (R.moveBy Y c (m, s) *ᵥ Pi.single (⟨t, j⟩ : R.fermionIdx Y m c) 1) ⟨u, j'⟩)) o := by
  have hs : (Pi.single (⟨m, (⟨s, i⟩, ⟨t, j⟩)⟩ : Σ b : J₀, R.fermionIdx X a b × R.fermionIdx Y b c) (1 : ℂ)) =
      relTensorVec m (Pi.single (⟨s, i⟩ : R.fermionIdx X a m) 1) (Pi.single (⟨t, j⟩ : R.fermionIdx Y m c) 1) := by
    funext ⟨b, p, q⟩
    by_cases hb : b = m
    · subst hb
      simp only [relTensorVec, dite_true, Pi.single_apply, Sigma.mk.inj_iff, heq_iff_eq, true_and, Prod.mk.injEq]
      split_ifs <;> simp_all
    · simp [relTensorVec, hb]
  have e : R.fermionJ X Y a c ⟨u, o⟩ ⟨m, (⟨s, i⟩, ⟨t, j⟩)⟩ =
      (R.fermionJ X Y a c *ᵥ Pi.single ⟨m, (⟨s, i⟩, ⟨t, j⟩)⟩ 1) ⟨u, o⟩ := by
    simp [mulVec_single]
  rw [e, hs, R.fermionJ_mulVec, Fintype.sum_eq_single s]
  · congr 2
    funext i'
    simp only [Pi.single_apply, Sigma.mk.inj_iff, heq_iff_eq, true_and]
  · intro s' hs'
    have h0 : (fun i' => (Pi.single (⟨s, i⟩ : R.fermionIdx X a m) (1 : ℂ) : R.fermionIdx X a m → ℂ) ⟨s', i'⟩) =
        0 := by
      funext i'
      simp [Ne.symm hs']
    rw [h0, relTensorVec_zero_left, mulVec_zero]
    rfl

/-- The unit vector of the fibre over the pairs at a label. -/
abbrev pairUnitVec (l : J₀) : R.fermionIdx .empty l l → ℂ :=
  Pi.single (⟨false, R.unitPt (l, false)⟩ : R.fermionIdx .empty l l) 1

/-- The fibre of a map from the unit on the fibre over the pairs at the unit point, at the exponent `false`. -/
theorem pair_unit_false {Y : Word L} (ω : F.homSpan .empty Y) (l : J₀) (o : R.Idx Y (l, false) (l, false)) :
    (R.fermionMap ω l l *ᵥ R.pairUnitVec l) ⟨false, o⟩ =
      (R.map ω (l, false) (l, false) *ᵥ Pi.single (R.unitPt (l, false)) 1) o := by
  rw [congrFun (R.fermionMap_mulVec ω l l (R.pairUnitVec l) false) o]
  congr 2
  funext o'
  simp only [pairUnitVec, Pi.single_apply, Sigma.mk.inj_iff, heq_iff_eq, true_and]

/-- The fibre of a map from the unit on the fibre over the pairs at the unit point vanishes at the exponent
`true`. -/
theorem pair_unit_true {Y : Word L} (ω : F.homSpan .empty Y) (l : J₀) (o : R.Idx Y (l, false) (l, true)) :
    (R.fermionMap ω l l *ᵥ R.pairUnitVec l) ⟨true, o⟩ = 0 := by
  rw [congrFun (R.fermionMap_mulVec ω l l (R.pairUnitVec l) true) o]
  have : IsEmpty (R.Idx .empty (l, false) (l, true)) := by
    rw [← Fintype.card_eq_zero_iff, R.unit_dim]
    simp
  have h0 : (fun o' => R.pairUnitVec l ⟨true, o'⟩) = 0 := by
    funext o'
    exact isEmptyElim o'
  rw [h0, mulVec_zero]
  rfl

/-- The adjoint applied to a vector, entrywise. -/
theorem conjTranspose_mulVec_apply {α β : Type} [Fintype α] (A : Matrix α β ℂ) (v : α → ℂ) (k : β) :
    (Aᴴ *ᵥ v) k = ∑ z, star (A z k) * v z := by
  simp only [mulVec, dotProduct, conjTranspose_apply]

/-- **The component of a cup on the fibre over the pairs** (Lemma 17.16): the component on the regular fibre at
the middle label `(m, s)`, paired with the second factor moved by the exponent `s` of the first. -/
theorem pairCupComp {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : J₀) (s : Bool)
    (i : R.Idx X (l, false) (m, s)) (t : Bool) (j : R.Idx Y (m, false) (l, t)) :
    cupComp R.pairFibre ω l m ⟨s, i⟩ ⟨t, j⟩ =
      ∑ j', star ((R.moveBy Y l (m, s) *ᵥ Pi.single (⟨t, j⟩ : R.fermionIdx Y m l) 1) ⟨false, j'⟩) *
        cupComp R.toRegularFibre ω (l, false) (m, s) i j' := by
  rw [cupComp_apply, cupVec]
  show ((R.fermionJ X Y l l)ᴴ *ᵥ (R.fermionMap ω l l *ᵥ R.pairUnitVec l)) ⟨m, (⟨s, i⟩, ⟨t, j⟩)⟩ = _
  rw [conjTranspose_mulVec_apply, Fintype.sum_sigma, Fintype.sum_bool]
  simp only [pair_unit_true, mul_zero, Finset.sum_const_zero, zero_add, pair_unit_false, fermionJ_apply,
    map_mulVec_unitPt]
  rw [sum_star_mulVec_unitary _ (R.j_unitary X Y (l, false) (l, false)).1]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (m, s)]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [relTensorVec, dite_true, Pi.single_eq_same, one_mul, cupComp_apply]
    · intro i' hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp [relTensorVec, hi']
  · intro bs hbs
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [relTensorVec, hbs]

/-- The cup component of the pair fibre between two even exponents is the cup component of the
    regular fibre at `(l, false)` and `(m, false)`. -/
theorem pairCupComp_ff {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : J₀)
    (i : R.Idx X (l, false) (m, false)) (j : R.Idx Y (m, false) (l, false)) :
    cupComp R.pairFibre ω l m ⟨false, i⟩ ⟨false, j⟩ = cupComp R.toRegularFibre ω (l, false) (m, false) i j := by
  rw [pairCupComp, Fintype.sum_eq_single j]
  · simp [moveBy]
  · intro j' hj'
    simp only [moveBy, mul_eq_zero, star_eq_zero]
    left
    simp [hj']

/-- The cup component of the pair fibre from an even to an odd exponent vanishes. -/
theorem pairCupComp_ft {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : J₀)
    (i : R.Idx X (l, false) (m, false)) (j : R.Idx Y (m, false) (l, true)) :
    cupComp R.pairFibre ω l m ⟨false, i⟩ ⟨true, j⟩ = 0 := by
  rw [pairCupComp]
  refine Finset.sum_eq_zero fun j' _ => ?_
  simp [moveBy]

/-- The cup component between two odd exponents. -/
theorem pairCupComp_tt {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : J₀)
    (i : R.Idx X (l, false) (m, true)) (j : R.Idx Y (m, false) (l, true)) :
    cupComp R.pairFibre ω l m ⟨true, i⟩ ⟨true, j⟩ =
      ∑ j', star (R.move Y (m, false) (l, true) j' j) * cupComp R.toRegularFibre ω (l, false) (m, true) i j' := by
  rw [pairCupComp]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [moveBy]
  rw [moveBlock_mulVec_false]
  congr 2
  simp [mulVec, dotProduct, Pi.single_apply]

/-- The cup component of the pair fibre from an odd to an even exponent vanishes. -/
theorem pairCupComp_tf {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : J₀)
    (i : R.Idx X (l, false) (m, true)) (j : R.Idx Y (m, false) (l, false)) :
    cupComp R.pairFibre ω l m ⟨true, i⟩ ⟨false, j⟩ = 0 := by
  rw [pairCupComp]
  refine Finset.sum_eq_zero fun j' _ => ?_
  simp only [moveBy]
  rw [moveBlock_mulVec_false]
  simp [mulVec, dotProduct]

/-- The move of the second factor of a cup at the exponent of its first, conjugated. -/
def pairCupMove (Y : Word L) (m l : J₀) : ∀ s : Bool, Matrix (R.Idx Y (m, s) (l, false)) (R.Idx Y (m, false) (l, s)) ℂ
  | false => 1
  | true => (R.move Y (m, false) (l, true)).map (starRingEnd ℂ)

/-- The cup moves on the fibre over the pairs are unitary. -/
theorem pairCupMove_unitary (Y : Word L) (m l : J₀) (s : Bool) :
    R.pairCupMove Y m l s * (R.pairCupMove Y m l s)ᴴ = 1 ∧ (R.pairCupMove Y m l s)ᴴ * R.pairCupMove Y m l s = 1 := by
  cases s with
  | false => simp [pairCupMove]
  | true =>
    have h1 := (R.move_unitary Y (m, false) (l, true)).1
    have h2 := (R.move_unitary Y (m, false) (l, true)).2
    have e : ((R.move Y (m, false) (l, true)).map (starRingEnd ℂ))ᴴ =
        (R.move Y (m, false) (l, true))ᴴ.map (starRingEnd ℂ) := by
      ext; simp [conjTranspose_apply]
    refine ⟨?_, ?_⟩
    · show (R.move Y (m, false) (l, true)).map (starRingEnd ℂ) *
          ((R.move Y (m, false) (l, true)).map (starRingEnd ℂ))ᴴ = 1
      rw [e, ← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    · show ((R.move Y (m, false) (l, true)).map (starRingEnd ℂ))ᴴ *
          (R.move Y (m, false) (l, true)).map (starRingEnd ℂ) = 1
      rw [e, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **The component of a cup on the fibre over the pairs, block by block** in the exponent. -/
theorem pairCupComp_eq {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : J₀) :
    cupComp R.pairFibre ω l m =
      blockDiagonal' fun s => cupComp R.toRegularFibre ω (l, false) (m, s) * R.pairCupMove Y m l s := by
  ext ⟨s, i⟩ ⟨t, j⟩
  cases s <;> cases t
  · rw [pairCupComp_ff, blockDiagonal'_apply_eq]
    simp [pairCupMove]
  · rw [pairCupComp_ft, blockDiagonal'_apply_ne _ _ _ (by simp)]
  · rw [pairCupComp_tf, blockDiagonal'_apply_ne _ _ _ (by simp)]
  · rw [pairCupComp_tt, blockDiagonal'_apply_eq]
    simp only [pairCupMove, Matrix.mul_apply, Matrix.map_apply]
    exact Finset.sum_congr rfl fun j' _ => mul_comm _ _

/-- **A standard cup of the regular fibre is standard on the fibre over the pairs.** -/
theorem pair_cup_standard {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y))
    (h : CupStandard R.toRegularFibre ω) : CupStandard R.pairFibre ω := by
  intro l m
  rw [pairCupComp_eq, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  constructor
  · rw [← blockDiagonal'_one]
    congr 1
    funext s
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.pairCupMove Y m l s),
      (R.pairCupMove_unitary Y m l s).1, Matrix.one_mul, (h (l, false) (m, s)).1]
    rfl
  · rw [← blockDiagonal'_one]
    congr 1
    funext s
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (cupComp _ _ _ _),
      (h (l, false) (m, s)).2, Matrix.one_mul, (R.pairCupMove_unitary Y m l s).2]
    rfl

/-- **A family commuting with the move is carried through the moved second factor of a cup by transposition.** -/
theorem pairCupMove_transpose {Y : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx Y a c) ℂ}
    (hH : R.MoveEquivariant H) (m l : J₀) (s : Bool) :
    (H (m, s) (l, false))ᵀ * R.pairCupMove Y m l s = R.pairCupMove Y m l s * (H (m, false) (l, s))ᵀ := by
  cases s with
  | false => simp [pairCupMove]
  | true =>
    set M : Matrix (R.Idx Y (m, true) (l, false)) (R.Idx Y (m, false) (l, true)) ℂ :=
      R.move Y (m, false) (l, true) with hM
    have e : H (m, true) (l, false) * M = M * H (m, false) (l, true) := hH (m, false) (l, true)
    have hu : Mᴴ * M = 1 ∧ M * Mᴴ = 1 := R.move_unitary Y (m, false) (l, true)
    have e' : Mᴴ * H (m, true) (l, false) * M = H (m, false) (l, true) := by
      rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
    have ct : (Mᴴ)ᵀ = M.map (starRingEnd ℂ) := by ext; simp
    have ct2 : (Mᴴ).map (starRingEnd ℂ) = Mᵀ := by ext; simp
    have hT : Mᵀ * (H (m, true) (l, false))ᵀ * M.map (starRingEnd ℂ) = (H (m, false) (l, true))ᵀ := by
      rw [← e', transpose_mul, transpose_mul, ct, Matrix.mul_assoc]
    have hc : M.map (starRingEnd ℂ) * Mᵀ = 1 := by
      have h2 := congrArg (fun A => A.map (starRingEnd ℂ)) hu.2
      simp only [Matrix.map_mul, ct2] at h2
      rw [h2, Matrix.map_one _ (map_zero _) (map_one _)]
    show (H (m, true) (l, false))ᵀ * M.map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * (H (m, false) (l, true))ᵀ
    rw [← hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.one_mul]

/-- **A cup intertwining two families on the regular fibre intertwines them on the fibre over the pairs** (Lemma 17.27,
a pure cup at a pair of mate labels), when the family on the second factor commutes with the move. -/
theorem pairCup_intertwine {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y))
    (H₁ : ∀ a c : J₀ × Bool, Matrix (R.Idx X a c) (R.Idx X a c) ℂ)
    (H₂ : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx Y a c) ℂ) (hH₂ : R.MoveEquivariant H₂)
    (h : ∀ l m, H₁ l m * cupComp R.toRegularFibre ω l m = cupComp R.toRegularFibre ω l m * (H₂ m l)ᵀ) (l m : J₀) :
    R.liftPair H₁ l m * cupComp R.pairFibre ω l m = cupComp R.pairFibre ω l m * (R.liftPair H₂ m l)ᵀ := by
  rw [pairCupComp_eq, liftPair, liftPair, blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 1
  funext s
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, pairCupMove_transpose R hH₂, ← Matrix.mul_assoc]

/-- **The projection onto the coordinates of a word of right exponent `s`** on the fibre over the pairs. -/
def expProj (W : Word L) (s : Bool) (a c : J₀) : Matrix (R.fermionIdx W a c) (R.fermionIdx W a c) ℂ :=
  blockDiagonal' fun t : Bool => if t = s then (1 : Matrix (R.Idx W (a, false) (c, t)) _ ℂ) else 0

/-- The exponent projections on the fibre over a pair sum to the identity. -/
theorem expProj_sum (W : Word L) (a c : J₀) : ∑ s, R.expProj W s a c = 1 := by
  rw [Fintype.sum_bool, expProj, expProj, ← blockDiagonal'_add, ← blockDiagonal'_one]
  congr 1
  funext t
  cases t <;> simp

/-- **A family on the regular fibre cut to one exponent has the rank of its block there.** -/
theorem rank_liftPair_expProj {X : Word L} (H : ∀ a c : J₀ × Bool, Matrix (R.Idx X a c) (R.Idx X a c) ℂ)
    (s : Bool) (a c : J₀) : (R.liftPair H a c * R.expProj X s a c).rank ≤ (H (a, false) (c, s)).rank := by
  classical
  let E : Matrix (R.fermionIdx X a c) (R.Idx X (a, false) (c, s)) ℂ :=
    Matrix.of fun p i => if p = ⟨s, i⟩ then 1 else 0
  have e : R.liftPair H a c * R.expProj X s a c = E * H (a, false) (c, s) * Eᴴ := by
    ext ⟨t, i⟩ ⟨t', j⟩
    rw [liftPair, expProj, ← blockDiagonal'_mul]
    simp only [E, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply]
    by_cases ht : t = t'
    · subst ht
      rw [blockDiagonal'_apply_eq]
      by_cases hs : t = s
      · subst hs
        rw [ite_eq_left rfl, Matrix.mul_one]
        simp
      · simp [hs]
    · rw [blockDiagonal'_apply_ne _ _ _ ht]
      by_cases hs : t = s
      · subst hs
        simp [Ne.symm ht]
      · simp [hs]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary

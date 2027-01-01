module

public import SymPlGH.Evaluation.Odd.Structure.AlgebraChartL
public import SymPlGH.Evaluation.Odd.Structure.ShoreActions
public import SymPlGH.Evaluation.Odd.Structure.ShoreSquaresAt
public import SymPlGH.Evaluation.Odd.Fine.CarrierLetter
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Frames.CarrierHomOpened
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Chains.PairSupport
public import SymPlGH.Evaluation.Odd.Chains.ChartPre
public import SymPlGH.Evaluation.Odd.Chains.BimWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The full support of the sources of the moves for `N = F(A_L)` (Theorem 44.3, Lemma 15.16)

Theorem 44.3 (every source vertex at `(l, s)` occurs in the source of the moves for every `i`: for a nonzero
source cut `p ≤ z_(l,s)`, the bend of `pWz_i^L ≠ 0` gives `p_i p ≠ 0` by Lemma 15.16, which gives full support without
a
rank comparison; the right multiplication by `z^L_i` on `Y` is the left action of a central projection `p_i` of `N`,
and
`a p_i ≠ 0` for every nonzero central projection `a`); Lemma 15.16.

* `eq_zero_of_bend`: an endomorphism `f` of `X` with `η (f ⊗ 1) = 0` for a coevaluation `η` with a snake vanishes;
* `rmul_eq_zero_of_full`: in a Frobenius algebra `N` with `h m (r(z) ⊗ 1) m^* = 1` (the fullness of `z`, Lemma 15.16),
  an endomorphism `G` with `m G = (1 ⊗ G) m` (a right multiplication) and a projection `p` under a position `l`
  commuting with `N` (Lemma 15.16): `l(l z) G r(p) = 0` forces `G r(p) = 0`;
* `ShoreMatrices.incl`: the isometric inclusion `ι = Φ⁻¹ F(Δ)` of `N` into `F(P) ⊗ F(Q)` for a coordinate copy
  `Δ : A_L → P ⊗ Q`; it intertwines the product of `N` with the left action of `N` on the first factor
  (`mul_incl`), so the compression `ι^* (r(z) ⊗ 1) ι` of a middle cut that keeps the image of `ι` is a right
  multiplication of `N` (`mul_inclMid`): the multiplication by `p_i` of Section 44;
* `ShoreMatrices.algLπW_supp`, `algLπD_supp`: **the full support of the sources** on `W Wᵛ` and on `Wᵛ W`:
  `l(z^L_o z^R_x) π m(z^L_i) r(p) ≠ 0` for every nonzero projection `p` under `z^L_o z^R_x'`. The middle cut by
  `z^L_i` is a right multiplication of `N` keeping the image of `N`; the fullness of `z^R_x` in `N` (`shore_full`)
  and the centrality of `z^L_o` in `N` (`leftPos_N`) reduce the claim to `ι^* m(z^L_i) ι r(p) ≠ 0`, which is read on
  the unit of `N`, the cup: it is the bend of `l(p) r(z^L_i)` on `W` (on `Wᵛ`), nonzero by the rank statements of
  Lemma 15.16 on the wire.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Bending is injective**: an endomorphism `f` of `X` with `η (f ⊗ 1) = 0` vanishes, for a coevaluation
`η : 𝟙 → X ⊗ Y` with a snake. -/
theorem eq_zero_of_bend {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (snake : (λ_ X).inv ≫ (η ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom = 𝟙 X)
    {f : X ⟶ X} (h : η ≫ (f ▷ Y) = 0) : f = 0 := by
  have e : f = (λ_ X).inv ≫ ((η ≫ (f ▷ Y)) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom := by
    calc f = ((λ_ X).inv ≫ (η ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom) ≫ f := by
          rw [snake, Category.id_comp]
      _ = _ := by
          simp only [Category.assoc, comp_whiskerRight]
          rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  rw [e, h, MonoidalPreadditive.zero_whiskerRight]
  simp

/-- Right actions of unit endomorphisms compose. -/
theorem unitRight_comp' (p p' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    unitRight p X ≫ unitRight p' X = unitRight (p ≫ p') X := by
  unfold unitRight
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- **A left action on the first factor commutes with the middle cut**: for `λ : N ⊗ X → X`,
`(a^{-1} (λ ⊗ 1))(r(z) ⊗ 1) = (1 ⊗ (r(z) ⊗ 1)) a^{-1} (λ ⊗ 1)`. -/
theorem lam_whisker_mid {N X Y : C} (lam : N ⊗ X ⟶ X) (z : 𝟙_ C ⟶ 𝟙_ C) :
    ((α_ N X Y).inv ≫ (lam ▷ Y)) ≫ (unitRight z X ▷ Y) =
      (N ◁ (unitRight z X ▷ Y)) ≫ (α_ N X Y).inv ≫ (lam ▷ Y) := by
  rw [Category.assoc, ← comp_whiskerRight, ← unitRight_natural z lam, MoritaWire.unitRight_tensor,
    comp_whiskerRight, ← associator_inv_naturality_middle_assoc]

/-- **The compression of an endomorphism commuting with a left action is a right multiplication**: if `ι`
intertwines the product of `N` with a left action `Λ` (`m ι = (1 ⊗ ι) Λ`), `m'` commutes with `Λ`, keeps the image
of `ι` and `ι ι^† = 1`, then `m (ι m' ι^†) = (1 ⊗ ι m' ι^†) m`. -/
theorem comp_rmul_of_incl {N Z : C} (mulN : N ⊗ N ⟶ N) (ι : N ⟶ Z) (ιd : Z ⟶ N) (Λ : N ⊗ Z ⟶ Z)
    (m' : Z ⟶ Z) (h1 : mulN ≫ ι = (N ◁ ι) ≫ Λ) (h2 : Λ ≫ m' = (N ◁ m') ≫ Λ)
    (h3 : ι ≫ m' ≫ ιd ≫ ι = ι ≫ m') (h4 : ι ≫ ιd = 𝟙 N) :
    mulN ≫ (ι ≫ m' ≫ ιd) = (N ◁ (ι ≫ m' ≫ ιd)) ≫ mulN := by
  calc mulN ≫ ι ≫ m' ≫ ιd = (N ◁ ι) ≫ Λ ≫ m' ≫ ιd := by rw [← Category.assoc, h1, Category.assoc]
    _ = (N ◁ ι) ≫ (N ◁ m') ≫ Λ ≫ ιd := by rw [← Category.assoc Λ, h2, Category.assoc]
    _ = (N ◁ (ι ≫ m' ≫ ιd)) ≫ (N ◁ ι) ≫ Λ ≫ ιd := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← h3]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (N ◁ (ι ≫ m' ≫ ιd)) ≫ mulN := by
        rw [← Category.assoc (N ◁ ι), ← h1, Category.assoc, h4, Category.comp_id]

/-- **A projection under an own position is not cut off by a full position** (Theorem 44.3 with Lemma 15.16):
in a Frobenius algebra `N` with `h m (r(z) ⊗ 1) m^* = 1`, for an endomorphism `G` with `m G = (1 ⊗ G) m`, an
endomorphism `l` of the unit commuting with `N` and `p` with `p l = p`, `l(l z) G r(p) = 0` forces `G r(p) = 0`. -/
theorem rmul_eq_zero_of_full (N : FrobeniusAlgebra d) (G : N.obj ⟶ N.obj)
    (hG : N.mul ≫ G = (N.obj ◁ G) ≫ N.mul) (z l p : 𝟙_ C ⟶ 𝟙_ C) (h : ℂ)
    (full : h • (d.adjoint N.mul ≫ (unitRight z N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj)
    (hl : UnitCommutes l N.obj) (hpl : p ≫ l = p)
    (h0 : unitLeft (l ≫ z) N.obj ≫ G ≫ unitRight p N.obj = 0) : G ≫ unitRight p N.obj = 0 := by
  have hρ : N.mul ≫ G ≫ unitRight p N.obj = (N.obj ◁ (G ≫ unitRight p N.obj)) ≫ N.mul := by
    rw [← Category.assoc, hG, Category.assoc, ← unitRight_natural, MoritaWire.unitRight_tensor,
      ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  have hz : unitLeft z N.obj ≫ G ≫ unitRight p N.obj = 0 := by
    have hl' : unitLeft l N.obj = unitRight l N.obj := hl
    have e : unitLeft (l ≫ z) N.obj ≫ G ≫ unitRight p N.obj = unitLeft z N.obj ≫ G ≫ unitRight p N.obj := by
      rw [← unitLeft_comp, Category.assoc,
        unitLeft_natural l (unitLeft z N.obj ≫ G ≫ unitRight p N.obj), hl']
      simp only [Category.assoc]
      rw [unitRight_comp', hpl]
    rw [← e]
    exact h0
  calc G ≫ unitRight p N.obj = 𝟙 N.obj ≫ G ≫ unitRight p N.obj := (Category.id_comp _).symm
    _ = (h • (d.adjoint N.mul ≫ (unitRight z N.obj ▷ N.obj) ≫ N.mul)) ≫ G ≫ unitRight p N.obj := by
        rw [full]
    _ = h • (d.adjoint N.mul ≫ (N.obj ◁ (unitLeft z N.obj ≫ G ≫ unitRight p N.obj)) ≫ N.mul) := by
        rw [Linear.smul_comp]
        simp only [Category.assoc]
        rw [hρ, ← whiskerLeft_unitLeft, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = 0 := by
        rw [hz, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- The right action of a unit endomorphism on the unit is the endomorphism. -/
theorem unitRight_unitObj (p : 𝟙_ C ⟶ 𝟙_ C) : unitRight p (𝟙_ C) = p := by
  unfold unitRight
  rw [← unitors_equal, ← unitors_inv_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **A cut read on a summand**: with `E` unitary onto `Y`, `j : N → Y` an isometry, actions `a`, `b` natural for
`E`, `E^†`, `j`, `j^†`, and `E^† m = m' E^†`, the vanishing of `a (E (j^† j) E^†) m b` gives that of
`a (j m' j^†) b` on `N`. -/
theorem conj_comp_eq_zero {X Y N : C} (E : X ⟶ Y) (E' : Y ⟶ X) (j : N ⟶ Y) (j' : Y ⟶ N)
    (aX : X ⟶ X) (aY : Y ⟶ Y) (aN : N ⟶ N) (bX : X ⟶ X) (bY : Y ⟶ Y) (bN : N ⟶ N) (m : X ⟶ X)
    (m' : Y ⟶ Y) (hE : E' ≫ E = 𝟙 Y) (hj : j ≫ j' = 𝟙 N) (ha : aX ≫ E = E ≫ aY) (haN : aN ≫ j = j ≫ aY)
    (hb : bY ≫ E' = E' ≫ bX) (hbN : bY ≫ j' = j' ≫ bN) (hm : E' ≫ m = m' ≫ E')
    (h0 : aX ≫ (E ≫ (j' ≫ j) ≫ E') ≫ m ≫ bX = 0) :
    aN ≫ (j ≫ m' ≫ j') ≫ bN = 0 := by
  have e : j ≫ E' ≫ (aX ≫ (E ≫ (j' ≫ j) ≫ E') ≫ m ≫ bX) ≫ E ≫ j' = aN ≫ (j ≫ m' ≫ j') ≫ bN := by
    simp only [Category.assoc]
    rw [reassoc_of% ha, reassoc_of% hE, reassoc_of% hm, ← reassoc_of% hb, reassoc_of% hE, hbN,
      ← reassoc_of% haN, reassoc_of% hj]
  rw [← e, h0]
  simp

/-- **A right multiplication vanishing on a summand reads on the coevaluation**: with `E` an isometry,
`u j = η E`, `m E = E m'`, actions `b` natural for `E` and `j`, `m'` commuting with `j^† j` and `η E` fixed by
`j^† j`, the vanishing of `(j m' j^†) b_N` gives `η m b_X = 0`. -/
theorem coev_cut_eq_zero {X Y N : C} (E : X ⟶ Y) (E' : Y ⟶ X) (j : N ⟶ Y) (j' : Y ⟶ N) (u : 𝟙_ C ⟶ N)
    (η : 𝟙_ C ⟶ X) (m : X ⟶ X) (m' : Y ⟶ Y) (bX : X ⟶ X) (bY : Y ⟶ Y) (bN : N ⟶ N)
    (hEE : E ≫ E' = 𝟙 X) (hu : u ≫ j = η ≫ E) (hm : m ≫ E = E ≫ m') (hb : bX ≫ E = E ≫ bY)
    (hbN : bN ≫ j = j ≫ bY) (hc : m' ≫ j' ≫ j = j' ≫ j ≫ m') (hfix : η ≫ E ≫ j' ≫ j = η ≫ E)
    (h0 : (j ≫ m' ≫ j') ≫ bN = 0) : η ≫ m ≫ bX = 0 := by
  have e : u ≫ ((j ≫ m' ≫ j') ≫ bN) ≫ j ≫ E' = η ≫ m ≫ bX := by
    simp only [Category.assoc]
    rw [reassoc_of% hbN, reassoc_of% hu, reassoc_of% hc, reassoc_of% hfix, ← reassoc_of% hm,
      ← reassoc_of% hb, hEE, Category.comp_id]
  rw [← e, h0]
  simp

/-- **The middle cut against the right action, bent**: for a coevaluation `η : 𝟙 → X ⊗ Y` with a snake,
`η (r(z) ⊗ 1) r(p) = 0` forces `l(p) r(z) = 0` on `X`. -/
theorem unitLeft_comp_unitRight_eq_zero_of_coev {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (snake : (λ_ X).inv ≫ (η ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom = 𝟙 X) (z p : 𝟙_ C ⟶ 𝟙_ C)
    (h : η ≫ (unitRight z X ▷ Y) ≫ unitRight p (X ⊗ Y) = 0) : unitLeft p X ≫ unitRight z X = 0 := by
  apply eq_zero_of_bend η ε snake
  have e1 : η ≫ unitRight p (X ⊗ Y) = η ≫ (unitLeft p X ▷ Y) := by
    calc η ≫ unitRight p (X ⊗ Y) = unitRight p (𝟙_ C) ≫ η := (unitRight_natural p η).symm
      _ = unitLeft p (𝟙_ C) ≫ η := by rw [unitRight_unitObj, unitLeft_unit]
      _ = η ≫ unitLeft p (X ⊗ Y) := unitLeft_natural p η
      _ = η ≫ (unitLeft p X ▷ Y) := by rw [unitLeft_whiskerRight]
  calc η ≫ ((unitLeft p X ≫ unitRight z X) ▷ Y) = η ≫ (unitLeft p X ▷ Y) ≫ (unitRight z X ▷ Y) := by
        rw [comp_whiskerRight]
    _ = η ≫ unitRight p (X ⊗ Y) ≫ (unitRight z X ▷ Y) := by rw [← Category.assoc, ← e1, Category.assoc]
    _ = η ≫ (unitRight z X ▷ Y) ≫ unitRight p (X ⊗ Y) := by
        rw [unitRight_natural p (unitRight z X ▷ Y)]
    _ = 0 := h

end General

namespace BimCat

open Matrix MulOpposite SymPlGH.Decision.Spaces.Pair

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}

/-- A unitary carries a commutation: `E^* m = m' E^*` when `m E = E m'`. -/
theorem adj_comp_of_comm {Y Z : BimCat F} (E : Y ⟶ Z) (hE : E ≫ adj E = 𝟙 Y) (hE' : adj E ≫ E = 𝟙 Z)
    {m : Y ⟶ Y} {m' : Z ⟶ Z} (hm : m ≫ E = E ≫ m') : adj E ≫ m = m' ≫ adj E := by
  calc adj E ≫ m = adj E ≫ m ≫ E ≫ adj E := by rw [hE, Category.comp_id]
    _ = adj E ≫ E ≫ m' ≫ adj E := by rw [← Category.assoc m E, hm, Category.assoc]
    _ = m' ≫ adj E := by rw [← Category.assoc (adj E) E, hE', Category.id_comp]

/-- **The left support of `W` from the left trace**: if `Tr_W(l(k) r(x)) = a τ(k)` for every `k`, `a ≠ 0`, then
`e W x ≠ 0` for every nonzero self-adjoint idempotent `e` of the unit. -/
theorem leftSupport_of_trace (W : BimCat F) (x : A) (hx : ∀ b, x * b = b * x) (a : ℂ) (ha : a ≠ 0)
    (htr : ∀ k : A, (W.bim.left k * W.bim.right (op x)).trace = a * F.τ k)
    (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (he : e ≫ e = e) (hs : adj e = e) (hne : e ≠ 0) :
    unitLeft e W ≫ unitRight (centralUnit x hx) W ≠ 0 := by
  obtain ⟨k, hk, -, -, hkc⟩ := exists_central_projection F e he hs
  have he' : e = centralUnit k hkc := mat_injective (by rw [hk]; rfl)
  have hτ : F.τ k ≠ 0 := by
    rw [← trace_leftMat, ← hk]
    exact trace_ne_zero_of_projection e he hs hne
  intro h0
  have h1 := congrArg (fun f => (mat f).trace) h0
  change (mat (unitLeft e W ≫ unitRight (centralUnit x hx) W)).trace =
    (mat (0 : W ⟶ W)).trace at h1
  rw [mat_comp, he', mat_unitRight, mat_unitLeft, Matrix.trace_mul_comm, htr, mat_zero, Matrix.trace_zero] at h1
  exact mul_ne_zero ha hτ h1

/-- **The left support of the genuine dual from the right trace**: if `Tr_W(l(x) r(k)) = a τ(k)` for every `k`,
`a ≠ 0`, then `e Wᵛ x ≠ 0` for every nonzero self-adjoint idempotent `e` of the unit. -/
theorem leftSupport_dual_of_trace (W : BimCat F) (x : A) (hx : ∀ b, x * b = b * x) (a : ℂ) (ha : a ≠ 0)
    (htr : ∀ k : A, (W.bim.left x * W.bim.right (op k)).trace = a * F.τ k)
    (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (he : e ≫ e = e) (hs : adj e = e) (hne : e ≠ 0) :
    unitLeft e (dualObj W) ≫ unitRight (centralUnit x hx) (dualObj W) ≠ 0 := by
  obtain ⟨k, hk, -, -, hkc⟩ := exists_central_projection F e he hs
  have he' : e = centralUnit k hkc := mat_injective (by rw [hk]; rfl)
  have hτ : F.τ k ≠ 0 := by
    rw [← trace_leftMat, ← hk]
    exact trace_ne_zero_of_projection e he hs hne
  intro h0
  have h1 := congrArg (fun f => (mat f).trace) h0
  change (mat (unitLeft e (dualObj W) ≫ unitRight (centralUnit x hx) (dualObj W))).trace =
    (mat (0 : dualObj W ⟶ dualObj W)).trace at h1
  rw [mat_comp, he', mat_unitRight, mat_unitLeft] at h1
  change ((W.bim.left x)ᵀ * (W.bim.right (op k))ᵀ).trace =
    (0 : Matrix (dualObj W).bim.ι (dualObj W).bim.ι ℂ).trace at h1
  rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm, htr, Matrix.trace_zero] at h1
  exact mul_ne_zero ha hτ h1

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

section CopyMatrices

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The all-ones column is the adjoint of the all-ones row. -/
theorem onesCol_eq_onesRow_adj : onesCol C = (Carrier.onesRow C)ᴴ := by
  ext a u
  simp [onesCol, Carrier.onesRow]

/-- The entry of the adjoint COPY at `(a, p)` is `1` when `p = (a, a)`, and `0` otherwise. -/
theorem copy_adj_apply (a : C) (p : C × C) :
    (coordinateCopy (C := C))ᴴ a p = if p = (a, a) then 1 else 0 := by
  rw [conjTranspose_apply]
  simp only [coordinateCopy]
  split_ifs <;> simp

/-- **The coordinate copy intertwines the COPY product with the pointwise action**:
`(Δ^* ⊗ 1) a (1 ⊗ Δ) = Δ Δ^*` on `C ⊗ C`. -/
theorem copy_assoc_copy :
    ((coordinateCopy (C := C))ᴴ ⊗ₖ (1 : Matrix C C ℂ)) *
        (Carrier.assocMat C C C * ((1 : Matrix C C ℂ) ⊗ₖ coordinateCopy (C := C))) =
      coordinateCopy (C := C) * (coordinateCopy (C := C))ᴴ := by
  rw [coordinateCopy_mul_adjoint]
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((a, a), b)]
  · rw [Carrier.assocMat_mul_apply]
    simp only [kroneckerMap_apply, copy_adj_apply, Matrix.one_apply, pairProjection, Matrix.diagonal_apply,
      coordinateCopy, Prod.mk.injEq]
    by_cases hac : a = c <;> by_cases hae : a = e <;> by_cases hbe : b = e <;> simp_all
  · rintro ⟨⟨x, y⟩, w⟩ - hu
    simp only [kroneckerMap_apply, copy_adj_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs with h1 h2 <;> simp_all
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `F(Δ) F(Δ^*) = F(Δ^* ⊗ 1) F(a) F(1 ⊗ Δ)` in the coordinates of the openings. -/
theorem one_kron_copy_identity {R : Type} [Fintype R] [DecidableEq R] :
    ((1 : Matrix R R ℂ) ⊗ₖ coordinateCopy (C := C)) * ((1 : Matrix R R ℂ) ⊗ₖ (coordinateCopy (C := C))ᴴ) =
      ((1 : Matrix R R ℂ) ⊗ₖ ((coordinateCopy (C := C))ᴴ ⊗ₖ (1 : Matrix C C ℂ))) *
        ((1 : Matrix R R ℂ) ⊗ₖ Carrier.assocMat C C C) *
        ((1 : Matrix R R ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ coordinateCopy (C := C))) := by
  simp only [← mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, copy_assoc_copy]

/-- `(1 ⊗ copy)(1 ⊗ onesCol)` is `1 ⊗ (copy · onesRowᴴ)`. -/
theorem one_kron_copy_ones {R : Type} [Fintype R] [DecidableEq R] :
    ((1 : Matrix R R ℂ) ⊗ₖ coordinateCopy (C := C)) * ((1 : Matrix R R ℂ) ⊗ₖ onesCol C) =
      (1 : Matrix R R ℂ) ⊗ₖ (coordinateCopy (C := C) * (Carrier.onesRow C)ᴴ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul, onesCol_eq_onesRow_adj]

/-- `(1 ⊗ copy)(1 ⊗ onesCol)` is `1 ⊗ (onesRow · copyᴴ)ᴴ`. -/
theorem one_kron_copy_ones' {R : Type} [Fintype R] [DecidableEq R] :
    ((1 : Matrix R R ℂ) ⊗ₖ coordinateCopy (C := C)) * ((1 : Matrix R R ℂ) ⊗ₖ onesCol C) =
      (1 : Matrix R R ℂ) ⊗ₖ (Carrier.onesRow C * (coordinateCopy (C := C))ᴴ)ᴴ := by
  rw [copy_cap_adj]
  exact one_kron_copy_ones

end CopyMatrices

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The COPY unit of `A_L` is natural. -/
theorem AL_unit_hom : Carrier.Hom (Carrier.unitC M.outerFamily) M.AL (onesCol (Fin q)) := by
  rw [onesCol_eq_onesRow_adj]
  exact (Carrier.hom_counit M.AL M.AL_rowUnit).adjoint

/-- **The pointwise product `A_L ⊗ Vᵛ → Vᵛ` is natural for both outer codes** (Theorem 15.11). -/
theorem AL_Lv_act : Carrier.Hom (M.AL.tensor M.Lv) M.Lv (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.Lv_false, M.AL_false]
    have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic
      ((period - 1) * 0) ((period - 1) * (period - 1))
    dsimp only at e
    rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.Lv_true, M.AL_true]
    have e := carrierPowerPassage_copyProduct _ normalPL gramPL 0 (period - 1)
    dsimp only at e
    rw [zero_add] at e
    exact e

/-- The left and right positions commute. -/
theorem rightPosS_comp_leftPosS (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ}
    {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
    (o : Fin (M.outerFamily.slotCount O.sort false)) (x : Fin (M.outerFamily.slotCount O.sort true)) :
    M.rightPosS O hV x ≫ M.leftPosS O hV o = M.leftPosS O hV o ≫ M.rightPosS O hV x := by
  unfold leftPosS rightPosS OuterOpening.unitPos
  rw [BimCat.centralUnit_comp, BimCat.centralUnit_comp]
  apply BimCat.mat_injective
  simp only [BimCat.mat_centralUnit]
  rw [O.cornerPos_central hV M.flipsR]

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (pAL : CPass O.res V M.AL)

/-- **`N = F(A_L)`** with the COPY product (`shoreN`), on the object `F(A_L)`. -/
abbrev Nalg : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  { M.shoreN O hV hp pAL with obj := (carrierData O.res M.AL hV hp pAL).letter }

/-- **The product of `N`** is the opening of the COPY product of `A_L` through the tensor comparison. -/
theorem Nalg_mul : (M.Nalg O hV hp pAL).mul =
    (carrierTensorIso O.res M.AL M.AL hV hp pAL pAL (passesCarrier_tensor O.res hV hp _ _ pAL pAL)).hom ≫
      carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic M.AL M.AL_magic)
        (passesCarrier_tensor O.res hV hp _ _ pAL pAL) pAL :=
  letterMul_eq O.res M.AL coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic M.AL M.AL_magic) M.AL_unit_hom pAL
    (passesCarrier_tensor O.res hV hp _ _ pAL pAL)

/-- **A right position is full in `N`** (Lemma 15.16) (`shore_full`). -/
theorem Nalg_full (x : Fin (M.outerFamily.slotCount O.sort true)) :
    classCountR (pair := pair) • (Chains.BimCat.adj (M.Nalg O hV hp pAL).mul ≫
        (unitRight (M.rightPosS O hV x) (M.Nalg O hV hp pAL).obj ▷ (M.Nalg O hV hp pAL).obj) ≫
        (M.Nalg O hV hp pAL).mul) = 𝟙 (M.Nalg O hV hp pAL).obj :=
  M.shore_full (O := O) (hV := hV) (hp := hp) (pAL := pAL) (i := M.outerFamily.slotAt O.sort true x)
    (hi := M.outerFamily.sort_slotAt true x)

/-- **A left position commutes with `N`** (Lemma 15.16) (`leftPos_N`). -/
theorem Nalg_leftPos (o : Fin (M.outerFamily.slotCount O.sort false)) :
    UnitCommutes (M.leftPosS O hV o) (M.Nalg O hV hp pAL).obj :=
  M.leftPos_N (O := O) (hV := hV) (hp := hp) (pAL := pAL) (l := M.outerFamily.slotAt O.sort false o)

/-! ### The inclusion of `N` into `F(P) ⊗ F(Q)` through a coordinate copy -/

section Inclusion

variable {Pc Qc : M.outerFamily.Carrier (Fin q)} (pP : CPass O.res V Pc) (pQ : CPass O.res V Qc)
  (hact : Carrier.Hom (M.AL.tensor Pc) Pc (coordinateCopy (C := Fin q))ᴴ)
  (hj : Carrier.Hom M.AL (Pc.tensor Qc) (coordinateCopy (C := Fin q)))

/-- The opening `F(Δ) : N → F(P ⊗ Q)` of a coordinate copy. -/
abbrev jIncl : (carrierData O.res M.AL hV hp pAL).letter ⟶
    (carrierData O.res (Pc.tensor Qc) hV hp (passesCarrier_tensor O.res hV hp _ _ pP pQ)).letter :=
  carrierHom O.res hV hp hj pAL (passesCarrier_tensor O.res hV hp _ _ pP pQ)

/-- The isometric inclusion `ι = Φ⁻¹ F(Δ) : N → F(P) ⊗ F(Q)`. -/
abbrev incl : (carrierData O.res M.AL hV hp pAL).letter ⟶
    (carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter :=
  M.jIncl O hV hp pAL pP pQ hj ≫
    (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv

/-- The left action `Φ F(Δ^*)` of `N` on `F(P)`. -/
abbrev lamP : (carrierData O.res M.AL hV hp pAL).letter ⊗ (carrierData O.res Pc hV hp pP).letter ⟶
    (carrierData O.res Pc hV hp pP).letter :=
  (carrierTensorIso O.res M.AL Pc hV hp pAL pP (passesCarrier_tensor O.res hV hp _ _ pAL pP)).hom ≫
    carrierHom O.res hV hp hact (passesCarrier_tensor O.res hV hp _ _ pAL pP) pP

/-- The left action of `N` on `F(P) ⊗ F(Q)` through the first factor. -/
abbrev lamPQ : (carrierData O.res M.AL hV hp pAL).letter ⊗
      ((carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter) ⟶
    (carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter :=
  (α_ _ _ _).inv ≫ (M.lamP O hV hp pAL pP hact ▷ (carrierData O.res Qc hV hp pQ).letter)

/-- The adjoint of the inverse tensor comparison of opened carriers is the comparison. -/
theorem adj_tensorIso_inv {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (A' : M.outerFamily.Carrier Z) (B' : M.outerFamily.Carrier Z') (pA pB pAB) :
    Chains.BimCat.adj (carrierTensorIso O.res A' B' hV hp pA pB pAB).inv =
      (carrierTensorIso O.res A' B' hV hp pA pB pAB).hom := by
  rw [← adj_carrierTensorIso_hom, Chains.BimCat.adj_adj_bim]

/-- The adjoint of the inclusion `jIncl` is the carrier map of the adjoint of `j`. -/
theorem adj_jIncl : Chains.BimCat.adj (M.jIncl O hV hp pAL pP pQ hj) =
    carrierHom O.res hV hp hj.adjoint (passesCarrier_tensor O.res hV hp _ _ pP pQ) pAL :=
  adj_carrierHom O.res hV hp _ _ _

/-- The inclusion `jIncl` is an isometry. -/
theorem jIncl_iso : M.jIncl O hV hp pAL pP pQ hj ≫ Chains.BimCat.adj (M.jIncl O hV hp pAL pP pQ hj) = 𝟙 _ := by
  rw [M.adj_jIncl O hV hp pAL pP pQ hj, carrierHom_comp]
  exact (carrierHom_congr _ _ _ _ (Carrier.Hom.id M.AL) coordinateCopy_isometry _ _).trans
    (carrierHom_id O.res hV hp M.AL pAL)

/-- The inclusion `jIncl` is fixed by the range projection of `j`. -/
theorem jIncl_proj : M.jIncl O hV hp pAL pP pQ hj ≫
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) = M.jIncl O hV hp pAL pP pQ hj := by
  rw [carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ copyProj_mul_copy _ _

/-- The inclusion `jIncl` has final projection the carrier map of `jᴴ j`. -/
theorem adj_jIncl_jIncl : Chains.BimCat.adj (M.jIncl O hV hp pAL pP pQ hj) ≫ M.jIncl O hV hp pAL pP pQ hj =
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) := by
  rw [M.adj_jIncl O hV hp pAL pP pQ hj, carrierHom_comp]

/-- The adjoint of the inclusion `incl` is the tensor comparison followed by the adjoint of
    `jIncl`. -/
theorem adj_incl : Chains.BimCat.adj (M.incl O hV hp pAL pP pQ hj) =
    (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom ≫
      Chains.BimCat.adj (M.jIncl O hV hp pAL pP pQ hj) := by
  unfold incl
  rw [Chains.BimCat.adj_comp', adj_tensorIso_inv]

/-- The inclusion of the sources is an isometry. -/
theorem incl_iso : M.incl O hV hp pAL pP pQ hj ≫ Chains.BimCat.adj (M.incl O hV hp pAL pP pQ hj) = 𝟙 _ := by
  rw [M.adj_incl O hV hp pAL pP pQ hj]
  unfold incl
  rw [Category.assoc, Iso.inv_hom_id_assoc, M.jIncl_iso O hV hp pAL pP pQ hj]

/-- **`F(Δ)` intertwines the product of `N` with its left action on `F(P) ⊗ F(Q)`.** -/
theorem mul_incl : (M.Nalg O hV hp pAL).mul ≫ M.incl O hV hp pAL pP pQ hj =
    ((carrierData O.res M.AL hV hp pAL).letter ◁ M.incl O hV hp pAL pP pQ hj) ≫
      M.lamPQ O hV hp pAL pP pQ hact := by
  rw [← cancel_mono (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom,
    M.Nalg_mul O hV hp pAL]
  unfold incl lamPQ lamP jIncl
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight]
  have hA := carrierTensorIso_assoc' O.res hV hp M.AL Pc Qc pAL pP pQ (passesCarrier_tensor O.res hV hp _ _ pAL pP)
    (passesCarrier_tensor O.res hV hp _ _ pP pQ)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pAL pP) pQ)
    (passesCarrier_tensor O.res hV hp _ _ pAL (passesCarrier_tensor O.res hV hp _ _ pP pQ))
  rw [nat_left Qc hact (passesCarrier_tensor O.res hV hp _ _ pAL pP) pP pQ
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pAL pP) pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ), ← reassoc_of% hA]
  simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  have hR := nat_right (R := O.res) (hV := hV) (hp := hp) M.AL hj pAL pAL (passesCarrier_tensor O.res hV hp _ _ pP pQ)
    (passesCarrier_tensor O.res hV hp _ _ pAL pAL)
    (passesCarrier_tensor O.res hV hp _ _ pAL (passesCarrier_tensor O.res hV hp _ _ pP pQ))
  rw [reassoc_of% hR]
  congr 1
  apply Chains.BimCat.mat_injective
  simp only [Chains.BimCat.mat_comp, mat_carrierHom]
  exact one_kron_copy_identity

variable (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))

/-- The middle cut by `z` on `F(P) ⊗ F(Q)`: the right action of `z` on the first factor. -/
abbrev midPQ : (carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter ⟶
    (carrierData O.res Pc hV hp pP).letter ⊗ (carrierData O.res Qc hV hp pQ).letter :=
  unitRight z (carrierData O.res Pc hV hp pP).letter ▷ (carrierData O.res Qc hV hp pQ).letter

/-- The left action `λ_PQ` commutes with the middle reading `mid_PQ`. -/
theorem lamPQ_mid : M.lamPQ O hV hp pAL pP pQ hact ≫ M.midPQ O hV hp pP pQ z =
    ((carrierData O.res M.AL hV hp pAL).letter ◁ M.midPQ O hV hp pP pQ z) ≫ M.lamPQ O hV hp pAL pP pQ hact := by
  unfold lamPQ midPQ
  exact lam_whisker_mid (M.lamP O hV hp pAL pP hact) z

/-- The compression `ι^* m(z) ι` of a middle cut to `N`. -/
abbrev inclMid : (carrierData O.res M.AL hV hp pAL).letter ⟶ (carrierData O.res M.AL hV hp pAL).letter :=
  M.incl O hV hp pAL pP pQ hj ≫ M.midPQ O hV hp pP pQ z ≫ Chains.BimCat.adj (M.incl O hV hp pAL pP pQ hj)

variable (hcomm : ((carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv ≫
      M.midPQ O hV hp pP pQ z ≫
      (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom) ≫
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) =
    carrierHom O.res hV hp (hj.adjoint.comp hj) (passesCarrier_tensor O.res hV hp _ _ pP pQ)
      (passesCarrier_tensor O.res hV hp _ _ pP pQ) ≫
    ((carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv ≫
      M.midPQ O hV hp pP pQ z ≫
      (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom))

include hcomm in
/-- A middle cut keeping the image of `N` keeps the image of `ι`. -/
theorem incl_mid_keep : M.incl O hV hp pAL pP pQ hj ≫ M.midPQ O hV hp pP pQ z ≫
      Chains.BimCat.adj (M.incl O hV hp pAL pP pQ hj) ≫ M.incl O hV hp pAL pP pQ hj =
    M.incl O hV hp pAL pP pQ hj ≫ M.midPQ O hV hp pP pQ z := by
  rw [M.adj_incl O hV hp pAL pP pQ hj]
  unfold incl
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj (M.jIncl O hV hp pAL pP pQ hj)) (M.jIncl O hV hp pAL pP pQ hj),
    M.adj_jIncl_jIncl O hV hp pAL pP pQ hj]
  have h := congrArg (fun f => M.jIncl O hV hp pAL pP pQ hj ≫ f ≫
    (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv) hcomm
  simp only [Category.assoc] at h
  rw [h, ← Category.assoc (M.jIncl O hV hp pAL pP pQ hj), M.jIncl_proj O hV hp pAL pP pQ hj]
  simp only [Iso.hom_inv_id, Category.comp_id]

include hact hcomm in
/-- **The compression of a middle cut keeping the image of `N` is a right multiplication of `N`** (Section 44). -/
theorem mul_inclMid : (M.Nalg O hV hp pAL).mul ≫ M.inclMid O hV hp pAL pP pQ hj z =
    ((carrierData O.res M.AL hV hp pAL).letter ◁ M.inclMid O hV hp pAL pP pQ hj z) ≫ (M.Nalg O hV hp pAL).mul :=
  comp_rmul_of_incl (M.Nalg O hV hp pAL).mul (M.incl O hV hp pAL pP pQ hj)
    (Chains.BimCat.adj (M.incl O hV hp pAL pP pQ hj)) (M.lamPQ O hV hp pAL pP pQ hact) (M.midPQ O hV hp pP pQ z)
    (M.mul_incl O hV hp pAL pP pQ hact hj) (M.lamPQ_mid O hV hp pAL pP pQ hact z)
    (M.incl_mid_keep O hV hp pAL pP pQ hj z hcomm) (M.incl_iso O hV hp pAL pP pQ hj)

end Inclusion

/-! ### The full support of the sources on `W Wᵛ` and `Wᵛ W` -/

section Supp

variable (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)

/-- The middle reading compressed by the inclusion is `jIncl`, followed by the middle map `midPQ`
    conjugated by the tensor comparison, followed by the adjoint of `jIncl`. -/
theorem inclMid_eq {Pc Qc : M.outerFamily.Carrier (Fin q)} (pP : CPass O.res V Pc) (pQ : CPass O.res V Qc)
    (hj : Carrier.Hom M.AL (Pc.tensor Qc) (coordinateCopy (C := Fin q)))
    (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    M.inclMid O hV hp pAL pP pQ hj z = M.jIncl O hV hp pAL pP pQ hj ≫
      ((carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).inv ≫
        M.midPQ O hV hp pP pQ z ≫
        (carrierTensorIso O.res Pc Qc hV hp pP pQ (passesCarrier_tensor O.res hV hp _ _ pP pQ)).hom) ≫
      Chains.BimCat.adj (M.jIncl O hV hp pAL pP pQ hj) := by
  unfold inclMid
  rw [M.adj_incl O hV hp pAL pP pQ hj]
  simp only [Category.assoc]

/-- The left positions are idempotent. -/
theorem leftPosS_idem (o : Fin (M.outerFamily.slotCount O.sort false)) :
    M.leftPosS O hV o ≫ M.leftPosS O hV o = M.leftPosS O hV o := by
  rw [M.leftPosS_comp O hV o o]
  simp

/-- A projection under `z^L_o z^R_x'` lies under `z^L_o`. -/
theorem comp_leftPosS_of_le (o : Fin (M.outerFamily.slotCount O.sort false))
    (x' : Fin (M.outerFamily.slotCount O.sort true)) (p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _)
    (hle : p ≫ (M.leftPosS O hV o ≫ M.rightPosS O hV x') = p) : p ≫ M.leftPosS O hV o = p := by
  calc p ≫ M.leftPosS O hV o = (p ≫ (M.leftPosS O hV o ≫ M.rightPosS O hV x')) ≫ M.leftPosS O hV o := by
        rw [hle]
    _ = p ≫ (M.leftPosS O hV o ≫ M.leftPosS O hV o) ≫ M.rightPosS O hV x' := by
        rw [Category.assoc, Category.assoc, M.rightPosS_comp_leftPosS O hV o x', Category.assoc]
    _ = p := by rw [M.leftPosS_idem O hV o, hle]

/-- The unit of `N` reads as the cup of `V` (`false`). -/
theorem unit_jIncl_L :
    ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp M.AL_unit_hom (passesCarrier_unitC O.res hV hp) pAL) ≫
      M.jIncl O hV hp pAL pL1 pLv M.AL_diagL = (M.objW O hV hp pL1).dualCoev ≫ M.endL O hV hp pL1 pLv := by
  rw [M.dualCoev_endL O hV hp pL1 pLv, Category.assoc]
  congr 1
  apply Chains.BimCat.mat_injective
  simp only [Chains.BimCat.mat_comp, mat_carrierHom]
  exact one_kron_copy_ones

/-- The unit of `N` reads as the adjoint cap of `V` (`true`). -/
theorem unit_jIncl_R :
    ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp M.AL_unit_hom (passesCarrier_unitC O.res hV hp) pAL) ≫
      M.jIncl O hV hp pAL pLv pL1 M.AL_diagR =
        Chains.BimCat.adj (M.objW O hV hp pL1).dualEv ≫ M.endR O hV hp pL1 pLv := by
  rw [M.adjDualEv_endR O hV hp pL1 pLv, Category.assoc]
  congr 1
  apply Chains.BimCat.mat_injective
  simp only [Chains.BimCat.mat_comp, mat_carrierHom]
  exact one_kron_copy_ones'

include pAL in
/-- **The full support of the sources on `W Wᵛ`** (Theorem 44.3): for a nonzero projection `p` under
`z^L_o z^R_x'`, `l(z^L_o z^R_x) π m(z^L_i) r(p) ≠ 0`. -/
theorem algLπW_supp (o : Fin (M.outerFamily.slotCount O.sort false))
    (x x' : Fin (M.outerFamily.slotCount O.sort true)) (i : Fin (M.outerFamily.slotCount O.sort false))
    (p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) (hpp : p ≫ p = p)
    (hps : Chains.BimCat.adj p = p) (hp0 : p ≠ 0) (hle : p ≫ (M.leftPosS O hV o ≫ M.rightPosS O hV x') = p) :
    unitLeft (M.leftPosS O hV o ≫ M.rightPosS O hV x)
        (M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
      M.algLπW O hV hp pL1 pLv ≫
      (unitRight (M.leftPosS O hV i) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
      unitRight p (M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≠ 0 := by
  intro h0
  have hpl := M.comp_leftPosS_of_le O hV o x' p hle
  have hproj : Chains.BimCat.adj (M.jIncl O hV hp pAL pL1 pLv M.AL_diagL) ≫
      M.jIncl O hV hp pAL pL1 pLv M.AL_diagL = M.projL O hV hp pL1 pLv :=
    M.adj_jIncl_jIncl O hV hp pAL pL1 pLv M.AL_diagL
  have hN := conj_comp_eq_zero (M.endL O hV hp pL1 pLv) (Chains.BimCat.adj (M.endL O hV hp pL1 pLv))
    (M.jIncl O hV hp pAL pL1 pLv M.AL_diagL) (Chains.BimCat.adj (M.jIncl O hV hp pAL pL1 pLv M.AL_diagL))
    _ _ (unitLeft (M.leftPosS O hV o ≫ M.rightPosS O hV x) (carrierData O.res M.AL hV hp pAL).letter)
    _ _ (unitRight p (carrierData O.res M.AL hV hp pAL).letter) _
    (M.midLv O hV hp pL1 pLv (M.leftPosS O hV i))
    (M.endL_coiso O hV hp pL1 pLv) (M.jIncl_iso O hV hp pAL pL1 pLv M.AL_diagL)
    (unitLeft_natural _ _) (unitLeft_natural _ _) (unitRight_natural _ _) (unitRight_natural _ _)
    (Chains.BimCat.adj_comp_of_comm _ (M.endL_iso O hV hp pL1 pLv) (M.endL_coiso O hV hp pL1 pLv)
      (endIsoL_mid ..)) (by rw [hproj]; exact h0)
  have hG := rmul_eq_zero_of_full (M.Nalg O hV hp pAL) (M.inclMid O hV hp pAL pL1 pLv M.AL_diagL (M.leftPosS O hV i))
    (M.mul_inclMid O hV hp pAL pL1 pLv M.leftAct_hom M.AL_diagL (M.leftPosS O hV i)
      (M.midLv_projL O hV hp pL1 pLv i))
    (M.rightPosS O hV x) (M.leftPosS O hV o) p _ (M.Nalg_full O hV hp pAL x) (M.Nalg_leftPos O hV hp pAL o) hpl
    (by rw [M.inclMid_eq O hV hp pAL pL1 pLv M.AL_diagL]; exact hN)
  rw [M.inclMid_eq O hV hp pAL pL1 pLv M.AL_diagL] at hG
  have hc := coev_cut_eq_zero (M.endL O hV hp pL1 pLv) (Chains.BimCat.adj (M.endL O hV hp pL1 pLv))
    (M.jIncl O hV hp pAL pL1 pLv M.AL_diagL) (Chains.BimCat.adj (M.jIncl O hV hp pAL pL1 pLv M.AL_diagL))
    _ (M.objW O hV hp pL1).dualCoev _ (M.midLv O hV hp pL1 pLv (M.leftPosS O hV i)) _ _ _
    (M.endL_iso O hV hp pL1 pLv) (M.unit_jIncl_L O hV hp pAL pL1 pLv) (endIsoL_mid ..)
    (unitRight_natural _ _) (unitRight_natural _ _)
    (by
      have h := M.midLv_projL O hV hp pL1 pLv i
      rw [← hproj] at h
      simpa only [Category.assoc] using h)
    (by rw [hproj, ← Category.assoc, M.dualCoev_endL O hV hp pL1 pLv, Category.assoc, M.cup_projL O hV hp pL1 pLv])
    hG
  have hz := unitLeft_comp_unitRight_eq_zero_of_coev (M.objW O hV hp pL1).dualCoev (M.objW O hV hp pL1).dualEv
    (M.objW O hV hp pL1).dual_snake (M.leftPosS O hV i) p hc
  have hzx : unitLeft p (M.objW O hV hp pL1) ≫
      unitRight (M.leftPosS O hV i ≫ M.rightPosS O hV x) (M.objW O hV hp pL1) = 0 := by
    rw [← unitRight_comp', ← Category.assoc, hz, Limits.zero_comp]
  rw [show M.leftPosS O hV i ≫ M.rightPosS O hV x = BimCat.centralUnit (M.cellPos O hV (i, x))
      (M.cellPos_central O hV (i, x)) from M.leftPosS_comp_rightPosS O hV (i, x)] at hzx
  exact BimCat.leftSupport_of_trace (M.objW O hV hp pL1) (M.cellPos O hV (i, x)) (M.cellPos_central O hV (i, x)) _
    M.cellScale_ne (fun k => M.trace_wire_cell_right O hV hp pL1 _ _ (M.outerFamily.sort_slotAt false i)
      (M.outerFamily.sort_slotAt true x) k) p hpp hps hp0 hzx

include pAL in
/-- **The full support of the sources on `Wᵛ W`** (Theorem 44.3): for a nonzero projection `p` under
`z^L_o z^R_x'`, `l(z^L_o z^R_x) π m(z^L_i) r(p) ≠ 0`. -/
theorem algLπD_supp (o : Fin (M.outerFamily.slotCount O.sort false))
    (x x' : Fin (M.outerFamily.slotCount O.sort true)) (i : Fin (M.outerFamily.slotCount O.sort false))
    (p : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) (hpp : p ≫ p = p)
    (hps : Chains.BimCat.adj p = p) (hp0 : p ≠ 0) (hle : p ≫ (M.leftPosS O hV o ≫ M.rightPosS O hV x') = p) :
    unitLeft (M.leftPosS O hV o ≫ M.rightPosS O hV x)
        (Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1) ≫
      M.algLπD O hV hp pL1 pLv ≫
      (unitRight (M.leftPosS O hV i) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
      unitRight p (Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1) ≠ 0 := by
  intro h0
  have hpl := M.comp_leftPosS_of_le O hV o x' p hle
  have hproj : Chains.BimCat.adj (M.jIncl O hV hp pAL pLv pL1 M.AL_diagR) ≫
      M.jIncl O hV hp pAL pLv pL1 M.AL_diagR = M.projR O hV hp pL1 pLv :=
    M.adj_jIncl_jIncl O hV hp pAL pLv pL1 M.AL_diagR
  have hN := conj_comp_eq_zero (M.endR O hV hp pL1 pLv) (Chains.BimCat.adj (M.endR O hV hp pL1 pLv))
    (M.jIncl O hV hp pAL pLv pL1 M.AL_diagR) (Chains.BimCat.adj (M.jIncl O hV hp pAL pLv pL1 M.AL_diagR))
    _ _ (unitLeft (M.leftPosS O hV o ≫ M.rightPosS O hV x) (carrierData O.res M.AL hV hp pAL).letter)
    _ _ (unitRight p (carrierData O.res M.AL hV hp pAL).letter) _
    (M.midvL O hV hp pL1 pLv (M.leftPosS O hV i))
    (M.endR_coiso O hV hp pL1 pLv) (M.jIncl_iso O hV hp pAL pLv pL1 M.AL_diagR)
    (unitLeft_natural _ _) (unitLeft_natural _ _) (unitRight_natural _ _) (unitRight_natural _ _)
    (Chains.BimCat.adj_comp_of_comm _ (M.endR_iso O hV hp pL1 pLv) (M.endR_coiso O hV hp pL1 pLv)
      (endIsoR_mid ..)) (by rw [hproj]; exact h0)
  have hG := rmul_eq_zero_of_full (M.Nalg O hV hp pAL) (M.inclMid O hV hp pAL pLv pL1 M.AL_diagR (M.leftPosS O hV i))
    (M.mul_inclMid O hV hp pAL pLv pL1 M.AL_Lv_act M.AL_diagR (M.leftPosS O hV i)
      (M.midvL_projR O hV hp pL1 pLv i))
    (M.rightPosS O hV x) (M.leftPosS O hV o) p _ (M.Nalg_full O hV hp pAL x) (M.Nalg_leftPos O hV hp pAL o) hpl
    (by rw [M.inclMid_eq O hV hp pAL pLv pL1 M.AL_diagR]; exact hN)
  rw [M.inclMid_eq O hV hp pAL pLv pL1 M.AL_diagR] at hG
  have hc := coev_cut_eq_zero (M.endR O hV hp pL1 pLv) (Chains.BimCat.adj (M.endR O hV hp pL1 pLv))
    (M.jIncl O hV hp pAL pLv pL1 M.AL_diagR) (Chains.BimCat.adj (M.jIncl O hV hp pAL pLv pL1 M.AL_diagR))
    _ (Chains.BimCat.adj (M.objW O hV hp pL1).dualEv) _ (M.midvL O hV hp pL1 pLv (M.leftPosS O hV i)) _ _ _
    (M.endR_iso O hV hp pL1 pLv) (M.unit_jIncl_R O hV hp pAL pL1 pLv) (endIsoR_mid ..)
    (unitRight_natural _ _) (unitRight_natural _ _)
    (by
      have h := M.midvL_projR O hV hp pL1 pLv i
      rw [← hproj] at h
      simpa only [Category.assoc] using h)
    (by rw [hproj, ← Category.assoc, M.adjDualEv_endR O hV hp pL1 pLv, Category.assoc,
      M.capAdj_projR O hV hp pL1 pLv])
    hG
  have hz := unitLeft_comp_unitRight_eq_zero_of_coev (Chains.BimCat.adj (M.objW O hV hp pL1).dualEv)
    (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) (M.objW O hV hp pL1).dual_snake_cupD
    (M.leftPosS O hV i) p hc
  have hzx : unitLeft p (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
      unitRight (M.leftPosS O hV i ≫ M.rightPosS O hV x) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) = 0 := by
    rw [← unitRight_comp', ← Category.assoc, hz, Limits.zero_comp]
  rw [show M.leftPosS O hV i ≫ M.rightPosS O hV x = BimCat.centralUnit (M.cellPos O hV (i, x))
      (M.cellPos_central O hV (i, x)) from M.leftPosS_comp_rightPosS O hV (i, x)] at hzx
  exact BimCat.leftSupport_dual_of_trace (M.objW O hV hp pL1) (M.cellPos O hV (i, x))
    (M.cellPos_central O hV (i, x)) _ M.cellScale_ne
    (fun k => M.trace_wire_cell O hV hp pL1 _ _ (M.outerFamily.sort_slotAt false i)
      (M.outerFamily.sort_slotAt true x) k) p hpp hps hp0 hzx

end Supp

/-! ### The algebra `N = F(A_L)` of the charts -/

/-- The scalar `|S_R| / q` is positive. -/
theorem rightScale_pos : (0 : ℝ) < (pair.rightSupport.card : ℝ) / q := by
  obtain ⟨a⟩ := ‹Nonempty pair.rightSupport›
  have hS : 0 < pair.rightSupport.card := Finset.card_pos.mpr ⟨_, a.2⟩
  have hq : 0 < q := a.1.pos
  positivity

/-- The real scalar `|S_R| / q` cast to the complex numbers. -/
theorem rightScale_cast : (((pair.rightSupport.card : ℝ) / q : ℝ) : ℂ) =
    (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  push_cast
  rw [div_eq_mul_inv]

variable (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)

/-- The projection `π_W` of `N` fixes the coevaluation of `W`. -/
theorem algLπW_coev' : Chains.BimCat.adj (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) ≫
    M.algLπW O hV hp pL1 pLv = Chains.BimCat.adj (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) := by
  rw [Chains.BimCat.adj_adj_bim]
  exact M.algLπW_coev O hV hp pL1 pLv

/-- The map `θ` of `N` sends the coevaluation of `W` to its evaluation. -/
theorem algLθ_coev' : Chains.BimCat.adj (Chains.BimCat.adj (M.objW O hV hp pL1).dualCoev) ≫
    M.algLθ O hV hp pL1 pLv = Chains.BimCat.adj (M.objW O hV hp pL1).dualEv := by
  rw [Chains.BimCat.adj_adj_bim]
  exact M.algLθ_coev O hV hp pL1 pLv

/-- Compressing a right position by `π_W` gives `|S_R| / q` times `π_W`. -/
theorem algLπW_exp' (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.algLπW O hV hp pL1 pLv ≫
        (unitRight (M.rightPosS O hV j) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
        M.algLπW O hV hp pL1 pLv =
      ((((pair.rightSupport.card : ℝ) / q : ℝ) : ℂ)) • M.algLπW O hV hp pL1 pLv := by
  rw [rightScale_cast (pair := pair)]
  exact M.algLπW_exp O hV hp pL1 pLv j

/-- Compressing a right position by `π_D` gives `|S_R| / q` times `π_D`. -/
theorem algLπD_exp' (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.algLπD O hV hp pL1 pLv ≫
        (unitRight (M.rightPosS O hV j) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
        M.algLπD O hV hp pL1 pLv =
      ((((pair.rightSupport.card : ℝ) / q : ℝ) : ℂ)) • M.algLπD O hV hp pL1 pLv := by
  rw [rightScale_cast (pair := pair)]
  exact M.algLπD_exp O hV hp pL1 pLv j

open EndAlgebra.FrobeniusProbe in
/-- **The algebra `N = F(A_L)` of the charts on the wire `W = F(V)`** (Section 44): the projections
`π` of `W Wᵛ` and `Wᵛ W` onto the image of `N`, the change `θ`, with the right multiplications by the left positions,
the expectation
`|S| / q` of the right positions (Lemma 15.16) and the full support of the sources. -/
def chartAlgebraL (seed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ M.objW O hV hp pL1)
    (hs : seed ≫ BimCat.bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV)))) :
    (BimCat.wireDataOf (M.objW O hV hp pL1) seed hs).AlgebraPre (M.leftPosS O hV) (M.rightPosS O hV) where
  π b := match b with
    | false => M.algLπW O hV hp pL1 pLv
    | true => M.algLπD O hV hp pL1 pLv
  π_idem b := by
    cases b
    · exact M.algLπW_idem O hV hp pL1 pLv
    · exact M.algLπD_idem O hV hp pL1 pLv
  π_sa b := by
    cases b
    · exact M.algLπW_adj O hV hp pL1 pLv
    · exact M.algLπD_adj O hV hp pL1 pLv
  π_coev b := by
    cases b
    · exact M.algLπW_coev' O hV hp pL1 pLv
    · exact M.algLπD_coev O hV hp pL1 pLv
  π_mid b l := by
    cases b
    · exact M.algLπW_mid O hV hp pL1 pLv l
    · exact M.algLπD_mid O hV hp pL1 pLv l
  π_exp b j := by
    cases b
    · exact ⟨(pair.rightSupport.card : ℝ) / q, rightScale_pos (pair := pair), M.algLπW_exp' O hV hp pL1 pLv j⟩
    · exact ⟨(pair.rightSupport.card : ℝ) / q, rightScale_pos (pair := pair), M.algLπD_exp' O hV hp pL1 pLv j⟩
  θ := M.algLθ O hV hp pL1 pLv
  θ_left := M.algLθ_left O hV hp pL1 pLv
  θ_right := M.algLθ_right O hV hp pL1 pLv
  θ_coev := ⟨1, one_ne_zero, (M.algLθ_coev' O hV hp pL1 pLv).trans (one_smul ℂ _).symm⟩
  supp b o x x' i p hpp hps hp0 hle := by
    cases b
    · exact M.algLπW_supp O hV hp pAL pL1 pLv o x x' i p hpp hps hp0 hle
    · exact M.algLπD_supp O hV hp pAL pL1 pLv o x x' i p hpp hps hp0 hle

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd

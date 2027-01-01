module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadout
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws
public import SymPlGH.Paper.Section15StepsStringsAppend

/-!
# Section 15.11, group D8: the readout of a letter on the lifted unit (Lemma 15.46)

The readout `J = ε (1_H ⊗ ȷ ⊗ 1_M)` of a single fine letter carries `𝟙 ⊗ Ω`, the vector `𝟙` of the letter
inserted between the legs of `Ω = ev^*(𝟙)`, to the realised unit `𝗎_c` (`letterReadout_unit`). Indeed
`ȷ(𝟙) = 1_V` (the fine classes add up to the identity), so `ȷ` inserts the cup of `V Vᵛ` cut by the place
(the unit of the host), the place moves through the concatenation onto the leg `H`, the cup is inserted
inside the cup `Ω` (`cupRight`), and `ε (r(p_c) ⊗ 1) (Q ⊗ P) ε^* = r_1(p_c)` leaves the cut of the place at
the first junction of `Vᵛ V Vᵛ V`; the cut at the third junction is the same, as the cup passes the place.

* `cupRight`: `y ↦ ε (y ⊗ cup)`, the cup of `V Vᵛ` inserted on the right of a string; in coordinates it
  is `y ⊗ ∑ₓ eₓ ⊗ ēₓ` (`cupRight_apply`), and it carries the right action (`cupRight_adjRight`).
* `junctionAction_mulVec_apply`: the action at a junction in coordinates.
* `jmath_mulVec_ones`: `ȷ(𝟙) = u_E`, the unit of the host.
* `letterReadout_unit`: `J (𝟙 ⊗ Ω) = 𝗎_c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- `(A ⊗ 1) v`, in coordinates. -/
theorem kron_one_mulVec_apply {X Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z] (A : Matrix X Y ℂ)
    (v : Y × Z → ℂ) (x : X) (z : Z) :
    ((A ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ v) (x, z) = (A *ᵥ fun y => v (y, z)) x := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The cup of `V Vᵛ` inserted on the right of a string** `S`: `y ↦ ε_{S, V Vᵛ} (y ⊗ cup)`. -/
def cupRight (S : List Bool) (y : F.Tup sort × strType q S → ℂ) : F.Tup sort × strType q (S ++ padded []) → ℂ :=
  strConcat K sort S (padded []) *ᵥ fun p => y p.1 * hostUnitCup F q sort p.2

/-- **The cup inserted on the right, in coordinates**: `ε (y ⊗ cup) = y ⊗ ∑ₓ eₓ ⊗ ēₓ`. -/
theorem cupRight_apply (S : List Bool) (y : F.Tup sort × strType q S → ℂ) (g : F.Tup sort)
    (t : strType q (S ++ padded [])) :
    cupRight K sort S y (g, t) = y (g, (strAppendEquiv S (padded []) t).1) *
      (if (strAppendEquiv S (padded []) t).2.1 = (strAppendEquiv S (padded []) t).2.2.1 then 1 else 0) := by
  have h0 := strConcat_mulVec_apply K sort S (padded [])
    (fun p => y p.1 * hostUnitCup F q sort p.2) g t
  refine h0.trans ?_
  have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)
  set c : ℂ := if (strAppendEquiv S (padded []) t).2.1 = (strAppendEquiv S (padded []) t).2.2.1 then 1 else 0
    with hc
  have e : ∀ a' : F.Tup sort, (fun r => y r * hostUnitCup F q sort (a', (strAppendEquiv S (padded []) t).2)) =
      c • y := by
    intro a'; funext r
    show y r * c = c * y r
    ring
  have hs : ∑ a' : F.Tup sort, (adjRight F sort (K.strCarrier S) (Pi.single a' (1 : ℂ) : F.Tup sort → ℂ) *ᵥ y) =
      adjRight F sort (K.strCarrier S) (F.frameUnit sort) *ᵥ y := by
    rw [hr.expand (F.frameUnit sort), Matrix.sum_mulVec]
    simp [CodeFamily.frameUnit]
  rw [hr.unit, Matrix.one_mulVec] at hs
  have hs' := congrFun hs (g, (strAppendEquiv S (padded []) t).1)
  rw [Finset.sum_apply] at hs'
  simp only [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, hs', mul_comm]

/-- **The action at a junction, in coordinates**: `r_{|S|}(η)` acts by `r_S(η)` on the first string. -/
theorem junctionAction_mulVec_apply (S S' : List Bool) (η : F.Tup sort → ℂ) (w : F.Tup sort × strType q (S ++ S') → ℂ)
    (g : F.Tup sort) (t : strType q (S ++ S')) :
    (junctionAction K sort S S' η *ᵥ w) (g, t) =
      (adjRight F sort (K.strCarrier S) η *ᵥ
        fun x => w ((strSplit sort S S').symm (x, (strAppendEquiv S S' t).2))) (g, (strAppendEquiv S S' t).1) := by
  rw [junctionAction, Matrix.submatrix_mulVec_equiv]
  have hsplit : strSplit sort S S' (g, t) = ((g, (strAppendEquiv S S' t).1), (strAppendEquiv S S' t).2) := rfl
  simp only [Function.comp_apply, hsplit, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M

/-- **The inserted cup carries the right action**: `r_{S V Vᵛ}(η) ε(y ⊗ cup) = ε(r_S(η) y ⊗ cup)`, since the
coarse classes pass the cup and the concatenation balances the two actions. -/
theorem cupRight_adjRight (S : List Bool) (η : G → ℂ) (y : G × strType q S → ℂ) :
    adjRight Fs sort ((Ks).strCarrier (S ++ padded [])) η *ᵥ cupRight Ks sort S y =
      cupRight Ks sort S (adjRight Fs sort ((Ks).strCarrier S) η *ᵥ y) := by
  have hv : ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier (padded [])) η) *ᵥ (fun p => y p.1 * hostUnitCup Fs q sort p.2) =
      ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        adjLeft (Y := strType q (padded [])) Fs sort η) *ᵥ (fun p => y p.1 * hostUnitCup Fs q sort p.2) := by
    rw [kron_mulVec_prodVec, kron_mulVec_prodVec, adjRight_unitCup, adjLeft_unitCup]
  rw [cupRight, Matrix.mulVec_mulVec, ← strConcat_adjRight, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec,
    strConcat_balance, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec, cupRight]

/-- **`ȷ(𝟙)` is the unit of the host**: the fine classes of a side add up to the identity of the leg, so
`ȷ` sends the vector `𝟙` of the letter to the cup of `V Vᵛ` cut by the place. -/
theorem jmath_mulVec_ones (had : (core D.presentation).IsHadamard) (positive : 0 < q) (l : FineLetter) :
    jmath M d sort pc l *ᵥ (fun _ => 1) = hostUnit M sort pc := by
  rw [jmath, ← Matrix.mulVec_mulVec, hostUnit]
  congr 1
  funext z
  obtain ⟨g, x, y, u⟩ := z
  have hs := congrFun (congrFun (classDiag_sum M d had positive l.1) x) y
  rw [Matrix.sum_apply] at hs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, jmathVec, CodeFamily.frameUnit, one_mul]
  rw [hs, Matrix.one_apply]
  rfl

/-- **The inner part of the readout of a letter on `c ⊗ 𝟙`**: `ε (1_H ⊗ ȷ)(c ⊗ 𝟙) = ε (r(p_c) c ⊗ cup)`. -/
theorem letterInner_mulVec (had : (core D.presentation).IsHadamard) (positive : 0 < q)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (l : FineLetter) (c : G × strType q [false] → ℂ) :
    (strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) *ᵥ
      (fun p => c p.1) =
      cupRight Ks sort [false] (adjRight Fs sort ((Ks).strCarrier [false]) pc *ᵥ c) := by
  have h1 : ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l) *ᵥ
      (fun p => c p.1) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        adjLeft (Y := strType q (padded [])) Fs sort pc) *ᵥ (fun p => c p.1 * hostUnitCup Fs q sort p.2) := by
    have e := kron_mulVec_prodVec (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
      (jmath M d sort pc l) c (fun _ => (1 : ℂ))
    simp only [mul_one] at e
    rw [e, kron_mulVec_prodVec, Matrix.one_mulVec, jmath_mulVec_ones M d sort pc had positive,
      adjLeft_unitCup, hostUnit_eq M sort pc hp]
    funext p
    ring
  rw [← Matrix.mulVec_mulVec, h1, cupRight]
  change strConcat Ks sort [false] (padded []) *ᵥ _ = _
  rw [Matrix.mulVec_mulVec, strConcat_balance, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec]

/-- **The outer concatenation on an inserted cup**: `ε_{Vᵛ V Vᵛ, V}` applied to `ε(y_m ⊗ cup) ⊗ e_m` is the
cup inserted in the middle of `ε_{Vᵛ, V}(y)`. -/
theorem outerConcat_cupRight_apply (y : G × strType q [true] → G × strType q [false] → ℂ) (g : G)
    (a b c e : Fin q) :
    (strConcatTo Ks sort [false, true, false] [true] realString rfl *ᵥ
        fun p : (G × strType q [false, true, false]) × (G × strType q [true]) => cupRight Ks sort [false] (y p.2) p.1)
      (g, (a, (b, (c, (e, ()))))) =
      (if b = c then 1 else 0) * (strConcat Ks sort [false] [true] *ᵥ fun p => y p.2 p.1) (g, (a, (e, ()))) := by
  have h0 := strConcat_mulVec_apply Ks sort [false, true, false] [true]
    (fun p : (G × strType q [false, true, false]) × (G × strType q [true]) => cupRight Ks sort [false] (y p.2) p.1)
    g (a, (b, (c, (e, ()))))
  have h1 := strConcat_mulVec_apply Ks sort [false] [true] (fun p => y p.2 p.1) g (a, (e, ()))
  change (strConcat Ks sort [false, true, false] [true] *ᵥ _) _ = _
  rw [h0, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have h2 := cupRight_adjRight M sort [false] (Pi.single a' (1 : ℂ)) (y (a', (e, ())))
  have h3 : (adjRight Fs sort ((Ks).strCarrier [false, true, false]) (Pi.single a' (1 : ℂ)) *ᵥ
      fun r => cupRight Ks sort [false] (y (a', (strAppendEquiv [false, true, false] [true] (a, (b, (c, (e, ()))))).2)) r)
      (g, (strAppendEquiv [false, true, false] [true] (a, (b, (c, (e, ()))))).1) =
      cupRight Ks sort [false] (adjRight Fs sort ((Ks).strCarrier [false]) (Pi.single a' (1 : ℂ)) *ᵥ y (a', (e, ())))
        (g, (a, (b, (c, ())))) := by
    rw [← h2]
    rfl
  rw [h3]
  erw [cupRight_apply]
  rw [mul_comm]
  rfl

/-- **The cut of the cap by the concatenation**: `ε_{Vᵛ,V} (r(p_c) ⊗ 1) Ω = r_1(p_c) cup`. -/
theorem concat_capVec (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc) :
    strConcat Ks sort [false] [true] *ᵥ ((adjRight Fs sort ((Ks).strCarrier [false]) pc ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ capVec M sort pc) =
      junctionAction Ks sort [false] [true] pc *ᵥ (cupMap Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort) := by
  have hQh' : (adjRight Fs sort ((Ks).strCarrier [false]) pc)ᴴ = adjRight Fs sort ((Ks).strCarrier [false]) pc := hQh
  have hPh' : (adjLeft (Y := strType q [true]) Fs sort pc)ᴴ = adjLeft (Y := strType q [true]) Fs sort pc := hPh
  have hQQ : adjRight Fs sort ((Ks).strCarrier [false]) pc * adjRight Fs sort ((Ks).strCarrier [false]) pc =
      adjRight Fs sort ((Ks).strCarrier [false]) pc := by rw [← adjRight_mul, hp]
  have hcap : capVec M sort pc = (adjRight Fs sort ((Ks).strCarrier [false]) pc ⊗ₖ
      adjLeft (Y := strType q [true]) Fs sort pc) *ᵥ ((strConcat Ks sort [false] [true])ᴴ *ᵥ
        (cupMap Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort)) := by
    rw [capVec, legCap, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker]
    erw [hQh', hPh']
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hco : strConcat Ks sort [false] [true] * (strConcat Ks sort [false] [true])ᴴ = 1 :=
    strConcatTo_coisometry Ks sort [false] [true] _ rfl
  have e1 : (adjRight Fs sort ((Ks).strCarrier [false]) pc ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
      (adjRight Fs sort ((Ks).strCarrier [false]) pc ⊗ₖ adjLeft (Y := strType q [true]) Fs sort pc) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ adjLeft (Y := strType q [true]) Fs sort pc) *
        (adjRight Fs sort ((Ks).strCarrier [false]) pc ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hQQ]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [hcap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc (strConcat Ks sort [false] [true]), e1, ← Matrix.mul_assoc, strConcat_balance,
    Matrix.mul_assoc (strConcat Ks sort [false] [true]), ← Matrix.mul_kronecker_mul, hQQ, Matrix.mul_one,
    ← strConcat_junction [false] [true] pc hc, Matrix.mul_assoc, hco, Matrix.mul_one]

/-- The vector `e_x` of the leg `Vᵛ`, beside the unit of the list algebra. -/
def legPoint (x : Fin q) : G × strType q [false] → ℂ := fun p => if p.2.1 = x then 1 else 0

/-- **The cut of the cup at the junction**, in coordinates: `(r_1(p_c) cup)(g, a, e) = (r(p_c) e_e)(g, a)`. -/
theorem junction_cup_apply (g : G) (a e : Fin q) :
    (junctionAction Ks sort [false] [true] pc *ᵥ (cupMap Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort))
      (g, (a, (e, ()))) = (adjRight Fs sort ((Ks).strCarrier [false]) pc *ᵥ legPoint M sort e) (g, (a, ())) := by
  erw [junctionAction_mulVec_apply]
  congr 1
  funext x
  obtain ⟨g', a', u⟩ := x
  simp only [cupMap, insertVec, legCupVec, legPoint, Matrix.mulVec, dotProduct, Matrix.of_apply,
    CodeFamily.frameUnit, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- **The realised unit in coordinates**: `𝗎_c(g, a, b, c, e) = [b = c] (r(p_c) e_e)(g, a)`. -/
theorem realUnit_mulVec_apply (hp : (shoreFamily M).frameProd sort pc pc = pc) (g : G) (a b c e : Fin q) :
    (realUnit Ks sort pc *ᵥ (shoreFamily M).frameUnit sort) (g, (a, (b, (c, (e, ()))))) =
      (if b = c then 1 else 0) * (adjRight Fs sort ((Ks).strCarrier [false]) pc *ᵥ legPoint M sort e) (g, (a, ())) := by
  set r := adjRight Fs sort ((Ks).strCarrier [false]) pc with hr
  have hrr : r * r = r := by rw [hr, ← adjRight_mul, hp]
  -- the nested cup is the cup inserted inside the cup
  have hn : ∀ (x : G × strType q [false, true, false]) (e' : Fin q),
      (nestedCup Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort)
        ((strSplit sort [false, true, false] [true]).symm (x, (e', ()))) =
      cupRight Ks sort [false] (legPoint M sort e') x := by
    intro x e'
    obtain ⟨g', a', b', c', u⟩ := x
    erw [cupRight_apply]
    simp only [nestedCup, insertVec, nestedCupVec, legPoint, Matrix.mulVec, dotProduct, Matrix.of_apply,
      CodeFamily.frameUnit, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (if a' = e' ∧ b' = c' then (1 : ℂ) else 0) = (if a' = e' then 1 else 0) * (if b' = c' then 1 else 0)
    by_cases h1 : a' = e' <;> by_cases h2 : b' = c' <;> simp [h1, h2]
  have h3 : ∀ (x : G × strType q [false, true, false]) (e' : Fin q),
      (junctionAt Ks sort [false, true, false] [true] (T := realString) rfl pc *ᵥ
          (nestedCup Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort))
        ((strSplit sort [false, true, false] [true]).symm (x, (e', ()))) =
      cupRight Ks sort [false] (r *ᵥ legPoint M sort e') x := by
    intro x e'
    obtain ⟨g', a', b', c', u⟩ := x
    change (junctionAction Ks sort [false, true, false] [true] pc *ᵥ _) (g', (a', (b', (c', (e', ()))))) = _
    erw [junctionAction_mulVec_apply]
    have e1 : (fun x => (nestedCup Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort)
        ((strSplit sort [false, true, false] [true]).symm
          (x, (strAppendEquiv [false, true, false] [true] (a', (b', (c', (e', ()))))).2))) =
        cupRight Ks sort [false] (legPoint M sort e') := by
      funext x; exact hn x e'
    rw [e1, ← cupRight_adjRight]
    rfl
  rw [realUnit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (junctionAction Ks sort [false] [true, false, true] pc *ᵥ _) (g, (a, (b, (c, (e, ()))))) = _
  erw [junctionAction_mulVec_apply]
  have e2 : (fun x : G × strType q [false] =>
      (junctionAt Ks sort [false, true, false] [true] (T := realString) rfl pc *ᵥ
          (nestedCup Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort))
        ((strSplit sort [false] [true, false, true]).symm (x, (strAppendEquiv [false] [true, false, true] (a, (b, (c, (e, ()))))).2))) =
      fun x => (if b = c then 1 else 0) * (r *ᵥ legPoint M sort e) x := by
    funext x
    obtain ⟨g', a', u⟩ := x
    have := h3 (g', (a', (b, (c, ())))) e
    refine this.trans ?_
    erw [cupRight_apply]
    rw [mul_comm]
    rfl
  rw [e2]
  have e3 : (fun x : G × strType q [false] => (if b = c then (1 : ℂ) else 0) * (r *ᵥ legPoint M sort e) x) =
      (if b = c then (1 : ℂ) else 0) • (r *ᵥ legPoint M sort e) := by
    funext x; rfl
  rw [e3, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hrr]
  rfl

/-- **Lemma 15.46, the readout of a letter on the lifted unit**: the readout `J = ε (1_H ⊗ ȷ ⊗ 1_M)` carries
`𝟙 ⊗ Ω`, the vector `𝟙` of the letter inserted between the legs of `Ω = ev^*(𝟙)`, to the realised unit
`𝗎_c`. -/
theorem letterReadout_unit (had : (core D.presentation).IsHadamard) (positive : 0 < q)
    (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc) (l : FineLetter) :
    letterReadout M d sort pc l *ᵥ (fun a => capVec M sort pc (a.1, a.2.2)) =
      realUnit Ks sort pc *ᵥ (shoreFamily M).frameUnit sort := by
  set r := adjRight Fs sort ((Ks).strCarrier [false]) pc with hr
  set y : G × strType q [true] → G × strType q [false] → ℂ :=
    fun m => r *ᵥ fun h => capVec M sort pc (h, m) with hy
  have hv : (fun a : (G × strType q [false]) × (fineWire d l.1 × (G × strType q [true])) =>
      capVec M sort pc (a.1, a.2.2)) ∘
        (Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true])).symm.symm =
      (fun b : ((G × strType q [false]) × fineWire d l.1) × (G × strType q [true]) => capVec M sort pc (b.1.1, b.2)) := by
    funext b; rfl
  rw [letterReadout, Matrix.submatrix_mulVec_equiv, hv, Function.comp_id, ← Matrix.mulVec_mulVec]
  have hin : ((strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ
      (fun b : ((G × strType q [false]) × fineWire d l.1) × (G × strType q [true]) => capVec M sort pc (b.1.1, b.2)) =
      fun p => cupRight Ks sort [false] (y p.2) p.1 := by
    funext p
    obtain ⟨z, m⟩ := p
    rw [kron_one_mulVec_apply]
    exact congrFun (letterInner_mulVec M d sort pc had positive hp l (fun h => capVec M sort pc (h, m))) z
  rw [hin]
  funext t
  obtain ⟨g, a, b, c, e, ⟨⟩⟩ := t
  erw [outerConcat_cupRight_apply, realUnit_mulVec_apply M sort pc hp]
  congr 1
  have hY : (fun p : (G × strType q [false]) × (G × strType q [true]) => y p.2 p.1) =
      (r ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ capVec M sort pc := by
    funext p
    obtain ⟨h, m⟩ := p
    rw [kron_one_mulVec_apply]
  rw [hY, concat_capVec M sort pc hp hc hQh hPh, junction_cup_apply]

end Shores

end SymPlGH.Paper.Section15Steps

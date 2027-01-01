module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadout
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws
public import SymPlGH.Paper.Section15StepsStringsAppend
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsLetterUnit
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: the readout of a letter on the lifted unit (Lemma 15.46), for charts with either leg

The declarations of `Section15StepsLiftsLetterUnit` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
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


section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left) (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (L : LegPlaceLaws K sort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => K

variable {pc} in
include L in
/-- **The inserted cup carries the right action**: `r_{S V Vᵛ}(η) ε(y ⊗ cup) = ε(r_S(η) y ⊗ cup)`, since the
coarse classes pass the cup and the concatenation balances the two actions. -/
theorem cupRight_adjRightGen (S : List Bool) (η : G → ℂ) (y : G × strType q S → ℂ) :
    adjRight Fs sort ((Ks).strCarrier (S ++ padded [])) η *ᵥ cupRight Ks sort S y =
      cupRight Ks sort S (adjRight Fs sort ((Ks).strCarrier S) η *ᵥ y) := by
  have hv : ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        adjRight Fs sort ((Ks).strCarrier (padded [])) η) *ᵥ (fun p => y p.1 * hostUnitCup Fs q sort p.2) =
      ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        adjLeft (Y := strType q (padded [])) Fs sort η) *ᵥ (fun p => y p.1 * hostUnitCup Fs q sort p.2) := by
    rw [kron_mulVec_prodVec, kron_mulVec_prodVec, adjRight_unitCupGen (K := K) (L := L), adjLeft_unitCup]
  rw [cupRight, Matrix.mulVec_mulVec, ← strConcat_adjRight, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec,
    strConcat_balance, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec, cupRight]

/-- **`ȷ(𝟙)` is the unit of the host**: the fine classes of a side add up to the identity of the leg, so
`ȷ` sends the vector `𝟙` of the letter to the cup of `V Vᵛ` cut by the place. -/
theorem jmath_mulVec_onesGen (hjl : ∀ (b : Bool) (w : strType q [true, false]), ∑ φ, jl b w φ = if w.1 = w.2.1 then 1 else 0) (l : FineLetter) :
    jmathGen (K := K) (jl := jl) M d sort pc l *ᵥ (fun _ => 1) = hostUnitGen (K := K) M sort pc := by
  rw [jmathGen, ← Matrix.mulVec_mulVec, hostUnitGen]
  congr 1
  funext z
  obtain ⟨g, x, y, u⟩ := z
  have hs := hjl l.1 (x, y, u)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, CodeFamily.frameUnit, one_mul]
  rw [hs]
  rfl

include L in
/-- **The inner part of the readout of a letter on `c ⊗ 𝟙`**: `ε (1_H ⊗ ȷ)(c ⊗ 𝟙) = ε (r(p_c) c ⊗ cup)`. -/
theorem letterInner_mulVecGen (hjl : ∀ (b : Bool) (w : strType q [true, false]), ∑ φ, jl b w φ = if w.1 = w.2.1 then 1 else 0)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (l : FineLetter) (c : G × strType q [false] → ℂ) :
    (strConcatTo K sort [false] [true, false] [false, true, false] rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l)) *ᵥ
      (fun p => c p.1) =
      cupRight Ks sort [false] (adjRight Fs sort ((Ks).strCarrier [false]) pc *ᵥ c) := by
  have h1 : ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l) *ᵥ
      (fun p => c p.1) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        adjLeft (Y := strType q (padded [])) Fs sort pc) *ᵥ (fun p => c p.1 * hostUnitCup Fs q sort p.2) := by
    have e := kron_mulVec_prodVec (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
      (jmathGen (K := K) (jl := jl) M d sort pc l) c (fun _ => (1 : ℂ))
    simp only [mul_one] at e
    rw [e, kron_mulVec_prodVec, Matrix.one_mulVec, jmath_mulVec_onesGen (K := K) (jl := jl) M d sort pc hjl,
      adjLeft_unitCup, hostUnit_eqGen (K := K) (L := L) M sort pc hp]
    funext p
    ring
  rw [← Matrix.mulVec_mulVec, h1, cupRight]
  change strConcat Ks sort [false] (padded []) *ᵥ _ = _
  rw [Matrix.mulVec_mulVec, strConcat_balance, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec]

variable {pc} in
include L in
/-- **The outer concatenation on an inserted cup**: `ε_{Vᵛ V Vᵛ, V}` applied to `ε(y_m ⊗ cup) ⊗ e_m` is the
cup inserted in the middle of `ε_{Vᵛ, V}(y)`. -/
theorem outerConcat_cupRight_applyGen (y : G × strType q [true] → G × strType q [false] → ℂ) (g : G)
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
  have h2 := cupRight_adjRightGen (K := K) (L := L) M sort [false] (Pi.single a' (1 : ℂ)) (y (a', (e, ())))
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
theorem concat_capVecGen (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (hQh : (legHs K sort pc)ᴴ = legHs K sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc) :
    strConcat Ks sort [false] [true] *ᵥ ((adjRight Fs sort ((Ks).strCarrier [false]) pc ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ capVecGen (K := K) M sort pc) =
      junctionAction Ks sort [false] [true] pc *ᵥ (cupMap Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort) := by
  have hQh' : (adjRight Fs sort ((Ks).strCarrier [false]) pc)ᴴ = adjRight Fs sort ((Ks).strCarrier [false]) pc := hQh
  have hPh' : (adjLeft (Y := strType q [true]) Fs sort pc)ᴴ = adjLeft (Y := strType q [true]) Fs sort pc := hPh
  have hQQ : adjRight Fs sort ((Ks).strCarrier [false]) pc * adjRight Fs sort ((Ks).strCarrier [false]) pc =
      adjRight Fs sort ((Ks).strCarrier [false]) pc := by rw [← adjRight_mul, hp]
  have hcap : capVecGen (K := K) M sort pc = (adjRight Fs sort ((Ks).strCarrier [false]) pc ⊗ₖ
      adjLeft (Y := strType q [true]) Fs sort pc) *ᵥ ((strConcat Ks sort [false] [true])ᴴ *ᵥ
        (cupMap Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort)) := by
    rw [capVecGen, legCap, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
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

/-- **The cut of the cup at the junction**, in coordinates: `(r_1(p_c) cup)(g, a, e) = (r(p_c) e_e)(g, a)`. -/
theorem junction_cup_applyGen (g : G) (a e : Fin q) :
    (junctionAction Ks sort [false] [true] pc *ᵥ (cupMap Fs (q := q) sort *ᵥ (shoreFamily M).frameUnit sort))
      (g, (a, (e, ()))) = (adjRight Fs sort ((Ks).strCarrier [false]) pc *ᵥ legPoint M sort e) (g, (a, ())) := by
  erw [junctionAction_mulVec_apply]
  congr 1
  funext x
  obtain ⟨g', a', u⟩ := x
  simp only [cupMap, insertVec, legCupVec, legPoint, Matrix.mulVec, dotProduct, Matrix.of_apply,
    CodeFamily.frameUnit, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

include L in
/-- **The realised unit in coordinates**: `𝗎_c(g, a, b, c, e) = [b = c] (r(p_c) e_e)(g, a)`. -/
theorem realUnit_mulVec_applyGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (g : G) (a b c e : Fin q) :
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
    rw [e1, ← cupRight_adjRightGen (K := K) (L := L)]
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

include L in
/-- **Lemma 15.46, the readout of a letter on the lifted unit**: the readout `J = ε (1_H ⊗ ȷ ⊗ 1_M)` carries
`𝟙 ⊗ Ω`, the vector `𝟙` of the letter inserted between the legs of `Ω = ev^*(𝟙)`, to the realised unit
`𝗎_c`. -/
theorem letterReadout_unitGen (hjl : ∀ (b : Bool) (w : strType q [true, false]), ∑ φ, jl b w φ = if w.1 = w.2.1 then 1 else 0)
    (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hc : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (hQh : (legHs K sort pc)ᴴ = legHs K sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc) (l : FineLetter) :
    letterReadoutGen (K := K) (jl := jl) M d sort pc l *ᵥ (fun a => capVecGen (K := K) M sort pc (a.1, a.2.2)) =
      realUnit Ks sort pc *ᵥ (shoreFamily M).frameUnit sort := by
  set r := adjRight Fs sort ((Ks).strCarrier [false]) pc with hr
  set y : G × strType q [true] → G × strType q [false] → ℂ :=
    fun m => r *ᵥ fun h => capVecGen (K := K) M sort pc (h, m) with hy
  have hv : (fun a : (G × strType q [false]) × (fineWire d l.1 × (G × strType q [true])) =>
      capVecGen (K := K) M sort pc (a.1, a.2.2)) ∘
        (Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true])).symm.symm =
      (fun b : ((G × strType q [false]) × fineWire d l.1) × (G × strType q [true]) => capVecGen (K := K) M sort pc (b.1.1, b.2)) := by
    funext b; rfl
  rw [letterReadoutGen, Matrix.submatrix_mulVec_equiv, hv, Function.comp_id, ← Matrix.mulVec_mulVec]
  have hin : ((strConcatTo K sort [false] [true, false] [false, true, false] rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen (K := K) (jl := jl) M d sort pc l)) ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ
      (fun b : ((G × strType q [false]) × fineWire d l.1) × (G × strType q [true]) => capVecGen (K := K) M sort pc (b.1.1, b.2)) =
      fun p => cupRight Ks sort [false] (y p.2) p.1 := by
    funext p
    obtain ⟨z, m⟩ := p
    rw [kron_one_mulVec_apply]
    exact congrFun (letterInner_mulVecGen (K := K) (L := L) (jl := jl) M d sort pc hjl hp l (fun h => capVecGen (K := K) M sort pc (h, m))) z
  rw [hin]
  funext t
  obtain ⟨g, a, b, c, e, ⟨⟩⟩ := t
  erw [outerConcat_cupRight_applyGen (K := K) (L := L), realUnit_mulVec_applyGen (K := K) (L := L) M sort pc hp]
  congr 1
  have hY : (fun p : (G × strType q [false]) × (G × strType q [true]) => y p.2 p.1) =
      (r ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ capVecGen (K := K) M sort pc := by
    funext p
    obtain ⟨h, m⟩ := p
    rw [kron_one_mulVec_apply]
  rw [hY, concat_capVecGen (K := K) M sort pc hp hc hQh hPh, junction_cup_applyGen (K := K)]

end Shores

end SymPlGH.Paper.Section15Steps

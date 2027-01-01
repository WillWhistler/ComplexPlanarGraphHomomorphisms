module

public import SymPlGH.Paper.Section15StepsLiftsMorita
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsLiftsPadGram
public import SymPlGH.Paper.Section15StepsLiftsCups

/-!
# Section 15.11, Lemma 15.43(i): the unit of the host

The unit `u_E` of the host `E = (V Vᵛ)^c` is a unit for the product `m_E` of the host on both sides:
`m_E (u_E ⊗ w) = E w` and `m_E (w ⊗ u_E) = E w` (`hostMul_unit_left`, `hostMul_unit_right`).

The proof: the cup of `V Vᵛ` beside the unit of the list algebra (`hostUnitCup`) is carried by the two
actions alike (the coarse classes pass the cup, `adjRight_unitCup`), so `u_E = l(p_c) 𝟙 = r(p_c) 𝟙`
(`hostUnit_eq`); the concatenation balances the two actions, so the place moves to the other factor;
the concatenation with the cup inserts the cup (`strConcat_unitCup_left`, `strConcat_unitCup_right`),
and the cap of the leg on the two middle letters removes it (the zigzag, `hostCapMid_mulVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Vectors

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- A Kronecker product of matrices applied to a product vector. -/
theorem kron_mulVec_prodVec (P : Matrix A C ℂ) (Q : Matrix B D ℂ) (x : C → ℂ) (y : D → ℂ) :
    (P ⊗ₖ Q) *ᵥ (fun p => x p.1 * y p.2) = fun p => (P *ᵥ x) p.1 * (Q *ᵥ y) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Vectors

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- A sum over the empty string. -/
theorem sum_strNil {q : ℕ} (f : strType q [] → ℂ) : ∑ t, f t = f () := by
  exact Fintype.sum_eq_single () fun b hb => absurd rfl hb

variable (F q) in
/-- **The cup of `V Vᵛ` beside the unit of the list algebra**: `𝟙 ⊗ ∑ₓ eₓ ⊗ ēₓ`. -/
def hostUnitCup : F.Tup sort × strType q (padded []) → ℂ := fun p => if p.2.1 = p.2.2.1 then 1 else 0

/-- On the empty string the right action of `η` carries the unit to `η`. -/
theorem adjRight_nil_ones (η : F.Tup sort → ℂ) :
    adjRight F sort (K.strCarrier []) η *ᵥ (fun _ => 1) = fun p => η p.1 := by
  have hP : ∀ (u : strType q []) (b s : F.Tup sort) (u' : strType q []),
      F.framePassage (K.strCarrier []) sort (u, b) (s, u') = if b = s then 1 else 0 := by
    intro u b s u'
    change cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (sort i)) b s u u' = _
    rw [cableBlocks_unitC]
    split_ifs
    · rfl
    · rfl
  funext p
  obtain ⟨g, u⟩ := p
  simp only [Matrix.mulVec, dotProduct, adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, hP,
    Fintype.sum_prod_type, mul_one, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hu : ∀ f : strType q [] → ℂ, ∑ t : strType q [], f t = f () := fun f => sum_strNil f
  rw [Finset.sum_congr rfl fun g' _ => hu _]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_unit_mul sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable (q) in
/-- The cup map `1 ↦ ∑ₓ eₓ ⊗ ēₓ` of `V Vᵛ`. -/
def hostCupMap : Matrix (strType q (padded [])) (strType q []) ℂ := (legCapVec q)ᴴ

theorem cupT_apply (t : strType q (padded [])) (u : strType q []) :
    hostCupMap q t u = if t.1 = t.2.1 then 1 else 0 := by
  show star (if t.1 = t.2.1 then (1 : ℂ) else 0) = _
  split_ifs <;> simp

/-- The cup beside the unit is the cup map applied to the unit. -/
theorem unitCup_eq_mulVec :
    hostUnitCup F q sort = ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ hostCupMap q) *ᵥ
      (fun _ : F.Tup sort × strType q [] => 1) := by
  funext p
  obtain ⟨g, t⟩ := p
  simp only [hostUnitCup, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupT_apply, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, sum_strNil]

/-- The left action of `η` on the cup beside the unit. -/
theorem adjLeft_unitCup (η : F.Tup sort → ℂ) :
    adjLeft (Y := strType q (padded [])) F sort η *ᵥ hostUnitCup F q sort = fun p => η p.1 * hostUnitCup F q sort p := by
  funext p
  obtain ⟨g, t⟩ := p
  simp only [Matrix.mulVec, dotProduct, adjLeft, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have hc : ∀ g' : F.Tup sort, hostUnitCup F q sort (g', t) = hostUnitCup F q sort (g, t) := fun _ => rfl
  simp only [hc, ← Finset.sum_mul, listLeft_rowSum]

/-- **The concatenation in coordinates**: `(ε v)(g, t t') = ∑ₐ (r(eₐ) v(·, a t'))(g, t)`. -/
theorem strConcat_mulVec_apply (S S' : List Bool) (v : (F.Tup sort × strType q S) × (F.Tup sort × strType q S') → ℂ)
    (g : F.Tup sort) (t : strType q (S ++ S')) :
    (strConcat K sort S S' *ᵥ v) (g, t) =
      ∑ a : F.Tup sort, ((adjRight F sort (K.strCarrier S) (Pi.single a (1 : ℂ) : F.Tup sort → ℂ) *ᵥ
        fun r : F.Tup sort × strType q S => v (r, (a, (strAppendEquiv S S' t).2)))
        (g, (strAppendEquiv S S' t).1) : ℂ) := by
  rw [strConcat_eq_submatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, concatSplit_apply, Fintype.sum_prod_type]
  have hsplit : strSplit sort S S' (g, t) = ((g, (strAppendEquiv S S' t).1), (strAppendEquiv S S' t).2) := rfl
  simp only [hsplit, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "rP" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) (padded []))
local notation "lProgram" => adjLeft (Y := strType q (padded [])) (shoreFamily M) sort
local notation "εE" => strConcatTo (shoreKindCharts M) sort (padded []) (padded []) [true, false, true, false] rfl

/-- **The coarse classes pass the cup**: the right action of `η` on the cup beside the unit is its
left action, `η ⊗ ∑ₓ eₓ ⊗ ēₓ`. -/
theorem adjRight_unitCup (η : Gs → ℂ) :
    rP η *ᵥ hostUnitCup (shoreFamily M) q sort = fun p => η p.1 * hostUnitCup (shoreFamily M) q sort p := by
  have hf : Carrier.Hom ((shoreKindCharts M).strCarrier []) ((shoreKindCharts M).strCarrier (padded [])) (hostCupMap q) :=
    (legCap'_hom M).adjoint
  have hc := adjRight_carrierHom sort ((shoreKindCharts M).strCarrier [])
    ((shoreKindCharts M).strCarrier (padded [])) (hostCupMap q) hf η
  have hv := congrArg (fun A => A *ᵥ (fun _ : Gs × strType q [] => (1 : ℂ))) hc
  simp only at hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjRight_nil_ones] at hv
  rw [unitCup_eq_mulVec, ← hv]
  funext p
  obtain ⟨g, t⟩ := p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupT_apply, ite_mul, one_mul, mul_one, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, sum_strNil]
  split_ifs <;> simp

/-- **The unit of the host is the place on the cup**: `u_E = l(p_c) 𝟙 = r(p_c) 𝟙`, for an
idempotent place. -/
theorem hostUnit_eq (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    hostUnit M sort pc = fun p => pc p.1 * hostUnitCup (shoreFamily M) q sort p := by
  have hc : (fun a : Eh => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then (1 : ℂ) else 0) =
      hostUnitCup (shoreFamily M) q sort := rfl
  have hl := adjLeft_unitCup (F := shoreFamily M) (q := q) sort pc
  rw [hostUnit, hc, returning, returnProj, ← Matrix.mulVec_mulVec, adjRight_unitCup, ← hl,
    Matrix.mulVec_mulVec, ← adjLeft_mul, hp]

theorem hostUnit_eq_left (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    hostUnit M sort pc = lProgram pc *ᵥ hostUnitCup (shoreFamily M) q sort := by
  rw [hostUnit_eq M sort pc hp, adjLeft_unitCup]

theorem hostUnit_eq_right (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    hostUnit M sort pc = rP pc *ᵥ hostUnitCup (shoreFamily M) q sort := by
  rw [hostUnit_eq M sort pc hp, adjRight_unitCup]

/-- **The cap of the leg on the two middle letters**, in coordinates. -/
theorem hostCapMid_mulVec (z : Gs × strType q [true, false, true, false] → ℂ) (g : Gs)
    (t : strType q (padded [])) :
    (hostCapMid M sort *ᵥ z) (g, t) = ∑ b : Fin q, z (g, (t.1, (b, (b, (t.2.1, ()))))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h0 : ∀ g' (y : strType q [true, false, true, false]), g' ≠ g → hostCapMid M sort (g, t) (g', y) = 0 := by
    intro g' y h
    simp only [hostCapMid, Matrix.of_apply]
    rw [if_neg]
    intro hh
    exact h hh.1.symm
  rw [Finset.sum_eq_single g (fun g' _ hg' => Finset.sum_eq_zero fun b _ => by rw [h0 g' b hg', zero_mul])
    (by simp)]
  have hcm : ∀ (a b c d : Fin q), hostCapMid M sort (g, t) (g, (a, (b, (c, (d, ()))))) =
      if t.1 = a ∧ t.2.1 = d ∧ b = c then 1 else 0 := by
    intro a b c d
    simp only [hostCapMid, Matrix.of_apply, true_and]
    rfl
  rw [sum_strCons]
  simp only [sum_strCons, sum_strNil]
  simp only [hcm]
  rw [Finset.sum_eq_single t.1 (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun d _ => by rw [if_neg (fun hh => ha hh.1.symm), zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun d _ => by
    rw [if_neg (fun hh => hc hh.2.2.symm), zero_mul]) (by simp)]
  rw [Finset.sum_eq_single t.2.1 (fun d _ hd => by rw [if_neg (fun hh => hd hh.2.1.symm), zero_mul]) (by simp)]
  rw [if_pos ⟨rfl, rfl, rfl⟩, one_mul]

/-- **The concatenation with the cup on the left inserts the cup.** -/
theorem strConcat_unitCup_left (y : Eh → ℂ) (g : Gs) (a b c d : Fin q) :
    (εE *ᵥ fun p => hostUnitCup (shoreFamily M) q sort p.1 * y p.2) (g, (a, (b, (c, (d, ()))))) =
      (if a = b then 1 else 0) * y (g, (c, (d, ()))) := by
  have h0 := strConcat_mulVec_apply (shoreKindCharts M) sort (padded []) (padded [])
    (fun p => hostUnitCup (shoreFamily M) q sort p.1 * y p.2) g (a, (b, (c, (d, ()))))
  refine h0.trans ?_
  have h : ∀ a' : Gs,
      (rP (Pi.single a' (1 : ℂ) : Gs → ℂ) *ᵥ fun r => hostUnitCup (shoreFamily M) q sort r * y (a', (c, (d, ()))))
        (g, (a, (b, ()))) = (Pi.single a' (1 : ℂ) : Gs → ℂ) g * (if a = b then 1 else 0) * y (a', (c, (d, ()))) := by
    intro a'
    have e : (fun r => hostUnitCup (shoreFamily M) q sort r * y (a', (c, (d, ())))) =
        y (a', (c, (d, ()))) • hostUnitCup (shoreFamily M) q sort := by
      funext r
      show hostUnitCup (shoreFamily M) q sort r * y (a', (c, (d, ()))) = y (a', (c, (d, ()))) * hostUnitCup (shoreFamily M) q sort r
      ring
    rw [e, Matrix.mulVec_smul, adjRight_unitCup]
    simp only [Pi.smul_apply, smul_eq_mul, hostUnitCup]
    ring
  exact (Finset.sum_congr rfl fun a' _ => h a').trans (by
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true])

/-- **The concatenation with the cup on the right inserts the cup.** -/
theorem strConcat_unitCup_right (y : Eh → ℂ) (g : Gs) (a b c d : Fin q) :
    (εE *ᵥ fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) (g, (a, (b, (c, (d, ()))))) =
      y (g, (a, (b, ()))) * (if c = d then 1 else 0) := by
  have h0 := strConcat_mulVec_apply (shoreKindCharts M) sort (padded []) (padded [])
    (fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) g (a, (b, (c, (d, ()))))
  refine h0.trans ?_
  have hr := isRightActionOf_adjRight (Y := strType q (padded [])) (sort := sort)
    ((shoreKindCharts M).strCarrier (padded []))
  have e : ∀ a' : Gs, (fun r => y r * hostUnitCup (shoreFamily M) q sort (a', (c, (d, ())))) =
      (if c = d then (1 : ℂ) else 0) • y := by
    intro a'; funext r
    show y r * (if c = d then 1 else 0) = (if c = d then (1 : ℂ) else 0) * y r
    ring
  have hs : ∑ a' : Gs, (rP (Pi.single a' (1 : ℂ) : Gs → ℂ) *ᵥ y) = rP ((shoreFamily M).frameUnit sort) *ᵥ y := by
    rw [hr.expand ((shoreFamily M).frameUnit sort), Matrix.sum_mulVec]
    simp [CodeFamily.frameUnit]
  rw [hr.unit, Matrix.one_mulVec] at hs
  have hs' := congrFun hs (g, (a, (b, ())))
  rw [Finset.sum_apply] at hs'
  change ∑ a', (rP (Pi.single a' (1 : ℂ) : Gs → ℂ) *ᵥ
    fun r => y r * hostUnitCup (shoreFamily M) q sort (a', (c, (d, ())))) (g, (a, (b, ()))) = _
  simp only [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, hs', mul_comm]

/-- The host is idempotent. -/
theorem host_idem (hp : (shoreFamily M).frameProd sort pc pc = pc) : E * E = E :=
  returning_idem (shoreKindCharts M) sort pc (padded []) hp

theorem host_adjLeft (hp : (shoreFamily M).frameProd sort pc pc = pc) : lProgram pc * E = E := by
  rw [returning, returnProj, ← Matrix.mul_assoc, ← adjLeft_mul, hp]

theorem host_adjRight (hp : (shoreFamily M).frameProd sort pc pc = pc) : E * rP pc = E := by
  rw [returning, returnProj, Matrix.mul_assoc, ← adjRight_mul, hp]

/-- The concatenation onto `V Vᵛ V Vᵛ` balances the two actions. -/
theorem hostConcat_balance (η : Gs → ℂ) :
    εE * ((1 : Matrix Eh Eh ℂ) ⊗ₖ lProgram η) = εE * (rP η ⊗ₖ (1 : Matrix Eh Eh ℂ)) :=
  strConcat_balance (K := shoreKindCharts M) (sort := sort) (padded []) (padded []) η

/-- **The unit of the host is a left unit**: `m_E (u_E ⊗ w) = E w`. -/
theorem hostMul_unit_left (hp : (shoreFamily M).frameProd sort pc pc = pc) (w : Eh → ℂ) :
    hostMul M sort pc *ᵥ (fun p => hostUnit M sort pc p.1 * w p.2) = E *ᵥ w := by
  have hEu : E *ᵥ hostUnit M sort pc = hostUnit M sort pc := by
    rw [hostUnit, Matrix.mulVec_mulVec, host_idem M sort pc hp]
  have hbal : ∀ z : Eh → ℂ, εE *ᵥ (fun p => (rP pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.1 * z p.2) =
      εE *ᵥ (fun p => hostUnitCup (shoreFamily M) q sort p.1 * (lProgram pc *ᵥ z) p.2) := by
    intro z
    have h1 : (fun p : Eh × Eh => (rP pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.1 * z p.2) =
        (rP pc ⊗ₖ (1 : Matrix Eh Eh ℂ)) *ᵥ (fun p => hostUnitCup (shoreFamily M) q sort p.1 * z p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    have h2 : (fun p : Eh × Eh => hostUnitCup (shoreFamily M) q sort p.1 * (lProgram pc *ᵥ z) p.2) =
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ lProgram pc) *ᵥ (fun p => hostUnitCup (shoreFamily M) q sort p.1 * z p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hostConcat_balance]
  have hz : lProgram pc *ᵥ (E *ᵥ w) = E *ᵥ w := by rw [Matrix.mulVec_mulVec, host_adjLeft M sort pc hp]
  have hcap : ∀ y : Eh → ℂ, hostCapMid M sort *ᵥ (εE *ᵥ fun p => hostUnitCup (shoreFamily M) q sort p.1 * y p.2) = y := by
    intro y
    funext p
    obtain ⟨g, t⟩ := p
    rw [hostCapMid_mulVec]
    simp only [strConcat_unitCup_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl
  unfold hostMul
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, hEu,
    hostUnit_eq_right M sort pc hp, hbal, hz, hcap, Matrix.mulVec_mulVec, host_idem M sort pc hp]

/-- **The unit of the host is a right unit**: `m_E (w ⊗ u_E) = E w`. -/
theorem hostMul_unit_right (hp : (shoreFamily M).frameProd sort pc pc = pc) (z : Eh → ℂ) :
    hostMul M sort pc *ᵥ (fun p => z p.1 * hostUnit M sort pc p.2) = E *ᵥ z := by
  have hEu : E *ᵥ hostUnit M sort pc = hostUnit M sort pc := by
    rw [hostUnit, Matrix.mulVec_mulVec, host_idem M sort pc hp]
  have hbal : ∀ y : Eh → ℂ, εE *ᵥ (fun p => y p.1 * (lProgram pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.2) =
      εE *ᵥ (fun p => (rP pc *ᵥ y) p.1 * hostUnitCup (shoreFamily M) q sort p.2) := by
    intro y
    have h1 : (fun p : Eh × Eh => y p.1 * (lProgram pc *ᵥ hostUnitCup (shoreFamily M) q sort) p.2) =
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ lProgram pc) *ᵥ (fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    have h2 : (fun p : Eh × Eh => (rP pc *ᵥ y) p.1 * hostUnitCup (shoreFamily M) q sort p.2) =
        (rP pc ⊗ₖ (1 : Matrix Eh Eh ℂ)) *ᵥ (fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hostConcat_balance]
  have hcap : ∀ y : Eh → ℂ, hostCapMid M sort *ᵥ (εE *ᵥ fun p => y p.1 * hostUnitCup (shoreFamily M) q sort p.2) = y := by
    intro y
    funext p
    obtain ⟨g, t⟩ := p
    rw [hostCapMid_mulVec]
    simp only [strConcat_unitCup_right, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl
  unfold hostMul
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, hEu,
    hostUnit_eq_left M sort pc hp, hbal, hcap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    host_adjRight M sort pc hp, host_idem M sort pc hp]

end Shores

end SymPlGH.Paper.Section15Steps

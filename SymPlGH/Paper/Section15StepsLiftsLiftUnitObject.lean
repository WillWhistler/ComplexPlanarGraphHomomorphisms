module

public import SymPlGH.Paper.Section15StepsLiftsStringReadoutLifts
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsMoritaMaps
public import SymPlGH.Paper.Section15StepsLiftsMoritaClause
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15StepsShoreChartsBridge

/-!
# Section 15.11, Lemma 15.46: the realisation of a lift of the empty string

Let `Y` be a lift at the place of the empty string `∅` (the unit object, with the passages of the empty string),
`A` its encoding by the cap `E = ev` of the leg and `ρ = λ₀⁻¹ E A` the realisation read out by the normalised cap.
The host sandwich of `∅` is `E^* E`, and it is `A A^*`; so `A A^* = E^* E`, and `ρ` is unitary.

* `capLeft_cut_eq`: `(l(e_b) Q ⊗ 1) Ω = E^* e_b`; `capRight_cut_eq`: `Ω^* (1 ⊗ r(e_a) P)` read through `E`.
* `liftHostPass_nil_apply`, `hostConcat_nil_apply`, `hostSandwich_nil_apply`: the host passage and the host
  sandwich of the empty string on entries.
* `hostSandwich_nil`: `S_host = E^* E`; `encoding_gram_nil`: `A A^* = E^* E` for every lift of `∅`.
* `capRow_gram_nil`, `capRow_range_nil`: `ρ^* ρ = 1` and `ρ ρ^* = 1`.
* `capRow_realisable_nil`: `ρ ρ^*` is realisable.
* `capRow_unit_nil`: `ρ` carries the lift of the vector `𝟙` to the unit `realUnitPow 0`.
* `capRow_realisation_nil`: **Lemma 15.46 for the empty string**, the three statements together.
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

/-- **A multiple of an isometry read through a cap with the same Gram matrix is unitary**: if `A A^* = E^* E`,
`E E^* = λ` and `A^* A = λ`, then `ρ = λ⁻¹ E A` has `ρ^* ρ = 1` and `ρ ρ^* = 1`. -/
theorem unitary_of_gram_eq {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    (E : Matrix X Y ℂ) (A : Matrix Y Z ℂ) {lam : ℂ} (hlam : lam ≠ 0) (hAA : A * Aᴴ = Eᴴ * E)
    (hEE : E * Eᴴ = lam • 1) (hA : Aᴴ * A = lam • 1) :
    ((lam⁻¹ • E) * A)ᴴ * ((lam⁻¹ • E) * A) = 1 ∧ ((lam⁻¹ • E) * A) * ((lam⁻¹ • E) * A)ᴴ = 1 := by
  set ρ := (lam⁻¹ • E) * A with hρ
  have h1 : ρ * Aᴴ = E := by
    rw [hρ, Matrix.mul_assoc, hAA, Matrix.smul_mul, ← Matrix.mul_assoc, hEE, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have h2 : A * ρᴴ = Eᴴ := by
    have e := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
  have h3 : A * (ρᴴ * ρ) = A := by
    rw [← Matrix.mul_assoc, h2, hρ, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← hAA, Matrix.mul_assoc,
      hA, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  refine ⟨?_, ?_⟩
  · show ρᴴ * ρ = 1
    have e : Aᴴ * (A * (ρᴴ * ρ)) = Aᴴ * A := by rw [h3]
    rw [← Matrix.mul_assoc, hA, Matrix.smul_mul, Matrix.one_mul] at e
    have e2 := congrArg (fun W => lam⁻¹ • W) e
    simpa only [smul_smul, inv_mul_cancel₀ hlam, one_smul] using e2
  · show ρ * ρᴴ = 1
    nth_rewrite 1 [hρ]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, h2, hEE, smul_smul, inv_mul_cancel₀ hlam, one_smul]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- `Ω^*` is the column sum of the cap: `Ω(x)^* = ∑_g E(g, x)`. -/
theorem star_capVec_eq (x : Gh × Gm) :
    star (capVec M sort pc x) = ∑ g : G, legCap (shoreKindCharts M) sort pc g x := by
  simp [capVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, star_sum]
  exact Finset.sum_congr rfl fun g _ => star_star _

/-- **`(l(e_b) Q ⊗ 1) Ω = E^* e_b`**: the cut `Q` is absorbed by `Ω`, and the left action passes `ev^*`. -/
theorem capLeft_cut_eq
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (b : G) (x : Gh × Gm) :
    ∑ h : Gh, (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) *
        legHs (shoreKindCharts M) sort pc) x.1 h * capVec M sort pc (h, x.2) =
      star (legCap (shoreKindCharts M) sort pc b x) := by
  set ev := legCap (shoreKindCharts M) sort pc with hev
  have hadj : (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * evᴴ =
      evᴴ * listLeft (shoreFamily M) sort (Pi.single b 1) := by
    refine (adj_comm_left (F := shoreFamily M) sort
      (lA := fun η => adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ))
      (lB := listLeft (shoreFamily M) sort) ?_ ?_ ev ?_ (Pi.single b 1)).symm
    · intro a a' h
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adjLeft_respects sort a a' h]
    · intro a a' h
      exact h
    · intro a
      exact legCap_left M sort pc a
  -- absorb the cut `Q`
  have e1 : ∑ h : Gh, (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) *
        legHs (shoreKindCharts M) sort pc) x.1 h * capVec M sort pc (h, x.2) =
      ∑ k : Gh, adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) x.1 k *
        capVec M sort pc (k, x.2) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [capVec_cut_H hQ hQh]
  -- the left action passes `ev^*`
  have e2 := congrFun (congrArg (fun W => W *ᵥ (shoreFamily M).frameUnit sort) hadj) x
  simp only [← Matrix.mulVec_mulVec] at e2
  rw [e1]
  have lhs : ∑ k : Gh, adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) x.1 k *
        capVec M sort pc (k, x.2) =
      ((adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
        (fun y => capVec M sort pc y)) x := by
    obtain ⟨h, g, s⟩ := x
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hcv : (fun y => capVec M sort pc y) = evᴴ *ᵥ (shoreFamily M).frameUnit sort := rfl
  rw [lhs, hcv, e2]
  have hrow : listLeft (shoreFamily M) sort (Pi.single b 1) *ᵥ (shoreFamily M).frameUnit sort = Pi.single b 1 := by
    funext z
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listLeft_rowSum (F := shoreFamily M) (sort' := sort) _ z
  rw [hrow]
  erw [Matrix.mulVec_single_one]
  rfl

/-- **`Ω^* (1 ⊗ r(e_a) P)` through the cap**: `∑_m Ω(h, m)^* (r(e_a) P)(m, m') = ∑_g (μ e_a)(g)`,
`μ = E(·, (h, m'))`. -/
theorem capRight_cut_eq
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (a : G) (x : Gh × Gm) :
    ∑ m : Gm, star (capVec M sort pc (x.1, m)) *
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1) *
          legMs (q := q) sort pc) m x.2 =
      ∑ g : G, (shoreFamily M).frameProd sort (fun j => legCap (shoreKindCharts M) sort pc j x) (Pi.single a 1) g := by
  set E := legCap (shoreKindCharts M) sort pc with hE
  set Z := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1) *
    legMs (q := q) sort pc with hZd
  have hZ : E * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Z) = listRight (shoreFamily M) sort (Pi.single a 1) * E := by
    rw [hZd, show (1 : Matrix Gh Gh ℂ) ⊗ₖ (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])
          (Pi.single a 1) * legMs (q := q) sort pc) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])
          (Pi.single a 1)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ legMs (q := q) sort pc) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hE, legCap_right, Matrix.mul_assoc, legCap_mul_one_legMs hP]
  have hz : ∀ g : G, ∑ m : Gm, E g (x.1, m) * Z m x.2 =
      (shoreFamily M).frameProd sort (fun j => E j x) (Pi.single a 1) g := by
    intro g
    have t := congrFun (congrFun hZ g) x
    have r : (listRight (shoreFamily M) sort (Pi.single a 1) * E) g x =
        (shoreFamily M).frameProd sort (fun j => E j x) (Pi.single a 1) g := by
      rw [Matrix.mul_apply]
      simp only [listRight, rightMulM, Matrix.of_apply, CodeFamily.frameProd, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← r, ← t]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [star_capVec_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => hz g

/-- The passage of the empty string through any string is the identity. -/
theorem stringPass_nil_eq {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) :
    stringPass d c [] = Matrix.of fun (p : Tw × stringWire d []) (r : stringWire d [] × Tw) =>
      if p.1 = r.2 then (1 : ℂ) else 0 := rfl

/-- **The passage of the empty string through a padded string, on the cut space**, is the cut `E`. -/
theorem cutStringThrough_nil_apply (T : List Bool) (x : G × strType q (padded T)) (u u' : stringWire d [])
    (y : G × strType q (padded T)) :
    cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [] (x, u) (u', y) =
      returning (shoreKindCharts M) sort pc (padded T) x y := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  rw [cutStringThrough, stringThrough, stringPass_nil_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_unique, Subsingleton.elim u u',
    ite_true, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  split_ifs with h
  · rfl
  · exact absurd (Subsingleton.elim _ _) h

/-- **The passage of the empty string through the host, read on `M ⊗ H`**: `D_host = ε^* E ε`. -/
theorem liftHostPass_nil_apply (x : Gm × Gh) (u u' : stringWire d []) (y : Gm × Gh) :
    liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T []) (x, u) (u', y) =
      ((strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ *
        returning (shoreKindCharts M) sort pc (padded []) *
          strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl) x y := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  have k1 : (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ ⊗ₖ
      (1 : Matrix (stringWire d []) (stringWire d []) ℂ) =
      ((strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ).submatrix Prod.fst Prod.fst := by
    ext a b
    rw [Matrix.kroneckerMap_apply, Subsingleton.elim a.2 b.2, Matrix.one_apply_eq, mul_one]
    rfl
  have k2 : cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [] =
      (returning (shoreKindCharts M) sort pc (padded [])).submatrix Prod.fst Prod.snd := by
    ext a b
    rw [cutStringThrough_nil_apply (FP := FP)]
    rfl
  have k3 : (1 : Matrix (stringWire d []) (stringWire d []) ℂ) ⊗ₖ
      strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl =
      (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl).submatrix Prod.snd Prod.snd := by
    ext a b
    rw [Matrix.kroneckerMap_apply, Subsingleton.elim a.1 b.1, Matrix.one_apply_eq, one_mul]
    rfl
  have hb1 : Function.Bijective (Prod.fst : (G × strType q (padded [])) × stringWire d [] → G × strType q (padded [])) :=
    (Equiv.prodUnique _ _).bijective
  have hb2 : Function.Bijective (Prod.snd : stringWire d [] × (G × strType q (padded [])) → G × strType q (padded [])) :=
    (Equiv.uniqueProd _ _).bijective
  rw [liftHostPass, k1, k2, k3, ← Matrix.submatrix_mul _ _ _ _ _ hb1, ← Matrix.submatrix_mul _ _ _ _ _ hb2]
  rfl

/-- **`ε^* E ε = B (P ⊗ Q)`** on entries: the product over `𝒩` of the two cut legs. -/
theorem hostConcat_nil_apply (x y : Gm × Gh) :
    ((strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ *
        returning (shoreKindCharts M) sort pc (padded []) *
          strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl) x y =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
            legMs (q := q) sort pc) x.1 y.1 *
          (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) *
            legHs (shoreKindCharts M) sort pc) x.2 y.2) := by
  rw [Matrix.mul_assoc, returning_host_concat, ← Matrix.mul_assoc,
    show (strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ *
        strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort) from
      strConcat_adjoint_mul_succ (shoreKindCharts M) sort [true] [false],
    balanceWith, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply]

/-- **The host sandwich of the empty string** on entries. -/
theorem hostSandwich_nil_apply (o i : Gh × (stringWire d [] × Gm)) :
    hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [])) o i =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        (∑ h : Gh, (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) *
          legHs (shoreKindCharts M) sort pc) o.1 h * capVec M sort pc (h, o.2.2)) *
          ∑ m : Gm, star (capVec M sort pc (i.1, m)) *
            (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
              legMs (q := q) sort pc) m i.2.2 := by
  rw [hostSandwich, Matrix.of_apply]
  simp only [liftHostPass_nil_apply (FP := FP), hostConcat_nil_apply]
  conv_lhs => simp only [Finset.mul_sum]
  conv_lhs => arg 2; ext h'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- The cap of the leg on `H ⊗ ∅ ⊗ M`. -/
def capEv : Matrix G (Gh × (stringWire d [] × Gm)) ℂ :=
  Matrix.of fun g o => legCap (shoreKindCharts M) sort pc g (o.1, o.2.2)

/-- **The host sandwich of the empty string is `E^* E`.** -/
theorem hostSandwich_nil (hpc : IsPlace M sort pc) :
    hostSandwich (M := M) (pc := pc) (liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [])) =
      (capEv (M := M) (d := d) (pc := pc))ᴴ * capEv (M := M) (d := d) (pc := pc) := by
  obtain ⟨-, -, hQh, hQ, -, hP⟩ := isPlace_letterFacts M sort pc hpc
  ext o i
  rw [hostSandwich_nil_apply (FP := FP)]
  simp only [capLeft_cut_eq hQh hQ _ (o.1, o.2.2), capRight_cut_eq hP _ (i.1, i.2.2)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [capEv, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have key := coUnit_unitPair_right (F := shoreFamily M) sort
    (fun j => legCap (shoreKindCharts M) sort pc j (i.1, i.2.2)) b
  beta_reduce at key
  rw [← key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- **The Gram matrix of the encoding of a lift of `∅` is that of the cap**: `A A^* = E^* E`. -/
theorem encoding_gram_nil (hpc : IsPlace M sort pc)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) :
    liftEncoding Y * (liftEncoding Y)ᴴ =
      (capEv (M := M) (d := d) (pc := pc))ᴴ * capEv (M := M) (d := d) (pc := pc) := by
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  rw [← hostSandwich_nil (FP := FP) hpc, hostSandwich_liftHostPass Y hP,
    liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]

/-- The cap of the leg on `H ⊗ ∅ ⊗ M`, onto `𝒩 ⊗ ∅`. -/
def capEvNil : Matrix (G × strType q (realPow (wordLen ([] : List FineLetter)))) (Gh × (stringWire d [] × Gm)) ℂ :=
  (capEv (M := M) (d := d) (pc := pc)).submatrix Prod.fst id

theorem capRow_eq_capEvNil (lam : ℂ) :
    capRow M d sort pc lam = lam⁻¹ • capEvNil (M := M) (d := d) (pc := pc) := by
  ext z p
  simp only [capRow, capEvNil, capEv, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply, id, smul_eq_mul]

/-- A sum over `H ⊗ ∅ ⊗ M` of a function of `H ⊗ M`. -/
theorem sum_unitSlot (f : Gh × Gm → ℂ) :
    ∑ p : Gh × (stringWire d [] × Gm), f (p.1, p.2.2) = ∑ y : Gh × Gm, f y := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]

theorem capEvNil_gram_left :
    (capEvNil (M := M) (d := d) (pc := pc))ᴴ * capEvNil (M := M) (d := d) (pc := pc) =
      (capEv (M := M) (d := d) (pc := pc))ᴴ * capEv (M := M) (d := d) (pc := pc) := by
  let _ : Unique (strType q (realPow (wordLen ([] : List FineLetter)))) := inferInstanceAs (Unique Unit)
  ext o o'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem capEvNil_gram_right {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) :
    capEvNil (M := M) (d := d) (pc := pc) * (capEvNil (M := M) (d := d) (pc := pc))ᴴ = lam • 1 := by
  let _ : Unique (strType q (realPow (wordLen ([] : List FineLetter)))) := inferInstanceAs (Unique Unit)
  ext ⟨g, u⟩ ⟨g', u'⟩
  have e := congrFun (congrFun hgram g) g'
  rw [Matrix.mul_apply] at e
  rw [Matrix.mul_apply]
  have hs := sum_unitSlot (d := d) (fun y => legCap (shoreKindCharts M) sort pc g y *
    (legCap (shoreKindCharts M) sort pc)ᴴ y g')
  refine (hs.trans e).trans ?_
  rw [Subsingleton.elim u u']
  by_cases h : g = g'
  · subst h; simp only [Matrix.smul_apply, Matrix.one_apply_eq]
  · rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (by simpa using h)]

/-- **Lemma 15.46, the empty string: `ρ` is unitary**, `ρ^* ρ = 1` and `ρ ρ^* = 1`, for `ρ = λ₀⁻¹ ev A` and every
lift of `∅`. -/
theorem capRow_unitary_nil (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) :
    (capRow M d sort pc lam * liftEncoding Y)ᴴ * (capRow M d sort pc lam * liftEncoding Y) = 1 ∧
      (capRow M d sort pc lam * liftEncoding Y) * (capRow M d sort pc lam * liftEncoding Y)ᴴ = 1 := by
  obtain ⟨-, -, -, -, -, hP⟩ := isPlace_letterFacts M sort pc hpc
  rw [capRow_eq_capEvNil]
  refine unitary_of_gram_eq _ _ hlam ?_ (capEvNil_gram_right hgram) (liftEncoding_gram Y lam hgram hP)
  rw [encoding_gram_nil hpc Y, capEvNil_gram_left]

theorem capRow_gram_nil (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) :
    (capRow M d sort pc lam * liftEncoding Y)ᴴ * (capRow M d sort pc lam * liftEncoding Y) = 1 :=
  (capRow_unitary_nil hpc hgram hlam Y).1

theorem capRow_range_nil (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) :
    (capRow M d sort pc lam * liftEncoding Y) * (capRow M d sort pc lam * liftEncoding Y)ᴴ = 1 :=
  (capRow_unitary_nil hpc hgram hlam Y).2

/-- **The realisation of a lift of `∅` carries the left action.** -/
theorem capRow_encoding_adjLeft (hpc : IsPlace M sort pc) (lam : ℂ)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) (η : G → ℂ) :
    (capRow M d sort pc lam * liftEncoding Y) * Y.Λ.bim.l η =
      adjLeft (Y := strType q (realPow (wordLen ([] : List FineLetter)))) (shoreFamily M) sort η *
        (capRow M d sort pc lam * liftEncoding Y) := by
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  rw [← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita, Matrix.mul_assoc, liftEncodingR_adjLeft,
    ← Matrix.mul_assoc, capRow_adjLeft, Matrix.mul_assoc]

/-- The left action on `𝒩 ⊗ ∅` applied to `𝟙`. -/
theorem adjLeft_nil_ones (η : G → ℂ) (z : G × strType q (realPow (wordLen ([] : List FineLetter)))) :
    (adjLeft (Y := strType q (realPow (wordLen ([] : List FineLetter)))) (shoreFamily M) sort η *ᵥ
      fun _ => (1 : ℂ)) z = η z.1 := by
  let _ : Unique (strType q (realPow (wordLen ([] : List FineLetter)))) := inferInstanceAs (Unique Unit)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 : ∀ a b : strType q (realPow (wordLen ([] : List FineLetter))),
      (1 : Matrix (strType q (realPow (wordLen ([] : List FineLetter))))
        (strType q (realPow (wordLen ([] : List FineLetter)))) ℂ) a b = 1 := fun a b => by
    rw [Subsingleton.elim a b, Matrix.one_apply_eq]
  simp only [adjLeft, Matrix.kroneckerMap_apply, Fintype.sum_unique, h1, mul_one]
  exact listLeft_rowSum (F := shoreFamily M) (sort' := sort) η z.1

/-- **Lemma 15.46, the empty string: the lift of the vector `𝟙` is carried to the unit**, with the positive
factor `1`: `ρ u = realUnitPow 0`. -/
theorem capRow_unit_nil (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) (u : Matrix Y.Λ.L G ℂ)
    (hu : IsLiftedVector Y (fun _ => 1) u) :
    (capRow M d sort pc lam * liftEncoding Y) * u = realUnitPow M sort pc 0 := by
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  set X := (capRow M d sort pc lam * liftEncoding Y) * u with hX
  -- `X` carries the left action
  have hXl : ∀ η, X * listLeft (shoreFamily M) sort η =
      adjLeft (Y := strType q (realPow (wordLen ([] : List FineLetter)))) (shoreFamily M) sort η * X := by
    intro η
    rw [hX, Matrix.mul_assoc, (hu.1 η).1, ← Matrix.mul_assoc, capRow_encoding_adjLeft hpc lam Y η,
      Matrix.mul_assoc]
  -- `X 𝟙 = 𝟙`
  have hX1 : X *ᵥ (shoreFamily M).frameUnit sort = fun _ => 1 := by
    rw [hX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      liftEncoding_liftedVector Y hP hPh (fun _ => 1) u hu]
    funext z
    have hs := sum_unitSlot (d := d) (fun y => lam⁻¹ * legCap (shoreKindCharts M) sort pc z.1 y * capVec M sort pc y)
    have hv : (capRow M d sort pc lam *ᵥ fun a => (fun _ => (1 : ℂ)) a.2.1 * capVec M sort pc (a.1, a.2.2)) z =
        ∑ p : Gh × (stringWire d [] × Gm), lam⁻¹ * legCap (shoreKindCharts M) sort pc z.1 (p.1, p.2.2) *
          capVec M sort pc (p.1, p.2.2) := by
      simp only [Matrix.mulVec, dotProduct, capRow, Matrix.of_apply, one_mul]
    rw [hv, hs]
    have e : (legCap (shoreKindCharts M) sort pc *ᵥ ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ
        (shoreFamily M).frameUnit sort)) z.1 = lam := by
      rw [Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      simp [CodeFamily.frameUnit]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show ∑ y : Gh × Gm, legCap (shoreKindCharts M) sort pc z.1 y * capVec M sort pc y =
      (legCap (shoreKindCharts M) sort pc *ᵥ ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ
        (shoreFamily M).frameUnit sort)) z.1 from rfl, e, inv_mul_cancel₀ hlam]
  ext z g
  have hsingle : Pi.single g (1 : ℂ) =
      listLeft (shoreFamily M) sort (Pi.single g 1) *ᵥ (shoreFamily M).frameUnit sort := by
    funext w
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact (listLeft_rowSum (F := shoreFamily M) (sort' := sort) _ w).symm
  have e := congrFun (congrArg (fun W => W *ᵥ (shoreFamily M).frameUnit sort) (hXl (Pi.single g 1))) z
  simp only [← Matrix.mulVec_mulVec, ← hsingle, hX1] at e
  have lhs : (X *ᵥ Pi.single g (1 : ℂ)) z = X z g := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← lhs, e, adjLeft_nil_ones]
  show (Pi.single g (1 : ℂ) : G → ℂ) z.1 = if z.1 = g then 1 else 0
  simp [Pi.single_apply]

section Charged

open WordChart

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Lemma 15.46, the empty string: the range projection of `ρ` is realisable**, being the identity. -/
theorem capRow_realisable_nil (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (positive : 0 < q) (hpc : IsPlace M sort pc) {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) []) :
    (shoreKindCharts M).Realisable sort [] []
      ((capRow M d sort pc lam * liftEncoding Y) * (capRow M d sort pc lam * liftEncoding Y)ᴴ) := by
  rw [capRow_range_nil hpc hgram hlam Y]
  exact Realisable.one_tensor_one (listChart_wire (M := M) xfer positive sort)
    (legString_wire (M := M) C positive [])

/-- **Lemma 15.46 for the empty string**: for every lift `Y` of `∅` at the place, `ρ = λ₀⁻¹ ev A` has
`ρ^* ρ = 1`, its range projection `ρ ρ^*` is realisable, and it carries the lift of the vector `𝟙` to the unit
`realUnitPow 0` (the positive factor `1`). -/
theorem capRow_realisation_nil (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (positive : 0 < q) (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T} {lam : ℂ}
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) []) :
    (capRow M d sort pc lam * liftEncoding Y)ᴴ * (capRow M d sort pc lam * liftEncoding Y) = 1 ∧
      (shoreKindCharts M).Realisable sort [] []
        ((capRow M d sort pc lam * liftEncoding Y) * (capRow M d sort pc lam * liftEncoding Y)ᴴ) ∧
      ∀ u, IsLiftedVector Y (fun _ => 1) u → (capRow M d sort pc lam * liftEncoding Y) * u = realUnitPow M sort pc 0 :=
  ⟨capRow_gram_nil hpc hgram hlam Y, capRow_realisable_nil xfer positive hpc hgram hlam Y,
    fun u hu => capRow_unit_nil hpc hgram hlam Y u hu⟩

end Charged

end SymPlGH.Paper.Section15Steps

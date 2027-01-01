module

public import SymPlGH.Evaluation.Odd.Record.UnaryTrack
public import SymPlGH.Evaluation.Odd.Record.KeyLevels

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coordinate bounds of the vectors of a track at the levels of its subtrees

Lemma 15.24 (all resulting bit lengths are polynomial; local contractions forming a table from
previously saved tables are sums of polynomially many products of bounded length at binary nodes; `D u` is computed
along the trees of Theorem 15.20).

The coefficients of the node types take finitely many values (`dCoeff_mem`, `coeffVals_finite`): `0`, `1`, the unit,
the entries of the slot actions and the values of the distributed vectors of the columns of the coupons, of their
adjoints, of the readers and of the states of the coupons. With one coordinate bound of these values and of the
vectors of the positions (`exists_posVec_bound`), the vectors of a node of a track over a tree with `σ` leaves have one
coordinate bound `(D, B)` with `D, B ≤ E^(2σ - 1)` (`TrackBounded`): at a leaf a sum of boundedly many products, at a
join a sum of boundedly many chain composites (`trackBounded_node`), the numbers of vectors of the children of the
joins of the track of a tree bounded by `(dimMax + 1)^lenMax` (`trackU_bounded`). The vectors carried by a node of
level `σ` are then operators of the cubic budget (`vops_opBounded`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open SymPlGH.Evaluation.Odd.Record.Height
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The values of the coefficients of the node types -/

/-- The values of the distributed vectors of the states of the coupons. -/
def stateVals (x : Σ kg : Fin R.signature.coupons × R.Perms, R.SIdx (canon (R.signature.output kg.1))) : L.K :=
  R.canonVec (R.stateColumn (R.signature.input x.1.1) (R.couponMat laws x.1.1 x.1.2)) x.2

/-- The values of the distributed vectors of the columns of the coupons. -/
def couponVals (x : Σ kg : Fin R.signature.coupons × R.Perms,
    (R.Reg × WordIdx R.letterDim (R.signature.input kg.1)) × R.SIdx (canon (R.signature.output kg.1))) : L.K :=
  R.canonVec (fun q => R.couponMat laws x.1.1 x.1.2 q x.2.1) x.2.2

/-- The values of the distributed vectors of the columns of the adjoints of the coupons. -/
def cupVals (x : Σ kg : Fin R.signature.coupons × R.Perms,
    (R.Reg × WordIdx R.letterDim (R.signature.output kg.1)) × R.SIdx (canon (R.signature.input kg.1))) : L.K :=
  R.canonVec (fun q => R.adj (R.couponMat laws x.1.1 x.1.2) q x.2.1) x.2.2

/-- The values of the distributed vectors of the columns of the readers. -/
def readerVals (x : Σ ai : Σ a : Fin R.letters, Fin (R.readerCount a),
    (R.Reg × WordIdx R.letterDim [ai.1]) × R.SIdx (canon [ai.1])) : L.K :=
  R.canonVec (fun q => R.wordReader x.1.1 x.1.2 q x.2.1) x.2.2

/-- **The values of the coefficients of the node types**: `0`, `1`, the unit, the values of the distributed vectors of
the states and of the columns of the coupons, of their adjoints and of the readers, and the entries of the slot
actions. -/
def coeffVals : Set L.K :=
  {0, 1} ∪ Set.range R.unit ∪ Set.range (R.stateVals laws) ∪ Set.range (R.couponVals laws) ∪
    Set.range (R.cupVals laws) ∪ Set.range R.readerVals ∪
    Set.range fun x : R.Perms × R.Reg × R.Reg => R.slotAction x.1 x.2.1 x.2.2

/-- Zero is a coefficient value. -/
theorem zero_mem_coeffVals : (0 : L.K) ∈ R.coeffVals laws :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _))))))

/-- One is a coefficient value. -/
theorem one_mem_coeffVals : (1 : L.K) ∈ R.coeffVals laws :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert_of_mem _ rfl))))))

/-- Every unit entry is a coefficient value. -/
theorem unit_mem_coeffVals (ρ : R.Reg) : R.unit ρ ∈ R.coeffVals laws :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_range_self ρ))))))

/-- Every state value is a coefficient value. -/
theorem stateVals_mem (x) : R.stateVals laws x ∈ R.coeffVals laws :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (Set.mem_union_right _ (Set.mem_range_self x)))))

/-- Every coupon value is a coefficient value. -/
theorem couponVals_mem (x) : R.couponVals laws x ∈ R.coeffVals laws :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_range_self x))))

/-- Every cup value is a coefficient value. -/
theorem cupVals_mem (x) : R.cupVals laws x ∈ R.coeffVals laws :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_range_self x)))

/-- Every reader value is a coefficient value. -/
theorem readerVals_mem (x) : R.readerVals x ∈ R.coeffVals laws :=
  Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_range_self x))

/-- Every slot action entry is a coefficient value. -/
theorem slotAction_mem_coeffVals (h : R.Perms) (ρ' ρ : R.Reg) : R.slotAction h ρ' ρ ∈ R.coeffVals laws :=
  Set.mem_union_right _ (Set.mem_range_self (f := fun x : R.Perms × R.Reg × R.Reg => R.slotAction x.1 x.2.1 x.2.2)
    (h, ρ', ρ))

/-- There are finitely many coefficient values. -/
theorem coeffVals_finite : (R.coeffVals laws).Finite :=
  (((((((Set.finite_singleton (1 : L.K)).insert 0).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)

variable {R}

/-- The canonical coefficients lie in every set containing the basic values. -/
theorem canonCoeff_mem {V : List (Fin R.letters)} {θ : R.Reg × WordIdx R.letterDim V → L.K} {S : Set L.K}
    (h0 : (0 : L.K) ∈ S) (h : ∀ d, R.canonVec θ d ∈ S) (js : List ℕ) : R.canonCoeff V θ js ∈ S := by
  unfold canonCoeff
  split
  · exact h _
  · exact h0

/-- The canonical vector of zero is zero. -/
theorem canonVec_zero {V : List (Fin R.letters)} (d : R.SIdx (canon V)) :
    R.canonVec (0 : R.Reg × WordIdx R.letterDim V → L.K) d = 0 := by
  simp [canonVec]

/-- The register reads of a function with values in a set containing zero lie in it. -/
theorem regAt_mem {f : R.Reg → L.K} {S : Set L.K} (h0 : (0 : L.K) ∈ S) (h : ∀ ρ, f ρ ∈ S) (c : ℕ) :
    R.regAt f c ∈ S := by
  unfold regAt
  split_ifs
  · exact h _
  · exact h0

/-- **A column of a map at an input code** is a column of the map or zero. -/
theorem growColumn_cases {W : Type} (u : List (Fin R.letters))
    (X : Matrix (R.Reg × W) (R.Reg × WordIdx R.letterDim u) L.K) (e : ℕ) :
    (∃ p : R.Reg × WordIdx R.letterDim u, R.growColumn u X e = fun q => X q p) ∨ R.growColumn u X e = 0 := by
  unfold growColumn
  cases R.wordOfCodes u [e / R.rdim] with
  | none => exact Or.inr (funext fun _ => rfl)
  | some x =>
    by_cases hc : e % R.rdim < R.rdim
    · exact Or.inl ⟨(⟨e % R.rdim, hc⟩, x), funext fun q => by simp [regAt, hc]⟩
    · exact Or.inr (funext fun q => by simp [regAt, hc])

/-- **A column of a map with empty input word at a coordinate** is a column of the map or zero. -/
theorem multColumn_cases {W : Type} (u : List (Fin R.letters))
    (X : Matrix (R.Reg × W) (R.Reg × WordIdx R.letterDim u) L.K) (e : ℕ) :
    (∃ p : R.Reg × WordIdx R.letterDim u, R.multColumn u X e = fun q => X q p) ∨ R.multColumn u X e = 0 := by
  unfold multColumn
  cases R.wordOfCodes u [] with
  | none => exact Or.inr (funext fun _ => rfl)
  | some x =>
    by_cases hc : e < R.rdim
    · exact Or.inl ⟨(⟨e, hc⟩, x), funext fun q => by simp [regAt, hc]⟩
    · exact Or.inr (funext fun q => by simp [regAt, hc])

variable (R)

/-- **The coefficients of the node types take the values of `coeffVals`.** -/
theorem dCoeff_mem : ∀ (ν : DNode R) (e : ℕ) (js : List ℕ), R.dCoeff laws ν e js ∈ R.coeffVals laws
  | .pair, _, js => by
    simp only [dCoeff]
    split_ifs
    · exact R.one_mem_coeffVals laws
    · exact R.zero_mem_coeffVals laws
  | .cupRoot, _, js => by
    simp only [dCoeff]
    split
    · exact regAt_mem (R.zero_mem_coeffVals laws) (R.unit_mem_coeffVals laws) _
    · exact R.zero_mem_coeffVals laws
  | .state k g, _, js => by
    simp only [dCoeff]
    refine canonCoeff_mem (R.zero_mem_coeffVals laws) (fun d => ?_) js
    exact R.stateVals_mem laws ⟨(k, g), d⟩
  | .grow k g, e, js => by
    simp only [dCoeff]
    rcases growColumn_cases (R.signature.input k) (R.couponMat laws k g) e with ⟨p, hp⟩ | hp
    · rw [hp]
      refine canonCoeff_mem (R.zero_mem_coeffVals laws) (fun d => ?_) js
      exact R.couponVals_mem laws ⟨(k, g), p, d⟩
    · rw [hp]
      exact canonCoeff_mem (R.zero_mem_coeffVals laws)
        (fun d => by rw [canonVec_zero]; exact R.zero_mem_coeffVals laws) js
  | .read a i, e, js => by
    simp only [dCoeff]
    rcases growColumn_cases [a] (R.wordReader a i) e with ⟨p, hp⟩ | hp
    · rw [hp]
      refine canonCoeff_mem (R.zero_mem_coeffVals laws) (fun d => ?_) js
      exact R.readerVals_mem laws ⟨⟨a, i⟩, p, d⟩
    · rw [hp]
      exact canonCoeff_mem (R.zero_mem_coeffVals laws)
        (fun d => by rw [canonVec_zero]; exact R.zero_mem_coeffVals laws) js
  | .twist (some _) h, e, js => by
    simp only [dCoeff]
    split
    · split_ifs
      · rw [one_mul]
        exact regAt_mem (R.zero_mem_coeffVals laws) (fun ρ' => regAt_mem (R.zero_mem_coeffVals laws)
          (fun ρ => R.slotAction_mem_coeffVals laws h ρ' ρ) _) _
      · rw [zero_mul]
        exact R.zero_mem_coeffVals laws
    · exact R.zero_mem_coeffVals laws
  | .twist none h, e, js => by
    simp only [dCoeff]
    split
    · exact regAt_mem (R.zero_mem_coeffVals laws) (fun ρ' => regAt_mem (R.zero_mem_coeffVals laws)
        (fun ρ => R.slotAction_mem_coeffVals laws h ρ' ρ) _) _
    · exact R.zero_mem_coeffVals laws
  | .cup k g, e, js => by
    simp only [dCoeff]
    rcases multColumn_cases (R.signature.output k) (R.adj (R.couponMat laws k g)) e with ⟨p, hp⟩ | hp
    · rw [hp]
      refine canonCoeff_mem (R.zero_mem_coeffVals laws) (fun d => ?_) js
      exact R.cupVals_mem laws ⟨(k, g), p, d⟩
    · rw [hp]
      exact canonCoeff_mem (R.zero_mem_coeffVals laws)
        (fun d => by rw [canonVec_zero]; exact R.zero_mem_coeffVals laws) js
  | .insert k g, e, js => by
    simp only [dCoeff]
    rcases multColumn_cases (R.signature.input k) (R.couponMat laws k g) e with ⟨p, hp⟩ | hp
    · rw [hp]
      refine canonCoeff_mem (R.zero_mem_coeffVals laws) (fun d => ?_) js
      exact R.couponVals_mem laws ⟨(k, g), p, d⟩
    · rw [hp]
      exact canonCoeff_mem (R.zero_mem_coeffVals laws)
        (fun d => by rw [canonVec_zero]; exact R.zero_mem_coeffVals laws) js

/-- The register reads of the unit are coefficient values. -/
theorem regAt_unit_mem (q : ℕ) : R.regAt R.unit q ∈ R.coeffVals laws :=
  regAt_mem (R.zero_mem_coeffVals laws) (R.unit_mem_coeffVals laws) q

/-- **One coordinate bound of the values of the coefficients of the node types.** -/
theorem exists_coeffVals_bound :
    ∃ D B : ℕ, 0 < D ∧ ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound D B x := by
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (R.coeffVals_finite laws).toFinset => (x : L.K)
  exact ⟨D, B, hD, fun x hx => h ⟨x, (R.coeffVals_finite laws).mem_toFinset.mpr hx⟩⟩

/-! ## The numbers of vectors -/

/-- A bound of the dimensions of the edges. -/
def dimMax (dmax : ℕ) : ℕ := R.rdim * dmax + R.rdim + 1

/-- Every edge dimension is at most the maximal dimension. -/
theorem dEdgeDim_le {dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (o : Option (Option (Fin R.letters))) :
    R.dEdgeDim o ≤ R.dimMax dmax := by
  rcases o with _ | (_ | a)
  · simp only [dEdgeDim, dimMax]
    omega
  · simp only [dEdgeDim, posDim, dimMax]
    omega
  · simp only [dEdgeDim, posDim, dimMax]
    have := Nat.mul_le_mul_left R.rdim (hdmax a)
    omega

/-- A bound of the numbers of outputs of the node types. -/
def lenMax : ℕ :=
  2 + ∑ k, (R.canonEdges (R.signature.output k)).length + ∑ k, (R.canonEdges (R.signature.input k)).length +
    ∑ a, (R.canonEdges [a]).length

/-- Every node has at most the maximal number of outputs. -/
theorem length_dOutputs_le (ν : DNode R) : (R.dOutputs ν).length ≤ R.lenMax := by
  have ho : ∀ k, (R.canonEdges (R.signature.output k)).length ≤
      ∑ k, (R.canonEdges (R.signature.output k)).length := fun k =>
    Finset.single_le_sum (f := fun k => (R.canonEdges (R.signature.output k)).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  have hi : ∀ k, (R.canonEdges (R.signature.input k)).length ≤
      ∑ k, (R.canonEdges (R.signature.input k)).length := fun k =>
    Finset.single_le_sum (f := fun k => (R.canonEdges (R.signature.input k)).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  have ha : ∀ a, (R.canonEdges [a]).length ≤ ∑ a, (R.canonEdges [a]).length := fun a =>
    Finset.single_le_sum (f := fun a => (R.canonEdges [a]).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  unfold lenMax
  cases ν with
  | pair => simp only [dOutputs, List.length_cons, List.length_nil]; omega
  | cupRoot => simp only [dOutputs, List.length_cons, List.length_nil]; omega
  | state k _ => have := ho k; simp only [dOutputs]; omega
  | grow k _ => have := ho k; simp only [dOutputs]; omega
  | read a _ => have := ha a; simp only [dOutputs]; omega
  | twist _ _ => simp only [dOutputs, List.length_cons, List.length_nil]; omega
  | cup k _ => have := hi k; simp only [dOutputs]; omega
  | insert k _ => have := ho k; simp only [dOutputs]; omega

end RecordDatum

namespace VerificationData
open VerShared (chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The vectors of the positions -/

variable (R) in
/-- The slot word of a position of at most one letter. -/
def optSlot : (o : Option (Fin R.letters)) → SlotWord o.toList
  | none => .mult .nil
  | some a => .letter a .nil

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (optSlot)

/-- **One coordinate bound of the vectors of the positions.** -/
theorem exists_posVec_bound :
    ∃ D B : ℕ, 0 < D ∧ ∀ (U : List (Fin V.pieces)) (q : ℕ), MatBound (recPres L) D B (V.posVec U q) := by
  classical
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ o : Option (Fin R.letters),
        R.SIdx (optSlot R o) × (R.Reg × WordIdx R.letterDim o.toList) × (R.Reg × Unit)) =>
      R.chainMat laws (optSlot R x.1) x.2.1 x.2.2.1 x.2.2.2
  refine ⟨D, B, hD, fun U q => ?_⟩
  match U with
  | [] =>
    refine ⟨hD, fun p r => ?_⟩
    show (recPres L).CoordinateBound D B (R.multVec laws q p r)
    unfold RecordDatum.multVec
    split_ifs with hq
    · exact h ⟨none, (⟨q, hq⟩, ()), p, r⟩
    · exact (recPres L).coordinateBound_zero D B hD
  | [P] =>
    refine ⟨hD, fun p r => ?_⟩
    show (recPres L).CoordinateBound D B (R.letterVec laws (V.base P) q p r)
    unfold RecordDatum.letterVec
    split_ifs with hq
    · exact h ⟨some (V.base P), (R.letterDecode (V.base P) q hq, ()), p, r⟩
    · exact (recPres L).coordinateBound_zero D B hD
  | _ :: _ :: _ => exact ⟨hD, fun _ _ => (recPres L).coordinateBound_zero D B hD⟩

/-- Every position dimension is at most the maximal dimension. -/
theorem posDimU_le {dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (U : List (Fin V.pieces)) :
    V.posDimU U ≤ R.dimMax dmax := by
  match U with
  | [] =>
    simp only [posDimU, RecordDatum.dimMax]
    omega
  | [P] => exact R.dEdgeDim_le hdmax (some (some (V.base P)))
  | _ :: _ :: _ => exact Nat.zero_le _

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Tracks of a level -/

/-- **A product of a bounded scalar and a bounded matrix.** -/
theorem matBound_smul {m n : Type} {Dc Bc D B : ℕ} {c : L.K} {M : Matrix m n L.K}
    (hc : (recPres L).CoordinateBound Dc Bc c) (hM : MatBound (recPres L) D B M) :
    MatBound (recPres L) (Dc * D * sDen (recPres L))
      ((recPres L).dimension * (recPres L).dimension * Bc * B * sNum (recPres L)) (c • M) :=
  ⟨Nat.mul_pos (Nat.mul_pos hc.denominator_pos hM.1) (sDen_pos _), fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact hc.mul (recPres L) (hM.2 i j)⟩

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

variable (V) in
/-- **A track of level `σ`**: one coordinate bound `(D, B)` of all its vectors, `D, B ≤ E^(2σ - 1)`. -/
def TrackBounded (E σ : ℕ) {t : ITree V.pieces} (S : V.VTrack t) : Prop :=
  ∃ D B : ℕ, (∀ b < S.dim, MatBound (recPres L) D B (S.vec b)) ∧ 0 < D ∧ D ≤ E ^ (2 * σ - 1) ∧
    B ≤ E ^ (2 * σ - 1)

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Joining two levels of exponents adds the exponents. -/
theorem pow_join {E σ₁ σ₂ : ℕ} (h₁ : 1 ≤ σ₁) (h₂ : 1 ≤ σ₂) :
    E * (E ^ (2 * σ₁ - 1) * E ^ (2 * σ₂ - 1)) = E ^ (2 * (σ₁ + σ₂) - 1) := by
  rw [← pow_add, ← pow_succ']
  congr 1
  omega

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (leaves_length_pos matBound_smul pow_join)

/-- **A leaf of a track is of level `1`** when its coefficients are products of two values of `coeffVals`. -/
theorem trackBounded_leaf {E Dκ Bκ Dv Bv pmax : ℕ}
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hp : ∀ U : List (Fin V.pieces), V.posDimU U ≤ pmax)
    (hED : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEB : pmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension *
      Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K)
    (hA : ∀ e q, ∃ x ∈ R.coeffVals laws, ∃ y ∈ R.coeffVals laws, A e q = x * y) :
    V.TrackBounded E (ITree.leaf U).leaves.length (VTrack.leaf U k A) := by
  have hA' : ∀ e q, (recPres L).CoordinateBound (Dκ * Dκ * sDen (recPres L))
      ((recPres L).dimension * (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) (A e q) := by
    intro e q
    obtain ⟨x, hx, y, hy, h⟩ := hA e q
    rw [h]
    exact (hκ x hx).mul (recPres L) (hκ y hy)
  have hpos : 0 < Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hκ0 hκ0) (sDen_pos _)) hv0) (sDen_pos _)
  have hlen : (ITree.leaf U).leaves.length = 1 := rfl
  rw [hlen]
  refine ⟨Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L), V.posDimU U * ((recPres L).dimension *
    (recPres L).dimension * ((recPres L).dimension * (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv *
      sNum (recPres L)), fun e _ => ?_, hpos, ?_, ?_⟩
  · rw [VTrack.vec_leaf]
    have h := MatBound.sum (Finset.range (V.posDimU U)) _ hpos fun q _ => matBound_smul (hA' e q) (hv U q)
    rw [Finset.card_range] at h
    exact h
  · simpa using hED
  · rw [show 2 * 1 - 1 = 1 from rfl, pow_one]
    exact (Nat.mul_le_mul_right _ (hp U)).trans hEB

/-- **A join of a track is of the sum of the levels of its children** when its coefficients are bounded and its
children have at most `kmax` vectors. -/
theorem trackBounded_node {E Dκ Bκ kmax : ℕ} (hκ0 : 0 < Dκ)
    (hED : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEB : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E)
    {l r : ITree V.pieces} (a : V.VTrack l) (b : V.VTrack r) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K)
    (hκ : ∀ i b₁ b₂, (recPres L).CoordinateBound Dκ Bκ (κ i b₁ b₂))
    (ha : V.TrackBounded E l.leaves.length a) (hb : V.TrackBounded E r.leaves.length b) (hka : a.dim ≤ kmax)
    (hkb : b.dim ≤ kmax) : V.TrackBounded E (ITree.node l r).leaves.length (VTrack.node a b k κ) := by
  obtain ⟨D₁, B₁, hm₁, hD₁, hD₁le, hB₁le⟩ := ha
  obtain ⟨D₂, B₂, hm₂, hD₂, hD₂le, hB₂le⟩ := hb
  have h₁ := leaves_length_pos l
  have h₂ := leaves_length_pos r
  have hlen : (ITree.node l r).leaves.length = l.leaves.length + r.leaves.length := by
    simp [ITree.leaves]
  rw [hlen]
  have hterm : ∀ i (b₁ : Fin a.dim) (b₂ : Fin b.dim), MatBound (recPres L)
      (Dκ * (D₁ * D₂ * sDen (recPres L)) * sDen (recPres L))
      ((recPres L).dimension * (recPres L).dimension * Bκ * (Fintype.card R.Reg * ((recPres L).dimension *
        (recPres L).dimension * B₁ * B₂ * sNum (recPres L))) * sNum (recPres L))
      (κ i b₁ b₂ • chainOn l.word r.word (a.vec b₁) (b.vec b₂)) :=
    fun i b₁ b₂ => matBound_smul (hκ _ _ _) (matBound_chainOn l.word r.word (hm₁ _ b₁.isLt) (hm₂ _ b₂.isLt))
  have hpos : 0 < Dκ * (D₁ * D₂ * sDen (recPres L)) * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos hκ0 (Nat.mul_pos (Nat.mul_pos hD₁ hD₂) (sDen_pos _))) (sDen_pos _)
  refine ⟨Dκ * (D₁ * D₂ * sDen (recPres L)) * sDen (recPres L), a.dim * (b.dim * ((recPres L).dimension *
    (recPres L).dimension * Bκ * (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ *
      sNum (recPres L))) * sNum (recPres L))), fun i _ => ?_, hpos, ?_, ?_⟩
  · rw [VTrack.vec_node]
    have h := MatBound.sum (Finset.univ : Finset (Fin a.dim)) _ hpos fun b₁ _ =>
      MatBound.sum (Finset.univ : Finset (Fin b.dim)) _ hpos fun b₂ _ => hterm i b₁ b₂
    rw [Finset.card_fin, Finset.card_fin] at h
    exact h
  · calc Dκ * (D₁ * D₂ * sDen (recPres L)) * sDen (recPres L)
        = (Dκ * sDen (recPres L) * sDen (recPres L)) * (D₁ * D₂) := by ring
      _ ≤ E * (E ^ (2 * l.leaves.length - 1) * E ^ (2 * r.leaves.length - 1)) :=
        Nat.mul_le_mul hED (Nat.mul_le_mul hD₁le hD₂le)
      _ = _ := pow_join h₁ h₂
  · calc a.dim * (b.dim * ((recPres L).dimension * (recPres L).dimension * Bκ * (Fintype.card R.Reg *
          ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L))) * sNum (recPres L)))
        = a.dim * b.dim * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
          (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) * (B₁ * B₂) := by
          ring
      _ ≤ kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
          (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) *
          (E ^ (2 * l.leaves.length - 1) * E ^ (2 * r.leaves.length - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hka hkb)) (Nat.mul_le_mul hB₁le hB₂le)
      _ ≤ E * (E ^ (2 * l.leaves.length - 1) * E ^ (2 * r.leaves.length - 1)) := Nat.mul_le_mul_right _ hEB
      _ = _ := pow_join h₁ h₂

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The track of a tree -/

/-- Every identity coefficient is a product of two coefficient values. -/
theorem idCoeff_mem (e q : ℕ) : ∃ x ∈ R.coeffVals laws, ∃ y ∈ R.coeffVals laws, (idCoeff e q : L.K) = x * y := by
  unfold idCoeff
  split_ifs
  · exact ⟨1, R.one_mem_coeffVals laws, 1, R.one_mem_coeffVals laws, (mul_one 1).symm⟩
  · exact ⟨0, R.zero_mem_coeffVals laws, 0, R.zero_mem_coeffVals laws, (mul_zero 0).symm⟩

/-- Edge dimensions are bounded by powers of the maximal dimension plus one. -/
theorem dim_le_pow {dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (o : Option (Option (Fin R.letters))) (m : ℕ)
    (hm : 1 ≤ m) : R.dEdgeDim o ≤ (R.dimMax dmax + 1) ^ m :=
  (R.dEdgeDim_le hdmax o).trans ((Nat.lt_succ_self _).le.trans
    ((pow_one (R.dimMax dmax + 1)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hm)))

/-- The maximal length is at least one. -/
theorem one_le_lenMax : 1 ≤ R.lenMax := by
  unfold RecordDatum.lenMax
  omega

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (dim_le_pow idCoeff idCoeff_mem one_le_lenMax)

mutual
/-- **The track of a tree is of the level of its number of leaves**, for a bound `E` of the constants of the leaves
and of the joins. -/
theorem trackU_bounded {E Dκ Bκ Dv Bv dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : (R.dimMax dmax + 1) ^ R.lenMax * (R.dimMax dmax + 1) ^ R.lenMax * ((recPres L).dimension *
      (recPres L).dimension * (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg *
        sNum (recPres L) * sNum (recPres L)) ≤ E) :
    ∀ (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
      V.TrackBounded E (DTree.nestU T ts ps).leaves.length (V.trackU d T ts ps)
  | d, .leaf, ts, ps => trackBounded_leaf hκ hκ0 hv hv0 (posDimU_le hdmax) hEl hEl' _ d idCoeff idCoeff_mem
  | d, .node ν [], _, _ => trackBounded_leaf hκ hκ0 hv hv0 (posDimU_le hdmax) hEl hEl' [] d _ fun e q =>
      ⟨_, R.dCoeff_mem laws ν e [], _, R.regAt_unit_mem laws q, rfl⟩
  | d, .node ν [c], ts, ps => by
    refine trackBounded_node hκ0 hEn hEn' (VTrack.leaf [] 1 fun _ q => R.regAt R.unit q)
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))) d (fun e _ b₂ => R.dCoeff laws ν e [b₂]) ?_
      (trackBounded_leaf hκ hκ0 hv hv0 (posDimU_le hdmax) hEl hEl' [] 1 _ fun _ q =>
        ⟨1, R.one_mem_coeffVals laws, _, R.regAt_unit_mem laws q, (one_mul _).symm⟩)
      (trackU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' _ c _ _) ?_ ?_
    · exact fun i _ b₂ => hκ _ (R.dCoeff_mem laws ν i [b₂])
    · exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    · rw [dim_trackU]
      exact dim_le_pow hdmax _ _ one_le_lenMax
  | d, .node ν (c₁ :: c₂ :: cs), ts, ps => by
    have hlen := R.length_dOutputs_le ν
    refine combU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' ν d (c₂ :: cs) (R.dOutputs ν).tail
      (ts.drop c₁.leaves) (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) (R.dEdgeDim ((R.dOutputs ν).headD none)) ?_ ?_ ?_
      (trackU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' _ c₁ _ _)
    · rw [List.length_tail]
      omega
    · rcases hR : R.dOutputs ν with _ | ⟨o, os⟩
      · exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      · rw [hR] at hlen
        simp only [List.length_cons] at hlen
        simp only [List.headD_cons, List.tail_cons]
        exact dim_le_pow hdmax _ _ (by omega)
    · rw [dim_trackU]
      rcases hR : R.dOutputs ν with _ | ⟨o, os⟩
      · exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      · rw [hR] at hlen
        simp only [List.length_cons] at hlen
        simp only [List.headD_cons, List.tail_cons]
        exact dim_le_pow hdmax _ _ (by omega)
/-- **The comb of the children of a node is of the level of its number of leaves.** -/
theorem combU_bounded {E Dκ Bκ Dv Bv dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : (R.dimMax dmax + 1) ^ R.lenMax * (R.dimMax dmax + 1) ^ R.lenMax * ((recPres L).dimension *
      (recPres L).dimension * (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg *
        sNum (recPres L) * sNum (recPres L)) ≤ E) (ν : DNode R) (d : ℕ) :
    ∀ (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
      (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)) (dimsRev : List ℕ) (tacc : ITree V.pieces)
      (acc : V.VTrack tacc) (kacc : ℕ),
      outs.length ≤ R.lenMax → kacc ≤ (R.dimMax dmax + 1) ^ (R.lenMax - outs.length) →
      acc.dim ≤ (R.dimMax dmax + 1) ^ (R.lenMax - outs.length) → V.TrackBounded E tacc.leaves.length acc →
      V.TrackBounded E (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).leaves.length
        (V.combU ν d dimsRev acc kacc cs outs ts ps)
  | [], _, _, _, _, _, _, _, _, _, _, hacc => hacc
  | [c], outs, ts, ps, dimsRev, tacc, acc, kacc, _, _, had, hacc => by
    have hpow : (R.dimMax dmax + 1) ^ (R.lenMax - outs.length) ≤ (R.dimMax dmax + 1) ^ R.lenMax :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)
    refine trackBounded_node hκ0 hEn hEn' acc (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))) d (fun e b₁ b₂ => R.dCoeff laws ν e
          (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev) (b₁ * R.dEdgeDim (outs.headD none) + b₂))) ?_
      hacc (trackU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' _ c _ _) (had.trans hpow) ?_
    · exact fun i b₁ b₂ => hκ _ (R.dCoeff_mem laws ν i _)
    · rw [dim_trackU]
      exact dim_le_pow hdmax _ _ one_le_lenMax
  | c :: c' :: cs, outs, ts, ps, dimsRev, tacc, acc, kacc, hol, hk, had, hacc => by
    have hpow : (R.dimMax dmax + 1) ^ (R.lenMax - outs.length) ≤ (R.dimMax dmax + 1) ^ R.lenMax :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)
    have hnext : kacc * R.dEdgeDim (outs.headD none) ≤ (R.dimMax dmax + 1) ^ (R.lenMax - outs.tail.length) := by
      rcases outs with _ | ⟨o, os⟩
      · simp only [List.headD_nil, List.tail_nil, RecordDatum.dEdgeDim, Nat.mul_one]
        exact hk
      · simp only [List.headD_cons, List.tail_cons]
        simp only [List.length_cons] at hol hk
        have he : R.lenMax - os.length = R.lenMax - (os.length + 1) + 1 := by omega
        rw [he, pow_succ]
        exact Nat.mul_le_mul hk ((R.dEdgeDim_le hdmax o).trans (Nat.lt_succ_self _).le)
    refine combU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' ν d (c' :: cs) outs.tail (ts.drop c.leaves)
      (ps.drop (countSome (ts.take c.leaves))) (R.dEdgeDim (outs.headD none) :: dimsRev) _
      (.node acc (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))
        (kacc * R.dEdgeDim (outs.headD none))
        fun i b₁ b₂ => if i = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0)
      (kacc * R.dEdgeDim (outs.headD none)) ?_ hnext hnext ?_
    · rw [List.length_tail]
      omega
    · refine trackBounded_node hκ0 hEn hEn' acc _ _ _ ?_ hacc
        (trackU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' _ c _ _) (had.trans hpow) ?_
      · intro i b₁ b₂
        split_ifs
        · exact hκ _ (R.one_mem_coeffVals laws)
        · exact hκ _ (R.zero_mem_coeffVals laws)
      · rw [dim_trackU]
        exact dim_le_pow hdmax _ _ one_le_lenMax
end

/-! ## The vectors carried by a node -/

/-- **The vectors carried by a node of level `σ` are operators of the cubic budget**, for `R`-line matrices of one
bound `(DΓ, BΓ)` and `7 · size Q ≤ Kv`, `Q` dominating the constants. -/
theorem vops_opBounded {E σ Kv DΓ BΓ dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (hΓ : ∀ G ∈ Γ, MatBound (recPres L) DΓ BΓ G)
    (hKv : 7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2) ≤ Kv)
    {t : ITree V.pieces} (S : V.VTrack t) (hS : V.TrackBounded E σ S) (hσ : 1 ≤ σ) (hw : t.word.length ≤ σ) :
    ∀ v ∈ S.vops Γ, OpBounded Kv σ v := by
  classical
  obtain ⟨D, B, hm, hD0, hD, hB⟩ := hS
  set Q := E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension + Fintype.card R.Reg + dmax + 2
    with hQdef
  have hQ1 : 1 ≤ Q := by omega
  have hQm : ∀ x, Q ^ x ≤ 2 ^ (Nat.size Q * x) := fun x => by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self Q).le x
  have hEQ : ∀ x, E ^ x ≤ Q ^ x := fun x => Nat.pow_le_pow_left (by omega) x
  have hcube : σ + 1 ≤ (σ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  intro v hv
  unfold VTrack.vops at hv
  obtain ⟨G, hG, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hv
  have hGb := hΓ G hG
  have hL : MatBound (recPres L) DΓ BΓ (R.lineInsert (W := WordIdx R.letterDim (t.word.map V.base)) G) := by
    refine ⟨hGb.1, fun p q => ?_⟩
    simp only [RecordDatum.lineInsert, Matrix.of_apply]
    split_ifs
    · rw [mul_one]
      exact hGb.2 _ _
    · rw [mul_zero]
      exact (recPres L).coordinateBound_zero _ _ hGb.1
  have hprod := hL.mul (hm b b.isLt)
  have hcard : Fintype.card (R.Reg × WordIdx R.letterDim (t.word.map V.base)) ≤ Q ^ (σ + 1) := by
    rw [Fintype.card_prod, pow_succ, mul_comm]
    have h1 := card_wordIdx_le R.letterDim hdmax (t.word.map V.base)
    rw [List.length_map] at h1
    exact Nat.mul_le_mul (h1.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right hQ1 hw))) (by omega)
  refine ⟨_, _, hprod, ?_, ?_⟩
  · calc DΓ * D * sDen (recPres L) = (DΓ * sDen (recPres L)) * D := by ring
      _ ≤ (Q * Q) * Q ^ (2 * σ - 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (hD.trans (hEQ _))
      _ = Q ^ (2 * σ + 1) := by
        rw [← pow_two, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (Nat.size Q * (2 * σ + 1)) := hQm _
      _ ≤ 2 ^ (Kv * (σ + 1) ^ 3) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc Nat.size Q * (2 * σ + 1) ≤ (7 * Nat.size Q) * (σ + 1) := by nlinarith
          _ ≤ Kv * (σ + 1) ^ 3 := Nat.mul_le_mul hKv hcube
  · have hinner : (recPres L).dimension * (recPres L).dimension * BΓ * B * sNum (recPres L) ≤
        Q ^ 4 * Q ^ (2 * σ - 1) := by
      calc (recPres L).dimension * (recPres L).dimension * BΓ * B * sNum (recPres L)
          = ((recPres L).dimension * (recPres L).dimension * BΓ * sNum (recPres L)) * B := by ring
        _ ≤ (Q * Q * Q * Q) * Q ^ (2 * σ - 1) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)) (hB.trans (hEQ _))
        _ = Q ^ 4 * Q ^ (2 * σ - 1) := by ring
    calc Fintype.card (R.Reg × WordIdx R.letterDim (t.word.map V.base)) * ((recPres L).dimension *
          (recPres L).dimension * BΓ * B * sNum (recPres L))
        ≤ Q ^ (σ + 1) * (Q ^ 4 * Q ^ (2 * σ - 1)) := Nat.mul_le_mul hcard hinner
      _ = Q ^ (3 * σ + 4) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (Nat.size Q * (3 * σ + 4)) := hQm _
      _ ≤ 2 ^ (Kv * (σ + 1) ^ 3) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc Nat.size Q * (3 * σ + 4) ≤ (7 * Nat.size Q) * (σ + 1) := by nlinarith
          _ ≤ Kv * (σ + 1) ^ 3 := Nat.mul_le_mul hKv hcube

end VerShared

end SymPlGH.Evaluation.Odd.Record

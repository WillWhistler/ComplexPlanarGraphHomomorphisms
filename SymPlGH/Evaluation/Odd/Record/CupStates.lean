module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStates
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint

/-!
# The distributed tree of the adjoint of a cap system

See Section 15.

The adjoint `v = C_0^*` of the unit value of a cap system is a cup state: read from the outside
in, each cap becomes the adjoint coupon inserted at the multiplier position of its gap. Its
distributed tree lives on the canonical slot word of the word (a multiplier position before,
between and after the letters).

* `slotAction_star`: the slot permutations commute with the involution of `R`.
* `twisted_adj`, `adj_growOp`: the adjoint of a coupon at one position is the
  adjoint coupon at the same position.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The involution of `R` -/

/-- Left multiplication by `y` applied to the unit is `y`. -/
theorem leftMulR_mulVec_unit (y : R.Reg → L.K) : leftMulR (R.regAlgebra laws) y *ᵥ R.unit = y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, leftMulR, regAlgebra, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ a, ∑ b, R.mul i (a, b) * y a * R.unit b = (∑ b, R.unit b * R.mul i (a, b)) * y a := by
    intro a
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h, laws.mul_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

include laws in
/-- **The slot permutations commute with the involution.** -/
theorem slotAction_star (g : R.Perms) (x : R.Reg → L.K) :
    R.slotAction g *ᵥ R.star x = R.star (R.slotAction g *ᵥ x) := by
  have hinv : R.slotAction g * R.slotAction g⁻¹ = 1 := by
    rw [← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one]
  have hconj : ∀ y, leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ y) =
      R.slotAction g * leftMulR (R.regAlgebra laws) y * R.slotAction g⁻¹ := by
    intro y
    rw [R.slotAction_leftMul laws, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have h : leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ R.star x) =
      leftMulR (R.regAlgebra laws) (R.star (R.slotAction g *ᵥ x)) := by
    rw [hconj, ← R.adj_leftMul laws, ← R.adj_leftMul laws, hconj, R.adj_mul, R.adj_mul,
      R.adj_slotAction laws, R.adj_slotAction laws, inv_inv, Matrix.mul_assoc]
  have := congrArg (· *ᵥ R.unit) h
  simpa only [R.leftMulR_mulVec_unit laws] using this

/-! ## Adjoints of twisted and right-linear maps -/

section Adjoint

variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- **The adjoint of a map twisted by `h` is twisted by `h⁻¹`.** -/
theorem twisted_adj {X : Matrix (R.Reg × V) (R.Reg × Y) L.K} {h : R.Perms} (hX : R.Twisted laws h X) :
    R.Twisted laws h⁻¹ (R.adj X) := by
  intro x
  set y := R.slotAction h⁻¹ *ᵥ R.star x
  have hy : R.slotAction h *ᵥ y = R.star x := by
    rw [Matrix.mulVec_mulVec, ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one,
      Matrix.one_mulVec]
  have h1 := congrArg R.adj (hX y)
  rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_kronecker, R.adj_one, R.adj_one,
    R.adj_leftMul laws, R.adj_leftMul laws, hy, RecordDatum.star_star laws] at h1
  have h2 : R.star y = R.slotAction h⁻¹ *ᵥ x := by
    rw [← R.slotAction_star laws, RecordDatum.star_star laws]
  rw [h2] at h1
  exact h1.symm

end Adjoint


/-! ## The adjoint of a coupon at one position -/

/-- **The passages of words are unitary.** -/
theorem wordPassage_cinv_adj : ∀ w : List (Fin R.letters),
    (wordPassage (R.refPassage laws) w).cinv = R.adj (wordPassage (R.refPassage laws) w).c
  | [] => by
    ext ⟨u, v⟩ ⟨v', u'⟩
    simp only [wordPassage, RefPassage.trivial, adj, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    by_cases h : u = u' <;> simp [h, eq_comm]
  | a :: w => by
    ext ⟨u, z, z'⟩ ⟨⟨y, y'⟩, v⟩
    change ((R.refPassage laws a).cable (wordPassage (R.refPassage laws) w)).cinv (u, (z, z'))
      ((y, y'), v) = R.conj (((R.refPassage laws a).cable (wordPassage (R.refPassage laws) w)).c
        ((y, y'), v) (u, (z, z')))
    rw [RefPassage.cable_cinv_apply, RefPassage.cable_c_apply, map_sum, wordPassage_cinv_adj w]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [map_mul, adj, Matrix.map_apply, Matrix.transpose_apply, refPassage]

/-- The adjoint of a right extension is the right extension of the adjoint. -/
theorem adj_extendRight {Y V W : Type} [DecidableEq W] (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.adj (R.extendRight X W) = R.extendRight (R.adj X) W := by
  ext ⟨r, y, w⟩ ⟨b, v, w'⟩
  simp only [adj, extendRight, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_mul]
  by_cases h : w = w' <;> simp [h, eq_comm]

include laws in
/-- **The adjoint of a loop through a unitary passage** is the loop of the adjoint. -/
theorem adj_loopMap {Y W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] (P : RefPassage R.Reg Y L.K) (hP : P.cinv = R.adj P.c)
    (Z : Matrix (R.Reg × W') (R.Reg × W) L.K) :
    R.adj (R.loopMap P Z) = R.loopMap P (R.adj Z) := by
  have hc : ∀ p q, R.conj (P.c p q) = P.cinv q p := by
    intro p q
    rw [hP]
    rfl
  have hci : ∀ p q, R.conj (P.cinv p q) = P.c q p := by
    intro p q
    rw [hP]
    exact R.conj_conj laws _
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  simp only [adj, Matrix.map_apply, Matrix.transpose_apply]
  rw [R.loopMap_apply, R.loopMap_apply]
  simp only [map_sum, map_mul, hc, hci, Matrix.map_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The adjoint of a growth operator is the growth operator of the adjoint. -/
theorem adj_growOp (l r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.adj (R.growOp laws l r X) = R.growOp laws l r (R.adj X) := by
  simp only [growOp, RecordDatum.adj_submatrix, R.adj_extendRight,
    R.adj_loopMap laws _ (R.wordPassage_cinv_adj laws l)]


/-! ## The canonical slot word of a cup state -/

namespace SlotWord

variable {n : ℕ}

/-- The canonical slot word of a word without its last multiplier position. -/
def initSlots : ∀ l : List (Fin n), SlotWord l
  | [] => .nil
  | a :: l => .mult (.letter a (initSlots l))

/-- Plain slot words concatenate. -/
theorem plain_append : ∀ (V r : List (Fin n)), (plain V).append (plain r) = plain (V ++ r)
  | [], _ => rfl
  | a :: V, r => by
    change SlotWord.letter a (SlotWord.mult ((plain V).append (plain r))) = _
    rw [plain_append V r]
    rfl

/-- **The gap after `l`** in the canonical slot word of `l r`. -/
theorem canon_split (r : List (Fin n)) : ∀ l : List (Fin n),
    canon ((l ++ []) ++ r) =
      ((initSlots l).append (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append (plain r)
  | [] => rfl
  | a :: l => by
    change SlotWord.mult (SlotWord.letter a (canon ((l ++ []) ++ r))) = _
    rw [canon_split r l]
    rfl

/-- **Inserting the canonical slot word of `V` at the gap** gives the canonical slot word. -/
theorem canon_insert (V r : List (Fin n)) : ∀ l : List (Fin n),
    ((initSlots l).append (SlotWord.nil.append (canon V))).append (plain r) = canon ((l ++ V) ++ r)
  | [] => by
    change SlotWord.mult ((plain V).append (plain r)) = _
    rw [plain_append]
    rfl
  | a :: l => by
    change SlotWord.mult (SlotWord.letter a
      (((initSlots l).append (SlotWord.nil.append (canon V))).append (plain r))) = _
    rw [canon_insert V r l]
    rfl

end SlotWord

/-- The slot types of the initial slots of a word have twice the length of the word. -/
theorem length_slotTypes_initSlots : ∀ l : List (Fin R.letters),
    (R.slotTypes (SlotWord.initSlots l)).length = 2 * l.length
  | [] => rfl
  | a :: l => by
    change (none :: some a :: R.slotTypes (SlotWord.initSlots l)).length = _
    rw [List.length_cons, List.length_cons, length_slotTypes_initSlots l]
    simp only [List.length_cons]
    ring

/-- **A cup tree represents a map from the empty word** on the canonical slot word of its word,
or the map vanishes. -/
def CupRep {w : List (Fin R.letters)} (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Option (DTree (DNode R) × List (Option (Fin R.letters))) → Prop
  | none => M = 0
  | some (T, ts) => ts = R.slotTypes (canon w) ∧ DTree.WF (R.distAlphabet laws) T ∧
      T.leaves = ts.length ∧ DTree.leafDims (R.distAlphabet laws) 1 T = ts.map R.posDim ∧
      DTree.Typed (R.distAlphabet laws) none T ∧
      DTree.leafTypes (R.distAlphabet laws) none T = ts.map some ∧
      ∀ τ, (fun p => M p (τ, ())) =
        ∑ d, DTree.sem (R.distAlphabet laws) T 0 (R.encS (canon w) d) • R.chainCol laws (canon w) d τ

/-- A cup representation is a tree representation. -/
theorem cupRep_treeRep {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    ∀ o, R.CupRep laws M o → R.TreeRep laws M o
  | none, h => h
  | some _, ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨canon w, h1, h2, h3, h4, h5, h6, h7⟩

/-- The cup representation without a tree holds exactly for the zero matrix. -/
theorem cupRep_none {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.CupRep laws M none ↔ M = 0 := Iff.rfl

/-- The chain unit of a multiplication of the empty word at `ρ` is the basis vector at `ρ`. -/
theorem chainUnit_mult_nil (ρ : R.Reg) :
    R.chainUnit laws (.mult .nil) (ρ, ()) = Pi.single (ρ, ()) 1 := by
  rw [R.chainUnit_mult laws, R.chainUnit_nil laws]
  funext ⟨r, u⟩
  rw [kron_one_mulVec_apply]
  simp only [leftMulR, regAlgebra, Matrix.of_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := laws.mul_unit r ρ
  rw [show ∑ x, R.mul r (ρ, x) * R.unit x = ∑ b, R.unit b * R.mul r (ρ, b) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  simp [Prod.ext_iff]

/-- The multiplication column. -/
theorem multColumn_mult {W : Type} [Fintype W]
    (X : Matrix (R.Reg × W) (R.Reg × WordIdx R.letterDim []) L.K)
    (dc : R.SIdx (SlotWord.mult (SlotWord.nil (n := R.letters)))) :
    R.multColumn [] X ((R.encS (.mult .nil) dc).headD 0) = X *ᵥ R.chainUnit laws (.mult .nil) dc := by
  obtain ⟨ρ, u⟩ := dc
  funext q
  rw [R.chainUnit_mult_nil laws]
  have hr : (X *ᵥ Pi.single (ρ, ()) 1) q = X q (ρ, ()) := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hr]
  simp only [multColumn, encS, List.headD_cons, wordOfCodes, R.regAt_val]

/-- **The cup tree after a coupon inserted at the gap after `n` letters.** -/
def growAtGap (acc : DTree (DNode R) × List (Option (Fin R.letters))) (n : ℕ) (h : R.Perms)
    (ν : DNode R) (V : List (Fin R.letters)) : DTree (DNode R) × List (Option (Fin R.letters)) :=
  (R.twistFrom laws h 0 (acc.2.take (2 * n))
      (DTree.subst (2 * n) (DTree.star (R.distAlphabet laws) ν) acc.1),
    acc.2.take (2 * n) ++ R.slotTypes (canon V) ++ acc.2.drop (2 * n + 1))

/-- A growth at a gap, split. -/
theorem growAtGap_split {l r V : List (Fin R.letters)} (h : R.Perms) (ν : DNode R)
    (T : DTree (DNode R)) :
    R.growAtGap laws (T, R.slotTypes (canon ((l ++ []) ++ r))) l.length h ν V =
      (R.growTree laws (SlotWord.initSlots l) .nil h ν T, R.slotTypes (canon ((l ++ V) ++ r))) := by
  rw [← SlotWord.canon_insert V r l, SlotWord.canon_split r l]
  have hnil : R.slotTypes ((SlotWord.initSlots l).append (SlotWord.nil (n := R.letters))) =
      R.slotTypes (SlotWord.initSlots l) := by
    simp [R.slotTypes_append, slotTypes]
  have hts : R.slotTypes (((SlotWord.initSlots l).append
      (SlotWord.nil.append (SlotWord.mult SlotWord.nil))).append (plain r)) =
      R.slotTypes (SlotWord.initSlots l) ++ none :: R.slotTypes (plain r) := by
    simp [R.slotTypes_append, slotTypes]
  have hl := R.length_slotTypes_initSlots l
  simp only [growAtGap, growTree, hnil, hts]
  rw [← hl]
  simp [R.slotTypes_append, slotTypes]

/-- **The cup step on representing trees**: a coupon from the empty word inserted at the gap. -/
theorem rep_cupAt {l r V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim []) L.K) (h : R.Perms)
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) V) X)
    (ν : DNode R) (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some)
    (hin : R.dInput ν = some none)
    (hcoef : ∀ e js, R.dCoeff laws ν e js = R.canonCoeff V (R.multColumn [] X e) js)
    (M : Matrix (R.Reg × WordIdx R.letterDim ((l ++ []) ++ r)) (R.Reg × Unit) L.K)
    (acc : DTree (DNode R) × List (Option (Fin R.letters))) (hrep : R.CupRep laws M (some acc)) :
    R.CupRep laws (R.growOp laws l r X * M) (some (R.growAtGap laws acc l.length h ν V)) := by
  obtain ⟨T, ts⟩ := acc
  obtain ⟨rfl, hT, hlv, hdims, hty, htys, hcol⟩ := hrep
  rw [R.growAtGap_split laws h ν T]
  rw [SlotWord.canon_split r l] at hlv hdims htys hcol
  obtain ⟨g1, g2, g3⟩ := R.growTree_shape laws (SlotWord.initSlots l) .nil (.mult .nil) (plain r) h ν
    rfl hν T hT hlv hdims
  obtain ⟨y1, y2⟩ := R.growTree_typed laws (SlotWord.initSlots l) .nil (.mult .nil) (plain r) h ν
    rfl hν hin T hT hlv hty htys
  rw [SlotWord.canon_insert V r l] at g2 g3 y2
  refine ⟨rfl, g1, g2, g3, y1, y2, fun τ => ?_⟩
  have hcoef' : ∀ (dc : R.SIdx (SlotWord.mult (SlotWord.nil (n := R.letters))))
      (dV : R.SIdx (canon V)),
      R.dCoeff laws ν ((R.encS (.mult .nil) dc).headD 0) (R.encS (canon V) dV) =
        R.canonVec (X *ᵥ R.chainUnit laws (.mult .nil) dc) dV := by
    intro dc dV
    rw [hcoef]
    simp only [canonCoeff, R.decodeS_encS]
    rw [R.multColumn_mult laws]
  have hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim none), f q =
      ∑ dc : R.SIdx (SlotWord.mult (SlotWord.nil (n := R.letters))),
        f ((R.encS (.mult .nil) dc).headD 0) := by
    intro f
    rw [R.sum_range_mult]
    erw [R.sum_SIdx_mult]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    erw [R.sum_SIdx_nil]
    rfl
  rw [R.col_mul, hcol τ]
  have key := (R.chainCol_growTree laws (SlotWord.initSlots l) .nil (.mult .nil) (plain r) h X ν rfl
    hν hX hXr hcoef' hsum (fun _ => rfl) T hT hlv hdims τ).symm
  rw [key, SlotWord.canon_insert V r l]


/-! ## The cup tree of a cap system -/

/-- **The cup tree after one cap**, read from the outside in: the adjoint coupon at the gap, or
`none` when rule 1 makes the step vanish. -/
def cupStep (acc : DTree (DNode R) × List (Option (Fin R.letters))) :
    ∀ {v w : List (Fin R.letters)} (B : Expr R.signature v w),
      Expr.Labels R.Perms R.readerCount B → Option (DTree (DNode R) × List (Option (Fin R.letters)))
  | _, _, .tensor (.tensor (.id l) (.coupon k)) (.id _), ℓ =>
      if R.StepOk (Expr.coupon k) ℓ then
        some (R.growAtGap laws acc l.length ℓ.2.1.2.2⁻¹ (.cup k ℓ.2.1.2.2) (R.signature.input k))
      else none
  | _, _, _, _ => none

/-- **The cup tree of a cap system at labels** (the adjoint of its unit value), with the types of
its leaf positions, or `none` when rule 1 makes the term vanish. -/
def cupTreeOf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → Option (DTree (DNode R) × List (Option (Fin R.letters)))
  | _, _, .id _, g =>
      if (1 : R.Perms) = g then some (DTree.star (R.distAlphabet laws) .cupRoot, [none]) else none
  | _, _, .comp B rest, ℓ =>
      if R.topLabel rest ℓ.2.2 * R.topLabel B ℓ.2.1 = ℓ.1 then
        (cupTreeOf rest ℓ.2.2).bind fun A => R.cupStep laws A B ℓ.2.1
      else none
  | _, _, _, _ => none

/-- A cup step with cast words. -/
theorem cupStep_cast (acc : DTree (DNode R) × List (Option (Fin R.letters)))
    {l r u V V' : List (Fin R.letters)} (h : V = V') (X : Expr R.signature u V)
    (ℓ' : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u V')) (Expr.id r))) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)),
      R.cupStep laws acc
          (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u V')) (Expr.id r)) ℓ' =
        R.cupStep laws acc (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ ∧
      (R.StepOk (h ▸ X : Expr R.signature u V') ℓ' ↔ R.StepOk X ℓ) ∧
      R.topLabel (h ▸ X : Expr R.signature u V') ℓ'.2.1.2.2 = R.topLabel X ℓ.2.1.2.2 ∧
      ∀ e, R.multColumn V' (R.adj (R.termX laws (h ▸ X : Expr R.signature u V') ℓ'.2.1.2.2)) e =
        R.multColumn V (R.adj (R.termX laws X ℓ.2.1.2.2)) e := by
  subst h
  exact ⟨ℓ', rfl, Iff.rfl, rfl, fun _ => rfl⟩

/-- The empty cup state. -/
theorem cupRep_root :
    R.CupRep laws (w := [])
      (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)
      (some (DTree.star (R.distAlphabet laws) .cupRoot, [none])) := by
  refine ⟨rfl, R.wf_star laws _, rfl, ?_, R.typed_star laws _, R.leafTypes_star laws _ _, fun τ => ?_⟩
  · rw [R.leafDims_star laws]
    rfl
  change (fun p => (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)
    p (τ, ())) = ∑ d, DTree.sem (R.distAlphabet laws) (DTree.star (R.distAlphabet laws) .cupRoot) 0
      (R.encS (SlotWord.mult (SlotWord.nil (n := R.letters))) d) •
      R.chainCol laws (SlotWord.mult (SlotWord.nil (n := R.letters))) d τ
  have hs : ∀ ρ : R.Reg, DTree.sem (R.distAlphabet laws) (DTree.star (R.distAlphabet laws) .cupRoot) 0
      (R.encS (SlotWord.mult (SlotWord.nil (n := R.letters))) (ρ, ())) = R.unit ρ := by
    intro ρ
    rw [R.sem_star_encS laws .cupRoot (SlotWord.mult SlotWord.nil) rfl]
    simp only [encS, dCoeff, R.regAt_val]
  have hc : ∀ (ρ r : R.Reg) (u : WordIdx R.letterDim []),
      R.chainCol laws (SlotWord.mult (SlotWord.nil (n := R.letters))) (ρ, ()) τ (r, u) =
        R.mul r (ρ, τ) := by
    intro ρ r u
    rw [R.chainCol_mult laws, kron_one_mulVec_apply]
    simp only [chainCol, chain, leftMulR_single, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  funext ⟨r, u⟩
  have hR : (∑ d, DTree.sem (R.distAlphabet laws) (DTree.star (R.distAlphabet laws) .cupRoot) 0
      (R.encS (SlotWord.mult (SlotWord.nil (n := R.letters))) d) •
        R.chainCol laws (SlotWord.mult (SlotWord.nil (n := R.letters))) d τ) (r, u) =
      if r = τ then 1 else 0 := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    erw [R.sum_SIdx_mult]
    simp only [R.sum_SIdx_nil, hs, hc]
    rw [laws.unit_mul r τ]
  show (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)
    (r, u) (τ, ()) = _
  rw [hR, Matrix.one_apply]
  by_cases h : r = τ
  · subst h
    simp
  · simp [h]

/-- **The cup tree of a cap system represents the adjoint of its unit value** (Section 15): column
by column `C_0^*(e_τ) = Σ_d T(d) K_{canon w}(e_d)(τ)`, or `C_0 = 0` by
rule 1. -/
theorem cupTreeOf_rep {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ ℓ, R.CupRep laws (R.adj (R.termX laws c ℓ)) (R.cupTreeOf laws c ℓ) := by
  induction hc with
  | done =>
    intro g
    rw [R.atUnit_term_id laws]
    simp only [cupTreeOf]
    by_cases h1 : (1 : R.Perms) = g
    · rw [ite_eq_left h1, ite_eq_left h1, R.adj_one]
      exact R.cupRep_root laws
    · rw [ite_eq_right h1, ite_eq_right h1, R.cupRep_none]
      ext i j
      simp [adj]
  | @cap l r k hk rest hrest ih =>
    intro ℓ
    rw [R.atUnit_term_comp laws]
    simp only [cupTreeOf]
    by_cases hc : R.topLabel rest ℓ.2.2 * R.topLabel (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) ℓ.2.1 = ℓ.1
    · rw [ite_eq_left hc, ite_eq_left hc, R.adj_mul]
      cases hA : R.cupTreeOf laws rest ℓ.2.2 with
      | none =>
        have h0 := ih ℓ.2.2
        rw [hA, R.cupRep_none] at h0
        rw [Option.bind_none, R.cupRep_none, h0, Matrix.mul_zero]
      | some A =>
        have hrep := ih ℓ.2.2
        rw [hA] at hrep
        rw [Option.bind_some]
        obtain ⟨ℓB, hst, hok, htop, hcolm⟩ := R.cupStep_cast laws A hk (Expr.coupon k) ℓ.2.1
        rw [hst, R.termX_step laws]
        by_cases hkk : R.StepOk (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1
        · rw [ite_eq_left hkk, R.adj_growOp laws]
          simp only [cupStep]
          rw [ite_eq_left (hok.mp hkk)]
          have hX : R.Twisted laws ℓB.2.1.2.2⁻¹ (R.adj (R.termX laws (hk ▸ Expr.coupon k :
              Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2)) := by
            have := R.twisted_adj laws (R.twisted_termX laws (hk ▸ Expr.coupon k :
              Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2)
            rw [htop] at this
            exact this
          have hXr := RecordDatum.rightLin_adj laws (R.term_rightLin laws (hk ▸ Expr.coupon k :
              Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2)
          exact R.rep_cupAt laws _ _ hX hXr (.cup k ℓB.2.1.2.2) rfl rfl
            (fun e js => by rw [hcolm e]; rfl) _ A hrep
        · rw [ite_eq_right hkk]
          simp only [cupStep]
          rw [ite_eq_right (fun h' => hkk (hok.mpr h')), R.cupRep_none]
          ext i j
          simp [adj, Matrix.mul_apply]
    · rw [ite_eq_right hc, ite_eq_right hc, R.cupRep_none]
      ext i j
      simp [adj]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

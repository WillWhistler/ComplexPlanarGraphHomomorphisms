module

public import SymPlGH.Decision.Compile.Bal.OrdinarySupply
public import SymPlGH.Decision.Compile.Bal.OrdPal.OrdinaryInts
public import SymPlGH.Decision.Compile.Bal.OrdPal.FrameTable
public import SymPlGH.Decision.Compile.Bal.OrdPal.FrameReadBack
public import SymPlGH.Evaluation.Frames.PhysicalLinear
public import SymPlGH.Decision.Compile.Bal.OrdPal.Sound

/-!
# The listed data of the ordinary branch at the mixed replica

See Section 43.

* **The palette literals have nonvanishing denominators** (`good_ordPal`): the entries of the replicated primitive
  states are products of the class tensors and cup coefficients read from the code at classes of the code.
* **Numberings and the reference of the corner**: the numbering of the coordinates of the letter by the flat numbers
  of the class tuples (`exists_classNum`), the casts of coordinates along the strand word (`eqIdx_symm_trans_trans`,
  `heq_eqIdx_trans`), the nonempty range of a link of a nonzero unit (`pos_of_cornerLink`) and the nonempty basis of
  a reference over a nonzero matrix algebra (`refFrobenius_k_pos`).
* **The bounds of the integers** (`rowLen_le_of`, `gen_le_wordLen_of`, `leafBound_le`), read through the projections
  of `ordParams (ordInts c)` (`ordInts_wordLen`, `ordInts_cnt`, `ordInts_litN`, `ordExtBound_le`,
  `ordDecl_within_ints`), and the listed data at a table of specifications whose ordinary entry is the ordinary rows
  (`skelSupply_ordRows_sps`).
* **The leaves at the frame** (`frame_leaf_cols`): the leaves of a literal table whose values are multiples of the
  literal values of leaf expressions are the flat matrices of generated columns of the words `A^n`.
* **The listed data at a range of the corner** (`frame_ordSupply`): over a frame input equal to the frame input of a
  mixed replica, the realized layer of the table (`exists_ordRealTable`) reads into the native span (`replica_hnat`),
  so the ordinary rows have their listed data at every skeleton within the integers `ordInts`.
* **At the replica** (`replicaSkelSupply_of_table`): the frame facts of the compressed strand of the replica
  (`replica_strand_word`, `cmp_towerR_map_real`, `cmp_real_p`, `map_cornerUnder_cmp`, `leftP_eq_rightP_tc`) and the
  natural generated matrices of the rows, the cup and `J J^†` (`replica_cutMat_of_natural`) give `ReplicaSkelSupply`.
* **At a normal form** (`replica_skelSupply_of`, `ordinarySkelSupply_ordInts`): the palette, the encoding of `X`, the
  literal table and its natural matrices at the mixed replica of a normal form presented over a number field of degree
  at most `ordL c` supply `OrdinarySkelSupply` at the integers `ordInts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat SymPlGH.Evaluation.Structural
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded
open SymPlGH.Evaluation.Ordinary hiding wlen
open SymPlGH.Assembly SymPlGH.Decision.Branch
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

/-! ### The palette literals have nonvanishing denominators -/

/-- An entry of a list of classes, with the default `0`, is a class. -/
theorem getD_lt_of_forall {k : ℕ} (hk : 0 < k) : ∀ {y : List ℕ}, (∀ C ∈ y, C < k) → ∀ n, y.getD n 0 < k
  | [], _, _ => by simpa using hk
  | a :: _, h, 0 => by simpa using h a List.mem_cons_self
  | _ :: y, h, n + 1 => by
    simpa using getD_lt_of_forall hk (y := y) (fun C hC => h C (List.mem_cons_of_mem _ hC)) n

/-- The digits of a replicated colour are classes. -/
theorem classAt_lt {k : ℕ} (hk : 0 < k) (d len idx t : ℕ) : ∀ C ∈ classAt k d len idx t, C < k := by
  intro C hC
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hC
  exact Nat.mod_lt _ hk

section Palette

variable {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ}
  (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb)
  (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y))

include Lf hr he in
/-- Every class mark number code is defined. -/
theorem good_mN (a : ℕ) {C : ℕ} (hC : C < nCls c) : NumC.Good (envOf Lv) (mN c a C) :=
  NumC.good_conj _ (NumC.good_npow _ (good_hN Lf hr he hC hC) _)

include Lf hL hr hc he in
/-- **The class tensor of a generator has a nonvanishing denominator** at target classes of the code. -/
theorem good_tensN [NeZero (nCls c)] (a i : ℕ) {y x : List ℕ} (hy : ∀ C ∈ y, C < nCls c) :
    NumC.Good (envOf Lv) (tensN c a i y x) := by
  have hg := getD_lt_of_forall (Nat.pos_of_ne_zero (NeZero.ne (nCls c))) hy
  unfold tensN
  split_ifs
  · exact good_mN Lf hr he a (hg 0)
  · exact NumC.good_ofInt _ 1
  · exact NumC.good_ofInt _ 0
  · exact NumC.good_ofInt _ 1
  · exact NumC.good_npow _ (good_hN Lf hr he (hg 0) (hg 1)) _
  · exact NumC.good_ofInt _ 1
  · exact NumC.good_ofInt _ 0
  · exact good_wN Lf hL hr hc he _ _ (hg 0)

include Lf hr he in
/-- The cup coefficients at classes of the code have nonvanishing denominators. -/
theorem good_cwLN (a : ℕ) : ∀ (ss : List Bool) (cs : List ℕ), (∀ C ∈ cs, C < nCls c) →
    NumC.Good (envOf Lv) (cwLN c a ss cs)
  | [], _, _ => NumC.good_ofInt _ 1
  | _ :: _, [], _ => NumC.good_ofInt _ 1
  | s :: ss, C :: cs, h => by
    refine NumC.good_mul _ ?_ (good_cwLN a ss cs fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))
    have hC := h C List.mem_cons_self
    unfold cwN
    split_ifs
    · exact NumC.good_npow _ (good_hN Lf hr he hC hC) _
    · exact NumC.good_ofInt _ 1

include Lf hL hr hc he in
/-- **The primitive state of a palette entry has a nonvanishing denominator** at classes of the code. -/
theorem good_sigmaN [NeZero (nCls c)] (a j : ℕ) {ys : List ℕ} (hys : ∀ C ∈ ys, C < nCls c) :
    NumC.Good (envOf Lv) (sigmaN c a j ys) := by
  have ht : ∀ C ∈ (ys.take (srcSA j).length).reverse, C < nCls c := fun C hC =>
    hys C (List.mem_of_mem_take (List.mem_reverse.1 hC))
  have hd : ∀ C ∈ ys.drop (srcSA j).length, C < nCls c := fun C hC => hys C (List.mem_of_mem_drop hC)
  refine NumC.good_mul _ ?_ (good_cwLN Lf hr he a _ _ ht)
  unfold tensAN
  split_ifs
  · exact NumC.good_conj _ (good_tensN Lf hL hr hc he _ _ ht)
  · exact good_tensN Lf hL hr hc he _ _ hd

include Lf hL hr hc he in
/-- An entry of a replicated primitive state has a nonvanishing denominator. -/
theorem good_entryNAt [NeZero (nCls c)] (i idx : ℕ) :
    NumC.Good (envOf Lv) (entryNAt pf c (ordDegAt pf c) (nCls c) i idx) := by
  have hk : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
  unfold entryNAt
  generalize List.range (ordDegAt pf c) = l
  induction l with
  | nil => exact NumC.good_ofInt _ 1
  | cons t l ih => exact NumC.good_mul _ (good_sigmaN Lf hL hr hc he _ _ (classAt_lt hk _ _ _ _)) ih

include Lf hL hr hc he in
/-- **The palette literals have nonvanishing denominators** at numbers describing the code. -/
theorem good_ordPalAt [NeZero (nCls c)] :
    ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j) := by
  intro x hx idx hidx j hj
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  simp only [palStateAt] at hidx hj ⊢
  obtain rfl : j = 0 := by omega
  have hget : ((List.range (nCls c ^ (ordDegAt pf c * lenI k))).map
      fun idx => [entryNAt pf c (ordDegAt pf c) (nCls c) k idx]).getD idx [] = [entryNAt pf c (ordDegAt pf c) (nCls c) k idx] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hidx)]
    simp
  simp only [Shape.lnum, hget, List.getD_cons_zero]
  exact good_entryNAt pf Lf hL hr hc he k idx

/-- `good_ordPalAt` at the period of the procedure. -/
theorem good_ordPal {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ} (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb) (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y)) [NeZero (nCls c)] :
    ∀ x ∈ ordPal c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j) :=
  good_ordPalAt codePeriod (qb := qb) (D := D) (Lf := Lf) (c := c) (Lv := Lv) (hL := hL) (hr := hr) (hc := hc) (he := he)

include Lf hL hr hc he in
/-- **The class chart at the class of a row of a tuple lift** is the tuple of the code classes of its digits. -/
theorem tupleClassEquiv_symm_rowClass {d q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dq : Fin q' ≃ (Fin d → Fin qb)) (dc : Fin Lr.order ≃ (Fin d → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t)) (x : Fin q') :
    (tupleClassEquiv Lf hL hr hc he Lr dc).symm (Lr.rowClass x) =
      fun t => ⟨clsN c (dq x t), (clsN_spec Lf.toPeriodicLift hL hr hc he (dq x t)).1⟩ := by
  rw [Equiv.symm_apply_eq, tupleClassEquiv, Equiv.trans_apply, Equiv.eq_symm_apply, hcls]
  funext t
  exact (codeClassEquiv_clsN Lf hL hr hc he (dq x t)).symm

include Lf hL hr hc he in
/-- Every class of the code is the class of a row. -/
theorem clsN_surjective : Function.Surjective fun x : Fin qb =>
    (⟨clsN c x, (clsN_spec Lf.toPeriodicLift hL hr hc he x).1⟩ : Fin (nCls c)) := fun C =>
  ⟨repF hr C.isLt, Fin.ext (clsN_rep Lf.toPeriodicLift hL hr hc he C.isLt)⟩

end Palette

/-! ### Numberings and the reference of the corner -/

/-- **A numbering of the class tuples by their flat numbers**, read through the tuple classes `E`. -/
theorem exists_classNum {d k n m : ℕ} (hk : 0 < k) (E : (Fin d → Fin k) ≃ Fin n)
    (hq : Fintype.card (Fin d → Fin k) = m) :
    ∃ e : Fin n ≃ Fin m, (∀ y, (e (E y) : ℕ) = ColNum.num y) ∧
      ∀ x, (e x : ℕ) = tupleIdx k (List.ofFn fun t => (E.symm x t : ℕ)) :=
  ⟨E.symm.trans ((ColNum.num (C := Fin d → Fin k)).trans (finCongr hq)), fun y => by simp,
    fun x => by simp [replicaNum_val hk]⟩

/-- The cast of the coordinates along an equality of words, undone. -/
theorem eqIdx_symm_trans_trans {Λ : Type} (dim : Λ → ℕ) {W W' : Word Λ} (h : W = W') {β : Type*}
    (e : Word.Index dim W' ≃ β) : (eqIdx dim h).symm.trans ((eqIdx dim h).trans e) = e := by
  rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]

/-- The cast of the coordinates along an equality of words is heterogeneously the identity. -/
theorem heq_eqIdx_trans {Λ : Type} (dim : Λ → ℕ) {W W' : Word Λ} (h : W = W') {β : Type*}
    (J : Word.Index dim W' ≃ β) : HEq ((eqIdx dim h).trans J) J := by
  subst h
  exact heq_of_eq (Equiv.ext fun _ => rfl)

section Link

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  {G : BimFunctor d F} {o : 𝟙_ C ⟶ 𝟙_ C} {r : ℕ} {V : Matrix X (Fin r) ℂ} {hp : V * Vᴴ ∈ A}

/-- **The range of the link of a nonzero unit projection is not empty.** -/
theorem pos_of_cornerLink (hl : CornerLink G o hp) (ho : o ≠ 0) : 0 < r := by
  refine Nat.pos_of_ne_zero fun h0 => pA_ne_zero_of_link hl ho ?_
  subst h0
  exact Subtype.ext (Matrix.ext fun i j => by simp [Matrix.mul_apply])

end Link

/-- **A reference over a nonzero matrix algebra has a nonempty basis.** -/
theorem refFrobenius_k_pos {r : ℕ} (hr : 0 < r) {A : StarSubalgebra ℂ (Matrix (Fin r) (Fin r) ℂ)}
    (F : RefFrobenius A) : 0 < F.k := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hs := F.sum_sq
  have he : IsEmpty (Fin F.k) := h0 ▸ Fin.isEmpty'
  rw [Fintype.sum_empty] at hs
  have h1 := congrArg (fun x : A => (x : Matrix (Fin r) (Fin r) ℂ) ⟨0, hr⟩ ⟨0, hr⟩) hs
  simp at h1

/-! ### The bounds of the integers -/

/-- **The letters of a row** are at most twice the bound of the leaves plus eight. -/
theorem rowLen_le_ofAt {c : SheetCode} {nl B : ℕ} {len : ℕ → ℕ} (hB : ∀ b < nl, len b ≤ B) {ρ : ORow}
    (hρ : ρ ∈ oRowsAt pf c nl) : rowLen len ρ ≤ 2 * B + 8 := by
  simp only [oRowsAt, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_nil_iff, or_false] at hρ
  rcases hρ with (((rfl | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨k, -, rfl⟩) | rfl
  · simp [rowLen]
  · have := hB a ha
    have := hB b hb
    simp only [rowLen]
    omega
  · have := hB a ha
    simp only [rowLen]
    omega
  · have h1 := length_encCodes_le 0 (palSorts k)
    rw [palSorts_length] at h1
    have := lenI_le k
    simp only [rowLen]
    omega
  · simp [rowLen]

/-- **The generators of the realized layer fit the word bound** when the leaves of the table have at most `2^D · 8`
letters. -/
theorem gen_le_wordLen_ofAt {c : SheetCode} {Lv : List ℝ} {T : OrdLitTableAt pf c Lv} {κ : Type} {iA : κ}
    (hT : ∀ b < T.nl, T.len b ≤ 2 ^ ordLeafDAt pf c * 8) {X Y : Word (Bool ⊕ κ)}
    (h : ∃ n m : ℕ, X = lwA (.inr iA) n ∧ Y = lwA (.inr iA) m ∧
      (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) :
    (leaves X).length + (leaves Y).length ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) := by
  obtain ⟨n, m, rfl, rfl, h⟩ := h
  refine gen_le_wordLenAt pf c (.inr iA) ?_
  rcases h with h | ⟨ρ, hρ, rfl, rfl⟩
  · exact .inl h
  · exact .inr ⟨hT _ (T.leaf_lt ρ hρ), rowLen_le_ofAt pf hT hρ⟩

/-- The word bound of the integers of the ordinary branch. -/
theorem ordInts_wordLenAt (c : SheetCode) :
    (ordParams (ordIntsAt pf c)).2.2.2.1 = ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) := by
  simp only [ordParams, ordIntsAt, ordIntsOfAt]

/-- The count bound of the integers of the ordinary branch. -/
theorem ordInts_cntAt (c : SheetCode) : (ordParams (ordIntsAt pf c)).2.2.2.2.1 = ordCntAt pf c := by
  simp only [ordParams, ordIntsAt, ordIntsOfAt]

/-- The literal size bound of the integers of the ordinary branch. -/
theorem ordInts_litNAt (c : SheetCode) : (ordParams (ordIntsAt pf c)).2.2.2.2.2.1 = ordLitNAt pf c := by
  simp only [ordParams, ordIntsAt, ordIntsOfAt]

/-- **The extension bound of the integers fits the ordinary extension** at the skeleton bound `pairBnd`, with at most
`ordLeafD c` leaves of literal size at most `ordLeafLT c`. -/
theorem ordExtBound_leAt (c : SheetCode) :
    extBound ordDataT (ordExtEAt pf c) (pairBnd (ordParams (ordIntsAt pf c)).skel) (ordParams (ordIntsAt pf c)).2.2.2.2.2.1
      (ordDataBAt pf c (pairBnd (ordParams (ordIntsAt pf c)).skel) (ordParams (ordIntsAt pf c)).2.2.2.1 (ordLeafDAt pf c)
        (ordLeafLTAt pf c)) ≤ (ordParams (ordIntsAt pf c)).2.2.2.2.2.2 := by
  simp only [ordExtraNAt, ordParams, ordIntsAt, ordInts₀At, ordIntsOfAt, PairInts.skel, le_refl]

/-- The declared slots lie within the word bound and the literal size bound of the integers. -/
theorem ordDecl_within_intsAt (c : SheetCode) (L : List ℝ) {J : FM} (hJ : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) :
    ∀ h ∈ ordDeclAt pf c L J, h.Within (ordParams (ordIntsAt pf c)).2.2.2.1 (ordParams (ordIntsAt pf c)).2.2.2.2.2.1 := by
  rw [ordInts_wordLenAt, ordInts_litNAt]
  exact ordDecl_withinAt pf c L hJ

/-- The bound of the leaves of the literal table of a lift of order `qOf c` over a field of degree at most `ordL c`. -/
theorem leafBound_leAt {c : SheetCode} {f n : ℕ} (hf : f ≤ ordLAt pf c) (hn : n = qOfAt pf c) :
    2 * 3 ^ (f * (n ^ 2) ^ 2) ≤ ordLeafDAt pf c := by
  subst hn
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hf))

/-! ### The listed data at a table of specifications -/

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ} {T : OrdLitTableAt pf c L}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

open SymPlGH.Decision.Replica in
/-- **The listed data of the ordinary branch at every skeleton**, for a table of specifications whose entry at the
ordinary branch is the ordinary rows (`skelSupply_ordRows_ext`). -/
theorem skelSupply_ordRows_spsAt {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) [NeZero (nCls c)]
    (RT : OrdRealTableAt pf G R D hz T Gs) (hk : 0 < F.k)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c L T.J).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c L T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1) {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j))
    {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet)
    (hFRT : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    (hnat : ∀ b < T.nl, ∀ M, CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M →
      fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz G R D hz [RT.codeA, RT.codeA]) (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRinAt pf RT b)) ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c))
            (posRep (ordDegAt pf c) (nCls c)) (ordNative P c))) :
    SkelSupply G R D hz prm bnd ((sps .ordinaryOdd).valid c) ((sps .ordinaryOdd).tests c) (· = L) := by
  rw [hsps, rowsSpec_valid, rowsSpec_tests]
  exact skelSupply_ordRows_extAt pf (more := ordMoreAt pf) (hmore := ordMore_computableAt pf) RT hk hGs hcnt hW hlen h2 hnl hlit
    hext hpal P hS hFRT hd hnat rfl

open SymPlGH.Decision.Replica in
/-- `skelSupply_ordRows_spsAt` at the period of the procedure. -/
theorem skelSupply_ordRows_sps {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F} {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts} {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ} {T : OrdLitTable c L} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordData ordMore ordMore_computable)) [NeZero (nCls c)]
    (RT : OrdRealTable G R D hz T Gs) (hk : 0 < F.k)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (ordDecl c L T.J).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDecl c L T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1) {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hext : extBound ordDataT (ordExtE c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataB c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPal c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j))
    {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet)
    (hFRT : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    (hnat : ∀ b < T.nl, ∀ M, CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M →
      fmul (qOf c * qOf c) (fsz G R D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz G R D hz [RT.codeA, RT.codeA]) (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRin RT b)) ∈ Submodule.span ℂ (mixedReads (ordL c) (SymPlGH.Decision.Arithmetic.mixedExp (ordL c))
            (posRep (ordDeg c) (nCls c)) (ordNative P c))) :
    SkelSupply G R D hz prm bnd ((sps .ordinaryOdd).valid c) ((sps .ordinaryOdd).tests c) (· = L) :=
  skelSupply_ordRows_spsAt codePeriod (C := C) (d := d) (K := K) (F := F) (G := G) (κ := κ) (R := R) (D := D) (z := z) (hz := hz) (prm := prm) (bnd := bnd) (c := c) (L := L) (T := T) (Gs := Gs) (sps := sps) (hsps := hsps) (RT := RT) (hk := hk) (hGs := hGs) (hcnt := hcnt) (hW := hW) (hlen := hlen) (h2 := h2) (NL := NL) (LT := LT) (hnl := hnl) (hlit := hlit) (hext := hext) (hpal := hpal) (q := q) (P := P) (hS := hS) (hFRT := hFRT) (hd := hd) (hnat := hnat)

end Supply

/-! ### The leaves at the frame -/

section FrameLeaves

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {iA : κ}

/-- **The leaves of a literal table are the flat matrices of generated columns of the words `A^n`**
(for Theorem 43.9) when the value of every leaf is a multiple of the literal value of a leaf
expression of as many letters, for
palette states and a cup of the frame ambient read as the primitive states of the palette and the entry `12`
(`frame_leaf_states`). -/
theorem frame_leaf_colsAt (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {c : SheetCode} {Lv : List ℝ} {J : FM} {pw : ℕ → Word Unit}
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c)) (cA : ℕ)
    {pv : ∀ k, Word.Mat U.alph.dim .empty (pw k)}
    {cup : Word.Mat U.alph.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpal : ∀ k, pv k ∈ U.alph.homSpan .empty (pw k))
    (hcupm : cup ∈ U.alph.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (pw k)) finOneEquiv.symm (pv k) =
      leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.tensor (.letter ()) (.letter ())))
      finOneEquiv.symm cup = palValAt pf c Lv 12)
    {T : OrdLitTableAt pf c Lv}
    (hT : ∀ b < T.nl, ∃ (x : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (x.word pw) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J pw x) :
    ∀ b < T.nl, ∃ v ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) (T.len b)),
      leafValAt pf c Lv (T.len b) (T.lit b) =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 (T.len b)).trans
          (finCongr (repSz_pow (qOfAt pf c) (T.len b) cA))) finOneEquiv.symm v := by
  intro b hb
  obtain ⟨x, μ, -, hlen, hval⟩ := hT b hb
  obtain ⟨v, hv, hxv⟩ := frame_leaf_statesAt pf L idxL hA c Lv J pw e1 cA hpal hcupm hpv hcup x
  have key : ∀ n, n = wlen (x.word pw) → ∃ v' ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) n),
      μ • ordLeafValAt pf c Lv J pw x =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 n).trans
          (finCongr (repSz_pow (qOfAt pf c) n cA))) finOneEquiv.symm v' := by
    rintro _ rfl
    exact ⟨μ • v, Submodule.smul_mem _ μ hv, by rw [hxv, matE_smul]⟩
  rw [hval]
  exact key _ hlen

/-- `frame_leaf_colsAt` at the period of the procedure. -/
theorem frame_leaf_cols {U : FrameCat.Input} {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))} {gens : Set (NaturalCat Xs)} {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)] (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι) {κ : Type} [Fintype κ] {iA : κ} (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {c : SheetCode} {Lv : List ℝ} {J : FM} {pw : ℕ → Word Unit}
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOf c)) (cA : ℕ)
    {pv : ∀ k, Word.Mat U.alph.dim .empty (pw k)}
    {cup : Word.Mat U.alph.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpal : ∀ k, pv k ∈ U.alph.homSpan .empty (pw k))
    (hcupm : cup ∈ U.alph.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (pw k)) finOneEquiv.symm (pv k) =
      leafPrim c Lv J k)
    (hcup : matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.tensor (.letter ()) (.letter ())))
      finOneEquiv.symm cup = palVal c Lv 12)
    {T : OrdLitTable c Lv}
    (hT : ∀ b < T.nl, ∃ (x : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (x.word pw) ∧
      leafVal c Lv (T.len b) (T.lit b) = μ • ordLeafVal c Lv J pw x) :
    ∀ b < T.nl, ∃ v ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) (T.len b)),
      leafVal c Lv (T.len b) (T.lit b) =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 (T.len b)).trans
          (finCongr (repSz_pow (qOf c) (T.len b) cA))) finOneEquiv.symm v :=
  frame_leaf_colsAt codePeriod (U := U) (S := S) (Ξ := Ξ) (Xs := Xs) (gens := gens) (o := o) (L := L) (idxL := idxL) (κ := κ) (iA := iA) (hA := hA) (c := c) (Lv := Lv) (J := J) (pw := pw) (e1 := e1) (cA := cA) (pv := pv) (cup := cup) (hpal := hpal) (hcupm := hcupm) (hpv := hpv) (hcup := hcup) (T := T) (hT := hT)

end FrameLeaves

/-! ### The listed data at a range of the corner -/

section TableSupply

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type}
  {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {Pc : Word.Mat U.F₁.dim S S}

open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType in
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates) in
/-- **The listed data of the ordinary branch at a range of the corner over one summand** (Theorem 43.4) at
the frame of the mixed replica: the realized layer of a literal table (`exists_ordRealTable`) whose leaves are the
flat matrices of generated columns of the words `A^n` (`frame_leaf_cols`) reads into the native span
(`replica_hnat`), so the ordinary rows have their listed data at every skeleton within the integers of the branch
(`skelSupply_ordRows_sps`). -/
theorem frame_ordSupplyAt (hcn : CutNatural Xs gens Pc) (hc : CentralUnit (tcDagger Xs gens) o)
    [Subsingleton (towerSum Xs gens o L).ι] (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (hLp : ∀ W : Word (Bool ⊕ κ), (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV)
    (hLq : ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV))
    {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] (T : OrdLitTableAt pf c Lv)
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c))
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())), f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate (rowLen T.len ρ) ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate (T.len (T.leaf ρ)) ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
            (canonL (List.replicate (T.len (T.leaf ρ)) ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (T.len (T.leaf ρ)) ()))) f = T.coef ρ)
    (hcup : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 0 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 0 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))) f = palValAt pf c Lv 12)
    (hpj : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ()))) f =
          fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
    {J : FM} {pv : ∀ k, Word.Mat U.alph.dim .empty (palLeafWordAt pf c k)}
    {cup : Word.Mat U.alph.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ U.alph.homSpan .empty (palLeafWordAt pf c k))
    (hcupm : cup ∈ U.alph.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) =
      leafPrimAt pf c Lv J k)
    (hcupv : matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.tensor (.letter ()) (.letter ())))
      finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (x.word (palLeafWordAt pf c)) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J (palLeafWordAt pf c) x)
    (hTlen : ∀ b < T.nl, T.len b ≤ 2 ^ ordLeafDAt pf c * 8) (hnl : T.nl ≤ ordLeafDAt pf c)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ ordLeafLTAt pf c)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
    {Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀} {hlin : Dr.IsLinear} {r₀ : ℕ} {c₀ : ℂ}
    (hU : U = replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀) (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, SymPlGH.Evaluation.Parity.liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q))
    (Jc : Fin (Lf.replicaMat R).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDegAt pf c) → Fin (nCls c))) (hJ₁ : HEq J₁ Jc)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    {sps : Branch → BranchSpec} (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) :
    SkelSupply (cornerFunctor Fo hl).ranges Rm D hz (ordParams (ordIntsAt pf c)) pairBnd ((sps .ordinaryOdd).valid c)
      ((sps .ordinaryOdd).tests c) (· = Lv) := by
  refine (exists_ordRealTableAt pf Fo hl L idxL D w hcn hc hLB hA hLp hLq hw hLπ hLR T e1 hz hrow hcup hpj).elim
    fun Gs h => h.elim fun RT hRT => ?_
  have hleaf := frame_leaf_colsAt pf L idxL hA e1 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) hpvm
    hcupm hpv hcupv hTleaf
  have hnat := replica_hnatAt pf Fo hl L idxL D w hU P c hr₀ hrh₀ hc₀ hW₀ hσ hroot e Jc hMr hπ₀ hπ₀s hπr hA e1 J₁ hJ₁ hJ
    hc.ne_zero hz RT hRT.1 hRT.2.1 hRT.2.2.1 hleaf
  exact skelSupply_ordRows_spsAt pf hsps RT (refFrobenius_k_pos (pos_of_cornerLink hl hc.ne_zero) Fo)
    (fun g hg => (gen_le_wordLen_ofAt pf hTlen (hRT.2.2.2.2 g hg)).trans_eq (ordInts_wordLenAt pf c).symm)
    (by rw [hRT.2.2.2.1, ordInts_cntAt]; exact ordDecl_gens_le_cntAt pf c Lv _ hnl)
    (ordDecl_within_intsAt pf c Lv T.J_boxed)
    (fun b hb => (leaf_le_wordLenAt pf c (hTlen b hb)).trans_eq (ordInts_wordLenAt pf c).symm)
    ((two_le_ordWordLenAt pf c).trans_eq (ordInts_wordLenAt pf c).symm)
    (NL := ordLeafDAt pf c) (LT := ordLeafLTAt pf c) hnl hTlit (ordExtBound_leAt pf c) hpal P hS hF hd hnat

end TableSupply

/-! ### The listed data at the replica -/

section Replica

open SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.GHStatement
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)

/-- The detector of the frame ambient of the replica. -/
local notation "Zr" => zXs (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
  (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The generators of `Tc` at the frame ambient of the replica: the strand. -/
local notation "Sr" => replicaGens Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The frame input of the replica. -/
local notation "Ur" => replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The strand of the frame ambient of the replica as an object of `Tc`. -/
local notation "Yr" => frameStrandTc _ _ _ Sr (replica_strand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)

set_option hygiene false in
/-- The compressed strand of the replica as a range of the corner of `o`. -/
local notation "Lc" => incl (Corner.dagger (d := tcDagger Zr Sr) (o := o)) (Pair.cmp o (incl (tcDagger Zr Sr) Yr))

/-- The replica lift. -/
local notation "Lr" => Lf.replicaMat R

/-- The frame alphabet of the replica. -/
local notation "Fr" => frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀

/-- **The listed data of the ordinary branch at the mixed replica from a literal table** (Theorem 43.4):
for a literal table whose leaves are multiples of the literal values of leaf expressions on the palette states,
generated matrices natural for the aggregate detector of the replica lift that read, in the numbering `e` of the
letter, as the coefficients of the rows, the cup of `A` and `J J^†`, the bounds of the leaves, and the native reading
data of the replica (the entries `hMr`, the classes `π₀` of the rows, the class chart `Jc`), the ordinary rows have
their listed data at every central unit component of `Tc` at the frame ambient of the replica (`frame_ordSupply` at
the compressed strand). -/
theorem replicaSkelSupply_of_tableAt {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) (T : OrdLitTableAt pf c Lv)
    (e : Fin ((scalarAlphabet (Lr).order).dim ()) ≃ Fin (qOfAt pf c)) {J : FM}
    {pv : ∀ k, Word.Mat (scalarAlphabet (Lr).order).dim .empty (palLeafWordAt pf c k)}
    {cup : Word.Mat (scalarAlphabet (Lr).order).dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ (Fr).homSpan .empty (palLeafWordAt pf c k))
    (hcupm : cup ∈ (Fr).homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum e (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : SymPlGH.Decision.Spaces.LeafExpr) (μ : ℂ), μ ≠ 0 ∧
      T.len b = SymPlGH.Decision.Spaces.Fibres.wlen (x.word (palLeafWordAt pf c)) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J (palLeafWordAt pf c) x)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ Mρ : Word.Mat (scalarAlphabet (Lr).order).dim
        (canonL (List.replicate (T.len (T.leaf ρ)) ())) (canonL (List.replicate (rowLen T.len ρ) ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mρ) ∧ Mρ ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum e (canonL (List.replicate (T.len (T.leaf ρ)) ()))) Mρ = T.ketBra.coef ρ)
    (hcupM : ∃ Mc : Word.Mat (scalarAlphabet (Lr).order).dim (canonL (List.replicate 0 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mc) ∧ Mc ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 0 ()))) Mc = palValAt pf c Lv 12)
    (hpjM : ∃ Mp : Word.Mat (scalarAlphabet (Lr).order).dim (canonL (List.replicate 2 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mp) ∧ Mp ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
        fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
    (hTlen : ∀ b < T.nl, T.len b ≤ 2 ^ ordLeafDAt pf c * 8) (hnl : T.nl ≤ ordLeafDAt pf c)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ ordLeafLTAt pf c)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT)
    (hd : Denotes c (.ordinary P)) (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lr).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0) {σ : ℂ} (hσ : σ ≠ 0)
    (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e' : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q)) (Jc : Fin (Lr).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam M X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e' X t) (e' Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc ((Lr).rowClass X) = π₀ ∘ e' X)
    (hJ : ∀ x, (e x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (Jc x t : ℕ))) :
    ReplicaSkelSupply Lf hdiag scale frt R Dr hlin r₀ c₀ sps pairBnd (ordParams (ordIntsAt pf c)) c Lv := by
  intro o _ hc r V hV hp hl D κ hκ Rm hunit
  refine (hunit ()).elim fun i hi => hi.elim fun w hw => ?_
  have := replica_strand_single Lf hdiag scale frt R Dr hlin r₀ c₀ o
  have hA := replica_strand_word Lf hdiag scale frt R Dr hlin r₀ c₀ o PUnit.unit i
  rw [← eqIdx_symm_trans_trans (Ur).F₁.dim hA e] at hrow hcupM hpjM hpv hcup
  exact frame_ordSupplyAt pf (cornerRefFrobenius hV) hl Lc PUnit.unit D w
    (cutNatural_zXs (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_code Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaGens Lf hdiag scale frt R Dr hlin r₀ c₀)) hc
    (replica_strand_under_p Lf hdiag scale frt R Dr hlin r₀ c₀ o) hA
    (cmp_towerR_map_real hl Lc hc.central Yr rfl) (cmp_real_p Lc Yr rfl) hw.1
    (map_cornerUnder_cmp (realization Ur) hl hc.central Yr)
    (congrArg mat (leftP_eq_rightP_tc (realization Ur) hl hc.central Yr)) T.ketBra ((eqIdx (Ur).F₁.dim hA).trans e)
    id_zeroRangeOf (fun ρ hρ => replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ (hrow ρ hρ))
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hcupM)
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hpjM) hpvm hcupm hpv hcup hTleaf hTlen hnl
    hTlit hpal rfl P hS hF hd hr₀ hrh₀ hc₀ hW₀ hσ hroot e' Jc hMr hπ₀ hπ₀s hπr ((eqIdx (Ur).F₁.dim hA).trans Jc)
    (heq_eqIdx_trans (Ur).F₁.dim hA Jc) (fun x => hJ _) hsps

end Replica

/-! ### The listed data at a normal form -/

section NormalForm

open SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.GHStatement
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

set_option hygiene false in
/-- The digits of the mixed replica at the code. -/
local notation "Rd" => ordDigitsAt pf c Lf hdiag scale hroot

set_option hygiene false in
/-- The mixed replica lift. -/
local notation "Lr" => Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)

set_option hygiene false in
/-- The lift of the sheet. -/
local notation "Lf₀" => ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀

set_option hygiene false in
/-- The tuple classes of the mixed replica. -/
local notation "Ec" => tupleClassEquiv (d := ordDegAt pf c) (ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀) hL₁ hr hc' hL₂
  (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)) (Lf.replicaMatDigits (ordDigitsAt pf c Lf hdiag scale hroot))

set_option hygiene false in
/-- The encoding of `X` in `A A`. -/
local notation "Jc" => oddEncJ (triangleDataOfLift (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot))
    (Lf.replicaMat_core_diag (ordDigitsAt pf c Lf hdiag scale hroot) hdiag))
  (probeRefPhi (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)) r₀)
  (tupleClassEquiv (d := ordDegAt pf c) (ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀) hL₁ hr hc' hL₂
    (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)) (Lf.replicaMatDigits (ordDigitsAt pf c Lf hdiag scale hroot)))
  (repGauge (ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀) hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)

/-- **The listed data of the ordinary branch at the replica of a normal form** (for Theorem 43.9): at a code of
the branch denoting a sheet at FRT, described by the numbers `L`, and a normal form of the sheet presented over a number
field of degree at most `ordL c` (a matrix `M` whose entries are `μ ≠ 0` times the entries of the sheet, with a lift
`Lf` of scale one and core diagonal one, `M` at FRT, its entries `l`-th roots of unity), the mixed replica with the
digits `ordDigits c Lf _ _ _` has, for some linear physical rule and the reference odd residue of nonzero moment, the
listed data of the ordinary rows within the integers `ordParams (ordInts c)`: the palette and the encoding of `X`
(`ordLine_frame_palette`, `oddEncJ_ordJLit`), the literal table (`exists_ordLitTable`) with its rows, cup and
projection natural for the aggregate detector (`exists_rowMat`, `exists_cupMat`, `exists_projMat`), realized at every
central unit component of `Tc` (`replicaSkelSupply_of_table`). -/
theorem replica_skelSupply_ofAt {q : ℕ} {P : Presentation q} {c : SheetCode} {L : List ℝ}
    (hb : branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet)
    (hF : (EdgeProblem.ordinary P).FRT) (hL₁ : List.Forall₂ Describes c.vars L)
    (hL₂ : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y))
    {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K ≤ ordLAt pf c) (ι : K →+* ℂ)
    (M : Matrix (Fin q) (Fin q) K) (μ : ℂ) (hμ : μ ≠ 0)
    (hM : ∀ x y, ι (M x y) = μ * P.field.complexEmbedding (P.interaction.table x y))
    (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : OrdinaryFRT M) (hroot : ∀ x y, ι (M x y) ^ ordLAt pf c = 1) {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) :
    ∃ (x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt Rd)).k)
      (Dr : PhysicalRule (replicaKin Lf hdiag scale frt Rd) _ x₀)
      (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ),
      ReplicaSkelSupply Lf hdiag scale frt Rd Dr hlin r₀ c₀ sps pairBnd (ordParams (ordIntsAt pf c)) c L := by
  obtain ⟨x₀, Dr, hlin⟩ := (copyCoordinates (replicaKin Lf hdiag scale frt Rd)).exists_linearPhysicalRule
  have hD₀ : ∀ x y, P.field.complexEmbedding (P.interaction.table x y) = μ⁻¹ * ι (M x y) := fun x y => by
    rw [hM, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
  obtain ⟨a₀, n₀, hn₀, ha₀⟩ := ordinaryOdd_exists_oddMoment hd hb Lf₀
  have hph : ∀ x, Lf.rowPhase x ^ (Rd).N = 1 := rowPhase_pow_two_mul Lf hdiag scale hroot
  obtain ⟨r₀, hr₀, hrh₀, hW₀⟩ := replica_exists_refResidue Lf Rd hph ⟨a₀, n₀, hn₀, ha₀⟩
  have hr : c.rows = q := hd.2.1
  have hc' : c.cols = q := hd.2.2.1
  have hdiag₀ : ∀ a, (Lf₀).core a a = 1 := hdiag
  have hn : nCls c = Lf.order := nCls_eq_order Lf₀ hL₁ hr hc' hL₂
  have : NeZero (nCls c) := ⟨by rw [hn]; exact Lf.order_pos.ne'⟩
  have hk : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) = qOfAt pf c := by rw [card_rep]; rfl
  have hLro : (Lr).order = qOfAt pf c := by
    show Lf.order ^ ordDegAt pf c = nCls c ^ ordDegAt pf c
    rw [hn]
  obtain ⟨e, hE, hE'⟩ : ∃ e : Fin ((scalarAlphabet (Lr).order).dim ()) ≃ Fin (qOfAt pf c),
      (∀ y, (e (Ec y) : ℕ) = ColNum.num y) ∧
      ∀ x, (e x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => ((Ec).symm x t : ℕ)) :=
    exists_classNum hk Ec hcard
  obtain ⟨pv, cup, hpvl, hcupl, hpvm, hcupm, hpv, hcup⟩ := ordLine_frame_paletteAt pf Lf₀ hL₁ hr hc' hL₂ hdiag₀ Lr
    (Lf.replicaMat_core_diag Rd hdiag) (Lf.replicaMat_scale Rd scale) (msDigits q (ordDegAt pf c))
    (Lf.replicaMatDigits Rd) (Lf.replicaMat_rowClass Rd) (Lf.replicaMat_rowPhase Rd) (Lf.replicaMat_core Rd) hr₀ hrh₀
    hW₀ e hE ((Rd).frt frt)
  have hpal := good_ordPalAt pf Lf₀ hL₁ hr hc' hL₂
  obtain ⟨s, hs, hJs, hJg⟩ := oddEncJ_ordJLitAt pf Lf₀ hL₁ hr hc' hL₂ hdiag₀ Lr (msDigits q (ordDegAt pf c))
    (Lf.replicaMatDigits Rd) (Lf.replicaMat_rowClass Rd) (Lf.replicaMat_rowPhase Rd) (Lf.replicaMat_core Rd)
    (Lf.replicaMat_core_diag Rd hdiag) hr₀ hW₀
  have hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jc := hcard ▸ boxed_oddEncJ _ _ _ _
  have hJi : fmul (qOfAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jc) Jc = fid (qOfAt pf c) :=
    hcard ▸ oddEncJ_iso _ _ _ _ (probeRefPhi_norm Lr hW₀) fun y =>
      (congrArg (· * repGauge Lf₀ hr (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) y) (repGauge_star Lf₀ hr _ y)).trans
        (inv_mul_cancel₀ (repGauge_ne_zero Lf₀ hr _ y))
  obtain ⟨T, hTJ, hTnl, hTlen, hTlit, hTleaf, hTrow⟩ := exists_ordLitTableAt pf Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) c L Jc (palLeafWordAt pf c) pv cup e hJb hJi hs hJs hJg hpal hpv hcup
    hpvl hcupl (fun k hk => wlen_palLeafWordAt pf c hk) (w := 8) (by norm_num)
    (fun k hk => (wlen_palLeafWordAt pf c hk).trans_le (leafLen_le_eightAt pf c k)) (D := ordLeafDAt pf c) (leafBound_leAt pf hK hLro)
  have hrowE := fun ρ (hρ : ρ ∈ oRowsAt pf c T.nl) => exists_rowMatAt pf Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) e r₀ (probeRefNorm Lr r₀) hpv hcup hpvl hcupl hpvm hcupm
    (fun k hk => wlen_palLeafWordAt pf c hk) T hTJ hTleaf hTrow hρ
  have hcupE := exists_cupMatAt pf Lf₀ hL₁ hr hc' hL₂ hdiag₀ Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) (msDigits q (ordDegAt pf c)) (Lf.replicaMatDigits Rd)
    (Lf.replicaMat_rowClass Rd) (Lf.replicaMat_rowPhase Rd) (Lf.replicaMat_core Rd) (r₀ := r₀) e hE
  obtain ⟨Mp, hMpn, hMpm, hMpe⟩ := exists_projMatAt pf Lf₀ hL₁ hr hc' hL₂ Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) (Lf.replicaMatDigits Rd) hr₀ hrh₀ hW₀ e hE
  have hMpe' : matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
      fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J) := by
    rw [hMpe, hTJ]
  have hroot' : ∀ x y, (μ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1 := fun x y =>
    hM x y ▸ hroot x y
  have hMr : ∀ X Y, ι (replicaMatrix (Rd).d (Rd).lam M X Y) =
      ∏ t, (μ * P.field.complexEmbedding (P.interaction.table (msDigits q (ordDegAt pf c) X t)
        (msDigits q (ordDegAt pf c) Y t))) ^ ordExpAt pf c t := fun X Y => by
    rw [map_replicaMatrix]
    exact Finset.prod_congr rfl fun t _ => by rw [hM]; rfl
  have hπr := tupleClassEquiv_symm_rowClass (d := ordDegAt pf c) Lf₀ hL₁ hr hc' hL₂ Lr (msDigits q (ordDegAt pf c))
    (Lf.replicaMatDigits Rd) (Lf.replicaMat_rowClass Rd)
  have hnl : T.nl ≤ ordLeafDAt pf c := hTnl.trans (leafBound_leAt pf hK hLro)
  exact ⟨x₀, Dr, hlin, r₀, probeRefNorm Lr r₀, replicaSkelSupply_of_tableAt pf Lf hdiag scale frt Rd Dr hlin r₀
    (probeRefNorm Lr r₀) hsps T e hpvm hcupm hpv hcup hTleaf hrowE hcupE ⟨Mp, hMpn, hMpm, hMpe'⟩ hTlen hnl
    (fun b hb => (hTlit b hb).trans (leafLitLT_le_ordLeafLTAt pf c r₀)) hpal P hS hF hd hr₀ hrh₀
    (probeRefNorm_ne_zero Lr hW₀) hW₀ hμ hroot' (msDigits q (ordDegAt pf c)) (Ec).symm hMr
    (π₀ := fun x => ⟨clsN c x, (clsN_spec (Lf₀).toPeriodicLift hL₁ hr hc' hL₂ x).1⟩) (fun _ => rfl)
    (clsN_surjective Lf₀ hL₁ hr hc' hL₂) hπr hE'⟩

end NormalForm

/-- **The listed data of the ordinary branch at every normal form** (for Theorem 43.9) at the integers
`ordInts`, for a table of specifications whose entry at the ordinary branch is the ordinary rows. -/
theorem ordinarySkelSupply_ordIntsAt {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) :
    OrdinarySkelSupplyAt pf sps pairBnd (ordIntsAt pf) := by
  intro _ _ _ _ hb hd hS hF hL _ _ _ hK ι M μ hμ hM Lf hdiag scale frt hroot
  exact replica_skelSupply_ofAt pf hb hd hS hF hL.1 hL.2 hK ι M μ hμ hM Lf hdiag scale frt hroot hsps

/-- `ordinarySkelSupply_ordIntsAt` at the period of the procedure. -/
theorem ordinarySkelSupply_ordInts {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordData ordMore ordMore_computable)) :
    OrdinarySkelSupply sps pairBnd ordInts :=
  ordinarySkelSupply_ordIntsAt codePeriod (sps := sps) (hsps := hsps)

end SymPlGH.Decision.Compile.Bal.OrdPal

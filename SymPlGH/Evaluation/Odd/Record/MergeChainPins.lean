module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionMerge
public import SymPlGH.Evaluation.Odd.Fine.MidCutPins

/-!
# The merges of the pairs outside `P` as the chain of the merges of one pair, pinned (Section 15)

Lemma 15.17 (with several independent pairs the merges are made one pair at a time),
Lemma 15.17 (the pins of the points of positive rank in a word of `V` and `Vᵛ`), Lemma 13.19.

* `powOfFun`, `powToFun`, `powFunEquiv`, `powMap`: the functions on `Fin p` as the points of the tensor power;
* `pairsTupEquiv_pinPow`: **the pins of the pairs of the tensor power of a function are the function** (the pin of the
  first factor sits at the first pair);
* `kronPow_submatrix_cols`: the tensor power of a matrix with renamed columns;
* `mergeCoordOn_eq_chain`: **the merges of `p` pairs are the chain of the merges of one pair**;
* `sortedPin_symm`, `pinChain_eq_mergeCoord`, `pin_sortedTailMerge`: the chain of the pinned merges of the pairs
  outside `P` is the pinned sorted merge, beside two words the pinned sorted tail merge;
* `cutChain_sortedTailMerge`: **the chain of the coevaluations cut in the middle at the pairs outside `P` is
  `κ₀^p (1 ⊗ ((Q ⊗ 1) ⊗ 1)) sortedTailMerge cD`** when every merge of one pair cuts the coevaluation into
  `κ₀ (1 ⊗ Wp) m_x`; at the cell `Wp` is the wire pin, `Q` the pin `dPinPow` of the D points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open scoped Kronecker

/-- The point of the tensor power of a function on `Fin p`. -/
def powOfFun {A : Type} : (p : ℕ) → (Fin p → A) → powTy A p
  | 0, _ => ()
  | p + 1, f => (f 0, powOfFun p (Fin.tail f))

variable (F : CodeFamily Bool)

/-- The points of the pairs of a tuple on the wires of `n` pairs, read with their sorts. -/
theorem pairSlotTup_sigma : ∀ (n : ℕ) (y : F.Tup (Codes.pairSlotSorts n)) (j : Fin n),
    (⟨false, (Codes.pairSlotTupEquiv F n y j).1⟩ : Σ r, F.X r) =
        ⟨Codes.pairSlotSorts n ⟨2 * j.val, by omega⟩, y ⟨2 * j.val, by omega⟩⟩ ∧
      (⟨true, (Codes.pairSlotTupEquiv F n y j).2⟩ : Σ r, F.X r) =
        ⟨Codes.pairSlotSorts n ⟨2 * j.val + 1, by omega⟩, y ⟨2 * j.val + 1, by omega⟩⟩
  | 0, _, j => j.elim0
  | n + 1, y, j => by
    refine Fin.cases ⟨rfl, rfl⟩ (fun j' => ?_) j
    exact pairSlotTup_sigma n (fun i => y i.succ.succ) j'

/-- The points of the pairs of a tuple on the sorts of `n` pairs, read with their sorts. -/
theorem pairsTup_sigma (n : ℕ) (z : F.Tup (pairSorts n)) (j : Fin n) :
    (⟨false, (Codes.pairsTupEquiv F n z j).1⟩ : Σ r, F.X r) =
        ⟨pairSorts n ⟨2 * j.val, by omega⟩, z ⟨2 * j.val, by omega⟩⟩ ∧
      (⟨true, (Codes.pairsTupEquiv F n z j).2⟩ : Σ r, F.X r) =
        ⟨pairSorts n ⟨2 * j.val + 1, by omega⟩, z ⟨2 * j.val + 1, by omega⟩⟩ := by
  obtain ⟨h1, h2⟩ := pairSlotTup_sigma F n
    (F.tupRenumber rfl (fun i => (Codes.pairSlotSorts_eq_pairSorts n i).symm) z) j
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · exact Codes.tupRenumber_sigma F rfl (fun i => (Codes.pairSlotSorts_eq_pairSorts n i).symm) z
      ⟨2 * j.val, by omega⟩
  · exact Codes.tupRenumber_sigma F rfl (fun i => (Codes.pairSlotSorts_eq_pairSorts n i).symm) z
      ⟨2 * j.val + 1, by omega⟩

/-- The pins of `p + 1` pairs at the first two wires and at the later wires. -/
theorem pinPow_sigma_succ (p : ℕ) (u : F.X false × F.X true) (w : powTy (F.X false × F.X true) p) :
    (⟨pairSorts (p + 1) ⟨0, by omega⟩, pinPowEquiv F (p + 1) (u, w) ⟨0, by omega⟩⟩ : Σ r, F.X r) = ⟨false, u.1⟩ ∧
      (⟨pairSorts (p + 1) ⟨1, by omega⟩, pinPowEquiv F (p + 1) (u, w) ⟨1, by omega⟩⟩ : Σ r, F.X r) =
        ⟨true, u.2⟩ ∧
      ∀ k : Fin (2 * p), (⟨pairSorts (p + 1) ⟨k.val + 2, by omega⟩,
          pinPowEquiv F (p + 1) (u, w) ⟨k.val + 2, by omega⟩⟩ : Σ r, F.X r) = ⟨pairSorts p k, pinPowEquiv F p w k⟩ := by
  have hs := fun i : Fin (2 * p + (1 + 1)) => Codes.tupRenumber_sigma F
    (show 2 * p + (1 + 1) = 2 * (p + 1) by ring) (pinSorts_succ p)
    (F.tupJoin (pairSorts p) (appendSort (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))
      (F.tupJoin (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) ((Equiv.funUnique (Fin 1) (F.X false)).symm u.1)
        ((Equiv.funUnique (Fin 1) (F.X true)).symm u.2)) (pinPowEquiv F p w)) i
  refine ⟨(hs ⟨0, by omega⟩).trans rfl, (hs ⟨1, by omega⟩).trans rfl, fun k => (hs ⟨k.val + 2, by omega⟩).trans ?_⟩
  rfl

/-- Equal dependent pairs over the same sort have equal second components. -/
theorem sigma_val_eq {r : Bool} {a b : F.X r} (h : (⟨r, a⟩ : Σ r, F.X r) = ⟨r, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj h).2

/-- **The pins of the pairs of the tensor power of a function are the function.** -/
theorem pairsTupEquiv_pinPow : ∀ (p : ℕ) (f : Fin p → F.X false × F.X true),
    Codes.pairsTupEquiv F p (pinPowEquiv F p (powOfFun p f)) = f
  | 0, f => funext fun i => i.elim0
  | p + 1, f => by
    funext i
    obtain ⟨h0, h1, hk⟩ := pinPow_sigma_succ F p (f 0) (powOfFun p (Fin.tail f))
    obtain ⟨a1, a2⟩ := pairsTup_sigma F (p + 1) (pinPowEquiv F (p + 1) (powOfFun (p + 1) f)) i
    refine Prod.ext (sigma_val_eq F (a1.trans ?_)) (sigma_val_eq F (a2.trans ?_))
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · have ih := congrFun (pairsTupEquiv_pinPow p (Fin.tail f)) j
        obtain ⟨b1, -⟩ := pairsTup_sigma F p (pinPowEquiv F p (powOfFun p (Fin.tail f))) j
        refine (hk ⟨2 * j.val, by omega⟩).trans (b1.symm.trans ?_)
        rw [ih]
        rfl
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact h1
      · have ih := congrFun (pairsTupEquiv_pinPow p (Fin.tail f)) j
        obtain ⟨-, b2⟩ := pairsTup_sigma F p (pinPowEquiv F p (powOfFun p (Fin.tail f))) j
        refine (hk ⟨2 * j.val + 1, by omega⟩).trans (b2.symm.trans ?_)
        rw [ih]
        rfl

/-- The tensor power of a map on the points. -/
def powMap {A B : Type} (e : A → B) : (p : ℕ) → powTy A p → powTy B p
  | 0 => id
  | p + 1 => Prod.map e (powMap e p)

/-- Mapping over the power built from a function is the power built from the composite. -/
theorem powMap_powOfFun {A B : Type} (e : A → B) : ∀ (p : ℕ) (f : Fin p → A),
    powMap e p (powOfFun p f) = powOfFun p (e ∘ f)
  | 0, _ => rfl
  | p + 1, f => by
    change (e (f 0), powMap e p (powOfFun p (Fin.tail f))) = (e (f 0), powOfFun p (Fin.tail (e ∘ f)))
    rw [powMap_powOfFun e p (Fin.tail f)]
    rfl

/-- The function on `Fin p` of a point of the tensor power. -/
def powToFun {A : Type} : (p : ℕ) → powTy A p → Fin p → A
  | 0, _ => Fin.elim0
  | p + 1, w => Fin.cons (show A × powTy A p from w).1 (powToFun p (show A × powTy A p from w).2)

/-- Converting the power built from a function back to a function recovers it. -/
theorem powToFun_powOfFun {A : Type} : ∀ (p : ℕ) (f : Fin p → A), powToFun p (powOfFun p f) = f
  | 0, f => funext fun i => i.elim0
  | p + 1, f => by
    change Fin.cons (f 0) (powToFun p (powOfFun p (Fin.tail f))) = f
    rw [powToFun_powOfFun p (Fin.tail f), Fin.cons_self_tail]

/-- Building the power from the function of a power element recovers it. -/
theorem powOfFun_powToFun {A : Type} : ∀ (p : ℕ) (w : powTy A p), powOfFun p (powToFun p w) = w
  | 0, _ => rfl
  | p + 1, w => by
    obtain ⟨u, v⟩ := (show A × powTy A p from w)
    change ((Fin.cons u (powToFun p v) : Fin (p + 1) → A) 0,
        powOfFun p (Fin.tail (Fin.cons u (powToFun p v) : Fin (p + 1) → A))) =
      (u, v)
    rw [Fin.cons_zero, Fin.tail_cons, powOfFun_powToFun p v]

/-- The functions on `Fin p` are the points of the tensor power. -/
def powFunEquiv {A : Type} (p : ℕ) : (Fin p → A) ≃ powTy A p :=
  ⟨powOfFun p, powToFun p, powToFun_powOfFun p, powOfFun_powToFun p⟩

/-- **The tensor power of a matrix with its columns renamed** is the tensor power with the powers of the columns
renamed. -/
theorem kronPow_submatrix_cols {Y A B : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (W : Matrix Y B ℂ) (e : A → B) : ∀ p,
    kronPow (W.submatrix id e) p = (kronPow W p).submatrix id (powMap e p)
  | 0 => by
    ext u v
    rfl
  | p + 1 => by
    rw [Fine.kronPow_succ', Fine.kronPow_succ', kronPow_submatrix_cols W e p]
    ext ⟨y, u⟩ ⟨a, v⟩
    rfl

variable (O : OuterOpening F)

/-- **The merges of `p` pairs are the chain of the merges of one pair**, entrywise. -/
theorem mergeCoordOn_eq_chain : ∀ (p : ℕ) (c : Fin p → PositionPair F O) (a : Fin O.k)
    (f : Fin p → F.X false × F.X true) (b : Fin O.k),
    mergeCoordOn F O p c (a, f) b =
      Fine.midPinChain (fun x => mergeCoordOn F O 1 (fun _ => x)) p c (a, powOfFun p (fun i _ => f i)) b
  | 0, c, a, f, b => by
    rw [mergeCoordOn_zero_apply]
    rfl
  | p + 1, c, a, f, b => by
    rw [mergeCoordOn_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [stepCoord_apply_spectators, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine (Finset.sum_congr rfl fun a' _ => ?_).trans
      (Fine.midPinChain_succ_apply _ p c a (fun _ => f 0) (powOfFun p (fun i _ => Fin.tail f i)) b).symm
    rw [mergeCoordOn_eq_chain p (fun j => c j.succ) a' (Fin.tail f) b, mergeCoordOn_one_apply]

section Sorted

variable {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop) [DecidablePred P]

/-- The points of the pairs outside `P` as a point of the tensor power of the functions on one pair. -/
def sortedPowEquiv :
    ({a // ¬ P a} → F.X false × F.X true) ≃ powTy (Fin 1 → F.X false × F.X true) (Fintype.card {a // ¬ P a}) :=
  (Equiv.arrowCongr (Fintype.equivFin _) (Equiv.funUnique (Fin 1) (F.X false × F.X true)).symm).trans
    (powFunEquiv _)

/-- The sorted power equivalence sends a choice of pairs to the power built from the choices in the
enumeration order. -/
theorem sortedPowEquiv_apply (d : {a // ¬ P a} → F.X false × F.X true) :
    sortedPowEquiv F P d =
      powOfFun (Fintype.card {a // ¬ P a}) (fun i _ => d ((Fintype.equivFin {a // ¬ P a}).symm i)) := rfl

/-- The pins of the pairs outside `P` at the tensor power of a function on `Fin p`. -/
theorem sortedPin_symm (d : {a // ¬ P a} → F.X false × F.X true) :
    ((pinPowEquiv F (Fintype.card {a // ¬ P a})).trans (Codes.sortedTailEquiv F P)).symm d =
      powOfFun (Fintype.card {a // ¬ P a}) (fun i => d ((Fintype.equivFin {a // ¬ P a}).symm i)) := by
  rw [Equiv.symm_apply_eq]
  funext a
  symm
  change (Codes.pairsTupEquiv F _ (pinPowEquiv F _ (powOfFun _ (fun i => d ((Fintype.equivFin _).symm i)))))
    (Fintype.equivFin _ a) = d a
  rw [pairsTupEquiv_pinPow, Equiv.symm_apply_apply]

/-- **The chain of the pinned merges of the pairs outside `P` is the pinned sorted merge**: with the pin `Wp` of
one pair, `(1 ⊗ Wp^⊗p)` after the chain of the merges at `cD` is `(1 ⊗ Q) m_(cD)` for the power `Q` of the pin read on
the functions on the pairs outside `P`. -/
theorem pinChain_eq_mergeCoord {Yw Wd : Type} [Fintype Yw] [DecidableEq Yw] [Fintype Wd] [DecidableEq Wd]
    (Wp : Matrix Yw (F.X false × F.X true) ℂ) (ε : Wd ≃ powTy Yw (Fintype.card {a // ¬ P a}))
    (cD : {a // ¬ P a} → PositionPair F O) :
    (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ kronPow (Wp.submatrix id (fun g : Fin 1 → F.X false × F.X true => g 0))
        (Fintype.card {a // ¬ P a})) *
      Fine.midPinChain (fun x => mergeCoordOn F O 1 (fun _ => x)) (Fintype.card {a // ¬ P a})
        (cD ∘ (Fintype.equivFin {a // ¬ P a}).symm)).submatrix (Prod.map id ε) id =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (kronPow Wp (Fintype.card {a // ¬ P a})).submatrix ε
          ((pinPowEquiv F (Fintype.card {a // ¬ P a})).trans (Codes.sortedTailEquiv F P)).symm) *
        mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD := by
  ext ⟨t, v⟩ t₀
  simp only [Matrix.submatrix_apply, Prod.map, id, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (Fintype.sum_equiv (sortedPowEquiv F P)
    (fun d => kronPow Wp (Fintype.card {a // ¬ P a}) (ε v)
      (((pinPowEquiv F (Fintype.card {a // ¬ P a})).trans (Codes.sortedTailEquiv F P)).symm d) *
        mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD (t, d) t₀)
    (fun u => kronPow (Wp.submatrix id (fun g : Fin 1 → F.X false × F.X true => g 0))
      (Fintype.card {a // ¬ P a}) (ε v) u *
        Fine.midPinChain (fun x => mergeCoordOn F O 1 (fun _ => x)) (Fintype.card {a // ¬ P a})
          (cD ∘ (Fintype.equivFin {a // ¬ P a}).symm) (t, u) t₀) fun d => ?_).symm
  rw [sortedPin_symm, mergeCoord_eq, Matrix.submatrix_apply, sortedPowEquiv_apply, kronPow_submatrix_cols,
    Matrix.submatrix_apply, powMap_powOfFun, mergeCoordOn_eq_chain]
  rfl

/-- The pinned sorted tail merge: the pin of the pairs outside `P` beside two words after the tail merge is the pinned
merge beside the words. -/
theorem pin_sortedTailMerge {Wd Wt Yt : Type} [Fintype Wd] [DecidableEq Wd] [Fintype Wt] [DecidableEq Wt]
    [Fintype Yt] [DecidableEq Yt] (Q : Matrix Wd ({a // ¬ P a} → F.X false × F.X true) ℂ)
    (cD : {a // ¬ P a} → PositionPair F O) :
    ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ((Q ⊗ₖ (1 : Matrix Wt Wt ℂ)) ⊗ₖ (1 : Matrix Yt Yt ℂ))) *
        Codes.sortedTailMerge F O P Wt Yt cD =
      ((((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Q) * mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD) ⊗ₖ
        (1 : Matrix (Wt × Yt) (Wt × Yt) ℂ)).submatrix (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id := by
  ext ⟨t, ⟨v, w⟩, y⟩ ⟨t₀, w', y'⟩
  simp only [Codes.sortedTailMerge, Codes.sortedTailWordEquiv, Matrix.submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Prod.mk.injEq, ite_and, Finset.sum_mul]
  by_cases hw : w = w' <;> by_cases hy : y = y' <;>
    simp [hw, hy, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- **The chain of the coevaluations cut in the middle at the pairs outside `P` is the pinned sorted tail merge**
(Section 15): when every merge of one pair cuts the coevaluation into `κ₀ (1 ⊗ Wp) m_x`, the chain at
`cD`, beside two words, is `κ₀^p (1 ⊗ ((Q ⊗ 1) ⊗ 1)) sortedTailMerge cD` with `Q` the power of `Wp` on the functions
on the pairs outside `P`. -/
theorem cutChain_sortedTailMerge {Yw Wd Wt Yt : Type} [Fintype Yw] [DecidableEq Yw] [Fintype Wd] [DecidableEq Wd]
    [Fintype Wt] [DecidableEq Wt] [Fintype Yt] [DecidableEq Yt]
    (cut : PositionPair F O → Matrix (Fin O.k × Yw) (Fin O.k) ℂ) (Wp : Matrix Yw (F.X false × F.X true) ℂ)
    (κ₀ : ℂ) (hcut : ∀ x, cut x = ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
      (κ₀ • Wp.submatrix id (fun g : Fin 1 → F.X false × F.X true => g 0))) * mergeCoordOn F O 1 (fun _ => x))
    (ε : Wd ≃ powTy Yw (Fintype.card {a // ¬ P a})) (cD : {a // ¬ P a} → PositionPair F O) :
    (((Fine.midPinChain cut (Fintype.card {a // ¬ P a}) (cD ∘ (Fintype.equivFin {a // ¬ P a}).symm)).submatrix
        (Prod.map id ε) id) ⊗ₖ (1 : Matrix (Wt × Yt) (Wt × Yt) ℂ)).submatrix
        (fun r : Fin O.k × ((Wd × Wt) × Yt) => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id =
      κ₀ ^ Fintype.card {a // ¬ P a} •
        (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ((((kronPow Wp (Fintype.card {a // ¬ P a})).submatrix ε
          ((pinPowEquiv F (Fintype.card {a // ¬ P a})).trans (Codes.sortedTailEquiv F P)).symm) ⊗ₖ
            (1 : Matrix Wt Wt ℂ)) ⊗ₖ (1 : Matrix Yt Yt ℂ))) * Codes.sortedTailMerge F O P Wt Yt cD) := by
  have e : cut = fun x => ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
      (κ₀ • Wp.submatrix id (fun g : Fin 1 → F.X false × F.X true => g 0))) * mergeCoordOn F O 1 (fun _ => x) :=
    funext hcut
  have hs : ∀ {A B C D : Type} (r : ℂ) (M : Matrix A B ℂ) (f : C → A) (g : D → B),
      (r • M).submatrix f g = r • M.submatrix f g := fun _ _ _ _ => rfl
  rw [e, Fine.midPinChain_pinned, Fine.kronPow_smul, Matrix.kronecker_smul, Matrix.smul_mul, hs,
    pinChain_eq_mergeCoord, pin_sortedTailMerge, Matrix.smul_kronecker, hs]

end Sorted

end SymPlGH.Evaluation.Odd

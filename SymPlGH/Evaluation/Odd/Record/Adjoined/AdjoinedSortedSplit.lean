module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameWord
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedTailInduction
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCableNatural

/-!
# The frame with all the pairs as the frame with the first pairs beside the labels of the last pairs (Section 15)

Lemma 15.17 and Section 13.

For `p = pB + pD` adjoined pairs, read the tuples of the frame with `p` pairs through `adjoinedSplit`:

* `pairsTupEquiv`: the tuples on the sorts of `pD` pairs are the points of the pairs;
* `adjoinedSplit_fst_sigma`, `adjoinedSplit_snd_sigma`: the labels of the two parts at their slots;
* `adjoinedTupEquiv_split_old`, `adjoinedTupEquiv_split_first`, `adjoinedTupEquiv_split_last`: the old tuple and the
  first pairs are those of the first part, the last pairs those of the second part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- The sorts of the pair slots agree with the pair sorts. -/
theorem pairSlotSorts_eq_pairSorts : ∀ (n : ℕ) (k : Fin (2 * n)), pairSlotSorts n k = pairSorts n k
  | 0, k => k.elim0
  | n + 1, k => by
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
    · rfl
    · rfl
    · have ih := pairSlotSorts_eq_pairSorts n k
      show pairSlotSorts n k = pairSorts (n + 1) k.succ.succ
      rw [ih]
      simp only [pairSorts, Fin.val_succ, decide_eq_decide]
      omega

/-- **The tuples on the sorts of `n` pairs are the points of the pairs.** -/
def pairsTupEquiv (n : ℕ) : F.Tup (pairSorts n) ≃ (Fin n → F.X false × F.X true) :=
  (F.tupRenumber rfl (fun i => (pairSlotSorts_eq_pairSorts n i).symm)).trans (pairSlotTupEquiv F n)

/-- Renumbering a tuple along an equality of lengths keeps each entry, as a dependent pair of sort and point. -/
theorem tupRenumber_sigma {σ : Type} [Fintype σ] [DecidableEq σ] (K : CodeFamily σ) {n n' : ℕ} (h : n = n')
    {u : Fin n → σ} {u' : Fin n' → σ} (hu : ∀ i, u i = u' (Fin.cast h i)) (z : K.Tup u) (i : Fin n) :
    (⟨u' (Fin.cast h i), K.tupRenumber h hu z (Fin.cast h i)⟩ : Σ r, K.X r) = ⟨u i, z i⟩ := by
  rw [tupRenumber_apply]
  exact Sigma.ext (hu i).symm (cast_heq _ _)

/-- The second part of a split tuple has the entries of the tuple at the shifted positions, as dependent pairs. -/
theorem tupSplit_snd_sigma {σ : Type} [Fintype σ] [DecidableEq σ] (K : CodeFamily σ) {P : ℕ} (t : Fin P → σ) :
    ∀ {N : ℕ} (s : Fin N → σ) (z : K.Tup (CodeFamily.appendSort t s)) (j : Fin P),
      (⟨t j, (K.tupSplit t s z).2 j⟩ : Σ r, K.X r) =
        ⟨CodeFamily.appendSort t s ⟨N + j.val, by omega⟩, z ⟨N + j.val, by omega⟩⟩
  | 0, s, z, j => congrArg (fun i => (⟨t i, z i⟩ : Σ r, K.X r)) (Fin.ext (Nat.zero_add _).symm)
  | N + 1, s, z, j => by
    have ih := tupSplit_snd_sigma K t (Fin.tail s) (Fin.tail z) j
    refine ih.trans ?_
    exact congrArg (fun i => (⟨CodeFamily.appendSort t s i, z i⟩ : Σ r, K.X r))
      (show Fin.succ (⟨N + j.val, by have := j.isLt; omega⟩ : Fin (P + N)) =
          (⟨N + 1 + j.val, by have := j.isLt; omega⟩ : Fin (P + (N + 1))) from
        Fin.ext (by simp only [Fin.val_succ]; omega))

/-- The first part of the split of a tuple of the adjoined sorts has the entries of the tuple at the same positions,
as dependent pairs. -/
theorem adjoinedSplit_fst_sigma {p pB pD : ℕ} (hp : p = pB + pD) (z : F.Tup (adjoinedSort F O p))
    (k : Fin (O.n + 2 * pB + 2)) :
    (⟨adjoinedSort F O pB k, (adjoinedSplit F O hp z).1 k⟩ : Σ c, F.X c) =
      ⟨adjoinedSort F O p ⟨k.val, by subst hp; omega⟩, z ⟨k.val, by subst hp; omega⟩⟩ := by
  refine Sigma.ext (adjoinedSort_add_eq F O hp k) ?_
  show HEq ((F.tupSplit _ _ (F.tupRenumber _ _ z)).1 k) _
  rw [tupSplit_fst_apply]
  refine (cast_heq _ _).trans ?_
  have e := tupRenumber_apply F (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp) z
    ⟨k.val, by subst hp; omega⟩
  exact (heq_of_eq e).trans (cast_heq _ _)

/-- The second part of the split of a tuple of the adjoined sorts has the entries of the tuple at the last pair slots,
as dependent pairs. -/
theorem adjoinedSplit_snd_sigma {p pB pD : ℕ} (hp : p = pB + pD) (z : F.Tup (adjoinedSort F O p))
    (j : Fin (2 * pD)) :
    (⟨pairSorts pD j, (adjoinedSplit F O hp z).2 j⟩ : Σ c, F.X c) =
      ⟨adjoinedSort F O p ⟨O.n + 2 * pB + 2 + j.val, by subst hp; omega⟩,
        z ⟨O.n + 2 * pB + 2 + j.val, by subst hp; omega⟩⟩ := by
  have e1 := tupSplit_snd_sigma F (pairSorts pD) (adjoinedSort F O pB)
    (F.tupRenumber (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp) z) j
  have e2 := tupRenumber_sigma F (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp) z
    ⟨O.n + 2 * pB + 2 + j.val, by subst hp; omega⟩
  exact e1.trans e2

/-- **The old tuple of a tuple of the frame with all the pairs** is that of its first part. -/
theorem adjoinedTupEquiv_split_old {p pB pD : ℕ} (hp : p = pB + pD) (z : F.Tup (adjoinedSort F O p)) :
    (adjoinedTupEquiv F O p z).1 = (adjoinedTupEquiv F O pB (adjoinedSplit F O hp z).1).1 := by
  funext i
  have h1 := adjoinedTupEquiv_old F O p z i
  have h2 := adjoinedTupEquiv_old F O pB (adjoinedSplit F O hp z).1 i
  have h3 := adjoinedSplit_fst_sigma F O hp z ⟨i.val, by omega⟩
  exact eq_of_heq (Sigma.mk.inj (h1.trans (h2.trans h3).symm)).2

/-- **The first pairs of a tuple of the frame with all the pairs** are those of its first part. -/
theorem adjoinedTupEquiv_split_first {p pB pD : ℕ} (hp : p = pB + pD) (z : F.Tup (adjoinedSort F O p))
    (j : Fin pB) :
    (adjoinedTupEquiv F O p z).2 ⟨j.val, by subst hp; omega⟩ =
      (adjoinedTupEquiv F O pB (adjoinedSplit F O hp z).1).2 j := by
  obtain ⟨a1, a2⟩ := adjoinedTupEquiv_pair F O p z ⟨j.val, by subst hp; omega⟩
  obtain ⟨b1, b2⟩ := adjoinedTupEquiv_pair F O pB (adjoinedSplit F O hp z).1 j
  have c1 := adjoinedSplit_fst_sigma F O hp z ⟨O.n + 2 + 2 * j.val, by omega⟩
  have c2 := adjoinedSplit_fst_sigma F O hp z ⟨O.n + 2 + 2 * j.val + 1, by omega⟩
  exact Prod.ext (eq_of_heq (Sigma.mk.inj (a1.trans (b1.trans c1).symm)).2)
    (eq_of_heq (Sigma.mk.inj (a2.trans (b2.trans c2).symm)).2)

/-- **The last pairs of a tuple of the frame with all the pairs** are the points of its second part. -/
theorem adjoinedTupEquiv_split_last {p pB pD : ℕ} (hp : p = pB + pD) (z : F.Tup (adjoinedSort F O p))
    (j : Fin pD) :
    (adjoinedTupEquiv F O p z).2 ⟨pB + j.val, by subst hp; omega⟩ =
      pairsTupEquiv F pD (adjoinedSplit F O hp z).2 j := by
  obtain ⟨a1, a2⟩ := adjoinedTupEquiv_pair F O p z ⟨pB + j.val, by subst hp; omega⟩
  set x := F.tupRenumber rfl (fun i => (pairSlotSorts_eq_pairSorts pD i).symm) (adjoinedSplit F O hp z).2
  have hx : (pairSlotTupEquiv F pD).symm (pairSlotTupEquiv F pD x) = x := Equiv.symm_apply_apply _ _
  have d1 := pairSlotTupEquiv_symm_fst F pD (pairSlotTupEquiv F pD x) j ⟨2 * j.val, by omega⟩ rfl
  have d2 := pairSlotTupEquiv_symm_snd F pD (pairSlotTupEquiv F pD x) j ⟨2 * j.val + 1, by omega⟩ rfl
  rw [hx] at d1 d2
  have e1 := tupRenumber_sigma F rfl (fun i => (pairSlotSorts_eq_pairSorts pD i).symm) (adjoinedSplit F O hp z).2
    ⟨2 * j.val, by omega⟩
  have e2 := tupRenumber_sigma F rfl (fun i => (pairSlotSorts_eq_pairSorts pD i).symm) (adjoinedSplit F O hp z).2
    ⟨2 * j.val + 1, by omega⟩
  have s1 := adjoinedSplit_snd_sigma F O hp z ⟨2 * j.val, by omega⟩
  have s2 := adjoinedSplit_snd_sigma F O hp z ⟨2 * j.val + 1, by omega⟩
  have i1 : (⟨adjoinedSort F O p ⟨O.n + 2 + 2 * (pB + j.val), by subst hp; omega⟩,
      z ⟨O.n + 2 + 2 * (pB + j.val), by subst hp; omega⟩⟩ : Σ c, F.X c) =
      ⟨adjoinedSort F O p ⟨O.n + 2 * pB + 2 + 2 * j.val, by subst hp; omega⟩,
        z ⟨O.n + 2 * pB + 2 + 2 * j.val, by subst hp; omega⟩⟩ :=
    congrArg (fun k => (⟨adjoinedSort F O p k, z k⟩ : Σ c, F.X c)) (Fin.ext (by simp only; ring))
  have i2 : (⟨adjoinedSort F O p ⟨O.n + 2 + 2 * (pB + j.val) + 1, by subst hp; omega⟩,
      z ⟨O.n + 2 + 2 * (pB + j.val) + 1, by subst hp; omega⟩⟩ : Σ c, F.X c) =
      ⟨adjoinedSort F O p ⟨O.n + 2 * pB + 2 + (2 * j.val + 1), by subst hp; omega⟩,
        z ⟨O.n + 2 * pB + 2 + (2 * j.val + 1), by subst hp; omega⟩⟩ :=
    congrArg (fun k => (⟨adjoinedSort F O p k, z k⟩ : Σ c, F.X c)) (Fin.ext (by simp only; ring))
  exact Prod.ext (eq_of_heq (Sigma.mk.inj (a1.trans (i1.trans (d1.symm.trans (e1.trans s1)).symm))).2)
    (eq_of_heq (Sigma.mk.inj (a2.trans (i2.trans (d2.symm.trans (e2.trans s2)).symm))).2)

section Sorted

variable {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop) [DecidablePred P]

/-- The elements satisfying `P` and those not satisfying it together number the elements of `J`. -/
theorem card_sorted_add : Fintype.card {a // P a} + Fintype.card {a // ¬ P a} = Fintype.card J := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl P)

/-- **The numbering of `J` with the elements satisfying `P` first.** -/
def sortedEnum : J ≃ Fin (Fintype.card J) :=
  (Equiv.sumCompl P).symm.trans (((Fintype.equivFin _).sumCongr (Fintype.equivFin _)).trans
    (finSumFinEquiv.trans (finCongr (card_sorted_add P))))

/-- The sorted number of an element satisfying `P` is its number among those elements. -/
theorem sortedEnum_val_pos (a : J) (h : P a) :
    (sortedEnum P a).val = (Fintype.equivFin {a // P a} ⟨a, h⟩).val := by
  simp [sortedEnum, Equiv.sumCompl_symm_apply_of_pos h]

/-- The sorted number of an element not satisfying `P` is the count of the elements satisfying `P` plus its number
among the others. -/
theorem sortedEnum_val_neg (a : J) (h : ¬ P a) :
    (sortedEnum P a).val = Fintype.card {a // P a} + (Fintype.equivFin {a // ¬ P a} ⟨a, h⟩).val := by
  simp [sortedEnum, Equiv.sumCompl_symm_apply_of_neg h]

/-- The old tuple through the sorted numbering is that of the first part. -/
theorem adjoinedTupEquivOf_sorted_fst (z : F.Tup (adjoinedSort F O (Fintype.card J))) :
    (adjoinedTupEquivOf F O J (sortedEnum P) z).1 =
      (adjoinedTupEquivOf F O {a // P a} (Fintype.equivFin _)
        (adjoinedSplit F O (card_sorted_add P).symm z).1).1 :=
  adjoinedTupEquiv_split_old F O (card_sorted_add P).symm z

/-- The points of a pair of `P` through the sorted numbering are those of the first part. -/
theorem adjoinedTupEquivOf_sorted_pos (z : F.Tup (adjoinedSort F O (Fintype.card J))) (a : J) (h : P a) :
    (adjoinedTupEquivOf F O J (sortedEnum P) z).2 a =
      (adjoinedTupEquivOf F O {a // P a} (Fintype.equivFin _)
        (adjoinedSplit F O (card_sorted_add P).symm z).1).2 ⟨a, h⟩ := by
  have e := adjoinedTupEquiv_split_first F O (card_sorted_add P).symm z (Fintype.equivFin {a // P a} ⟨a, h⟩)
  have hi : sortedEnum P a = ⟨(Fintype.equivFin {a // P a} ⟨a, h⟩).val, by
      have := (Fintype.equivFin {a // P a} ⟨a, h⟩).isLt; have := card_sorted_add P; omega⟩ :=
    Fin.ext (sortedEnum_val_pos P a h)
  show (adjoinedTupEquiv F O (Fintype.card J) z).2 (sortedEnum P a) = _
  rw [hi]
  exact e

/-- The points of a pair outside `P` through the sorted numbering are those of the second part. -/
theorem adjoinedTupEquivOf_sorted_neg (z : F.Tup (adjoinedSort F O (Fintype.card J))) (a : J) (h : ¬ P a) :
    (adjoinedTupEquivOf F O J (sortedEnum P) z).2 a =
      pairsTupEquiv F _ (adjoinedSplit F O (card_sorted_add P).symm z).2
        (Fintype.equivFin {a // ¬ P a} ⟨a, h⟩) := by
  have e := adjoinedTupEquiv_split_last F O (card_sorted_add P).symm z (Fintype.equivFin {a // ¬ P a} ⟨a, h⟩)
  have hi : sortedEnum P a = ⟨Fintype.card {a // P a} + (Fintype.equivFin {a // ¬ P a} ⟨a, h⟩).val, by
      have := (Fintype.equivFin {a // ¬ P a} ⟨a, h⟩).isLt; have := card_sorted_add P; omega⟩ :=
    Fin.ext (sortedEnum_val_neg P a h)
  show (adjoinedTupEquiv F O (Fintype.card J) z).2 (sortedEnum P a) = _
  rw [hi]
  exact e

/-- The functions on `J`, split by `P`, beside the regular coordinates. -/
def sortedColEquiv (X : Type) (k : ℕ) :
    Fin k × (J → X) ≃ (Fin k × ({a // P a} → X)) × ({a // ¬ P a} → X) where
  toFun kf := ((kf.1, fun b => kf.2 b.1), fun b => kf.2 b.1)
  invFun g := (g.1.1, fun a => if h : P a then g.1.2 ⟨a, h⟩ else g.2 ⟨a, h⟩)
  left_inv kf := Prod.ext rfl (funext fun a => by by_cases h : P a <;> simp [h])
  right_inv g := by
    obtain ⟨⟨k, f⟩, f'⟩ := g
    refine Prod.ext (Prod.ext rfl (funext fun b => ?_)) (funext fun b => ?_)
    · simp [b.2]
    · simp [b.2]

/-- The labels of the last pairs as functions on the elements outside `P`. -/
def sortedTailEquiv : F.Tup (pairSorts (Fintype.card {a // ¬ P a})) ≃ ({a // ¬ P a} → F.X false × F.X true) :=
  (pairsTupEquiv F _).trans (Equiv.arrowCongr (Fintype.equivFin _).symm (Equiv.refl _))


/-- **The coordinates of the frame with the pairs `J` in the sorted numbering** are those of the frame with the pairs of
`P` beside the identity on the points of the other pairs, read through `adjoinedSplit`. -/
theorem adjoinedIota_sorted :
    adjoinedIota F O J (sortedEnum P) =
      (adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix
        ((adjoinedSplit F O (card_sorted_add P).symm).trans ((Equiv.refl _).prodCongr (sortedTailEquiv F P)))
        (sortedColEquiv P (F.X false × F.X true) O.k) := by
  ext z ⟨k, f⟩
  simp only [adjoinedIota, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, sortedColEquiv, Equiv.coe_fn_mk]
  rw [adjoinedTupEquivOf_sorted_fst, mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hiff : (adjoinedTupEquivOf F O J (sortedEnum P) z).2 = f ↔
      (adjoinedTupEquivOf F O {a // P a} (Fintype.equivFin _) (adjoinedSplit F O (card_sorted_add P).symm z).1).2 =
        (fun b => f b.1) ∧
      sortedTailEquiv F P (adjoinedSplit F O (card_sorted_add P).symm z).2 = (fun b => f b.1) := by
    constructor
    · rintro rfl
      refine ⟨funext fun b => (adjoinedTupEquivOf_sorted_pos F O P z b.1 b.2).symm, funext fun b => ?_⟩
      exact (adjoinedTupEquivOf_sorted_neg F O P z b.1 b.2).symm
    · rintro ⟨h1, h2⟩
      funext a
      by_cases h : P a
      · rw [adjoinedTupEquivOf_sorted_pos F O P z a h]
        exact congrFun h1 ⟨a, h⟩
      · rw [adjoinedTupEquivOf_sorted_neg F O P z a h]
        exact congrFun h2 ⟨a, h⟩
  by_cases h : (adjoinedTupEquivOf F O J (sortedEnum P) z).2 = f
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h).1, ite_eq_left (hiff.mp h).2, mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : (adjoinedTupEquivOf F O {a // P a} (Fintype.equivFin _)
        (adjoinedSplit F O (card_sorted_add P).symm z).1).2 = (fun b => f b.1)
    · have h2 : ¬ sortedTailEquiv F P (adjoinedSplit F O (card_sorted_add P).symm z).2 = (fun b => f b.1) :=
        fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The coordinates of the frame with the pairs `J` beside a word and `Y`, with the frame of the pairs of `P` and the
points of the other pairs moved into the word. -/
def sortedWordEquiv (W Y : Type) :
    (F.Tup (adjoinedSort F O (Fintype.card {a // P a})) × (({a // ¬ P a} → F.X false × F.X true) × W)) × Y ≃
      (F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    (((adjoinedSplit F O (card_sorted_add P).symm).trans
      ((Equiv.refl _).prodCongr (sortedTailEquiv F P))).symm.prodCongr (Equiv.refl W))).prodCongr (Equiv.refl Y)

/-- The compressed coordinates, with the points of the pairs outside `P` moved into the word. -/
def sortedCoordEquiv (W Y : Type) :
    ((Fin O.k × (J → F.X false × F.X true)) × W) × Y ≃
      ((Fin O.k × ({a // P a} → F.X false × F.X true)) × (({a // ¬ P a} → F.X false × F.X true) × W)) × Y :=
  (((sortedColEquiv P (F.X false × F.X true) O.k).prodCongr (Equiv.refl W)).trans
    (Equiv.prodAssoc _ _ _)).prodCongr (Equiv.refl Y)

/-- The inclusion of the adjoined frame in the sorted numbering, tensored with two identities, split into its two
parts. -/
theorem adjoinedIota_sorted_kron {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] :
    (adjoinedIota F O J (sortedEnum P) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)).submatrix (sortedWordEquiv F O P W Y).symm (sortedCoordEquiv F O P W Y) := by
  rw [adjoinedIota_sorted]
  ext ⟨⟨z, w⟩, y⟩ ⟨⟨⟨k, f⟩, w'⟩, y'⟩
  simp only [sortedWordEquiv, sortedCoordEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Prod.map, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.symm_trans_apply,
    Prod.mk.injEq]
  by_cases hw : w = w' <;> by_cases hy : y = y' <;> simp [hw, hy]

/-- **The compression of a map of the frame with the pairs `J`, in the sorted numbering,** is the compression of the
map over the frame of the pairs of `P`, with the points of the other pairs moved into the word. -/
theorem pairsCompress_sorted {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) :
    pairsCompress F O J (sortedEnum P) X =
      (pairsCompress F O {a // P a} (Fintype.equivFin _)
        (X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y))).submatrix
        (sortedCoordEquiv F O P W Y) (sortedCoordEquiv F O P W Y) := by
  have hB := adjoinedIota_sorted_kron F O P (W := W) (Y := Y)
  have e1 : (adjoinedIota F O J (sortedEnum P) ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((adjoinedIota F O J (sortedEnum P) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [conjTranspose_kronecker _ (1 : Matrix Y Y ℂ), conjTranspose_one]
  have e2 : (adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ))ᴴ ⊗ₖ
        (1 : Matrix Y Y ℂ) =
      ((adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ))ᴴ := by
    rw [conjTranspose_kronecker _ (1 : Matrix Y Y ℂ), conjTranspose_one]
  have hX : X = (X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y)).submatrix
      (sortedWordEquiv F O P W Y).symm (sortedWordEquiv F O P W Y).symm := by
    rw [Matrix.submatrix_submatrix]
    simp
  unfold pairsCompress
  erw [e1, e2, hB, conjTranspose_submatrix]
  conv_lhs => rw [hX]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end Sorted

end SymPlGH.Evaluation.Odd.Codes

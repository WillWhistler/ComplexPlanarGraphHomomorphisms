module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombNode
public import SymPlGH.Evaluation.Odd.Record.JoinColumnsFold

@[expose] public section

attribute [local simp] Function.swap

/-!
# The compressed corner algebras along a comb, at keys acting on columns

Lemma 15.24 (the join of the corner families; the passage coefficients act on values and return to
columns by renewal), Lemma 15.24.

The keys of a node of a comb are linear maps of its columns: the static keys and the actions are matrices, the passage
keys may be hatted (`RecordDatum.hatKey`), the derived keys are products of the flagged actions with the passage keys,
and the line-inserted keys of a letter insert a line matrix after the key.

* `linePairC_of_chainSplit`, `SplitClauseC`, `clause_affTermsC`, `combSchemes_splitsC`,
  `combSchemes_splits_nodeListC`: **the schemes `combSchemes` split the extra keys of a join** when the candidate keys
  split into the derived keys of the left child and the actions of the letter, and the passage keys of the node into
  those of the left child and of the letter.
* `blocksOfC_mul_eq`, `mulTab_semTabC`, `mulTabProgram_correctC`: the tables of a product of keys, the second mapping
  the members into the span of the family, from the tables of the two keys.
* `combPost_semTabC`, `combPost_joinC`, `combJoin_tablesC`: the post-join step of a node.
* `combNode_evalC`: **the value of a join of a comb** with the extension `combX`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

section Basic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The key of the identity is the identity. -/
theorem mkey_one {m : Type} [Fintype m] [DecidableEq m] : mkey R (1 : Matrix m m L.K) = 1 :=
  LinearMap.ext fun X => by rw [mkey_apply, Matrix.one_mul, Module.End.one_apply]

/-- The blocks of the identity key are the blocks at `1`. -/
theorem blocksOfC_one {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) :
    blocksOfC R f 1 = blocksOf R f 1 := by
  rw [← mkey_one, blocksOfC_mkey]

/-- The semantic table of concatenated keys is the concatenation of the semantic tables. -/
theorem semTabC_append {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (Ks Ks' : List (ColKey R m)) : semTabC R f (Ks ++ Ks') = semTabC R f Ks ++ semTabC R f Ks' :=
  List.map_append

/-- The semantic table as a list. -/
theorem semTabC_eq_ofFn {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (Ks : List (ColKey R m)) :
    semTabC R f Ks = List.ofFn fun o : Fin Ks.length => encBlk (blocksOfC R f (Ks.get o)) := by
  rw [semTabC, map_eq_ofFn]

/-- The tables of a key on a family only see its values on the family. -/
theorem blocksOfC_congr_right {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (K K' : ColKey R m) (h : ∀ j, K (f j) = K' (f j)) : blocksOfC R f K = blocksOfC R f K' := by
  funext i j t t'
  simp only [blocksOfC, h]

/-- The trace form of the blocks. -/
theorem gtr_blocksOfC {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) (K : ColKey R m)
    (j j' : Fin n) : gtr (blocksOfC R f K) j j' = trForm R (f j) (K (f j')) := by
  simp only [gtr, blocksOfC, trForm, Matrix.of_apply, Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Fintype.sum_equiv (Fintype.equivFin R.Reg).symm _ _ fun _ => rfl

end Basic

/-! ## The splits of the extra keys -/

namespace VerificationData
open VerShared (chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "c₀" => Fintype.card R.Reg

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "c₀" => Fintype.card R.Reg
open VerificationData (list_sum_flatMap)

/-- **The pairing of chain composites under a split key on columns** (Section 15): if `K (X₁ ⋆ X₂)` is
`∑_n (A_n X₁) ⋆ (B_n X₂)`, the pairing of two chain composites under `K` is
`∑_n ∑_{s, s'} (X₁'^* A_n X₁)(s, s') · (X₂'^* (E_{s s'} ⊗ 1) B_n X₂)(t, t')` in numbered line indices. -/
theorem linePairC_of_chainSplit (A B : List (Fin V.pieces)) {N : Type} [Fintype N]
    (K : ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)))
    (Af : N → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (Bf : N → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (h : K (chainOn A B X₁ X₂) = ∑ n, chainOn A B (Af n X₁) (Bf n X₂)) (t t' : ℕ) :
    linePairC R (chainOn A B X₁' X₂') K (chainOn A B X₁ X₂) t t' =
      ∑ n, ∑ s : Fin c₀, ∑ s' : Fin c₀, linePairC R X₁' (Af n) X₁ s s' *
        linePairC R X₂' (mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * Bf n)
          X₂ t t' := by
  by_cases ht : t < c₀ ∧ t' < c₀
  · have hp : R.adj (chainOn A B X₁' X₂') * K (chainOn A B X₁ X₂) =
        ∑ n, ∑ s, ∑ s', (R.adj X₁' * Af n X₁) (s, ()) (s', ()) •
          (R.adj X₂' * R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (Matrix.single (s, ()) (s', ()) 1) *
            Bf n X₂) := by
      rw [h, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [adj_chainOn_mul_chainOn, RecordDatum.adj_mul_lineInsert_mul]
    have hpe := congrFun (congrFun hp ((Fintype.equivFin R.Reg).symm ⟨t, ht.1⟩, ()))
      ((Fintype.equivFin R.Reg).symm ⟨t', ht.2⟩, ())
    simp only [linePairC, ht, and_self, dite_true, Fin.is_lt, Fin.eta]
    rw [hpe]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [Matrix.mul_assoc]
    rfl
  · have h0 : ∀ {w : List (Fin R.letters)} (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
        (Z : ColKey R (R.Reg × WordIdx R.letterDim w)) (Y' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K),
        linePairC R Y Z Y' t t' = 0 := fun _ _ _ => by
      simp only [linePairC]
      exact dite_eq_right_iff.mpr (fun h => absurd h ht)
    rw [h0]
    simp only [h0, mul_zero, Finset.sum_const_zero]

variable (V) in
/-- **The clause of one key on columns of a scheme**: the pairing of two chain composites (the first factors
right-linear) under `K` is the sum over the terms of `sc` of the products of the pairings of the halves. -/
def SplitClauseC (A B : List (Fin V.pieces))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (K : ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))) (sc : List Term) : Prop :=
  ∀ (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K),
    R.RightLinVec laws X₁ → R.RightLinVec laws X₂ → ∀ t t' : ℕ,
      linePairC R (chainOn A B X₁' X₂') K (chainOn A B X₁ X₂) t t' =
        (sc.map fun e => linePairC R X₁' (Ks₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePairC R X₂' (Ks₂.getD e.2.2.2 0) X₂ t t').sum

/-- **A scheme splits a list of keys on columns when its clauses hold key by key.** -/
theorem schemeSplitsC_of_forall₂ (A B : List (Fin V.pieces))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (sch : List (List Term)) (h : List.Forall₂ (V.SplitClauseC A B Ks₁ Ks₂) Ks sch) :
    V.SchemeSplitsC A B Ks Ks₁ Ks₂ sch := by
  refine ⟨h.length_eq.symm, fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  by_cases ho : o < Ks.length
  · have ho' : o < sch.length := h.length_eq ▸ ho
    rw [List.getD_eq_getElem _ _ ho, List.getD_eq_getElem _ _ ho']
    exact (List.forall₂_iff_get.mp h).2 o ho ho' X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
  · have ho' : ¬ o < sch.length := h.length_eq ▸ ho
    rw [List.getD_eq_default _ _ (not_lt.mp ho), List.getD_eq_default _ _ (not_lt.mp ho')]
    simp [linePairC]

/-- **The clause of a split key on columns with an affine layout** (Section 15): when `K` splits on chain composites
over the window `n < m` into `Af n` on the left and `Bf n` on the right, and the left keys `x₁ + n a₁` and the
line-inserted right keys `x₂ + (s c + s') a₂ + n a₃` are `Af n` and `(E_{s s'} ⊗ 1) Bf n`, the terms `affTerms`
satisfy the clause of `K`. -/
theorem clause_affTermsC (A B : List (Fin V.pieces))
    (K : ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))) {m : ℕ}
    (Af : Fin m → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (Bf : Fin m → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (hsplit : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      K (chainOn A B X₁ X₂) = ∑ n, chainOn A B (Af n X₁) (Bf n X₂))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (a₁ a₂ a₃ x₁ x₂ : ℕ) (h₁ : ∀ n : Fin m, Ks₁.getD (x₁ + n * a₁) 0 = Af n)
    (h₂ : ∀ (n : Fin m) (s s' : Fin c₀), Ks₂.getD (x₂ + (s * c₀ + s') * a₂ + n * a₃) 0 =
      mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * Bf n) :
    V.SplitClauseC A B Ks₁ Ks₂ K (CombExt.affTerms c₀ m a₁ a₂ a₃ x₁ x₂) := by
  intro X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
  rw [linePairC_of_chainSplit A B K Af Bf X₁ X₁' X₂ X₂' (hsplit X₁ X₂ hX₁ hX₂)]
  simp only [CombExt.affTerms, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [h₁, h₂]

/-- **The schemes of a join of a comb split its extra keys on columns** (Lemma 15.24: the parent corner and word are
included in their child products, the restricted passage is used, then the child actions; a moving list of one
letter splits the receiver and passes the letter across its children in sequence). At a join `A B` of a comb, with `B`
a letter: the left child carries the identity at `s₁`, its passage keys `PiL a k' k` and its derived keys
`DerL e a k' g`; the letter carries the line-inserted copies of the identity, of the actions `ActR k'` of its members
and of its passage keys `PiR a k'' k'` after its first line key. If every candidate `Cand e g` acts on chain composites
as `∑ k', (DerL e b k' g ·) ⋆ (ActR k' ·)` and every passage key `PiM a k'' k` of the node as
`∑ k', (PiL a k' k ·) ⋆ (PiR a k'' k' ·)`, then `combSchemes` splits the identity, the candidates and the passage keys of
the node. -/
theorem combSchemes_splitsC (A B : List (Fin V.pieces)) {d p n₁ : ℕ} (s₁ N₁ s₂ N₂ n₂ : ℕ) (b : Fin p)
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (PiL : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (DerL : Fin n₁ → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (ActR : Fin d → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (PiR : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (h1 : Ks₁.getD s₁ 0 = 1)
    (hPiL : ∀ (a : Fin p) (k' k : Fin d), Ks₁.getD (CombExt.piIdx d s₁ N₁ a k' k) 0 = PiL a k' k)
    (hDerL : ∀ (e : Fin n₁) (a : Fin p) (k' g : Fin d),
      Ks₁.getD (CombExt.derIdx d p s₁ N₁ e a k' g) 0 = DerL e a k' g)
    (hL1 : ∀ s s' : Fin c₀, Ks₂.getD (CombExt.lineBase d p s₂ N₂ n₂ + (s * c₀ + s')) 0 =
      mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * 1)
    (hLA : ∀ (s s' : Fin c₀) (k' : Fin d),
      Ks₂.getD (CombExt.lineBase d p s₂ N₂ n₂ + (c₀ * c₀ + ((s * c₀ + s') * d + k'))) 0 =
        mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * ActR k')
    (hLP : ∀ (s s' : Fin c₀) (a : Fin p) (k'' k' : Fin d),
      Ks₂.getD (CombExt.lineBase d p s₂ N₂ n₂ +
        (c₀ * c₀ + c₀ * c₀ * d + ((s * c₀ + s') * CombExt.nPi d p + ((a * d + k'') * d + k')))) 0 =
        mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * PiR a k'' k')
    (Cand : Fin n₁ → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)))
    (PiM : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)))
    (hCand : ∀ e g X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Cand e g (chainOn A B X₁ X₂) = ∑ k', chainOn A B (DerL e b k' g X₁) (ActR k' X₂))
    (hPiM : ∀ a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      PiM a k'' k (chainOn A B X₁ X₂) = ∑ k', chainOn A B (PiL a k' k X₁) (PiR a k'' k' X₂)) :
    V.SchemeSplitsC A B
      (1 :: (((List.finRange n₁).flatMap fun e => (List.finRange d).map fun g => Cand e g) ++ CombExt.piList PiM))
      Ks₁ Ks₂ (CombExt.combSchemes c₀ d p s₁ N₁ n₁ s₂ N₂ n₂ b) := by
  apply schemeSplitsC_of_forall₂
  unfold CombExt.combSchemes
  simp only [← CombExt.map_val_finRange, List.flatMap_map, List.map_map, List.singleton_append]
  refine List.Forall₂.cons ?_ (List.rel_append ?_ ?_)
  · -- the identity
    refine clause_affTermsC A B 1 (fun _ : Fin 1 => 1) (fun _ => 1) (fun X₁ X₂ _ _ => by simp) Ks₁ Ks₂
      0 1 0 s₁ _ (fun n => by simpa using h1) (fun n s s' => ?_)
    simpa using hL1 s s'
  · -- the candidates
    refine CombExt.forall₂_flatMap_same _ _ _ fun e _ => CombExt.forall₂_map_same _ _ _ fun g _ => ?_
    refine clause_affTermsC A B (Cand e g) (fun k' => DerL e b k' g) ActR (hCand e g) Ks₁ Ks₂ d d 1 _ _
      (fun k' => ?_) (fun k' s s' => ?_)
    · rw [← hDerL e b k' g]
      congr 1
    · rw [← hLA s s' k']
      congr 1
      ring
  · -- the passage keys
    unfold CombExt.piList
    refine CombExt.forall₂_flatMap_same _ _ _ fun a _ => CombExt.forall₂_flatMap_same _ _ _ fun k'' _ =>
      CombExt.forall₂_map_same _ _ _ fun k _ => ?_
    refine clause_affTermsC A B (PiM a k'' k) (fun k' => PiL a k' k) (fun k' => PiR a k'' k') (hPiM a k'' k) Ks₁ Ks₂
      d (CombExt.nPi d p) 1 _ _ (fun k' => ?_) (fun k' s s' => ?_)
    · rw [← hPiL a k' k]
      congr 1
    · rw [← hLP s s' a k'' k']
      congr 1
      ring

/-- **The schemes of a join of a comb split its extra keys on columns**, with the key lists of the children in their
layout: the left child `nodeList S₁ C₁ Pi₁ Dr₁ Ls₁`, the letter `nodeList S₂ (ofFn Xs) Pi₂ Dr₂ (lineList …)` with the
line-inserted copies of the identity, of its actions `Xs` and of its passage keys `Pi₂`. -/
theorem combSchemes_splits_nodeListC (A B : List (Fin V.pieces)) {d p n₁ n₂ : ℕ} (b : Fin p)
    (S₁ C₁ Ls₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Pi₁ : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (Dr₁ : Fin n₁ → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (S₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (Xs : Fin d → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (Pi₂ : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (Dr₂ : Fin n₂ → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base)))
    (Cand : Fin n₁ → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)))
    (PiM : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)))
    (hCand : ∀ e g X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Cand e g (chainOn A B X₁ X₂) = ∑ k', chainOn A B (Dr₁ e b k' g X₁) (Xs k' X₂))
    (hPiM : ∀ a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      PiM a k'' k (chainOn A B X₁ X₂) = ∑ k', chainOn A B (Pi₁ a k' k X₁) (Pi₂ a k'' k' X₂)) :
    V.SchemeSplitsC A B
      (1 :: (((List.finRange n₁).flatMap fun e => (List.finRange d).map fun g => Cand e g) ++ CombExt.piList PiM))
      (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁)
      (CombExt.nodeList S₂ (List.ofFn Xs) Pi₂ Dr₂
        (CombExt.lineList (fun s s' => mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * 1)
          (fun s s' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * Xs k')
          (fun s s' a k'' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) *
            Pi₂ a k'' k')))
      (CombExt.combSchemes c₀ d p S₁.length C₁.length n₁ S₂.length d n₂ b) := by
  have hN₂ : (List.ofFn Xs).length = d := List.length_ofFn
  refine combSchemes_splitsC A B S₁.length C₁.length S₂.length d n₂ b _ _ Pi₁ Dr₁ Xs Pi₂
    (CombExt.getD_nodeList_one _ _ _ _ _) (CombExt.getD_nodeList_pi _ _ _ _ _)
    (CombExt.getD_nodeList_der _ _ _ _ _) (fun s s' => ?_) (fun s s' k' => ?_) (fun s s' a k'' k' => ?_)
    Cand PiM hCand hPiM
  all_goals
    have hl := fun j => CombExt.getD_nodeList_line S₂ (List.ofFn Xs) Pi₂ Dr₂
      (CombExt.lineList (fun s s' => mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * 1)
        (fun s s' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) * Xs k')
        (fun s s' a k'' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s')) *
          Pi₂ a k'' k')) j
    simp only [hN₂] at hl
    rw [hl]
  · exact CombExt.getD_lineList_one _ _ _ s s'
  · exact CombExt.getD_lineList_act _ _ _ s s' k'
  · exact CombExt.getD_lineList_pi _ _ _ s s' a k'' k'

/-- **Schemes of two lists of keys on columns** split their concatenation. -/
theorem schemeSplitsC_append (A B : List (Fin V.pieces))
    (Ks Ks' : List (ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (sch sch' : List (List Term)) (h : V.SchemeSplitsC A B Ks Ks₁ Ks₂ sch)
    (h' : V.SchemeSplitsC A B Ks' Ks₁ Ks₂ sch') : V.SchemeSplitsC A B (Ks ++ Ks') Ks₁ Ks₂ (sch ++ sch') := by
  refine ⟨by rw [List.length_append, List.length_append, h.1, h'.1], fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  by_cases ho : o < Ks.length
  · rw [List.getD_append _ _ _ _ ho, List.getD_append _ _ _ _ (h.1 ▸ ho)]
    exact h.2 o X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
  · rw [List.getD_append_right _ _ _ _ (not_lt.mp ho), List.getD_append_right _ _ _ _ (h.1 ▸ not_lt.mp ho), h.1]
    exact h'.2 (o - Ks.length) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

/-- **Schemes reading only the first keys of the children** split the keys on columns of the node against any
extensions of the children's lists. -/
theorem schemeSplitsC_extend (A B : List (Fin V.pieces))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))))
    (Ks₁ Ks₁' : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ Ks₂' : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (sch : List (List Term)) (h : V.SchemeSplitsC A B Ks Ks₁ Ks₂ sch)
    (hb : ∀ s ∈ sch, ∀ e ∈ s, e.1 < Ks₁.length ∧ e.2.2.2 < Ks₂.length) :
    V.SchemeSplitsC A B Ks (Ks₁ ++ Ks₁') (Ks₂ ++ Ks₂') sch := by
  refine ⟨h.1, fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  rw [h.2 o X₁ X₁' X₂ X₂' hX₁ hX₂ t t']
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hb' : e.1 < Ks₁.length ∧ e.2.2.2 < Ks₂.length := by
    by_cases ho : o < sch.length
    · rw [List.getD_eq_getElem _ _ ho] at he
      exact hb _ (List.getElem_mem ho) e he
    · rw [List.getD_eq_default _ _ (not_lt.mp ho)] at he
      simp at he
  rw [List.getD_append _ _ _ _ hb'.1, List.getD_append _ _ _ _ hb'.2]

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "c₀" => Fintype.card R.Reg

end VerificationData

/-! ## The products of keys and the post-join step -/

namespace CombExt

section PostC

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

local notation "c₀" => Fintype.card R.Reg

include laws in
/-- **The block table of a product of keys on a family** (Lemma 15.24: products of matrix elements use the inverse Gram
at each joined index): when `K₂` maps the members into the span of `f`,
`(f_i^* K₁ K₂ f_j)(t, t') = ∑_l λ^j_l (f_i^* K₁ h_l)(t, t')`
over the flagged members `h`, with `λ^j = G⁻¹ (tr(h_k^* K₂ f_j))_k`. -/
theorem blocksOfC_mul_eq {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (K₁ K₂ : ColKey R (R.Reg × WordIdx R.letterDim w))
    (hK : ∀ j, K₂ (f j) ∈ Submodule.span L.K (Set.range f)) (i j : Fin k) (t t' : Fin c₀) :
    blocksOfC R f (K₁ * K₂) i j t t' =
      ∑ l, ((gramMat R (VerificationData.selFam f))⁻¹ *ᵥ
          fun k' => trForm R (VerificationData.selFam f k') (K₂ (f j))) l *
        blocksOfC R f K₁ i ((sel₁ (blocksOf R f 1)).get l) t t' := by
  have hBj : K₂ (f j) ∈ Submodule.span L.K (Set.range (VerificationData.selFam f)) := by
    rw [VerificationData.span_selFam (laws := laws) f]
    exact hK j
  have hc := eq_sum_coord laws (VerificationData.selFam f) (VerificationData.linearIndependent_selFam f) _ hBj
  simp only [blocksOfC, Module.End.mul_apply]
  conv_lhs => rw [← hc]
  rw [map_sum, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

include laws in
/-- **The product tables of pairs of keys on columns** (Section 15): on the tables of a family `f` at keys, for pairs
`(a, b)` whose second key maps the members into the span of `f`, `mulTab` is the list of block tables of the products. -/
theorem mulTab_semTabC {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim w))) (pairs : List (Fin Ks.length × Fin Ks.length))
    (hB : ∀ p ∈ pairs, ∀ j, Ks.get p.2 (f j) ∈ Submodule.span L.K (Set.range f)) :
    OpProd.mulTab (recPres L) c₀ (semTabC R f Ks) ((sel₁ (blocksOf R f 1)).map Fin.val)
        (List.ofFn fun i => List.ofFn (gramMat R (VerificationData.selFam f) i)) (pairs.map fun p => (p.1.val, p.2.val)) =
      pairs.map fun p => encBlk (blocksOfC R f (Ks.get p.1 * Ks.get p.2)) := by
  have hunit : IsUnit (gramMat R (VerificationData.selFam f)).det :=
    isUnit_gramMat laws _ (VerificationData.linearIndependent_selFam f)
  rw [OpProd.mulTab, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  have hT : ∀ o : Fin Ks.length, (semTabC R f Ks)[o.val]?.getD [] = encBlk (blocksOfC R f (Ks.get o)) := fun o => by
    rw [semTabC_eq_ofFn, CapRead.ofFn_getD _ _ _ o.isLt]
  simp only [Function.comp_apply]
  rw [hT p.1, hT p.2, length_encBlk (recPres L) c₀, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t' => ?_)
  have hrhs : ((sel₁ (blocksOf R f 1)).map Fin.val).map (fun k' =>
      gtrValue c₀ (encBlk (blocksOfC R f (Ks.get p.2))) k' j) =
      List.ofFn fun s => trForm R (VerificationData.selFam f s) (Ks.get p.2 (f j)) := by
    rw [List.map_map, map_eq_ofFn]
    refine congrArg List.ofFn (funext fun s => ?_)
    rw [Function.comp_apply, List.get_eq_getElem]
    exact (gtrValue_encBlk (recPres L) c₀ _ ((sel₁ (blocksOf R f 1)).get s) j).trans (gtr_blocksOfC _ _ _ _)
  have hlam : (solveSquare (recPres L)).run (List.ofFn fun i => List.ofFn (gramMat R (VerificationData.selFam f) i),
      ((sel₁ (blocksOf R f 1)).map Fin.val).map (fun k' =>
        gtrValue c₀ (encBlk (blocksOfC R f (Ks.get p.2))) k' j)) =
      List.ofFn ((gramMat R (VerificationData.selFam f))⁻¹ *ᵥ
        fun s => trForm R (VerificationData.selFam f s) (Ks.get p.2 (f j))) := by
    rw [hrhs]
    convert solveSquare_ofFn (recPres L) (gramMat R (VerificationData.selFam f)) hunit
      (fun s => trForm R (VerificationData.selFam f s) (Ks.get p.2 (f j))) using 2
  rw [hlam, List.length_map, sum_range_eq,
    blocksOfC_mul_eq laws f (Ks.get p.1) (Ks.get p.2) (hB p hp) i j t t']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hσ : ((sel₁ (blocksOf R f 1)).map Fin.val)[l.val]?.getD 0 = ((sel₁ (blocksOf R f 1)).get l).val := by
    simp
  rw [CapRead.ofFn_getD _ _ _ l.isLt, hσ, blkAt_encBlk _ _ _ _ _ i.isLt t.isLt (Fin.isLt _) t'.isLt]

include laws in
/-- **The product tables of keys on columns as a program** (Section 15): from the tables of a family `f` at keys with
the identity at the Gram key, the program prints the block tables of the products of the given pairs of keys whose
second key maps the members into the span of `f`. -/
theorem mulTabProgram_correctC {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim w)))
    (gram : Fin Ks.length) (hgram : Ks.get gram = mkey R 1) (pairs : List (Fin Ks.length × Fin Ks.length))
    (hB : ∀ p ∈ pairs, ∀ j, Ks.get p.2 (f j) ∈ Submodule.span L.K (Set.range f)) :
    (OpProd.mulTabProgram (recPres L) c₀).run ((semTabC R f Ks, gram.val), pairs.map fun p => (p.1.val, p.2.val)) =
      pairs.map fun p => encBlk (blocksOfC R f (Ks.get p.1 * Ks.get p.2)) := by
  let Bs : Fin Ks.length → Blocks L.K c₀ k := fun o => blocksOfC R f (Ks.get o)
  have hcore : (semTabC R f Ks, (([] : List ℕ), gram.val)) =
      coreIn (recPres L) c₀ Bs ([] : List (Fin Ks.length)) gram := by
    rw [semTabC_eq_ofFn]
    rfl
  have hBg : Bs gram = blocksOf R f 1 := by
    show blocksOfC R f (Ks.get gram) = blocksOf R f 1
    rw [hgram, blocksOfC_mkey]
  have hsel : (s1Program (recPres L) c₀).run (semTabC R f Ks, ([], gram.val)) = (sel₁ (blocksOf R f 1)).map Fin.val := by
    rw [hcore, s1Program_run', hBg]
  have hgam : (gtrSP (recPres L) c₀).run (semTabC R f Ks, ([], gram.val)) =
      List.ofFn fun i => List.ofFn (gramMat R (VerificationData.selFam f) i) := by
    rw [hcore, gtrSP_run', hBg]
    refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun i' => ?_))
    rw [gtr_blocksOf_one]
    rfl
  rw [OpProd.mulTabProgram_run, hsel, hgam]
  exact mulTab_semTabC laws f Ks pairs hB

include laws in
/-- **The post-join step of a node of a comb, at keys on columns** (Section 15): on the tables of a family `f` at
the identity, the candidate actions `Cops` and the passage keys `piList Pi`, the actions mapping the span of `f` to
itself and the passage keys mapping the members into it, `combPost` returns the tables of `f` at the products of the
flagged keys among the identity and the candidates with the passage keys (`derList`), and the record of the node. -/
theorem combPost_semTabC {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (e₁ e₂ : CombE L.K) (s₀ : ℕ) {d p : ℕ}
    (Cops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (hC : Cops.length = e₁.2.1.length * d)
    (Pi : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim w))
    (hCs : ∀ X ∈ Cops, ∀ Y ∈ Submodule.span L.K (Set.range f), X * Y ∈ Submodule.span L.K (Set.range f))
    (hPs : ∀ a k' k j, Pi a k' k (f j) ∈ Submodule.span L.K (Set.range f)) :
    combPost (recPres L) R.conj c₀ d p e₁ e₂ s₀ (semTabC R f (1 :: (Cops.map (mkey R) ++ piList Pi))) =
      (semTabC R f (derList fun (c : Fin (opSel f (1 :: Cops)).length) a k' g =>
          mkey R ((1 :: Cops).get ((opSel f (1 :: Cops)).get c)) * Pi a k' g),
        ((s₀, e₁.2.1.length * d, e₂.1.2.2), ((opSel f (1 :: Cops)).map Fin.val,
          e₁.2.2 ++ [((opSel f (1 :: Cops)).map Fin.val, opCoordL f (1 :: Cops))]))) := by
  set N := e₁.2.1.length * d with hN
  set ops := (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :: Cops with hops
  have hfull : (1 :: (Cops.map (mkey R) ++ piList Pi)) = ops.map (mkey R) ++ piList Pi := by
    rw [hops, List.map_cons, mkey_one]
    rfl
  have hlen : (ops.map (mkey R)).length = 1 + N := by
    rw [List.length_map, hops, List.length_cons, hC]
    omega
  -- the tables at the identity and the candidates
  have htake : (semTabC R f (1 :: (Cops.map (mkey R) ++ piList Pi))).take (1 + N) = semTab R f ops := by
    rw [hfull, semTabC_append, List.take_left' (by rw [semTabC, List.length_map, hlen]), semTabC_mkey]
  have hB : ∀ o, ∀ X ∈ Submodule.span L.K (Set.range f), ops.get o * X ∈ Submodule.span L.K (Set.range f) := by
    intro o X hX
    rcases o with ⟨_ | j, hj⟩
    · simpa [hops] using hX
    · exact hCs _ (by simp [hops]) X hX
  have hj := opJoinProgram_correct laws f ops ⟨0, by simp [hops]⟩ rfl hB
  unfold combPost
  dsimp only
  rw [← hN, htake, hj]
  refine Prod.ext ?_ rfl
  -- the derived tables
  have hlt₁ : ∀ o : Fin ops.length, o.val < (ops.map (mkey R) ++ piList Pi).length := fun o => by
    rw [List.length_append, List.length_map]
    omega
  have hlt₂ : ∀ π : Fin (nPi d p), 1 + N + π.val < (ops.map (mkey R) ++ piList Pi).length := fun π => by
    rw [List.length_append, hlen, length_piList]
    omega
  let pairsFin : List (Fin (ops.map (mkey R) ++ piList Pi).length × Fin (ops.map (mkey R) ++ piList Pi).length) :=
    (opSel f ops).flatMap fun o => (List.finRange (nPi d p)).map fun π => (⟨o.val, hlt₁ o⟩, ⟨1 + N + π.val, hlt₂ π⟩)
  have hpairs : combPairs d p N ((opSel f ops).map Fin.val) = pairsFin.map fun q => (q.1.val, q.2.val) := by
    unfold combPairs
    have h := flatMap_range_getD (opSel f ops) (fun x => (List.range (nPi d p)).map fun π => (x, 1 + N + π))
    rw [List.length_map, h]
    simp only [pairsFin, List.map_flatMap, List.map_map, Function.comp_def]
    refine congrArg (fun F => List.flatMap F (opSel f ops)) (funext fun o => ?_)
    rw [← map_val_finRange, List.map_map]
    rfl
  have hgetπ : ∀ π : Fin (nPi d p),
      (ops.map (mkey R) ++ piList Pi).get ⟨1 + N + π.val, hlt₂ π⟩ = (piList Pi).getD π.val 0 := fun π => by
    have hπ : π.val < (piList Pi).length := by rw [length_piList]; exact π.isLt
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_right (by rw [hlen]; omega), List.getD_eq_getElem _ _ hπ]
    congr 1
    rw [hlen]
    omega
  have hBp : ∀ q ∈ pairsFin, ∀ j, (ops.map (mkey R) ++ piList Pi).get q.2 (f j) ∈ Submodule.span L.K (Set.range f) := by
    intro q hq j
    simp only [pairsFin, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨o, -, π, -, rfl⟩ := hq
    rw [hgetπ]
    have hπ : π.val < (piList Pi).length := by rw [length_piList]; exact π.isLt
    have hmem : (piList Pi)[π.val] ∈ piList Pi := List.getElem_mem hπ
    change _ ∈ (List.finRange p).flatMap _ at hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨a, k', k, hk⟩ := hmem
    rw [List.getD_eq_getElem _ _ hπ, ← hk]
    exact hPs a k' k j
  have hgram0 : (ops.map (mkey R) ++ piList Pi).get ⟨0, by rw [List.length_append, hlen]; omega⟩ = mkey R 1 := by
    simp [hops]
  rw [hfull, hpairs, mulTabProgram_correctC laws f (ops.map (mkey R) ++ piList Pi) _ hgram0 pairsFin hBp]
  -- the products in the layout of `derList`
  have hL : (pairsFin.map fun q => encBlk (blocksOfC R f ((ops.map (mkey R) ++ piList Pi).get q.1 *
      (ops.map (mkey R) ++ piList Pi).get q.2))) =
      (opSel f ops).flatMap fun o => (List.finRange (nPi d p)).map fun π =>
        encBlk (blocksOfC R f (mkey R (ops.get o) * (piList Pi).getD π.val 0)) := by
    simp only [pairsFin, List.map_flatMap, List.map_map, Function.comp_def]
    refine congrArg (fun F => List.flatMap F (opSel f ops)) (funext fun o => ?_)
    refine List.map_congr_left fun π _ => ?_
    have h1 : (ops.map (mkey R) ++ piList Pi).get ⟨o.val, hlt₁ o⟩ = mkey R (ops.get o) := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left (by rw [List.length_map]; exact o.isLt), List.getElem_map]
    rw [h1, hgetπ]
  have hR : semTabC R f (derList fun (c : Fin (opSel f ops).length) a k' g =>
      mkey R (ops.get ((opSel f ops).get c)) * Pi a k' g) =
      (opSel f ops).flatMap fun o => (List.finRange (nPi d p)).map fun π =>
        encBlk (blocksOfC R f (mkey R (ops.get o) * (piList Pi).getD π.val 0)) := by
    unfold semTabC derList
    simp only [List.map_flatMap]
    rw [flatMap_finRange_get (opSel f ops) (fun o => (piList fun a k' g =>
      mkey R (ops.get o) * Pi a k' g).map fun X => encBlk (blocksOfC R f X))]
    refine congrArg (fun F => List.flatMap F (opSel f ops)) (funext fun o => ?_)
    rw [← piList_map Pi (fun X => mkey R (ops.get o) * X), List.map_map, ← map_finRange_getD (piList Pi) 0,
      length_piList]
    rfl
  exact hL.trans hR.symm

include laws in
/-- **The post-join step of a node of a comb, at keys on columns** (Lemma 15.24: the projection to the parent): on the
tables of a corner family `f` of a self-adjoint `𝔇` at the static keys, the identity, the candidate actions `Cand`
(keeping right-linear vectors right-linear) and the passage keys `PiM` (mapping the members into the span of `f`),
`combPost` flags the identity and the projected candidates `𝔇 Cand 𝔇` and returns the tables of the products
`OpC c · PiM a k' g` for any operators `OpC c` agreeing on the span of `f` with the flagged keys, and the record of
the node. -/
theorem combPost_joinC {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) (h𝔇 : R.adj 𝔇 = 𝔇)
    (hf : IsCornerFamily laws 𝔇 f) (e₁ e₂ : CombE L.K) {d p n₁ : ℕ} (hn₁ : e₁.2.1.length = n₁)
    (opsS : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (Cand : Fin n₁ → Fin d → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (PiM : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim w))
    (hCand : ∀ e g v, R.RightLinVec laws v → R.RightLinVec laws (Cand e g * v))
    (hPi : ∀ a k' k j, PiM a k' k (f j) ∈ Submodule.span L.K (Set.range f))
    (OpC : Fin (opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).length →
      Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hOp : ∀ c, ∀ v ∈ Submodule.span L.K (Set.range f), OpC c * v =
      (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇).get
        ((opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).get c) * v) :
    combPost (recPres L) R.conj c₀ d p e₁ e₂ opsS.length
        ((semTabC R f (opsS.map (mkey R) ++ (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)))).drop
          opsS.length) =
      (semTabC R f (derList fun c a k' g => mkey R (OpC c) * PiM a k' g),
        ((opsS.length, n₁ * d, e₂.1.2.2), ((opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
          e₁.2.2 ++ [((opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
            opCoordL f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇))]))) := by
  subst hn₁
  have hdrop : (semTabC R f (opsS.map (mkey R) ++ (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)))).drop
      opsS.length = semTabC R f (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)) := by
    rw [semTabC_append, List.drop_left' (by simp [semTabC])]
  have hcand : (candList fun e g => mkey R (Cand e g)).map (fun K => encBlk (blocksOfC R f K)) =
      ((candList fun e g => 𝔇 * Cand e g * 𝔇).map (mkey R)).map (fun K => encBlk (blocksOfC R f K)) := by
    simp only [candList_map, blocksOfC_mkey, blocksOf_proj 𝔇 h𝔇 f (fun i => (hf.1 i).2)]
  have hproj : semTabC R f (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)) =
      semTabC R f (1 :: ((candList fun e g => 𝔇 * Cand e g * 𝔇).map (mkey R) ++ piList PiM)) := by
    unfold semTabC
    rw [List.map_cons, List.map_cons, List.map_append, List.map_append, hcand]
  have hCs : ∀ X ∈ candList (fun e g => 𝔇 * Cand e g * 𝔇), ∀ Y ∈ Submodule.span L.K (Set.range f),
      X * Y ∈ Submodule.span L.K (Set.range f) := by
    intro X hX Y hY
    simp only [candList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hX
    obtain ⟨e, g, rfl⟩ := hX
    exact proj_mul_mem_span laws 𝔇 f hf (Cand e g) (hCand e g) hY
  have hpost := combPost_semTabC laws f e₁ e₂ opsS.length (candList fun e g => 𝔇 * Cand e g * 𝔇)
    (length_candList _) PiM hCs hPi
  rw [hdrop, hproj, hpost]
  refine Prod.ext ?_ (by with_reducible rfl)
  dsimp only
  unfold semTabC
  rw [derList_map, derList_map]
  refine congrArg derList (funext fun c => funext fun a => funext fun k' => funext fun g => ?_)
  rw [blocksOfC_congr_right f (mkey R ((1 :: candList fun e g => 𝔇 * Cand e g * 𝔇).get
      ((opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).get c)) * PiM a k' g) (mkey R (OpC c) * PiM a k' g)
    fun j => by
      rw [Module.End.mul_apply, Module.End.mul_apply, mkey_apply, mkey_apply, hOp c _ (hPi a k' g j)]]

end PostC

end CombExt

/-! ## The values of a join of a comb -/

namespace VerificationData
open VerShared (combSchemes_splits_nodeListC schemeSplitsC_append)
open VerShared (candFam chainOn classAverageOp clsL clsR opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "c₀" => Fintype.card R.Reg

/-- **The value of a join of a comb with the extension `combX`, at keys on columns** (Section 15).
At a join `A b` read at the member `i` (the letter `b` at the member `j` reached at the right end of `A`): the children
carry the tables of their corner families at the keys `nodeList S₁ C₁ Pi₁ Dr₁ Ls₁` and `letterOps … S₂ Xs Pi₂ Dr₂`
with their records; the static keys `opsS` of the node are split by `schS` and carry the class three-cycles and the
identity; every candidate `Cand e g` acts on chain composites as `∑ k', (Dr₁ e b k' g ·) ⋆ (Xs k' ·)` and keeps
right-linear vectors right-linear; every passage key `PiM a k'' k` acts as `∑ k', (Pi₁ a k' k ·) ⋆ (Pi₂ a k'' k' ·)` and
maps the right-linear vectors fixed by the corner of the node to such vectors. Then the value of the join is the value
of the corner family of the node at the keys `nodeList opsS (candList Cand) PiM Dr []`, `Dr` the products of the flagged
keys among the identity and the projected candidates with the passage keys, with the record of the node. The family of
the node is linearly independent, its members are projected candidates `𝔇 (f₁ a ⋆ f₂ c)`, and its labels are labels of
the left child followed by labels of the letter. -/
theorem combNode_evalC (Fam : VerFamily V.toLetters) (hcp : Fam.ClassParity) (i j : Fam.ι)
    (hM : (V.memberOf Fam i).ActMul) (hA : (V.memberOf Fam i).ActAdj)
    (A : List (Fin V.pieces)) (b : Fin V.pieces) (htr : Fam.trm i A = some j) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin (A ++ [b]).length → C) (hcls : ∀ a a', cls a = cls a' → (A ++ [b]).get a = (A ++ [b]).get a')
    (D : (V.memberOf Fam i).NMor [] (A ++ [b]))
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ [b]) ((V.memberOf Fam i).classAverageOp (A ++ [b])
        cls))
    (D₁ : (V.memberOf Fam i).NMor [] A)
    (hD₁ : D₁.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A (clsL A [b] cls)))
    (hJ : ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D₁.1) = act laws V.pass A D₁.1)
    (D₂ : (V.memberOf Fam j).NMor [] [b])
    (hD₂ : D₂.ω = opCoords (V := (V.memberOf Fam j).toShared) [b] ((V.memberOf Fam j).classAverageOp [b] (clsR A [b]
        cls)))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = A.length) (hℓ₂ : ∀ ℓ ∈ ℓ₂, ℓ.length = [b].length)
    (hf₁ : IsCornerFamily laws ((V.memberOf Fam i).stateMat A D₁) ((V.memberOf Fam i).labelFamily A D₁ ℓ₁))
    (hf₂ : IsCornerFamily laws ((V.memberOf Fam j).stateMat [b] D₂) ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂))
    {d n₁ n₂ : ℕ}
    (S₁ C₁ Ls₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Pi₁ : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (Dr₁ : Fin n₁ → Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base)))
    (S₂ : List (ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base))))
    (Xs : Fin d → ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base)))
    (Pi₂ : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base)))
    (Dr₂ : Fin n₂ → Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base)))
    (e₁ e₂ : CombExt.CombE L.K) (he₁ : e₁.1.1 = S₁.length ∧ e₁.1.2.1 = C₁.length ∧ e₁.2.1.length = n₁)
    (he₂ : e₂.1.1 = S₂.length ∧ e₂.1.2.1 = d ∧ e₂.2.1.length = n₂ ∧ e₂.1.2.2 = b.val)
    (opsS : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) L.K)) (schS : List (List Term))
    (hsS : (V.memberOf Fam i).SchemeSplitsC A [b] (opsS.map (mkey R)) (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁)
      (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂) schS)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : (V.memberOf Fam i).VSchemeSplits A [b] vops vops₁ vops₂ vsch)
    (tests : List (Fin opsS.length)) (gram : Fin opsS.length) (hgram : opsS.get gram = 1)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ [b]) ((V.memberOf Fam i).permOp (A ++ [b]) g) →
        ∃ q, (V.memberOf Fam i).stateMat (A ++ [b]) S = opsS.get (tests.get q))
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ [b]) ((V.memberOf Fam i).permOp (A ++ [b]) g) ∧
        (V.memberOf Fam i).stateMat (A ++ [b]) S = opsS.get (tests.get q))
    (Cand : Fin n₁ → Fin d →
      Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) L.K)
    (PiM : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)))
    (hCand : ∀ e g X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Cand e g * chainOn (V := V.toShared) A [b] X₁ X₂ =
        ∑ k', chainOn (V := V.toShared) A [b] (Dr₁ e b k' g X₁) (Xs k' X₂))
    (hPiM : ∀ a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      PiM a k'' k (chainOn (V := V.toShared) A [b] X₁ X₂) =
        ∑ k', chainOn (V := V.toShared) A [b] (Pi₁ a k' k X₁) (Pi₂ a k'' k' X₂))
    (hCandRL : ∀ e g (v : Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → R.RightLinVec laws (Cand e g * v))
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) L.K)
    (h𝔇eq : (V.memberOf Fam i).stateMat (A ++ [b]) D = 𝔇)
    (hPiCorner : ∀ a k' k (v : Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → 𝔇 * v = v → R.RightLinVec laws (PiM a k' k v) ∧ 𝔇 * PiM a k' k v = PiM a k' k v)
    (h𝔇 : R.adj 𝔇 = 𝔇) :
    ∃ labs : List (List (ℕ × ℕ)),
      (∀ ℓ ∈ labs, ℓ.length = (A ++ [b]).length) ∧
      IsCornerFamily laws 𝔇 ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs) ∧
      JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces) schS vsch (tests.map Fin.val)
          gram.val
          ((semTabC R ((V.memberOf Fam i).labelFamily A D₁ ℓ₁) (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁),
            vTab R ((V.memberOf Fam i).labelFamily A D₁ ℓ₁) vops₁, ℓ₁), e₁)
          ((semTabC R ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂)
              (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂),
            vTab R ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂) vops₂, ℓ₂), e₂) =
        ((semTabC R ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs)
            (CombExt.nodeList (opsS.map (mkey R)) (CombExt.candList fun e g => mkey R (Cand e g)) PiM
              (fun c a k' g => mkey R ((1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇).get
                ((CombExt.opSel ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs)
                  (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇)).get c)) * PiM a k' g) []),
          vTab R ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs) vops, labs),
          ((opsS.length, n₁ * d, e₂.1.2.2),
            ((CombExt.opSel ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs)
              (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
            e₁.2.2 ++ [((CombExt.opSel ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs)
              (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
              CombExt.opCoordL ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs)
                (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇))]))) ∧
      LinearIndependent L.K ((V.memberOf Fam i).labelFamily (A ++ [b]) D labs) ∧
      (∀ k, ∃ α, (V.memberOf Fam i).labelFamily (A ++ [b]) D labs k =
        𝔇 * candFam (V := V.toShared) A [b] ((V.memberOf Fam i).labelFamily A D₁ ℓ₁)
          ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂) α) ∧
      ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ c ∈ ℓ₂, ℓ = a ++ c := by
  classical
  -- the keys of the node
  have hsX := combSchemes_splits_nodeListC (V := V.toShared) A [b] b S₁ C₁ Ls₁ Pi₁ Dr₁ S₂ Xs Pi₂ Dr₂
    (fun e g => mkey R (Cand e g)) PiM hCand hPiM
  have hs := schemeSplitsC_append (V := V.toShared) A [b] (opsS.map (mkey R)) _ _ _ schS _ hsS hsX
  set Ks := opsS.map (mkey R) ++ (1 :: (CombExt.candList (fun e g => mkey R (Cand e g)) ++ CombExt.piList PiM))
    with hKs
  have hle : opsS.length ≤ Ks.length := by
    rw [hKs, List.length_append, List.length_map]
    exact Nat.le_add_right _ _
  have hgetK : ∀ q : Fin opsS.length, Ks.getD (Fin.castLE hle q) 0 = mkey R (opsS.get q) := fun q => by
    rw [Fin.val_castLE, hKs, List.getD_append _ _ _ _ (by rw [List.length_map]; exact q.isLt), getD_map_mkey,
      List.getD_eq_getElem _ _ q.isLt, List.get_eq_getElem]
  have hgram' : Ks.getD (Fin.castLE hle gram) 0 = mkey R 1 := by rw [hgetK, hgram]
  have hlenT : (tests.map (Fin.castLE hle)).length = tests.length := List.length_map _
  let W : Fin (tests.map (Fin.castLE hle)).length → Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) L.K := fun q => opsS.get (tests.get (Fin.cast hlenT q))
  have hWk : ∀ q, Ks.getD ((tests.map (Fin.castLE hle)).get q) 0 = mkey R (W q) := fun q => by
    have e : (tests.map (Fin.castLE hle)).get q = Fin.castLE hle (tests.get (Fin.cast hlenT q)) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [e, hgetK]
  have hW1' : ∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ [b]) ((V.memberOf Fam i).permOp (A ++ [b]) g) →
        ∃ q, (V.memberOf Fam i).stateMat (A ++ [b]) S = W q := fun g hg S hS => by
    obtain ⟨q, hq⟩ := hW1 g hg S hS
    refine ⟨Fin.cast hlenT.symm q, ?_⟩
    rw [hq]
    simp only [W, Fin.cast_cast, Fin.cast_eq_self]
  have hW2' : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ [b]) ((V.memberOf Fam i).permOp (A ++ [b]) g) ∧
        (V.memberOf Fam i).stateMat (A ++ [b]) S = W q := fun q => hW2 (Fin.cast hlenT q)
  have hne₁ : CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁ ≠ [] := by simp [CombExt.nodeList]
  have hne₂ : CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂ ≠ [] := by
    simp [CombExt.letterOps, CombExt.nodeList]
  have htests : (tests.map (Fin.castLE hle)).map Fin.val = tests.map Fin.val := by
    rw [List.map_map]
    rfl
  have key := joinNode_evalC Fam hcp i j hM hA A [b] htr cls hcls D hD D₁ hD₁ hJ D₂ hD₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ hf₁ hf₂
    Ks _ _ hne₁ hne₂ _ hs vops vops₁ vops₂ vsch hvs rfl (tests.map (Fin.castLE hle)) (Fin.castLE hle gram) hgram' W hWk
    hW1' hW2' _ rfl
  dsimp only at key
  obtain ⟨hlen, hfam, hT, hVT, hli, hrep, hcat⟩ := key
  rw [htests] at hlen hfam hT hVT hli hrep hcat
  simp only [Fin.val_castLE] at hlen hfam hT hVT hli hrep hcat
  rw [h𝔇eq] at hfam hrep
  refine ⟨_, hlen, hfam, ?_, hli, hrep, hcat⟩
  have hsch : (CombExt.combX (recPres L) R.conj c₀ d V.pieces).schP.run (e₁, e₂) =
      CombExt.combSchemes c₀ d V.pieces S₁.length C₁.length n₁ S₂.length d n₂ b := by
    rw [CombExt.combX_schP_run, he₁.1, he₁.2.1, he₁.2.2, he₂.1, he₂.2.1, he₂.2.2.1, he₂.2.2.2]
  have hPi : ∀ a k' k j', PiM a k' k ((V.memberOf Fam i).labelFamily (A ++ [b]) D _ j') ∈
      Submodule.span L.K (Set.range ((V.memberOf Fam i).labelFamily (A ++ [b]) D _)) := fun a k' k j' => by
    obtain ⟨h1, h2⟩ := hPiCorner a k' k _ (hfam.1 j').1 (hfam.1 j').2
    rw [← h2]
    exact hfam.2 _ h1
  have hpost := CombExt.combPost_joinC laws _ 𝔇 h𝔇 hfam e₁ e₂ he₁.2.2 opsS Cand PiM hCandRL hPi _
    (fun c v _ => rfl)
  have hlenS : schS.length = opsS.length := by rw [hsS.1, List.length_map]
  unfold JoinProg.joinValX JoinProg.joinValXp JoinProg.joinValXv
  rw [hsch, CombExt.combX_testsP_run, List.append_nil]
  unfold JoinProg.joinVal
  dsimp only
  rw [hT, hVT, CombExt.combX_postP_run, hlenS, hpost]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only [hKs, CombExt.nodeList, List.append_nil, semTabC_append, List.append_assoc]

end VerificationData

end SymPlGH.Evaluation.Odd.Record

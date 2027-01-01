module

public import SymPlGH.Evaluation.Odd.Record.JoinNodeR

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of a join of a comb over a representation

Lemma 15.24 (the join of the corner families; the passage coefficients act on values and return to
columns by renewal), the proof of Lemma 15.24.

On a word map, the schemes of a join of a comb split its keys acting on columns
(`PhaseComp.WordMap.combSchemes_splits_nodeListC`, `PhaseComp.WordMap.schemeSplitsC_append`,
`PhaseComp.WordMap.schemeSplitsC_extend`) when the candidate keys split into the derived keys of the left child and
the actions of the letter, and the passage keys of the node into those of the left child and of the letter.

`PhaseComp.ElemRep.combNode_evalC`: over a representation, at a join `A b` of a comb on a word of read pieces whose
children carry the tables of the corner families of the representations of `x₁`, `x₂`, joined through a state of the
block-group average: the value of the join with the extension `combX` is the value of the corner family of the node at
the keys `nodeList`, with the record of the node; the family is linearly independent, its members are projected
candidates and its labels are labels of the left child followed by labels of the letter.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

/-! ## The post-join step with the candidates projected by a separate matrix -/

namespace CombExt

section PostC₂

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

local notation "c₀" => Fintype.card R.Reg

include laws in
/-- **The post-join step of a node of a comb, at keys on columns, with the candidates projected by `𝔈`** (Lemma 15.24:
project to the parent): as `combPost_joinC`, for a self-adjoint `𝔈` fixing the members of the family `f` whose
projected candidates `𝔈 Cand 𝔈` map the span of `f` into itself. -/
theorem combPost_joinC₂ {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (𝔈 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) (h𝔈 : R.adj 𝔈 = 𝔈)
    (hfix : ∀ i, 𝔈 * f i = f i) (e₁ e₂ : CombE L.K) {d p n₁ : ℕ} (hn₁ : e₁.2.1.length = n₁)
    (opsS : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (Cand : Fin n₁ → Fin d → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (PiM : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim w))
    (hclos : ∀ e g, ∀ v ∈ Submodule.span L.K (Set.range f),
      𝔈 * Cand e g * 𝔈 * v ∈ Submodule.span L.K (Set.range f))
    (hPi : ∀ a k' k j, PiM a k' k (f j) ∈ Submodule.span L.K (Set.range f))
    (OpC : Fin (opSel f (1 :: candList fun e g => 𝔈 * Cand e g * 𝔈)).length →
      Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hOp : ∀ c, ∀ v ∈ Submodule.span L.K (Set.range f), OpC c * v =
      (1 :: candList fun e g => 𝔈 * Cand e g * 𝔈).get
        ((opSel f (1 :: candList fun e g => 𝔈 * Cand e g * 𝔈)).get c) * v) :
    combPost (recPres L) R.conj c₀ d p e₁ e₂ opsS.length
        ((semTabC R f (opsS.map (mkey R) ++ (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)))).drop
          opsS.length) =
      (semTabC R f (derList fun c a k' g => mkey R (OpC c) * PiM a k' g),
        ((opsS.length, n₁ * d, e₂.1.2.2), ((opSel f (1 :: candList fun e g => 𝔈 * Cand e g * 𝔈)).map Fin.val,
          e₁.2.2 ++ [((opSel f (1 :: candList fun e g => 𝔈 * Cand e g * 𝔈)).map Fin.val,
            opCoordL f (1 :: candList fun e g => 𝔈 * Cand e g * 𝔈))]))) := by
  subst hn₁
  have hdrop : (semTabC R f (opsS.map (mkey R) ++ (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)))).drop
      opsS.length = semTabC R f (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)) := by
    rw [semTabC_append, List.drop_left' (by simp [semTabC])]
  have hcand : (candList fun e g => mkey R (Cand e g)).map (fun K => encBlk (blocksOfC R f K)) =
      ((candList fun e g => 𝔈 * Cand e g * 𝔈).map (mkey R)).map (fun K => encBlk (blocksOfC R f K)) := by
    simp only [candList_map, blocksOfC_mkey, blocksOf_proj 𝔈 h𝔈 f hfix]
  have hproj : semTabC R f (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)) =
      semTabC R f (1 :: ((candList fun e g => 𝔈 * Cand e g * 𝔈).map (mkey R) ++ piList PiM)) := by
    unfold semTabC
    rw [List.map_cons, List.map_cons, List.map_append, List.map_append, hcand]
  have hCs : ∀ X ∈ candList (fun e g => 𝔈 * Cand e g * 𝔈), ∀ Y ∈ Submodule.span L.K (Set.range f),
      X * Y ∈ Submodule.span L.K (Set.range f) := by
    intro X hX Y hY
    simp only [candList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hX
    obtain ⟨e, g, rfl⟩ := hX
    exact hclos e g Y hY
  have hpost := combPost_semTabC laws f e₁ e₂ opsS.length (candList fun e g => 𝔈 * Cand e g * 𝔈)
    (length_candList _) PiM hCs hPi
  rw [hdrop, hproj, hpost]
  refine Prod.ext ?_ (by with_reducible rfl)
  dsimp only
  unfold semTabC
  rw [derList_map, derList_map]
  refine congrArg derList (funext fun c => funext fun a => funext fun k' => funext fun g => ?_)
  rw [blocksOfC_congr_right f (mkey R ((1 :: candList fun e g => 𝔈 * Cand e g * 𝔈).get
      ((opSel f (1 :: candList fun e g => 𝔈 * Cand e g * 𝔈)).get c)) * PiM a k' g) (mkey R (OpC c) * PiM a k' g)
    fun j => by
      rw [Module.End.mul_apply, Module.End.mul_apply, mkey_apply, mkey_apply, hOp c _ (hPi a k' g j)]]

end PostC₂

end CombExt

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws}

local notation "c₀" => Fintype.card R.Reg

/-! ## The splits of the extra keys on a word map -/

namespace WordMap

variable (ω : WordMap V)

/-- **The pairing of chain composites under a split key on columns** on the word map (Lemma 15.24): if `K (X₁ ⋆ X₂)` is
`∑_n (A_n X₁) ⋆ (B_n X₂)`, the pairing of two chain composites under `K` is
`∑_n ∑_{s, s'} (X₁'^* A_n X₁)(s, s') · (X₂'^* (E_{s s'} ⊗ 1) B_n X₂)(t, t')` in numbered line indices. -/
theorem linePairC_of_chainSplit (A B : List (Fin V.pieces)) {N : Type} [Fintype N]
    (K : ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B))))
    (Af : N → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A)))
    (Bf : N → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K)
    (h : K (ω.chainOn A B X₁ X₂) = ∑ n, ω.chainOn A B (Af n X₁) (Bf n X₂)) (t t' : ℕ) :
    linePairC R (ω.chainOn A B X₁' X₂') K (ω.chainOn A B X₁ X₂) t t' =
      ∑ n, ∑ s : Fin c₀, ∑ s' : Fin c₀, linePairC R X₁' (Af n) X₁ s s' *
        linePairC R X₂' (mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * Bf n)
          X₂ t t' := by
  by_cases ht : t < c₀ ∧ t' < c₀
  · have hp : R.adj (ω.chainOn A B X₁' X₂') * K (ω.chainOn A B X₁ X₂) =
        ∑ n, ∑ s, ∑ s', (R.adj X₁' * Af n X₁) (s, ()) (s', ()) •
          (R.adj X₂' * R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (Matrix.single (s, ()) (s', ()) 1) *
            Bf n X₂) := by
      rw [h, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ω.adj_chainOn_mul_chainOn, RecordDatum.adj_mul_lineInsert_mul]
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

/-- **The clause of one key on columns of a scheme** on the word map: the pairing of two chain composites (the first
factors right-linear) under `K` is the sum over the terms of `sc` of the products of the pairings of the halves. -/
def SplitClauseC (A B : List (Fin V.pieces))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (K : ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B)))) (sc : List Term) : Prop :=
  ∀ (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K),
    R.RightLinVec laws X₁ → R.RightLinVec laws X₂ → ∀ t t' : ℕ,
      linePairC R (ω.chainOn A B X₁' X₂') K (ω.chainOn A B X₁ X₂) t t' =
        (sc.map fun e => linePairC R X₁' (Ks₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePairC R X₂' (Ks₂.getD e.2.2.2 0) X₂ t t').sum

/-- **A scheme splits a list of keys on columns when its clauses hold key by key**, on the word map. -/
theorem schemeSplitsC_of_forall₂ (A B : List (Fin V.pieces))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B)))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (sch : List (List Term)) (h : List.Forall₂ (ω.SplitClauseC A B Ks₁ Ks₂) Ks sch) :
    ω.SchemeSplitsC A B Ks Ks₁ Ks₂ sch := by
  refine ⟨h.length_eq.symm, fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  by_cases ho : o < Ks.length
  · have ho' : o < sch.length := h.length_eq ▸ ho
    rw [List.getD_eq_getElem _ _ ho, List.getD_eq_getElem _ _ ho']
    exact (List.forall₂_iff_get.mp h).2 o ho ho' X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
  · have ho' : ¬ o < sch.length := h.length_eq ▸ ho
    rw [List.getD_eq_default _ _ (not_lt.mp ho), List.getD_eq_default _ _ (not_lt.mp ho')]
    simp [linePairC]

/-- **The clause of a split key on columns with an affine layout** on the word map (Lemma 15.24):
when `K` splits on chain
composites over the window `n < m` into `Af n` on the left and `Bf n` on the right, and the left keys `x₁ + n a₁` and
the line-inserted right keys `x₂ + (s c + s') a₂ + n a₃` are `Af n` and `(E_{s s'} ⊗ 1) Bf n`, the terms `affTerms`
satisfy the clause of `K`. -/
theorem clause_affTermsC (A B : List (Fin V.pieces))
    (K : ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B)))) {m : ℕ}
    (Af : Fin m → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A)))
    (Bf : Fin m → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (hsplit : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      K (ω.chainOn A B X₁ X₂) = ∑ n, ω.chainOn A B (Af n X₁) (Bf n X₂))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (a₁ a₂ a₃ x₁ x₂ : ℕ) (h₁ : ∀ n : Fin m, Ks₁.getD (x₁ + n * a₁) 0 = Af n)
    (h₂ : ∀ (n : Fin m) (s s' : Fin c₀), Ks₂.getD (x₂ + (s * c₀ + s') * a₂ + n * a₃) 0 =
      mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * Bf n) :
    ω.SplitClauseC A B Ks₁ Ks₂ K (CombExt.affTerms c₀ m a₁ a₂ a₃ x₁ x₂) := by
  intro X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
  rw [ω.linePairC_of_chainSplit A B K Af Bf X₁ X₁' X₂ X₂' (hsplit X₁ X₂ hX₁ hX₂)]
  simp only [CombExt.affTerms, List.map_flatMap, VerificationData.list_sum_flatMap, List.map_map,
    Function.comp_def]
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [h₁, h₂]

/-- **The schemes of a join of a comb split its extra keys on columns**, on the word map (Lemma 15.24: include the
parent corner and word in their respective child products, use that restricted passage and then the child actions).
At a join `A B` of a comb, with `B` a letter: the left child carries the identity at `s₁`, its passage keys
`PiL a k' k` and its derived keys `DerL e a k' g`; the letter carries the line-inserted copies of the identity, of the
actions `ActR k'` of its members and of its passage keys `PiR a k'' k'` after its first line key. If every candidate
`Cand e g` acts on chain composites as `∑ k', (DerL e b k' g ·) ⋆ (ActR k' ·)` and every passage key `PiM a k'' k` of
the node as `∑ k', (PiL a k' k ·) ⋆ (PiR a k'' k' ·)`, then `combSchemes` splits the identity, the candidates and the
passage keys of the node. -/
theorem combSchemes_splitsC (A B : List (Fin V.pieces)) {d p n₁ : ℕ} (s₁ N₁ s₂ N₂ n₂ : ℕ) (b : Fin p)
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (PiL : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A)))
    (DerL : Fin n₁ → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A)))
    (ActR : Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (PiR : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (h1 : Ks₁.getD s₁ 0 = 1)
    (hPiL : ∀ (a : Fin p) (k' k : Fin d), Ks₁.getD (CombExt.piIdx d s₁ N₁ a k' k) 0 = PiL a k' k)
    (hDerL : ∀ (e : Fin n₁) (a : Fin p) (k' g : Fin d),
      Ks₁.getD (CombExt.derIdx d p s₁ N₁ e a k' g) 0 = DerL e a k' g)
    (hL1 : ∀ s s' : Fin c₀, Ks₂.getD (CombExt.lineBase d p s₂ N₂ n₂ + (s * c₀ + s')) 0 =
      mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * 1)
    (hLA : ∀ (s s' : Fin c₀) (k' : Fin d),
      Ks₂.getD (CombExt.lineBase d p s₂ N₂ n₂ + (c₀ * c₀ + ((s * c₀ + s') * d + k'))) 0 =
        mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * ActR k')
    (hLP : ∀ (s s' : Fin c₀) (a : Fin p) (k'' k' : Fin d),
      Ks₂.getD (CombExt.lineBase d p s₂ N₂ n₂ +
        (c₀ * c₀ + c₀ * c₀ * d + ((s * c₀ + s') * CombExt.nPi d p + ((a * d + k'') * d + k')))) 0 =
        mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * PiR a k'' k')
    (Cand : Fin n₁ → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B))))
    (PiM : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B))))
    (hCand : ∀ e g X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Cand e g (ω.chainOn A B X₁ X₂) = ∑ k', ω.chainOn A B (DerL e b k' g X₁) (ActR k' X₂))
    (hPiM : ∀ a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      PiM a k'' k (ω.chainOn A B X₁ X₂) = ∑ k', ω.chainOn A B (PiL a k' k X₁) (PiR a k'' k' X₂)) :
    ω.SchemeSplitsC A B
      (1 :: (((List.finRange n₁).flatMap fun e => (List.finRange d).map fun g => Cand e g) ++ CombExt.piList PiM))
      Ks₁ Ks₂ (CombExt.combSchemes c₀ d p s₁ N₁ n₁ s₂ N₂ n₂ b) := by
  apply schemeSplitsC_of_forall₂
  unfold CombExt.combSchemes
  simp only [← CombExt.map_val_finRange, List.flatMap_map, List.map_map, List.singleton_append]
  refine List.Forall₂.cons ?_ (List.rel_append ?_ ?_)
  · -- the identity
    refine ω.clause_affTermsC A B 1 (fun _ : Fin 1 => 1) (fun _ => 1) (fun X₁ X₂ _ _ => by simp) Ks₁ Ks₂
      0 1 0 s₁ _ (fun n => by simpa using h1) (fun n s s' => ?_)
    simpa using hL1 s s'
  · -- the candidates
    refine CombExt.forall₂_flatMap_same _ _ _ fun e _ => CombExt.forall₂_map_same _ _ _ fun g _ => ?_
    refine ω.clause_affTermsC A B (Cand e g) (fun k' => DerL e b k' g) ActR (hCand e g) Ks₁ Ks₂ d d 1 _ _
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
    refine ω.clause_affTermsC A B (PiM a k'' k) (fun k' => PiL a k' k) (fun k' => PiR a k'' k') (hPiM a k'' k)
      Ks₁ Ks₂ d (CombExt.nPi d p) 1 _ _ (fun k' => ?_) (fun k' s s' => ?_)
    · rw [← hPiL a k' k]
      congr 1
    · rw [← hLP s s' a k'' k']
      congr 1
      ring

/-- **The schemes of a join of a comb split its extra keys on columns**, on the word map, with the key lists of the
children in their layout: the left child `nodeList S₁ C₁ Pi₁ Dr₁ Ls₁`, the letter `nodeList S₂ (ofFn Xs) Pi₂ Dr₂
(lineList …)` with the line-inserted copies of the identity, of its actions `Xs` and of its passage keys `Pi₂`. -/
theorem combSchemes_splits_nodeListC (A B : List (Fin V.pieces)) {d p n₁ n₂ : ℕ} (b : Fin p)
    (S₁ C₁ Ls₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Pi₁ : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A)))
    (Dr₁ : Fin n₁ → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A)))
    (S₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (Xs : Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (Pi₂ : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (Dr₂ : Fin n₂ → Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (Cand : Fin n₁ → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B))))
    (PiM : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B))))
    (hCand : ∀ e g X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Cand e g (ω.chainOn A B X₁ X₂) = ∑ k', ω.chainOn A B (Dr₁ e b k' g X₁) (Xs k' X₂))
    (hPiM : ∀ a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      PiM a k'' k (ω.chainOn A B X₁ X₂) = ∑ k', ω.chainOn A B (Pi₁ a k' k X₁) (Pi₂ a k'' k' X₂)) :
    ω.SchemeSplitsC A B
      (1 :: (((List.finRange n₁).flatMap fun e => (List.finRange d).map fun g => Cand e g) ++ CombExt.piList PiM))
      (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁)
      (CombExt.nodeList S₂ (List.ofFn Xs) Pi₂ Dr₂
        (CombExt.lineList (fun s s' => mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * 1)
          (fun s s' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * Xs k')
          (fun s s' a k'' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) *
            Pi₂ a k'' k')))
      (CombExt.combSchemes c₀ d p S₁.length C₁.length n₁ S₂.length d n₂ b) := by
  have hN₂ : (List.ofFn Xs).length = d := List.length_ofFn
  refine ω.combSchemes_splitsC A B S₁.length C₁.length S₂.length d n₂ b _ _ Pi₁ Dr₁ Xs Pi₂
    (CombExt.getD_nodeList_one _ _ _ _ _) (CombExt.getD_nodeList_pi _ _ _ _ _)
    (CombExt.getD_nodeList_der _ _ _ _ _) (fun s s' => ?_) (fun s s' k' => ?_) (fun s s' a k'' k' => ?_)
    Cand PiM hCand hPiM
  all_goals
    have hl := fun j => CombExt.getD_nodeList_line S₂ (List.ofFn Xs) Pi₂ Dr₂
      (CombExt.lineList (fun s s' => mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * 1)
        (fun s s' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) * Xs k')
        (fun s s' a k'' k' => mkey R (R.lineInsert (W := WordIdx R.letterDim (ω.w B)) (lineUnit R s s')) *
          Pi₂ a k'' k')) j
    simp only [hN₂] at hl
    rw [hl]
  · exact CombExt.getD_lineList_one _ _ _ s s'
  · exact CombExt.getD_lineList_act _ _ _ s s' k'
  · exact CombExt.getD_lineList_pi _ _ _ s s' a k'' k'

/-- **Schemes of two lists of keys on columns** split their concatenation, on the word map. -/
theorem schemeSplitsC_append (A B : List (Fin V.pieces))
    (Ks Ks' : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B)))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (sch sch' : List (List Term)) (h : ω.SchemeSplitsC A B Ks Ks₁ Ks₂ sch)
    (h' : ω.SchemeSplitsC A B Ks' Ks₁ Ks₂ sch') : ω.SchemeSplitsC A B (Ks ++ Ks') Ks₁ Ks₂ (sch ++ sch') := by
  refine ⟨by rw [List.length_append, List.length_append, h.1, h'.1], fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  by_cases ho : o < Ks.length
  · rw [List.getD_append _ _ _ _ ho, List.getD_append _ _ _ _ (h.1 ▸ ho)]
    exact h.2 o X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
  · rw [List.getD_append_right _ _ _ _ (not_lt.mp ho), List.getD_append_right _ _ _ _ (h.1 ▸ not_lt.mp ho), h.1]
    exact h'.2 (o - Ks.length) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

/-- **Schemes reading only the first keys of the children** split the keys on columns of the node against any
extensions of the children's lists, on the word map. -/
theorem schemeSplitsC_extend (A B : List (Fin V.pieces))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B)))))
    (Ks₁ Ks₁' : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Ks₂ Ks₂' : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (sch : List (List Term)) (h : ω.SchemeSplitsC A B Ks Ks₁ Ks₂ sch)
    (hb : ∀ s ∈ sch, ∀ e ∈ s, e.1 < Ks₁.length ∧ e.2.2.2 < Ks₂.length) :
    ω.SchemeSplitsC A B Ks (Ks₁ ++ Ks₁') (Ks₂ ++ Ks₂') sch := by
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

/-- **The schemes of a join split the keys of its children in their layouts** when they split their static keys, on
the word map: the static keys come first in the layout `nodeList` of the left child and in the layout `letterOps` of
the letter. -/
theorem schemeSplitsC_layouts (A₁ B : List (Fin V.pieces)) {p d' n₁ n₂ c : ℕ}
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A₁ ++ B)))))
    (S₁ C₁ Ls₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A₁))))
    (Pi₁ : Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A₁)))
    (Dr₁ : Fin n₁ → Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (ω.w A₁)))
    (lineIns : Fin c → Fin c → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (S₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B))))
    (Xs : Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (Pi₂ : Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (Dr₂ : Fin n₂ → Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))
    (sch : List (List Term)) (h : ω.SchemeSplitsC A₁ B Ks S₁ S₂ sch)
    (hb : ∀ s ∈ sch, ∀ e ∈ s, e.1 < S₁.length ∧ e.2.2.2 < S₂.length) :
    ω.SchemeSplitsC A₁ B Ks (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁) (CombExt.letterOps lineIns S₂ Xs Pi₂ Dr₂) sch := by
  unfold CombExt.letterOps CombExt.nodeList
  simp only [List.append_assoc]
  exact ω.schemeSplitsC_extend A₁ B Ks S₁ _ S₂ _ sch h hb

end WordMap

/-! ## The value of a join of a comb -/

namespace ElemRep

open VerificationData (classThreeCycles)
open VerShared (classAverageOp permOp opCoords blockAverageOp)

variable {A : PhaseAction V} {C : PhaseComp A} {ρ : ElemRep A} {G : List (Fin V.pieces) → Prop}

/-- **The value of a join of a comb with the extension `combX`, at keys on columns**, over a representation
(Lemma 15.24). At a join `A₁ b` on a word of read pieces, joined through a state `y` of the
block-group average whose corner projection acts on chain composites as `cor x₁ ⋆ cor x₂`: the children carry the
tables of the corner families of the labels `ℓ₁`, `ℓ₂` cut by the corner projections of `x₁`, `x₂` at the keys
`nodeList S₁ C₁ Pi₁ Dr₁ Ls₁` and `letterOps … S₂ Xs Pi₂ Dr₂` with their records; the static keys `opsS` of the node are
split by `schS` and carry both actions of the class three-cycles and the identity; every candidate `Cand e g` acts
on chain composites as `∑ k', (Dr₁ e b k' g ·) ⋆ (Xs k' ·)` and keeps right-linear vectors right-linear; every passage
key `PiM a k'' k` acts as `∑ k', (Pi₁ a k' k ·) ⋆ (Pi₂ a k'' k' ·)` and maps the right-linear vectors fixed by the
corner of the node to such vectors. Then the value of the join is the
value of the corner family of the node at the keys `nodeList opsS (candList Cand) PiM Dr []`, `Dr` the products of the
flagged keys among the identity and the projected candidates with the passage keys, with the record of the node. The
family of the node is linearly independent, its members are projected candidates `𝔇 (f₁ a ⋆ f₂ c)`, and its labels
are labels of the left child followed by labels of the letter. -/
theorem combNode_evalC (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ : List (Fin V.pieces)) (b : Fin V.pieces) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ [b]).length → Cl)
    (hcls : ∀ a a', cls a = cls a' → (A₁ ++ [b]).get a = (A₁ ++ [b]).get a') (hU : C.LiveWord (A₁ ++ [b]))
    (D : C.NMor [] (A₁ ++ [b])) (hD : D.ω = opCoords (A₁ ++ [b]) (V.classAverageOp (A₁ ++ [b]) cls))
    (y : C.NMor [] (A₁ ++ [b])) (hy : y.ω = opCoords (A₁ ++ [b]) (blockAverageOp A₁ [b] cls))
    (x₁ : A.St A₁) (x₂ : A.St [b])
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ [b]) y.1 * ρ.wm.chainOn A₁ [b] X₁ X₂ = ρ.wm.chainOn A₁ [b] (ρ.cor A₁ x₁ * X₁) (ρ.cor [b] x₂ * X₂))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = (ρ.wm.w A₁).length)
    (hℓ₂ : ∀ ℓ ∈ ℓ₂, ℓ.length = (ρ.wm.w [b]).length)
    (hf₁ : IsCornerFamily laws (ρ.cor A₁ x₁) (ρ.labelFamily A₁ x₁ ℓ₁))
    (hf₂ : IsCornerFamily laws (ρ.cor [b] x₂) (ρ.labelFamily [b] x₂ ℓ₂))
    {d n₁ n₂ : ℕ}
    (S₁ C₁ Ls₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁))))
    (Pi₁ : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)))
    (Dr₁ : Fin n₁ → Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)))
    (S₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w [b]))))
    (Xs : Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])))
    (Pi₂ : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])))
    (Dr₂ : Fin n₂ → Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])))
    (e₁ e₂ : CombExt.CombE L.K) (he₁ : e₁.1.1 = S₁.length ∧ e₁.1.2.1 = C₁.length ∧ e₁.2.1.length = n₁)
    (he₂ : e₂.1.1 = S₂.length ∧ e₂.1.2.1 = d ∧ e₂.2.1.length = n₂ ∧ e₂.1.2.2 = b.val)
    (opsS : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b])))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) L.K)) (schS : List (List Term))
    (hsS : ρ.wm.SchemeSplitsC A₁ [b] (opsS.map (mkey R)) (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁)
      (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂) schS)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : ρ.wm.VSchemeSplits A₁ [b] vops vops₁ vops₂ vsch)
    (tests : List (Fin opsS.length)) (gram : Fin opsS.length) (hgram : opsS.get gram = 1)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) →
        (∃ q, ρ.rep (A₁ ++ [b]) S.1 = opsS.get (tests.get q)) ∧ ∃ q, ρ.repR (A₁ ++ [b]) S.1 = opsS.get (tests.get q))
    (hW2 : ∀ q, opsS.get (tests.get q) = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) ∧
        (ρ.rep (A₁ ++ [b]) S.1 = opsS.get (tests.get q) ∨ ρ.repR (A₁ ++ [b]) S.1 = opsS.get (tests.get q)))
    (Cand : Fin n₁ → Fin d → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b])))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) L.K)
    (PiM : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))))
    (hCand : ∀ e g X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Cand e g * ρ.wm.chainOn A₁ [b] X₁ X₂ = ∑ k', ρ.wm.chainOn A₁ [b] (Dr₁ e b k' g X₁) (Xs k' X₂))
    (hPiM : ∀ a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      PiM a k'' k (ρ.wm.chainOn A₁ [b] X₁ X₂) = ∑ k', ρ.wm.chainOn A₁ [b] (Pi₁ a k' k X₁) (Pi₂ a k'' k' X₂))
    (hCandRL : ∀ e g (v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → R.RightLinVec laws (Cand e g * v))
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b])))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) L.K)
    (h𝔇eq : ρ.cor (A₁ ++ [b]) D.1 = 𝔇)
    (hPiCorner : ∀ a k' k (v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → 𝔇 * v = v → R.RightLinVec laws (PiM a k' k v) ∧ 𝔇 * PiM a k' k v = PiM a k' k v)
    (𝔈 : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b])))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) L.K) (h𝔈 : R.adj 𝔈 = 𝔈)
    (h𝔈fix : ∀ v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K,
      R.RightLinVec laws v → 𝔇 * v = v → 𝔈 * v = v)
    (h𝔈RL : ∀ v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K,
      R.RightLinVec laws v → R.RightLinVec laws (𝔈 * v))
    (hCandCor : ∀ e g (v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → 𝔇 * v = v → 𝔇 * (𝔈 * (Cand e g * v)) = 𝔈 * (Cand e g * v)) :
    ∃ labs : List (List (ℕ × ℕ)),
      (∀ ℓ ∈ labs, ℓ.length = (ρ.wm.w (A₁ ++ [b])).length) ∧
      IsCornerFamily laws 𝔇 (ρ.labelFamily (A₁ ++ [b]) D.1 labs) ∧
      JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces) schS vsch (tests.map Fin.val)
          gram.val
          ((semTabC R (ρ.labelFamily A₁ x₁ ℓ₁) (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁),
            vTab R (ρ.labelFamily A₁ x₁ ℓ₁) vops₁, ℓ₁), e₁)
          ((semTabC R (ρ.labelFamily [b] x₂ ℓ₂)
              (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂),
            vTab R (ρ.labelFamily [b] x₂ ℓ₂) vops₂, ℓ₂), e₂) =
        ((semTabC R (ρ.labelFamily (A₁ ++ [b]) D.1 labs)
            (CombExt.nodeList (opsS.map (mkey R)) (CombExt.candList fun e g => mkey R (Cand e g)) PiM
              (fun c a k' g => mkey R ((1 :: CombExt.candList fun e g => 𝔈 * Cand e g * 𝔈).get
                ((CombExt.opSel (ρ.labelFamily (A₁ ++ [b]) D.1 labs)
                  (1 :: CombExt.candList fun e g => 𝔈 * Cand e g * 𝔈)).get c)) * PiM a k' g) []),
          vTab R (ρ.labelFamily (A₁ ++ [b]) D.1 labs) vops, labs),
          ((opsS.length, n₁ * d, e₂.1.2.2),
            ((CombExt.opSel (ρ.labelFamily (A₁ ++ [b]) D.1 labs)
              (1 :: CombExt.candList fun e g => 𝔈 * Cand e g * 𝔈)).map Fin.val,
            e₁.2.2 ++ [((CombExt.opSel (ρ.labelFamily (A₁ ++ [b]) D.1 labs)
              (1 :: CombExt.candList fun e g => 𝔈 * Cand e g * 𝔈)).map Fin.val,
              CombExt.opCoordL (ρ.labelFamily (A₁ ++ [b]) D.1 labs)
                (1 :: CombExt.candList fun e g => 𝔈 * Cand e g * 𝔈))]))) ∧
      LinearIndependent L.K (ρ.labelFamily (A₁ ++ [b]) D.1 labs) ∧
      (∀ k, ∃ α, ρ.labelFamily (A₁ ++ [b]) D.1 labs k =
        𝔇 * ρ.wm.candFam A₁ [b] (ρ.labelFamily A₁ x₁ ℓ₁) (ρ.labelFamily [b] x₂ ℓ₂) α) ∧
      ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ c ∈ ℓ₂, ℓ = a ++ c := by
  classical
  -- the keys of the node
  have hsX := ρ.wm.combSchemes_splits_nodeListC A₁ [b] b S₁ C₁ Ls₁ Pi₁ Dr₁ S₂ Xs Pi₂ Dr₂
    (fun e g => mkey R (Cand e g)) PiM hCand hPiM
  have hs := ρ.wm.schemeSplitsC_append A₁ [b] (opsS.map (mkey R)) _ _ _ schS _ hsS hsX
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
  let W : Fin (tests.map (Fin.castLE hle)).length → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b])))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) L.K := fun q => opsS.get (tests.get (Fin.cast hlenT q))
  have hWk : ∀ q, Ks.getD ((tests.map (Fin.castLE hle)).get q) 0 = mkey R (W q) := fun q => by
    have e : (tests.map (Fin.castLE hle)).get q = Fin.castLE hle (tests.get (Fin.cast hlenT q)) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [e, hgetK]
  have hW1' : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) →
        (∃ q, ρ.rep (A₁ ++ [b]) S.1 = W q) ∧ ∃ q, ρ.repR (A₁ ++ [b]) S.1 = W q := fun g hg S hS => by
    obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := hW1 g hg S hS
    refine ⟨⟨Fin.cast hlenT.symm q, ?_⟩, ⟨Fin.cast hlenT.symm q', ?_⟩⟩
    · rw [hq]
      simp only [W, Fin.cast_cast, Fin.cast_eq_self]
    · rw [hq']
      simp only [W, Fin.cast_cast, Fin.cast_eq_self]
  have hW2' : ∀ q, W q = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) ∧
        (ρ.rep (A₁ ++ [b]) S.1 = W q ∨ ρ.repR (A₁ ++ [b]) S.1 = W q) := fun q => hW2 (Fin.cast hlenT q)
  have hne₁ : CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁ ≠ [] := by simp [CombExt.nodeList]
  have hne₂ : CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂ ≠ [] := by
    simp [CombExt.letterOps, CombExt.nodeList]
  have htests : (tests.map (Fin.castLE hle)).map Fin.val = tests.map Fin.val := by
    rw [List.map_map]
    rfl
  have key := joinNode_evalC hA hρ A₁ [b] cls hcls hU D hD y hy x₁ x₂ hjoin ℓ₁ ℓ₂ hℓ₁ hℓ₂ hf₁ hf₂
    Ks _ _ hne₁ hne₂ _ hs vops vops₁ vops₂ vsch hvs rfl (tests.map (Fin.castLE hle)) (Fin.castLE hle gram) hgram' W
    hWk hW1' hW2' _ rfl
  dsimp only at key
  obtain ⟨hlen, hfam, hT, hVT, hli, hrep, hcat⟩ := key
  rw [htests] at hlen hfam hT hVT hli hrep hcat
  simp only [Fin.val_castLE] at hlen hfam hT hVT hli hrep hcat
  rw [h𝔇eq] at hfam hrep
  refine ⟨_, hlen, hfam, ?_, hli, hrep, hcat⟩
  have hsch : (CombExt.combX (recPres L) R.conj c₀ d V.pieces).schP.run (e₁, e₂) =
      CombExt.combSchemes c₀ d V.pieces S₁.length C₁.length n₁ S₂.length d n₂ b := by
    rw [CombExt.combX_schP_run, he₁.1, he₁.2.1, he₁.2.2, he₂.1, he₂.2.1, he₂.2.2.1, he₂.2.2.2]
  have hPi : ∀ a k' k j', PiM a k' k (ρ.labelFamily (A₁ ++ [b]) D.1 _ j') ∈
      Submodule.span L.K (Set.range (ρ.labelFamily (A₁ ++ [b]) D.1 _)) := fun a k' k j' => by
    obtain ⟨h1, h2⟩ := hPiCorner a k' k _ (hfam.1 j').1 (hfam.1 j').2
    rw [← h2]
    exact hfam.2 _ h1
  have hclos : ∀ {m : ℕ} (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K),
      IsCornerFamily laws 𝔇 f → ∀ e g, ∀ v ∈ Submodule.span L.K (Set.range f),
        𝔈 * Cand e g * 𝔈 * v ∈ Submodule.span L.K (Set.range f) := by
    intro m f hf e g v hv
    have hRL := CombExt.rightLinVec_of_mem_span laws f (fun i => (hf.1 i).1) hv
    have h𝔇v := CombExt.fixed_of_mem_span 𝔇 f (fun i => (hf.1 i).2) hv
    rw [Matrix.mul_assoc (𝔈 * Cand e g) 𝔈 v, h𝔈fix v hRL h𝔇v, Matrix.mul_assoc 𝔈 (Cand e g) v,
      ← hCandCor e g v hRL h𝔇v]
    exact hf.2 _ (h𝔈RL _ (hCandRL e g v hRL))
  have hfix : ∀ {m : ℕ} (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ [b]))) (R.Reg × Unit) L.K),
      IsCornerFamily laws 𝔇 f → ∀ i, 𝔈 * f i = f i :=
    fun f hf i => h𝔈fix (f i) (hf.1 i).1 (hf.1 i).2
  have hpost := CombExt.combPost_joinC₂ laws _ 𝔈 h𝔈 (hfix _ hfam) e₁ e₂ he₁.2.2 opsS Cand PiM (hclos _ hfam) hPi _
    (fun c v _ => rfl)
  have hlenS : schS.length = opsS.length := by rw [hsS.1, List.length_map]
  unfold JoinProg.joinValX JoinProg.joinValXp JoinProg.joinValXv
  rw [hsch, CombExt.combX_testsP_run, List.append_nil]
  unfold JoinProg.joinVal
  dsimp only
  rw [hT, hVT, CombExt.combX_postP_run, hlenS, hpost]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only [hKs, CombExt.nodeList, List.append_nil, semTabC_append, List.append_assoc]

end ElemRep

end PhaseComp

end SymPlGH.Evaluation.Odd.Record

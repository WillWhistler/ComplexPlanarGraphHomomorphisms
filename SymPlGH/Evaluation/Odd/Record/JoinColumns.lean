module

public import SymPlGH.Evaluation.Odd.Record.JoinSemantic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of keys acting on columns

See Section 14.

A key of a node is a linear map of its columns (`ColKey`); a matrix `M` is the key `X ↦ M X` (`mkey`). The tables of
a family `f` at a key `K` are the blocks `(f_j^* K f_{j'})(t, t')` (`blocksOfC`, `semTabC`); a scheme splits keys
(`SchemeSplitsC`) when the pairing of two chain composites under every key is the sum over the terms of the products
of the pairings of the halves.

* `candBlocks_eqC`, `candProgram_semTabC`: the candidate program prints the blocks of the candidates at the keys.
* `blocksOf_joinC`: on the flagged projected candidates the blocks of a key are `outBlocks` of its candidate blocks.
* `joinTables_semTabC`: **the step of the fold prints the tables, at the keys of the node, of the family of
  projected candidates, a corner family**, when the Gram key is `1` and the test keys are the class three-cycles.

For matrices these are the statements on operators: `candBlocks_eq_of_C`, `blocksOf_join_of_C`,
`joinTables_semTab_of_C`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- **A key acting on columns**: a linear map of the columns `m → R`. -/
abbrev ColKey (m : Type) [Fintype m] := Matrix m (R.Reg × Unit) L.K →ₗ[L.K] Matrix m (R.Reg × Unit) L.K

variable (R) in
/-- **The key of a matrix**: `X ↦ M X`. -/
def mkey {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m L.K) : ColKey R m where
  toFun X := M * X
  map_add' X Y := Matrix.mul_add M X Y
  map_smul' c X := Matrix.mul_smul M c X

/-- The column key of a matrix `M` acts on a column `X` by left multiplication. -/
theorem mkey_apply {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m L.K) (X : Matrix m (R.Reg × Unit) L.K) :
    mkey R M X = M * X := rfl

/-- The column key of the zero matrix is zero. -/
theorem mkey_zero {m : Type} [Fintype m] [DecidableEq m] : mkey R (0 : Matrix m m L.K) = 0 :=
  LinearMap.ext fun X => by simp [mkey_apply]

/-- Reading a list of column keys at an index is the column key of the matrix read there. -/
theorem getD_map_mkey {m : Type} [Fintype m] [DecidableEq m] (ops : List (Matrix m m L.K)) (o : ℕ) :
    (ops.map (mkey R)).getD o 0 = mkey R (ops.getD o 0) := by
  rw [← mkey_zero, List.getD_map]

variable (R) in
/-- **The blocks of a family at a key on columns**: `(f_j^* K f_{j'})(t, t')`. -/
def blocksOfC {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) (K : ColKey R m) :
    Blocks L.K (Fintype.card R.Reg) n :=
  fun j j' t t' => (R.adj (f j) * K (f j')) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ())

/-- The blocks of a family under the column key of `M` are the blocks of the family under `M`. -/
theorem blocksOfC_mkey {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (M : Matrix m m L.K) : blocksOfC R f (mkey R M) = blocksOf R f M := by
  funext j j' t t'
  simp only [blocksOfC, blocksOf, mkey_apply, Matrix.mul_assoc]

variable (R) in
/-- **The tables of a family at a list of keys on columns.** -/
def semTabC {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) (Ks : List (ColKey R m)) :
    Tab L.K :=
  Ks.map fun K => encBlk (blocksOfC R f K)

/-- The table of a family under the column keys of a list of matrices is the table under the matrices. -/
theorem semTabC_mkey {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (ops : List (Matrix m m L.K)) : semTabC R f (ops.map (mkey R)) = semTab R f ops := by
  simp only [semTabC, semTab, List.map_map, Function.comp_def, blocksOfC_mkey]

variable (R) in
/-- The pairing `(X^* K Z)(s, s')` at numbered line indices, zero off them. -/
def linePairC {m : Type} [Fintype m] (X : Matrix m (R.Reg × Unit) L.K) (K : ColKey R m)
    (Z : Matrix m (R.Reg × Unit) L.K) (s s' : ℕ) : L.K :=
  if h : s < Fintype.card R.Reg ∧ s' < Fintype.card R.Reg then
    (R.adj X * K Z) ((Fintype.equivFin R.Reg).symm ⟨s, h.1⟩, ()) ((Fintype.equivFin R.Reg).symm ⟨s', h.2⟩, ())
  else 0

/-- The line pairing through the column key of `M` is the line pairing through `M`. -/
theorem linePairC_mkey {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m (R.Reg × Unit) L.K) (M : Matrix m m L.K)
    (Z : Matrix m (R.Reg × Unit) L.K) : linePairC R X (mkey R M) Z = linePair R X M Z := by
  funext s s'
  simp only [linePairC, linePair, mkey_apply, Matrix.mul_assoc]

/-- A table of a family of length `n` under a nonempty key list has `n` members. -/
theorem memCount_semTabC {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (Ks : List (ColKey R m)) (h : Ks ≠ []) : memCount (semTabC R f Ks) = n := by
  obtain ⟨K, Ks', rfl⟩ := List.exists_cons_of_ne_nil h
  simp [memCount, semTabC, encBlk]

/-- The entry of the table under keys at key `o` and members `j, j'` is the line pairing of the members through the
key `o`. -/
theorem blkAt_semTabC {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (Ks : List (ColKey R m)) (o j s j' s' : ℕ) (hj : j < n) (hj' : j' < n) :
    blkAt ((semTabC R f Ks)[o]?.getD []) j s j' s' = linePairC R (f ⟨j, hj⟩) (Ks.getD o 0) (f ⟨j', hj'⟩) s s' := by
  by_cases ho : o < Ks.length
  · simp only [semTabC, List.getElem?_map, List.getElem?_eq_getElem ho, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, Option.getD_some]
    rw [blkAt_encBlk' _ _ _ _ _ hj hj', linePairC]
    rfl
  · have h1 : (semTabC R f Ks)[o]? = none := by simp [semTabC, ho]
    have h2 : Ks.getD o 0 = 0 := by simp [List.getD_eq_getElem?_getD, ho]
    rw [h1, h2]
    simp [blkAt, linePairC]

/-- **The blocks of combinations of a family at a key on columns.** -/
theorem blocksOfC_comb {m : Type} [Fintype m] {n k : ℕ} (b : Fin n → Matrix m (R.Reg × Unit) L.K)
    (a : Fin k → Fin n → L.K) (K : ColKey R m) :
    blocksOfC R (fun s => ∑ j, a s j • b j) K =
      fun s s' t t' => ∑ j, ∑ j', R.conj (a s j) * a s' j' * blocksOfC R b K j j' t t' := by
  funext s s' t t'
  have hadj : R.adj (∑ j, a s j • b j) = ∑ j, R.conj (a s j) • R.adj (b j) := by
    ext p q
    simp [RecordDatum.adj, Matrix.sum_apply, map_sum]
  have hmat : R.adj (∑ j, a s j • b j) * K (∑ j', a s' j' • b j') =
      ∑ j, ∑ j', (R.conj (a s j) * a s' j') • (R.adj (b j) * K (b j')) := by
    rw [hadj, map_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [map_smul, Matrix.mul_smul, smul_smul]
  simp only [blocksOfC]
  rw [hmat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

variable {laws : R.Laws}

namespace VerificationData

variable {V : VerificationData R laws}

/-- **The blocks of the family of a join at a key on columns** (Lemma 15.24; the product is sandwiched with the stored
inclusions of the child bases on both sides): on the flagged projected candidates the blocks of a key are `outBlocks`
of the candidate blocks of the key. -/
theorem blocksOf_joinC {m : Type} [Fintype m] [DecidableEq m] {n q : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin q → Matrix m m L.K) (𝔇 : Matrix m m L.K)
    (hproj : ∀ α, 𝔇 * c α = ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j)
    (K : ColKey R m) :
    blocksOfC R (fun s => 𝔇 * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) K =
      outBlocks R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) (blocksOfC R c K) := by
  simp only [hproj]
  rw [blocksOfC_comb]
  rfl

end VerificationData

namespace VerShared

variable {V : VerShared R laws}

variable (V) in
/-- **A scheme splitting the keys on columns of a join** (Lemma 15.24, `pairing_window_of_splits`): for every key `o`,
the pairing of two chain composites (the first factors right-linear) under the key `o` is the sum over the terms
`(o₁, s, s', o₂)` of `o` of the products of the pairings of the halves at `(s, s')` and at `(t, t')`. -/
def SchemeSplitsC (A B : List (Fin V.pieces))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (sch : List (List Term)) : Prop :=
  sch.length = Ks.length ∧
  ∀ (o : ℕ) (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K),
    R.RightLinVec laws X₁ → R.RightLinVec laws X₂ → ∀ t t' : ℕ,
      linePairC R (chainOn A B X₁' X₂') (Ks.getD o 0) (chainOn A B X₁ X₂) t t' =
        ((sch.getD o []).map fun e => linePairC R X₁' (Ks₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePairC R X₂' (Ks₂.getD e.2.2.2 0) X₂ t t').sum

/-- **A scheme splitting operators splits their keys.** -/
theorem schemeSplitsC_mkey (A B : List (Fin V.pieces))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K))
    (sch : List (List Term)) (hs : V.SchemeSplits A B ops ops₁ ops₂ sch) :
    V.SchemeSplitsC A B (ops.map (mkey R)) (ops₁.map (mkey R)) (ops₂.map (mkey R)) sch := by
  refine ⟨by rw [List.length_map]; exact hs.1, fun o X₁ X₁' X₂ X₂' h1 h2 t t' => ?_⟩
  rw [getD_map_mkey, linePairC_mkey, hs.2 o X₁ X₁' X₂ X₂' h1 h2 t t']
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [getD_map_mkey, getD_map_mkey, linePairC_mkey, linePairC_mkey]

/-- **The candidate blocks of a scheme splitting keys on columns are the blocks of the candidates.** -/
theorem candBlocks_eqC (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : ∀ a, R.RightLinVec laws (f₁ a)) (hf₂ : ∀ b, R.RightLinVec laws (f₂ b))
    (Ks Ks₁ Ks₂) (sch : List (List Term)) (hs : V.SchemeSplitsC A B Ks Ks₁ Ks₂ sch) (o : ℕ) :
    candBlocks (Fintype.card R.Reg) n₁ n₂ (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) (sch.getD o []) =
      blocksOfC R (candFam A B f₁ f₂) (Ks.getD o 0) := by
  funext α α' t t'
  have h := hs.2 o (f₁ (finProdFinEquiv.symm α').1) (f₁ (finProdFinEquiv.symm α).1)
    (f₂ (finProdFinEquiv.symm α').2) (f₂ (finProdFinEquiv.symm α).2) (hf₁ _) (hf₂ _) t t'
  simp only [linePairC, t.2, t'.2, and_self, dite_true, Fin.eta] at h
  simp only [blocksOfC, candFam]
  rw [h]
  simp only [candBlocks, candValue]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [blkAt_semTabC f₁ Ks₁ _ _ _ _ _ (finProdFinEquiv.symm α).1.2 (finProdFinEquiv.symm α').1.2,
    blkAt_semTabC f₂ Ks₂ _ _ _ _ _ (finProdFinEquiv.symm α).2.2 (finProdFinEquiv.symm α').2.2]
  simp only [linePairC, dite_eq_left (And.intro t.2 t'.2)]

end VerShared

namespace VerificationData
open VerShared (schemeSplitsC_mkey)
open VerShared (candBlocks_eqC candFam)

variable {V : VerificationData R laws}

end VerificationData

namespace VerShared

variable {V : VerShared R laws}

/-- **The candidate program prints the blocks of the candidates at the keys on columns of the node**, for a scheme
splitting the keys and families of right-linear members with tables at non-empty key lists. -/
theorem candProgram_semTabC (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : ∀ a, R.RightLinVec laws (f₁ a)) (hf₂ : ∀ b, R.RightLinVec laws (f₂ b))
    (Ks Ks₁ Ks₂) (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term))
    (hs : V.SchemeSplitsC A B Ks Ks₁ Ks₂ sch) {N : ℕ} (hN : Ks.length = N) :
    (candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R f₁ Ks₁, semTabC R f₂ Ks₂) =
      List.ofFn fun o : Fin N => encBlk (blocksOfC R (candFam A B f₁ f₂) (Ks.getD o 0)) := by
  have hc := candProgram_correct (recPres L) (Fintype.card R.Reg) sch (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂)
  rw [hc]
  have hm₁ : memCount (K := (recPres L).K) (semTabC R f₁ Ks₁) = n₁ := memCount_semTabC f₁ Ks₁ hne₁
  have hm₂ : memCount (K := (recPres L).K) (semTabC R f₂ Ks₂) = n₂ := memCount_semTabC f₂ Ks₂ hne₂
  rw [hm₁, hm₂]
  apply List.ext_get (by rw [List.length_map, List.length_ofFn, hs.1, hN])
  intro o h1 h2
  have ho : o < sch.length := by simpa using h1
  have h := candBlocks_eqC A B f₁ f₂ hf₁ hf₂ Ks Ks₁ Ks₂ sch hs o
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some] at h
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  exact congrArg encBlk h

end VerShared

namespace VerificationData
open VerShared (schemeSplitsC_mkey)
open VerShared (blockAverageOp candFam candProgram_semTabC chainOn classAverageOp opCoords permOp)

variable {V : VerificationData R laws}

/-- **The step of the fold at a join prints the tables, at keys on columns, of the family of projected candidates**
(Section 15): the halves `A`, `B` carry corner families `f₁`, `f₂` of `𝔇₁`, `𝔇₂` with their tables
at the key lists `Ks₁`, `Ks₂` (non-empty); the node `A ++ B` is read through `y` acting on chain composites as
`𝔇₁ ⋆ 𝔇₂`; the scheme splits the keys `Ks` of the node, numbered by `Fin N`; the test keys are the matrices `W`, the
actions of exactly the class three-cycles, and the Gram key is `1`. Then the step prints the tables at `Ks` of the
flagged projected candidates `𝔇 (f₁ a ⋆ f₂ b)`, a corner family of the node. -/
theorem joinTables_semTabC (hM : V.ActMul) (hA : V.ActAdj) (A B : List (Fin V.pieces)) {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : IsCornerFamily laws 𝔇₁ f₁) (hf₂ : IsCornerFamily laws 𝔇₂ f₂)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B.map V.base))))
    (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplitsC A B Ks Ks₁ Ks₂ sch)
    {N : ℕ} (hN : Ks.length = N) (tests : List (Fin N)) (gram : Fin N) (hgram : Ks.getD gram 0 = mkey R 1)
    (W : Fin tests.length → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (hWk : ∀ q, Ks.getD (tests.get q) 0 = mkey R (W q))
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] (A ++ B), S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) →
      ∃ q, V.stateMat (A ++ B) S = W q)
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : V.NMor [] (A ++ B),
      S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) ∧ V.stateMat (A ++ B) S = W q) :
    let c := candFam A B f₁ f₂
    let f := fun s => V.stateMat (A ++ B) D * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) = semTabC R f Ks ∧
      IsCornerFamily laws (V.stateMat (A ++ B) D) f := by
  intro c f
  have hcRL₁ : ∀ a, R.RightLinVec laws (f₁ a) := fun a => (hf₁.1 a).1
  have hcRL₂ : ∀ b, R.RightLinVec laws (f₂ b) := fun b => (hf₂.1 b).1
  obtain ⟨hproj, hfam⟩ := join_projected hM hA A B cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin (Set.range f₁) (Set.range f₂)
    (by rintro _ ⟨a, rfl⟩; exact hf₁.1 a) (by rintro _ ⟨b, rfl⟩; exact hf₂.1 b) hf₁.2 hf₂.2 c
    (fun α => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
      simp [c, candFam])
    W hW1 hW2
  refine ⟨?_, hfam⟩
  let Bs : Fin N → Blocks L.K (Fintype.card R.Reg) (n₁ * n₂) := fun o => blocksOfC R c (Ks.getD o 0)
  have hct := candProgram_semTabC A B f₁ f₂ hcRL₁ hcRL₂ Ks Ks₁ Ks₂ hne₁ hne₂ sch hs hN
  have hBg : Bs gram = blocksOf R c 1 := by
    show blocksOfC R c (Ks.getD gram 0) = blocksOf R c 1
    rw [hgram, blocksOfC_mkey]
  have hT : testsOf (recPres L) (Fintype.card R.Reg) Bs tests = fun r => blocksOf R c (W r) := by
    funext r
    show blocksOfC R c (Ks.getD (tests.get r) 0) = blocksOf R c (W r)
    rw [hWk, blocksOfC_mkey]
  have hΓ : IsUnit (gam R.conj (Bs gram) (testsOf (recPres L) (Fintype.card R.Reg) Bs tests)).det := by
    rw [hBg, hT]
    exact isUnit_gam (laws := laws) c W
  have hcore := coreProgram_correct (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  rw [hBg, hT] at hcore
  have hj : joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
      (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) =
      (coreProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        (coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram) := by
    simp only [joinTables]
    rw [hct]
  rw [hj, hcore]
  have hout : ∀ o : Fin N, outBlocks R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) (Bs o) =
      blocksOfC R f (Ks.getD o 0) := fun o =>
    (blocksOf_joinC c W (V.stateMat (A ++ B) D) hproj (Ks.getD o 0)).symm
  simp only [hout]
  apply List.ext_get (by simp [semTabC, hN])
  intro o h1 h2
  have ho : o < Ks.length := by simpa [semTabC] using h2
  simp [semTabC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]

end VerificationData

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.JoinFold
public import SymPlGH.Evaluation.Odd.Record.JoinNode

@[expose] public section

attribute [local simp] Function.swap

/-!
# The step of the fold computes the tables of the family of a join

See Section 15.

The tables of a family `f` at a list of operators are the nested lists of the blocks `(f_j^* X f_{j'})(t, t')`
(`semTab`). A scheme *splits* the operators of a join (`SchemeSplits`) when the pairing of two chain composites
under the operator of every key is the sum over its terms `(o₁, s, s', o₂)` of the products of the pairings of
the halves (`linePair`, zero off the indices); this is the form of `pairing_window_of_splits`.

`joinTables_semTab`: **at a node `A ++ B` whose halves carry corner families with their tables, with a scheme
splitting the operators of the node, test keys listing the actions of the class three-cycles and a Gram key `1`,
the step of the fold prints the tables of the family of projected candidates of the node, a corner family**.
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

/-- The presented record field, with its field `L.K` (the fields of `toValueCodecPresentation`). -/
abbrev recPres (L : ExactFieldPresentation) : Presentation 0 where
  K := L.K
  field := L.field
  algebra := L.algebra
  dimension := L.dimension
  coordinates := L.coordinates
  intoQbar := L.intoQbar
  palette := ⟨[], []⟩

variable (R) in
/-- **The tables of a family at a list of operators.** -/
def semTab {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (ops : List (Matrix m m L.K)) : Tab L.K :=
  ops.map fun X => encBlk (blocksOf R f X)

variable (R) in
/-- The pairing `(X^* Y Z)(s, s')` at numbered line indices, zero off them. -/
def linePair {m : Type} [Fintype m] (X : Matrix m (R.Reg × Unit) L.K) (Y : Matrix m m L.K)
    (Z : Matrix m (R.Reg × Unit) L.K) (s s' : ℕ) : L.K :=
  if h : s < Fintype.card R.Reg ∧ s' < Fintype.card R.Reg then
    (R.adj X * Y * Z) ((Fintype.equivFin R.Reg).symm ⟨s, h.1⟩, ()) ((Fintype.equivFin R.Reg).symm ⟨s', h.2⟩, ())
  else 0

/-- Reading encoded blocks at in-range members gives the block entry when both colours are in range and zero
otherwise. -/
theorem blkAt_encBlk' {K : Type} [Zero K] {c n : ℕ} (B : Blocks K c n) (j t j' t' : ℕ) (hj : j < n) (hj' : j' < n) :
    blkAt (encBlk B) j t j' t' = if h : t < c ∧ t' < c then B ⟨j, hj⟩ ⟨j', hj'⟩ ⟨t, h.1⟩ ⟨t', h.2⟩ else 0 := by
  by_cases ht : t < c <;> by_cases ht' : t' < c <;> simp [blkAt, encBlk, hj, hj', ht, ht']

/-- The entry of the table of a family at operator `o` and members `j, j'` is the line pairing of the members through
operator `o`. -/
theorem blkAt_semTab {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (ops : List (Matrix m m L.K)) (o j s j' s' : ℕ) (hj : j < n) (hj' : j' < n) :
    blkAt ((semTab R f ops)[o]?.getD []) j s j' s' = linePair R (f ⟨j, hj⟩) (ops.getD o 0) (f ⟨j', hj'⟩) s s' := by
  by_cases ho : o < ops.length
  · simp only [semTab, List.getElem?_map, List.getElem?_eq_getElem ho, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, Option.getD_some]
    rw [blkAt_encBlk' _ _ _ _ _ hj hj', linePair]
    rfl
  · have h1 : (semTab R f ops)[o]? = none := by simp [semTab, ho]
    have h2 : ops.getD o 0 = 0 := by simp [List.getD_eq_getElem?_getD, ho]
    rw [h1, h2]
    simp [blkAt, linePair]

variable {laws : R.Laws}

namespace VerShared

variable {V : VerShared R laws}

variable (V) in
/-- **A scheme splitting the operators of a join** (Lemma 15.24, `pairing_window_of_splits`): for every key `o`, the
pairing of two chain composites (the first factors right-linear) under the operator of `o` is the sum over the
terms `(o₁, s, s', o₂)` of `o` of the products of the pairings of the halves at `(s, s')` and at `(t, t')`. -/
def SchemeSplits (A B : List (Fin V.pieces))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K))
    (sch : List (List Term)) : Prop :=
  sch.length = ops.length ∧
  ∀ (o : ℕ) (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K),
    R.RightLinVec laws X₁ → R.RightLinVec laws X₂ → ∀ t t' : ℕ,
      linePair R (chainOn A B X₁' X₂') (ops.getD o 0) (chainOn A B X₁ X₂) t t' =
        ((sch.getD o []).map fun e => linePair R X₁' (ops₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePair R X₂' (ops₂.getD e.2.2.2 0) X₂ t t').sum

/-- The candidates of a join: the chain composites `f₁ a ⋆ f₂ b`, numbered by `finProdFinEquiv`. -/
abbrev candFam (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    Fin (n₁ * n₂) → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K :=
  fun α => chainOn A B (f₁ (finProdFinEquiv.symm α).1) (f₂ (finProdFinEquiv.symm α).2)

end VerShared

namespace VerificationData

variable {V : VerificationData R laws}

/-- The table of a family of length `n` under a nonempty operator list has `n` members. -/
theorem memCount_semTab {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (ops : List (Matrix m m L.K)) (h : ops ≠ []) : memCount (semTab R f ops) = n := by
  obtain ⟨X, ops', rfl⟩ := List.exists_cons_of_ne_nil h
  simp [memCount, semTab, encBlk]

end VerificationData

namespace VerShared

variable {V : VerShared R laws}

/-- **The candidate blocks of a splitting scheme are the blocks of the candidates.** -/
theorem candBlocks_eq (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : ∀ a, R.RightLinVec laws (f₁ a)) (hf₂ : ∀ b, R.RightLinVec laws (f₂ b))
    (ops ops₁ ops₂) (sch : List (List Term)) (hs : V.SchemeSplits A B ops ops₁ ops₂ sch) (o : ℕ) :
    candBlocks (Fintype.card R.Reg) n₁ n₂ (semTab R f₁ ops₁) (semTab R f₂ ops₂) (sch.getD o []) =
      blocksOf R (candFam A B f₁ f₂) (ops.getD o 0) := by
  funext α α' t t'
  have h := hs.2 o (f₁ (finProdFinEquiv.symm α').1) (f₁ (finProdFinEquiv.symm α).1)
    (f₂ (finProdFinEquiv.symm α').2) (f₂ (finProdFinEquiv.symm α).2) (hf₁ _) (hf₂ _) t t'
  simp only [linePair, t.2, t'.2, and_self, dite_true, Fin.eta] at h
  simp only [blocksOf, candFam]
  rw [h]
  simp only [candBlocks, candValue]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [blkAt_semTab f₁ ops₁ _ _ _ _ _ (finProdFinEquiv.symm α).1.2 (finProdFinEquiv.symm α').1.2,
    blkAt_semTab f₂ ops₂ _ _ _ _ _ (finProdFinEquiv.symm α).2.2 (finProdFinEquiv.symm α').2.2]
  simp only [linePair, dite_eq_left (And.intro t.2 t'.2)]

end VerShared

namespace VerificationData
open VerShared (blockAverageOp candBlocks_eq candFam chainOn classAverageOp opCoords permOp)

variable {V : VerificationData R laws}

end VerificationData

end SymPlGH.Evaluation.Odd.Record

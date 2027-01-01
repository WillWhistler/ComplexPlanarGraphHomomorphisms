module

public import SymPlGH.Evaluation.Odd.Record.JoinSemantic
public import SymPlGH.Evaluation.Odd.Record.JoinLabels

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vector tables of a join

See Section 27.

Beside the block tables of the keys, a node of the fold carries the *vector tables* of a list of vectors: for every
vector `v` and every member `f_j` of the family of the node, the block `(f_j^* v)(t, s)` (`vTab`). A scheme splits the
vectors of a join (`VSchemeSplits`) when the pairing of a chain composite with every vector is the sum over the terms
`((o₁, s, s', o₂), κ)` of `κ` times the product of the pairings of the halves with vectors of the children; the bra
side is arbitrary. The coefficients `κ` are those of the contraction at the join (Lemma 15.24): the
vector of a node of a tensor tree is
a combination of chain composites of vectors of its two halves.
Then

* the vector blocks of the candidates `f₁ a ⋆ f₂ b` are read from the vector tables of the children
  (`candVVal_eq`), and
* the vector blocks of the family of the node, `𝔇 c_α = ∑_j coef_{α j} c_{sel₁ j}`, are
  `∑_j conj(coef_{α j}) (c_{sel₁ j}^* v)` (`vlinePair_sum_smul`).

The list functions `candVVal`, `nodeVTab` and `nodeLabels` (the labels of the selected candidates, the concatenation of
the labels of their two factors) are what the step of the fold computes.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace JoinProg

variable {K : Type}

/-- The entry `[o][j][t][s]` of vector tables (zero off the tables). -/
def vAt [Zero K] (VT : VTab K) (o j t s : ℕ) : K :=
  (((VT[o]?.getD [])[j]?.getD [])[t]?.getD [])[s]?.getD 0

/-- **A term of a vector scheme**: the vector `o₁` of the first half at the line indices `(s, s')`, the vector `o₂` of
the second half, and the coefficient of their product. -/
abbrev VTerm (K : Type) := Term × K

/-- **The vector block of a candidate** `α = a n₂ + b` for the terms of one vector, from the vector tables of the
children. -/
def candVVal [CommRing K] (n₂ : ℕ) (VT₁ VT₂ : VTab K) (terms : List (VTerm K)) (α t t' : ℕ) : K :=
  (terms.map fun e => e.2 * vAt VT₁ e.1.1 (α / n₂) e.1.2.1 e.1.2.2.1 * vAt VT₂ e.1.2.2.2 (α % n₂) t t').sum

/-- **The vector tables of a node**: for every vector, every member of the family of the node (with its row of
coefficients over the flagged candidates `sel1`) and every pair of line indices, `∑_j conj(coef_j) (c_{sel1 j}^* v)`. -/
def nodeVTab [CommRing K] (conj : K →+* K) (c n₂ : ℕ) (VT₁ VT₂ : VTab K) (vsch : List (List (VTerm K)))
    (sel1 : List ℕ) (rows : List (List K)) : VTab K :=
  vsch.map fun terms => rows.map fun row => (List.range c).map fun t => (List.range c).map fun t' =>
    ((row.zip sel1).map fun p => conj p.1 * candVVal n₂ VT₁ VT₂ terms p.2 t t').sum

/-- **The labels of a node**: for every selected candidate `α = a n₂ + b`, the labels of `a` followed by those of
`b`. -/
def nodeLabels (n₂ : ℕ) (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (sel2 : List ℕ) : List (List (ℕ × ℕ)) :=
  sel2.map fun α => ℓ₁.getD (α / n₂) [] ++ ℓ₂.getD (α % n₂) []

end JoinProg

namespace VerificationData
open VerShared (candFam chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (R) in
/-- The pairing `(X^* v)(s, s')` at numbered line indices, zero off them. -/
def vlinePair {m : Type} [Fintype m] (X v : Matrix m (R.Reg × Unit) L.K) (s s' : ℕ) : L.K :=
  if h : s < Fintype.card R.Reg ∧ s' < Fintype.card R.Reg then
    (R.adj X * v) ((Fintype.equivFin R.Reg).symm ⟨s, h.1⟩, ()) ((Fintype.equivFin R.Reg).symm ⟨s', h.2⟩, ())
  else 0

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (vlinePair)

variable (V) in
/-- **A scheme splitting the vectors of a join**: for every vector `o`, the pairing of a chain composite with the
vector of `o` is the sum over the terms `((o₁, s, s', o₂), κ)` of `o` of `κ` times the product of the pairing of the
first factor with the vector `o₁` of the first half at `(s, s')` and of the second factor with the vector `o₂` of the
second half at `(t, t')`. -/
def VSchemeSplits (A B : List (Fin V.pieces))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) : Prop :=
  vsch.length = vops.length ∧
  ∀ (o : ℕ) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) (t t' : ℕ),
    vlinePair R (chainOn A B X₁ X₂) (vops.getD o 0) t t' =
      ((vsch.getD o []).map fun e => e.2 * vlinePair R X₁ (vops₁.getD e.1.1 0) e.1.2.1 e.1.2.2.1 *
        vlinePair R X₂ (vops₂.getD e.1.2.2.2 0) t t').sum

end VerShared

namespace VerificationData

open VerShared (candFam chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Reading a list built from `g` at `k`, with default `d`, gives `g k` when `k < n` and `d` otherwise. -/
theorem getElem?_getD_ofFn {α : Type} {n : ℕ} (g : Fin n → α) (d : α) (k : ℕ) :
    (List.ofFn g)[k]?.getD d = if h : k < n then g ⟨k, h⟩ else d := by
  by_cases h : k < n <;> simp [h]

/-- **The entries of vector tables are the pairings.** -/
theorem vAt_vTab {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (vs : List (Matrix m (R.Reg × Unit) L.K)) (o j t s : ℕ) (hj : j < n) :
    vAt (vTab R f vs) o j t s = vlinePair R (f ⟨j, hj⟩) (vs.getD o 0) t s := by
  unfold vAt vTab vlinePair
  rw [List.getElem?_map]
  by_cases ho : o < vs.length
  · have hv : vs.getD o 0 = vs[o]'ho := by simp [List.getD_eq_getElem?_getD, ho]
    rw [List.getElem?_eq_getElem ho, Option.map_some, Option.getD_some, hv]
    unfold vBlk
    rw [getElem?_getD_ofFn, dite_eq_left hj, getElem?_getD_ofFn]
    by_cases ht : t < Fintype.card R.Reg
    · rw [dite_eq_left ht, getElem?_getD_ofFn]
      by_cases hs : s < Fintype.card R.Reg
      · rw [dite_eq_left hs, dite_eq_left ⟨ht, hs⟩]
      · rw [dite_eq_right hs, dite_eq_right fun h => hs h.2]
    · rw [dite_eq_right ht, dite_eq_right fun h => ht h.1]
      simp
  · have hv : vs.getD o 0 = 0 := by simp [List.getD_eq_getElem?_getD, ho]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt ho), hv]
    split_ifs <;> simp

/-- The two components of an index of `Fin (n₁ * n₂)` under the product equivalence are its quotient and remainder by
`n₂`. -/
theorem finProdFinEquiv_symm_val {n₁ n₂ : ℕ} (α : Fin (n₁ * n₂)) :
    ((finProdFinEquiv.symm α).1 : ℕ) = α / n₂ ∧ ((finProdFinEquiv.symm α).2 : ℕ) = α % n₂ := by
  simp [finProdFinEquiv]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (finProdFinEquiv_symm_val vAt_vTab vlinePair)

/-- **The vector blocks of the candidates of a splitting scheme** are read from the vector tables of the children. -/
theorem candVVal_eq (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (vops vops₁ vops₂) (vsch : List (List (VTerm L.K))) (hs : V.VSchemeSplits A B vops vops₁ vops₂ vsch) (o : ℕ)
    (α : Fin (n₁ * n₂)) (t t' : ℕ) :
    candVVal n₂ (vTab R f₁ vops₁) (vTab R f₂ vops₂) (vsch.getD o []) α t t' =
      vlinePair R (candFam A B f₁ f₂ α) (vops.getD o 0) t t' := by
  obtain ⟨ha, hb⟩ := finProdFinEquiv_symm_val α
  rw [hs.2 o]
  unfold candVVal
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  have h₁ := vAt_vTab f₁ vops₁ e.1.1 (α / n₂) e.1.2.1 e.1.2.2.1 (ha ▸ (finProdFinEquiv.symm α).1.isLt)
  have h₂ := vAt_vTab f₂ vops₂ e.1.2.2.2 (α % n₂) t t' (hb ▸ (finProdFinEquiv.symm α).2.isLt)
  rw [h₁, h₂]
  congr 4

end VerShared

namespace VerificationData

open VerShared (candFam chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The vector blocks of the family of a node**: if the member `σ` of the family is `∑_j a_{σ j} c_{s j}`, its
pairing with a vector is `∑_j conj(a_{σ j}) (c_{s j}^* v)`. -/
theorem vlinePair_sum_smul {m : Type} [Fintype m] {k : ℕ} (c : Fin k → Matrix m (R.Reg × Unit) L.K)
    (a : Fin k → L.K) (v : Matrix m (R.Reg × Unit) L.K) (t t' : ℕ) :
    vlinePair R (∑ j, a j • c j) v t t' = ∑ j, R.conj (a j) * vlinePair R (c j) v t t' := by
  unfold vlinePair
  split_ifs with h
  · have hadj : R.adj (∑ j, a j • c j) = ∑ j, R.conj (a j) • R.adj (c j) := by
      ext p q
      simp [RecordDatum.adj, Matrix.sum_apply, map_sum]
    rw [hadj, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  · simp

end VerificationData

end SymPlGH.Evaluation.Odd.Record

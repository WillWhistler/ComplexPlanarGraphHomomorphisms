module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombPost

@[expose] public section

attribute [local simp] Function.swap

/-!
# The compressed corner algebras along a comb: the tables of a join

Lemma 15.24 (the projections at the children are module maps and commute with the join balance; the
parent corner and word are included in their child products, the restricted passage is used, then the child
actions, and the result is projected to the parent).

At a join of a comb, the candidate keys are the actions of the unprojected candidates (they split over the children);
on a corner family `f` of a self-adjoint `𝔇` their tables are those of the projected candidates `𝔇 X 𝔇`
(`blocksOf_proj`), which map the span of `f` to itself when `X` keeps right-linear vectors right-linear
(`proj_mul_mem_span`). `combPost_join`: **the post-join step of a node reads the tables of the node at its extra keys
as those of the projected candidates**, flags them, and prints the tables of the products `OpC c · Π` of operators
`OpC c` agreeing on the span of `f` with the flagged projected candidates; with the tables of the static and extra keys
these are the tables of the node in the layout `nodeList` (`combJoin_tables`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace CombExt

/-- **The candidate keys of a join**, `X e g` at `e d + g`. -/
def candList {M : Type} {n d : ℕ} (X : Fin n → Fin d → M) : List M :=
  (List.finRange n).flatMap fun e => (List.finRange d).map fun g => X e g

/-- The candidate list has `n d` entries. -/
theorem length_candList {M : Type} {n d : ℕ} (X : Fin n → Fin d → M) : (candList X).length = n * d := by
  unfold candList
  rw [length_flatMap_uniform _ _ d fun e => by simp, List.length_finRange]

/-- Mapping `G` over the candidate list of `X` gives the candidate list of `G ∘ X`. -/
theorem candList_map {M M' : Type} {n d : ℕ} (X : Fin n → Fin d → M) (G : M → M') :
    (candList X).map G = candList fun e g => G (X e g) := by
  unfold candList
  simp only [List.map_flatMap, List.map_map, Function.comp_def]

section Join

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

local notation "c₀" => Fintype.card R.Reg

/-- A vector in the span is right linear. -/
theorem rightLinVec_of_mem_span {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hf : ∀ i, R.RightLinVec laws (f i)) {v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (hv : v ∈ Submodule.span L.K (Set.range f)) : R.RightLinVec laws v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hf i
  | zero => intro z; simp
  | add x y _ _ hx hy => intro z; rw [Matrix.add_mul, Matrix.mul_add, hx z, hy z]
  | smul a x _ hx => intro z; rw [Matrix.smul_mul, Matrix.mul_smul, hx z]

/-- A vector in the span is fixed by the corner. -/
theorem fixed_of_mem_span {k : ℕ} (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hf : ∀ i, 𝔇 * f i = f i)
    {v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hv : v ∈ Submodule.span L.K (Set.range f)) :
    𝔇 * v = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hf i
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy]
  | smul a x _ hx => rw [Matrix.mul_smul, hx]

/-- **The tables of a projected operator** on a family fixed by a self-adjoint `𝔇` are those of the operator. -/
theorem blocksOf_proj {k : ℕ} (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (h𝔇 : R.adj 𝔇 = 𝔇) (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hf : ∀ i, 𝔇 * f i = f i) (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    blocksOf R f (𝔇 * X * 𝔇) = blocksOf R f X := by
  funext i j t t'
  have hi : R.adj (f i) * 𝔇 = R.adj (f i) := by
    conv_lhs => rw [← h𝔇]
    rw [← R.adj_mul, hf i]
  simp only [blocksOf]
  rw [show R.adj (f i) * (𝔇 * X * 𝔇) * f j = (R.adj (f i) * 𝔇) * X * (𝔇 * f j) by
    simp only [Matrix.mul_assoc], hi, hf j]

include laws in
/-- **A projected operator maps the span of a corner family to itself** when the operator keeps right-linear vectors
right-linear. -/
theorem proj_mul_mem_span {k : ℕ} (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hf : IsCornerFamily laws 𝔇 f)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hX : ∀ v, R.RightLinVec laws v → R.RightLinVec laws (X * v))
    {v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hv : v ∈ Submodule.span L.K (Set.range f)) :
    𝔇 * X * 𝔇 * v ∈ Submodule.span L.K (Set.range f) := by
  rw [Matrix.mul_assoc, fixed_of_mem_span 𝔇 f (fun i => (hf.1 i).2) hv, Matrix.mul_assoc]
  exact hf.2 _ (hX v (rightLinVec_of_mem_span laws f (fun i => (hf.1 i).1) hv))

/-- Mapping `G` over the derived list of `Dr` gives the derived list of `G ∘ Dr`. -/
theorem derList_map {M M' : Type} {n p d : ℕ} (Dr : Fin n → Fin p → Fin d → Fin d → M) (G : M → M') :
    (derList Dr).map G = derList fun c a k' g => G (Dr c a k' g) := by
  unfold derList
  simp only [List.map_flatMap, piList_map]

/-! ## The letters -/

/-- **The keys of a letter** with static keys `S`, the actions `Xs` of a complete family of its letter algebra and its
passage keys `Pi`: in the layout `nodeList`, with the products `Dr` of its flagged members with the passage keys and,
after them, the line-inserted copies of the identity, of the actions and of the passage keys (read by the parent when
the letter is a right child). -/
def letterOps {M : Type} [Zero M] [One M] [Mul M] {d p n : ℕ} {c : ℕ} (lineIns : Fin c → Fin c → M) (S : List M)
    (Xs : Fin d → M) (Pi : Fin p → Fin d → Fin d → M) (Dr : Fin n → Fin p → Fin d → Fin d → M) : List M :=
  nodeList S (List.ofFn Xs) Pi Dr
    (lineList (fun s s' => lineIns s s' * 1) (fun s s' k' => lineIns s s' * Xs k')
      (fun s s' a k'' k' => lineIns s s' * Pi a k'' k'))

/-- **The record of a letter** `b` with `s₀` static keys and the family `Xs` on its corner family `f`: `d` candidate
keys, the flagged keys among the identity and `Xs`, and their coordinates. -/
def letterRec {k d : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (s₀ b : ℕ)
    (Xs : Fin d → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) : CombE L.K :=
  ((s₀, d, b), ((opSel f (1 :: List.ofFn Xs)).map Fin.val,
    [((opSel f (1 :: List.ofFn Xs)).map Fin.val, opCoordL f (1 :: List.ofFn Xs))]))

end Join

end CombExt

end SymPlGH.Evaluation.Odd.Record

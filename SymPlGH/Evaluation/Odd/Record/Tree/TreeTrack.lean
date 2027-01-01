module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerMember
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStates

/-!
# The vector track of a represented tree along its tree of intervals

Lemma 15.24 and its proof (D u and D v are computed along the trees of the hypothesis; at
a leaf the matrix for each pair of boundary indices is stored, and at a join the two child matrices are
tensored and the common indices contracted; the tree state `u` is the value of a bounded tensor tree).

A map `M : R → F(w)` represented by a distributed tree `T` with position types `ts` (`TreeRep`) is the sum over the
codes `ls` of the leaves of `T(0, ls)` times the chain map at `ls` (`flat_of_treeRep`): the chain map of a slot word at
a distributed index is the chain composite of the vectors of its positions (`chainMat_eq_chainMatL`), and the sum over
the distributed indices is the sum over the box of the codes (`sum_SIdx_boxSum`).

* `chainMat`, `chainMat_append`: the chain map at one distributed index, and its splitting.
* `multVec`, `letterVec`, `chainMatL`, `chainMatL_append`: the vectors of single positions at codes, and the chain map
  at a list of codes, a chain composite along the positions.
* `boxSum`: sums over the boxes of codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

/-! ## Sums over boxes of codes -/

/-- **The sum over the box of code lists** with the given ranges. -/
def boxSum {M : Type} [AddCommMonoid M] : List ℕ → (List ℕ → M) → M
  | [], f => f []
  | n :: ns, f => ∑ j ∈ Finset.range n, boxSum ns fun ls => f (j :: ls)

/-- A box sum over a concatenation of ranges is an iterated box sum. -/
theorem boxSum_append {M : Type} [AddCommMonoid M] :
    ∀ (ns₁ ns₂ : List ℕ) (f : List ℕ → M),
      boxSum (ns₁ ++ ns₂) f = boxSum ns₁ fun l₁ => boxSum ns₂ fun l₂ => f (l₁ ++ l₂)
  | [], ns₂, f => rfl
  | n :: ns₁, ns₂, f => by
    simp only [List.cons_append, boxSum]
    exact Finset.sum_congr rfl fun j _ => boxSum_append ns₁ ns₂ _

/-- Box sums agree for summands agreeing on the box. -/
theorem boxSum_congr {M : Type} [AddCommMonoid M] :
    ∀ (ns : List ℕ) (f g : List ℕ → M), (∀ ls, ls.length = ns.length → f ls = g ls) → boxSum ns f = boxSum ns g
  | [], f, g, h => h [] rfl
  | n :: ns, f, g, h => by
    simp only [boxSum]
    exact Finset.sum_congr rfl fun j _ => boxSum_congr ns _ _ fun ls hl => h (j :: ls) (by simp [hl])

/-- Box sums commute with finite sums. -/
theorem boxSum_sum {M : Type} [AddCommMonoid M] {ι : Type} (s : Finset ι) :
    ∀ (ns : List ℕ) (f : ι → List ℕ → M), boxSum ns (fun ls => ∑ i ∈ s, f i ls) = ∑ i ∈ s, boxSum ns (f i)
  | [], f => rfl
  | n :: ns, f => by
    simp only [boxSum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => boxSum_sum s ns _

/-- Box sums commute with scalar multiplication. -/
theorem boxSum_smul {M : Type} [AddCommMonoid M] {S : Type} [Monoid S] [DistribMulAction S M] (a : S) :
    ∀ (ns : List ℕ) (f : List ℕ → M), boxSum ns (fun ls => a • f ls) = a • boxSum ns f
  | [], f => rfl
  | n :: ns, f => by
    simp only [boxSum]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => boxSum_smul a ns _

/-- Box sums over two boxes can be exchanged. -/
theorem boxSum_comm {M : Type} [AddCommMonoid M] :
    ∀ (ns₁ ns₂ : List ℕ) (f : List ℕ → List ℕ → M),
      boxSum ns₁ (fun l₁ => boxSum ns₂ fun l₂ => f l₁ l₂) = boxSum ns₂ fun l₂ => boxSum ns₁ fun l₁ => f l₁ l₂
  | [], ns₂, f => rfl
  | n :: ns₁, ns₂, f => by
    simp only [boxSum]
    rw [Finset.sum_congr rfl fun j _ => boxSum_comm ns₁ ns₂ (fun ls l₂ => f (j :: ls) l₂)]
    exact (boxSum_sum (Finset.range n) ns₂ (fun j l₂ => boxSum ns₁ fun ls => f (j :: ls) l₂)).symm

/-- A box sum of scalars times `X` is the scalar box sum times `X`. -/
theorem boxSum_smul_right {M : Type} [AddCommMonoid M] {S : Type} [Semiring S] [Module S M] (X : M) :
    ∀ (ns : List ℕ) (f : List ℕ → S), (boxSum ns f) • X = boxSum ns fun ls => f ls • X
  | [], f => rfl
  | n :: ns, f => by
    simp only [boxSum]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => boxSum_smul_right X ns _

/-- A box sum over one range is a sum over singletons. -/
theorem boxSum_singleton {M : Type} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M) :
    boxSum [n] f = ∑ j ∈ Finset.range n, f [j] := rfl

/-- The left-to-right numbering of the boxes of codes, read from the last range: `mixDecodeRev (d :: ds) i` is
`mixDecodeRev ds (i / d)` followed by `i % d`. -/
def mixDecodeRev : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, i => mixDecodeRev ds (i / d) ++ [i % d]

/-- A sum over `range (m * n)` splits as a double sum. -/
theorem sum_range_mul_split {M : Type} [AddCommMonoid M] (m n : ℕ) (g : ℕ → M) :
    ∑ b ∈ Finset.range (m * n), g b = ∑ b₁ ∈ Finset.range m, ∑ b₂ ∈ Finset.range n, g (b₁ * n + b₂) := by
  rw [Finset.sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- **The numbering of a box of codes**: the sum over the numbers below the product of the ranges is the sum over
the box. -/
theorem sum_mixDecodeRev {M : Type} [AddCommMonoid M] :
    ∀ (rs : List ℕ) (F : List ℕ → M), ∑ b ∈ Finset.range rs.prod, F (mixDecodeRev rs b) = boxSum rs.reverse F
  | [], F => by simp [mixDecodeRev, boxSum]
  | d :: rs, F => by
    rw [List.prod_cons, Nat.mul_comm, sum_range_mul_split, List.reverse_cons, boxSum_append]
    have hdec : ∀ b₁ b₂, b₂ < d → mixDecodeRev (d :: rs) (b₁ * d + b₂) = mixDecodeRev rs b₁ ++ [b₂] := by
      intro b₁ b₂ hb
      have hd : 0 < d := by omega
      simp only [mixDecodeRev]
      rw [show (b₁ * d + b₂) / d = b₁ by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hb,
        Nat.zero_add], show (b₁ * d + b₂) % d = b₂ by rw [Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hb]]
    refine Eq.trans ?_ (sum_mixDecodeRev rs (fun js => ∑ b₂ ∈ Finset.range d, F (js ++ [b₂])))
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ hb₂ => ?_
    rw [hdec b₁ b₂ (Finset.mem_range.mp hb₂)]

namespace DTree

variable {K : Type} [CommRing K] (A : DAlphabet K)

/-- **The product of the values of a list of trees** at their input indices, on consecutive blocks of leaf codes. -/
def prodSem : List (DTree A.node) → List ℕ → List ℕ → K
  | [], _, ls => if ls = [] then 1 else 0
  | c :: cs, j :: js, ls => sem A c j (ls.take c.leaves) * prodSem cs js (ls.drop c.leaves)
  | _ :: _, [], _ => 0

/-- Multiplication on the left commutes with box sums. -/
theorem boxSum_mul_left (a : K) (ns : List ℕ) (f : List ℕ → K) :
    a * boxSum ns f = boxSum ns fun ls => a * f ls := by
  rw [← smul_eq_mul, ← boxSum_smul]
  rfl

/-- **The value of a node from a prefix of indices** is the sum over the indices of the remaining children of the
coefficient times the product of the values of the children. -/
theorem semL_eq_boxSum (k : A.node) (e : ℕ) : ∀ (pre : List ℕ) (ts : List A.edge) (cs : List (DTree A.node))
    (ls : List ℕ), ts.length = cs.length →
    semL A k e pre ts cs ls = boxSum (ts.map A.dim) fun js => A.coeff k e (pre ++ js) * prodSem A cs js ls
  | pre, [], [], ls, _ => by
    simp only [semL, List.map_nil, boxSum, List.append_nil, prodSem]
    split_ifs <;> simp
  | pre, t :: ts, c :: cs, ls, h => by
    simp only [semL, List.map_cons, boxSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [semL_eq_boxSum k e (pre ++ [j]) ts cs _ (by simpa using h), boxSum_mul_left]
    refine boxSum_congr _ _ _ fun js _ => ?_
    simp only [prodSem, List.append_assoc, List.singleton_append]
    ring
  | _, [], _ :: _, _, h => absurd h (by simp)
  | _, _ :: _, [], _, h => absurd h (by simp)

omit [CommRing K] in
/-- The leaf dimensions of a concatenation are the concatenation. -/
theorem leafDimsL_append : ∀ (ts₁ ts₂ : List A.edge) (cs₁ cs₂ : List (DTree A.node)), ts₁.length = cs₁.length →
    leafDimsL A (ts₁ ++ ts₂) (cs₁ ++ cs₂) = leafDimsL A ts₁ cs₁ ++ leafDimsL A ts₂ cs₂
  | [], ts₂, [], cs₂, _ => by simp [leafDimsL]
  | t :: ts₁, ts₂, c :: cs₁, cs₂, h => by
    simp only [List.cons_append, leafDimsL, List.append_assoc]
    rw [leafDimsL_append ts₁ ts₂ cs₁ cs₂ (by simpa using h)]
  | [], _, _ :: _, _, h => absurd h (by simp)
  | _ :: _, _, [], _, h => absurd h (by simp)

omit [CommRing K] in
/-- The leaves of a concatenation are the sum. -/
theorem leavesL_append : ∀ (cs₁ cs₂ : List (DTree A.node)), leavesL (cs₁ ++ cs₂) = leavesL cs₁ + leavesL cs₂
  | [], cs₂ => by simp [leavesL]
  | c :: cs₁, cs₂ => by
    simp only [List.cons_append, leavesL]
    rw [leavesL_append cs₁ cs₂]
    omega

/-- The product semantics of a concatenation is the product. -/
theorem prodSem_append : ∀ (cs₁ cs₂ : List (DTree A.node)) (js₁ js₂ ls₁ ls₂ : List ℕ), js₁.length = cs₁.length →
    ls₁.length = leavesL cs₁ →
    prodSem A (cs₁ ++ cs₂) (js₁ ++ js₂) (ls₁ ++ ls₂) = prodSem A cs₁ js₁ ls₁ * prodSem A cs₂ js₂ ls₂
  | [], cs₂, js₁, js₂, ls₁, ls₂, hj, hl => by
    obtain rfl : js₁ = [] := List.length_eq_zero_iff.mp hj
    obtain rfl : ls₁ = [] := List.length_eq_zero_iff.mp (by simpa [leavesL] using hl)
    simp [prodSem]
  | c :: cs₁, cs₂, j :: js₁, js₂, ls₁, ls₂, hj, hl => by
    simp only [leavesL] at hl
    simp only [List.cons_append, prodSem]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      prodSem_append cs₁ cs₂ js₁ js₂ _ ls₂ (by simpa using hj) (by simp; omega), mul_assoc]
  | _ :: _, _, [], _, _, _, hj, _ => absurd hj (by simp)

end DTree

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The chain map at one distributed index -/

/-- **The chain map at a distributed index**, as a map `R → F(w)`: its column `τ` is `K_s(e_d)(e_τ)`. -/
def chainMat {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K :=
  Matrix.of fun p q => R.chainCol laws s d q.1 p

/-- **The chain map of a concatenation is the chain composite of the chain maps of the parts.** -/
theorem chainMat_append {l w : List (Fin R.letters)} (s : SlotWord l) (t : SlotWord w) (d : R.SIdx (s.append t)) :
    R.chainMat laws (s.append t) d =
      R.chainComp (R.chainMat laws s (R.sAppend s t d).1) (R.chainMat laws t (R.sAppend s t d).2) := by
  ext ⟨r, x⟩ ⟨τ, u⟩
  simp only [chainMat, chainComp, Matrix.of_apply]
  rw [R.chainCol_append laws]
  refine (R.catMat_mulVec_apply (R.regAlgebra laws) _ _ _ r _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [← R.chainCol_rightAct laws s _ σ]
  rfl

/-- The chain composite with a first factor on the empty word is associative. -/
theorem chainComp_nil_assoc {w w₂ : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Z : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp X (R.chainComp Y Z) = R.chainComp (R.chainComp X Y) Z := by
  ext ⟨r, x⟩ ⟨q, u⟩
  change ∑ t, X (r, ()) (t, ()) * (∑ v, Y (t, (appendEquiv R.letterDim w w₂ x).1) (v, ()) *
      Z (v, (appendEquiv R.letterDim w w₂ x).2) (q, u)) =
    ∑ v, (∑ t, X (r, ()) (t, ()) * Y (t, (appendEquiv R.letterDim w w₂ x).1) (v, ())) *
      Z (v, (appendEquiv R.letterDim w w₂ x).2) (q, u)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The chain composite with the unit on the empty word as second factor, for a first factor on one letter. -/
theorem chainComp_one_right_single (a : Fin R.letters)
    (X : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × Unit) L.K) :
    R.chainComp X (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K) = X := by
  ext ⟨r, ⟨i, u⟩⟩ ⟨q, v⟩
  change ∑ t, X (r, (i, ())) (t, ()) * (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (t, ()) (q, v) = X (r, (i, u)) (q, v)
  simp [Matrix.one_apply]
  rfl

/-- The chain composite with the unit on the empty word as second factor, for a first factor on the empty word. -/
theorem chainComp_one_right_nil (X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K) :
    R.chainComp X (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K) = X := by
  ext ⟨r, u⟩ ⟨q, v⟩
  change ∑ t, X (r, ()) (t, ()) * (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (t, ()) (q, v) = X (r, u) (q, v)
  simp [Matrix.one_apply]
  rfl

/-! ## Vectors of single positions and chain maps at codes -/

/-- **The vector of a multiplier position at a code**: the chain map of the position, zero off range. -/
def multVec (q : ℕ) : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K :=
  if h : q < R.rdim then R.chainMat laws (SlotWord.mult .nil) (⟨q, h⟩, ()) else 0

/-- **The vector of a letter position at a code**: the chain map of the position, zero off range. -/
def letterVec (a : Fin R.letters) (q : ℕ) : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × Unit) L.K :=
  if h : q < R.posDim (some a) then R.chainMat laws (SlotWord.letter a .nil) (R.letterDecode a q h, ()) else 0

/-- **The chain map at a list of codes** over a list of position types and a word: the chain composite of the vectors
of the positions (zero when the position types, the word and the codes do not fit). -/
def chainMatL : List (Option (Fin R.letters)) → (w : List (Fin R.letters)) → List ℕ →
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K
  | [], [], _ => 1
  | none :: ts, w, l :: ls => R.chainComp (R.multVec laws l) (chainMatL ts w ls)
  | some _ :: ts, a :: w, l :: ls => R.chainComp (R.letterVec laws a l) (chainMatL ts w ls)
  | _, _, _ => 0

/-- The chain matrix of the empty word is the identity. -/
theorem chainMatL_nil_nil (ls : List ℕ) : R.chainMatL laws [] [] ls = 1 := by
  cases ls <;> rfl

/-- The chain matrix of an empty slot composes the multiplication vector. -/
theorem chainMatL_none (ts : List (Option (Fin R.letters))) (w : List (Fin R.letters)) (l : ℕ) (ls : List ℕ) :
    R.chainMatL laws (none :: ts) w (l :: ls) = R.chainComp (R.multVec laws l) (R.chainMatL laws ts w ls) := by
  cases w <;> rfl

/-- The chain matrix of a letter slot composes the letter vector. -/
theorem chainMatL_some (a b : Fin R.letters) (ts : List (Option (Fin R.letters))) (w : List (Fin R.letters)) (l : ℕ)
    (ls : List ℕ) :
    R.chainMatL laws (some b :: ts) (a :: w) (l :: ls) =
      R.chainComp (R.letterVec laws a l) (R.chainMatL laws ts w ls) := rfl

/-- **The chain map at the codes of a concatenation** is the chain composite of the chain maps of the parts. -/
theorem chainMatL_append : ∀ (ts₁ ts₂ : List (Option (Fin R.letters))) (w₁ w₂ : List (Fin R.letters))
    (ls₁ ls₂ : List ℕ), ts₁.filterMap id = w₁ → ls₁.length = ts₁.length →
    R.chainMatL laws (ts₁ ++ ts₂) (w₁ ++ w₂) (ls₁ ++ ls₂) =
      R.chainComp (R.chainMatL laws ts₁ w₁ ls₁) (R.chainMatL laws ts₂ w₂ ls₂)
  | [], ts₂, w₁, w₂, ls₁, ls₂, hw, hl => by
    obtain rfl : w₁ = [] := hw.symm
    obtain rfl : ls₁ = [] := List.length_eq_zero_iff.mp hl
    rw [chainMatL_nil_nil]
    exact (R.chainComp_one_left _).symm
  | none :: ts₁, ts₂, w₁, w₂, l :: ls₁, ls₂, hw, hl => by
    rw [List.cons_append, List.cons_append, chainMatL_none, chainMatL_none,
      chainMatL_append ts₁ ts₂ w₁ w₂ ls₁ ls₂ (by simpa using hw) (by simpa using hl), chainComp_nil_assoc]
  | some a :: ts₁, ts₂, w₁, w₂, l :: ls₁, ls₂, hw, hl => by
    obtain ⟨w₁', rfl⟩ : ∃ w₁', w₁ = a :: w₁' := ⟨ts₁.filterMap id, by rw [← hw]; simp⟩
    change R.chainComp (R.letterVec laws a l) (R.chainMatL laws (ts₁ ++ ts₂) (w₁' ++ w₂) (ls₁ ++ ls₂)) =
      R.chainComp (R.chainComp (R.letterVec laws a l) (R.chainMatL laws ts₁ w₁' ls₁)) (R.chainMatL laws ts₂ w₂ ls₂)
    rw [chainMatL_append ts₁ ts₂ w₁' w₂ ls₁ ls₂ (by simpa using hw) (by simpa using hl)]
    exact R.chainComp_single_assoc a _ _ _
  | _ :: _, _, _, _, [], _, _, hl => absurd hl (by simp)

/-- **The chain map at a distributed index is the chain map at its codes.** -/
theorem chainMat_eq_chainMatL : ∀ {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s),
    R.chainMat laws s d = R.chainMatL laws (R.slotTypes s) w (R.encS s d)
  | _, .nil, () => by
    rw [show R.slotTypes (SlotWord.nil (n := R.letters)) = [] from rfl, chainMatL_nil_nil]
    ext ⟨r, u⟩ ⟨q, v⟩
    simp [chainMat, chainCol, chain, Matrix.one_apply]
  | _, .mult (w := w) s, (ρ, d) => by
    have h := R.chainMat_append laws (SlotWord.mult .nil) s (ρ, d)
    change R.chainMat laws (SlotWord.mult s) (ρ, d) = _ at h
    rw [h]
    change _ = R.chainMatL laws (none :: R.slotTypes s) w (ρ.val :: R.encS s d)
    rw [chainMatL_none, ← chainMat_eq_chainMatL s d]
    congr 1
    simp only [multVec, ρ.isLt, dite_true]
    rfl
  | _, .letter a (w := w) s, (p, d) => by
    have h := R.chainMat_append laws (SlotWord.letter a .nil) s (p, d)
    change R.chainMat laws (SlotWord.letter a s) (p, d) = _ at h
    rw [h]
    change _ = R.chainMatL laws (some a :: R.slotTypes s) (a :: w) (R.letterCode p :: R.encS s d)
    rw [chainMatL_some, ← chainMat_eq_chainMatL s d]
    congr 1
    simp only [letterVec, R.letterCode_lt p, dite_true, R.letterDecode_code]
    rfl

/-- **Sums over the distributed indices are sums over the box of their codes.** -/
theorem sum_SIdx_boxSum {M : Type} [AddCommMonoid M] : ∀ {w : List (Fin R.letters)} (s : SlotWord w)
    (f : List ℕ → M), ∑ d, f (R.encS s d) = boxSum ((R.slotTypes s).map R.posDim) f
  | _, .nil, f => by
    rw [R.sum_SIdx_nil]
    rfl
  | _, .mult s, f => by
    rw [R.sum_SIdx_mult]
    change _ = ∑ j ∈ Finset.range (R.posDim none), boxSum ((R.slotTypes s).map R.posDim) fun ls => f (j :: ls)
    rw [R.sum_range_mult]
    exact Finset.sum_congr rfl fun ρ _ => sum_SIdx_boxSum s (fun ls => f (ρ.val :: ls))
  | _, .letter a s, f => by
    rw [R.sum_SIdx_letter]
    change _ = ∑ j ∈ Finset.range (R.posDim (some a)), boxSum ((R.slotTypes s).map R.posDim) fun ls => f (j :: ls)
    rw [R.sum_range_letter]
    exact Finset.sum_congr rfl fun p _ => sum_SIdx_boxSum s (fun ls => f (R.letterCode p :: ls))

/-- **A represented map is the sum over the codes of the leaves of the value of the tree times the chain map.** -/
theorem flat_of_treeRep {w : List (Fin R.letters)} (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (hrep : R.TreeRep laws M (some (T, ts))) :
    M = boxSum (DTree.leafDims (R.distAlphabet laws) 1 T) fun ls =>
      DTree.sem (R.distAlphabet laws) T 0 ls • R.chainMatL laws ts w ls := by
  obtain ⟨s, rfl, -, -, hdims, -, -, hcol⟩ := hrep
  rw [hdims, ← R.sum_SIdx_boxSum s]
  ext p ⟨τ, u⟩
  have h := congrFun (hcol τ) p
  simp only [Matrix.sum_apply, Matrix.smul_apply] at h ⊢
  rw [h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← R.chainMat_eq_chainMatL laws s d]
  rfl

/-! ## Flat vectors of trees -/

/-- **The flat vector of a tree at an input code**: `∑_{ls} T(e, ls) • K(ls)` over the box of the leaf codes, for a
root edge of dimension `d`. -/
def flatVec (T : DTree (DNode R)) (d : ℕ) (ts : List (Option (Fin R.letters))) (w : List (Fin R.letters)) (e : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K :=
  boxSum (DTree.leafDims (R.distAlphabet laws) d T) fun ls =>
    DTree.sem (R.distAlphabet laws) T e ls • R.chainMatL laws ts w ls

/-- **The flat vector of a list of children at their indices**: `∑_{ls} (∏ c_i(j_i, ls_i)) • K(ls)`. -/
def prodFlat (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (w : List (Fin R.letters)) (js : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K :=
  boxSum (DTree.leafDimsL (R.distAlphabet laws) outs cs) fun ls =>
    DTree.prodSem (R.distAlphabet laws) cs js ls • R.chainMatL laws ts w ls

/-- **The flat vector of a node** is the sum over the indices of its children of the coefficient times the flat vector
of the children. -/
theorem flatVec_node (ν : DNode R) (cs : List (DTree (DNode R))) (d : ℕ) (ts : List (Option (Fin R.letters)))
    (w : List (Fin R.letters)) (e : ℕ) (hl : (R.dOutputs ν).length = cs.length) :
    R.flatVec laws (.node ν cs) d ts w e =
      boxSum ((R.dOutputs ν).map R.dEdgeDim) fun js =>
        R.dCoeff laws ν e js • R.prodFlat laws cs (R.dOutputs ν) ts w js := by
  have hs : ∀ ls, DTree.sem (R.distAlphabet laws) (.node ν cs) e ls =
      boxSum ((R.dOutputs ν).map R.dEdgeDim) fun js =>
        R.dCoeff laws ν e js * DTree.prodSem (R.distAlphabet laws) cs js ls := fun ls =>
    DTree.semL_eq_boxSum (R.distAlphabet laws) ν e [] (R.dOutputs ν) cs ls hl
  unfold flatVec prodFlat
  simp only [DTree.leafDims, hs, boxSum_smul_right]
  rw [boxSum_comm]
  refine boxSum_congr _ _ _ fun js _ => ?_
  rw [← boxSum_smul]
  refine boxSum_congr _ _ _ fun ls _ => ?_
  rw [mul_smul]

/-! ## Bilinearity of the chain composite -/

/-- The chain composite is linear on the left. -/
theorem chainComp_smul_left {w₁ w₂ : List (Fin R.letters)} (a : L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp (a • X) Y = a • R.chainComp X Y := by
  ext p q
  simp [chainComp, Finset.mul_sum, mul_assoc]

/-- The chain composite is linear on the right. -/
theorem chainComp_smul_right {w₁ w₂ : List (Fin R.letters)} (a : L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp X (a • Y) = a • R.chainComp X Y := by
  ext p q
  simp only [chainComp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The chain composite commutes with finite sums on the left. -/
theorem chainComp_sum_left {w₁ w₂ : List (Fin R.letters)} {ι : Type} (s : Finset ι)
    (X : ι → Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp (∑ i ∈ s, X i) Y = ∑ i ∈ s, R.chainComp (X i) Y := by
  ext p q
  simp only [chainComp, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The chain composite commutes with finite sums on the right. -/
theorem chainComp_sum_right {w₁ w₂ : List (Fin R.letters)} {ι : Type} (s : Finset ι)
    (X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (Y : ι → Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp X (∑ i ∈ s, Y i) = ∑ i ∈ s, R.chainComp X (Y i) := by
  ext p q
  simp only [chainComp, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The chain composite commutes with box sums on the left. -/
theorem chainComp_boxSum_left {w₁ w₂ : List (Fin R.letters)}
    (Y : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    ∀ (ns : List ℕ) (X : List ℕ → Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K),
      R.chainComp (boxSum ns X) Y = boxSum ns fun ls => R.chainComp (X ls) Y
  | [], X => rfl
  | n :: ns, X => by
    simp only [boxSum]
    rw [chainComp_sum_left]
    exact Finset.sum_congr rfl fun j _ => chainComp_boxSum_left Y ns _

/-- The chain composite commutes with box sums on the right. -/
theorem chainComp_boxSum_right {w₁ w₂ : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K) :
    ∀ (ns : List ℕ) (Y : List ℕ → Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K),
      R.chainComp X (boxSum ns Y) = boxSum ns fun ls => R.chainComp X (Y ls)
  | [], Y => rfl
  | n :: ns, Y => by
    simp only [boxSum]
    rw [chainComp_sum_right]
    exact Finset.sum_congr rfl fun j _ => chainComp_boxSum_right X ns _

/-- **The flat vector of a list of children with one more child at the end** is the chain composite of the flat
vector of the list and the flat vector of the child. -/
theorem prodFlat_concat (cs : List (DTree (DNode R))) (c : DTree (DNode R))
    (outs : List (Option (Option (Fin R.letters)))) (o : Option (Option (Fin R.letters)))
    (ts₁ ts₂ : List (Option (Fin R.letters))) (w₁ w₂ : List (Fin R.letters)) (js : List ℕ) (j : ℕ)
    (hwf : DTree.WFL (R.distAlphabet laws) cs) (hwc : DTree.WF (R.distAlphabet laws) c)
    (ho : outs.length = cs.length) (hj : js.length = cs.length) (ht : ts₁.length = DTree.leavesL cs)
    (hw : ts₁.filterMap id = w₁) :
    R.prodFlat laws (cs ++ [c]) (outs ++ [o]) (ts₁ ++ ts₂) (w₁ ++ w₂) (js ++ [j]) =
      R.chainComp (R.prodFlat laws cs outs ts₁ w₁ js) (R.flatVec laws c (R.dEdgeDim o) ts₂ w₂ j) := by
  unfold prodFlat flatVec
  rw [DTree.leafDimsL_append (R.distAlphabet laws) outs [o] cs [c] ho, boxSum_append, chainComp_boxSum_left]
  have hl₁ := DTree.length_leafDimsL (R.distAlphabet laws) outs cs ho hwf
  have hl₂ := DTree.length_leafDims (R.distAlphabet laws) (R.dEdgeDim o) c hwc
  refine boxSum_congr _ _ _ fun ls₁ hls₁ => ?_
  rw [chainComp_boxSum_right]
  simp only [DTree.leafDimsL, List.append_nil]
  refine boxSum_congr _ _ _ fun ls₂ hls₂ => ?_
  rw [DTree.prodSem_append (R.distAlphabet laws) cs [c] js [j] ls₁ ls₂ hj (by rw [hls₁, hl₁]),
    R.chainMatL_append laws ts₁ ts₂ w₁ w₂ ls₁ ls₂ hw (by rw [hls₁, hl₁, ht]), chainComp_smul_left,
    chainComp_smul_right, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have h2 : ls₂.length = c.leaves := by rw [hls₂, hl₂]
  simp [DTree.prodSem, h2, List.take_of_length_le (Nat.le_of_eq h2), mul_comm]

/-! ## Reading on an equal word -/

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

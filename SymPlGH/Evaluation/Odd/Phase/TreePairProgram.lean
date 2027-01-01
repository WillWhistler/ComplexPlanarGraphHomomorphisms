module

public import SymPlGH.Evaluation.Odd.Phase.TreePair
public import SymPlGH.Evaluation.Odd.Phase.PhysicalTrees
public import SymPlGH.Statement.SquareMatrixFoldProgram
public import SymPlGH.Statement.CoordinateBoundArithmetic
public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FiniteProgramSelection
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# The pairing of two trees of the same shape, as a program

See Section 15.

The pairing matrices of the pairs of subtrees, padded to the largest edge dimension, are carried by a stack along the
two preorders read from the right (`pairClient`: for each pair of node types one fixed contraction, `pairCoordProgram`),
under the polynomial cap of the record stacks (`cappedRecordStackProgram`). The coordinates of a stack entry have
denominator `D^h` and numerators at most `B^h` for fixed `D, B`; along a contraction the exponents of the children add
up, plus at most a fixed number, so the exponents of a stack sum to a fixed multiple of the number of steps
(`stateAfter_heights`). Hence every prefix stack has quadratic size (`pair_prefix_bound`) and the cap is never reached.

* `treePairProgram`: from the two trees in preorder, `Σ_{i,j} reading i j` times the pairing matrix of the two trees.
* `treePairProgram_run_preorder`: its value on two well-typed trees of the same shape.
* `treePairProgram_run`: on the valid inputs whose two trees have the same shape, `physTreeCoefficient`.
* `treePairPhysProgram`: the program of Lemma 15.24 (`PhysPhaseProgram`) on the valid inputs whose two trees have the
  same shape.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record (cappedRecordStackProgram cappedRecordStackProgram_run_of_prefixBound)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation}

/-- The presentation of the values. -/
abbrev VP (L : ExactFieldPresentation) : Presentation 0 := L.toValueCodecPresentation

/-- The encoding of the values. -/
abbrev pairValBits (L : ExactFieldPresentation) : BitEncoding L.K := (VP L).bitEncoding

/-! ## Sums, products and matrices of value programs -/

section Arith

variable {In : Type} {inBits : BitEncoding In}

/-- The sum of a list of value programs. -/
def pairSumProgram (L : ExactFieldPresentation) :
    List (Program In L.K inBits (pairValBits L)) → Program In L.K inBits (pairValBits L)
  | [] => constant inBits (pairValBits L) 0
  | p :: ps => (VP L).additionProgram.comp (p.fanout (pairSumProgram L ps))

/-- The sum program returns the sum of the values of the programs. -/
theorem pairSumProgram_run (ps : List (Program In L.K inBits (pairValBits L))) (x : In) :
    (pairSumProgram L ps).run x = (ps.map fun p => p.run x).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

/-- The product of two value programs. -/
def pairMulProgram (L : ExactFieldPresentation) (p q : Program In L.K inBits (pairValBits L)) :
    Program In L.K inBits (pairValBits L) :=
  (VP L).multiplicationProgram.comp (p.fanout q)

/-- The product program returns the product of the values of the two programs. -/
@[simp] theorem pairMulProgram_run (p q : Program In L.K inBits (pairValBits L)) (x : In) :
    (pairMulProgram L p q).run x = p.run x * q.run x := rfl

variable {W : ℕ}

/-- A row of value programs, filled at the columns of a list. -/
def pairRowProgram (L : ExactFieldPresentation) (f : Fin W → Program In L.K inBits (pairValBits L)) :
    List (Fin W) → Program In (Fin W → L.K) inBits (squareRowBits (VP L) W)
  | [] => constant inBits (squareRowBits (VP L) W) fun _ => 0
  | c :: cs => (finitePiSet (fun _ : Fin W => pairValBits L) c).comp ((pairRowProgram L f cs).fanout (f c))

/-- The row program returns the value of `f c` on the listed columns and zero elsewhere. -/
theorem pairRowProgram_run (f : Fin W → Program In L.K inBits (pairValBits L)) (cs : List (Fin W)) (x : In)
    (c : Fin W) : (pairRowProgram L f cs).run x c = if c ∈ cs then (f c).run x else 0 := by
  induction cs with
  | nil => rfl
  | cons c' cs ih =>
    change Function.update ((pairRowProgram L f cs).run x) c' ((f c').run x) c = _
    by_cases h : c = c'
    · subst h
      simp
    · rw [Function.update_of_ne h, ih]
      simp [h]

/-- A matrix of value programs, filled at the rows of a list. -/
def pairMatProgram (L : ExactFieldPresentation) (f : Fin W → Fin W → Program In L.K inBits (pairValBits L)) :
    List (Fin W) → Program In (Matrix (Fin W) (Fin W) L.K) inBits (squareMatrixBits (VP L) W)
  | [] => constant inBits (squareMatrixBits (VP L) W) fun _ _ => 0
  | r :: rs => (finitePiSet (fun _ : Fin W => squareRowBits (VP L) W) r).comp
      ((pairMatProgram L f rs).fanout (pairRowProgram L (f r) (List.finRange W)))

/-- The matrix program returns the value of `f r c` on the listed rows and zero elsewhere. -/
theorem pairMatProgram_run (f : Fin W → Fin W → Program In L.K inBits (pairValBits L)) (rs : List (Fin W))
    (x : In) (r c : Fin W) : (pairMatProgram L f rs).run x r c = if r ∈ rs then (f r c).run x else 0 := by
  induction rs with
  | nil => rfl
  | cons r' rs ih =>
    change Function.update (fun r₁ => (pairMatProgram L f rs).run x r₁) r'
      ((pairRowProgram L (f r') (List.finRange W)).run x) r c = _
    by_cases h : r = r'
    · subst h
      rw [Function.update_self, pairRowProgram_run]
      simp
    · rw [Function.update_of_ne h, ih]
      simp [h]

end Arith

/-- Bounds on a list of values with one common denominator add up. -/
theorem pairBound_list_sum (l : List L.K) (D N : ℕ) (hD : 0 < D) (h : ∀ x ∈ l, (VP L).CoordinateBound D N x) :
    (VP L).CoordinateBound D (l.length * N) l.sum := by
  induction l with
  | nil => exact (VP L).coordinateBound_zero D _ hD
  | cons x l ih =>
    have hs := (h x (by simp)).add_same_denominator (VP L) (ih fun y hy => h y (by simp [hy]))
    have heq : N + l.length * N = (x :: l).length * N := by
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [List.sum_cons, ← heq]
    exact hs

/-- A sum of values with a common coordinate bound has the bound scaled by the number of terms. -/
theorem pairBound_map_sum {ι : Type} (l : List ι) (f : ι → L.K) (D N : ℕ) (hD : 0 < D)
    (h : ∀ a ∈ l, (VP L).CoordinateBound D N (f a)) : (VP L).CoordinateBound D (l.length * N) (l.map f).sum := by
  have hs := pairBound_list_sum (l.map f) D N hD fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha
  rwa [List.length_map] at hs

/-! ## The stack of padded pairing matrices -/

namespace TreeAlphabet

variable {S : SiteAlphabet} (T : TreeAlphabet L S)

/-- The width of the padded pairing matrices: the largest edge dimension. -/
def pairWidth : ℕ := Finset.univ.sup T.edgeDim

/-- Every edge dimension is at most the pair width. -/
theorem edgeDim_le_pairWidth (e : Fin T.edges) : T.edgeDim e ≤ T.pairWidth :=
  Finset.le_sup (f := T.edgeDim) (Finset.mem_univ e)

end TreeAlphabet

section Generic

variable {S : SiteAlphabet} (T : TreeAlphabet L S) (conj : L.K →+* L.K)

/-- A pairing matrix padded to the width. -/
abbrev PairMat := Matrix (Fin T.pairWidth) (Fin T.pairWidth) L.K

/-- The encoding of a padded pairing matrix, by rows. -/
abbrev pairMatBits : BitEncoding (PairMat T) := squareMatrixBits (VP L) T.pairWidth

/-- The encoding of a stack of padded pairing matrices. -/
abbrev pairStackBits : BitEncoding (List (PairMat T)) := listBitEncoding (pairMatBits T)

/-- The encoding of a pair of node types. -/
abbrev pairTokenBits : BitEncoding (Fin T.nodes × Fin T.nodes) :=
  prodBitEncoding (finBitEncoding T.nodes) (finBitEncoding T.nodes)

/-- The entry `(a, b)` of the stack entry `m`, zero past the end of the stack. -/
def pairStackEntry (m : ℕ) (a b : Fin T.pairWidth) :
    Program (List (PairMat T)) L.K (pairStackBits T) (pairValBits L) :=
  (finitePiGet (fun _ : Fin T.pairWidth => pairValBits L) b).comp
    ((finitePiGet (fun _ : Fin T.pairWidth => squareRowBits (VP L) T.pairWidth) a).comp
      ((selectFramedListGetD (pairMatBits T) 0).comp
        ((constant (pairStackBits T) natBitEncoding m).fanout (Program.identity (pairStackBits T)))))

/-- The stack entry program reads entry `(a, b)` of the matrix at depth `m`. -/
@[simp] theorem pairStackEntry_run (m : ℕ) (a b : Fin T.pairWidth) (st : List (PairMat T)) :
    (pairStackEntry T m a b).run st = (st[m]?.getD 0) a b := rfl

/-- **The pairing coordinate of a pair of nodes as a program on the stack** (`pairCoordinates`), the children read
from the stack entries `m, m + 1, …`. -/
def pairCoordProgram (k k' : Fin T.nodes) (i j : ℕ) :
    List ℕ → List ℕ → List (Fin S.types ⊕ Fin T.edges) → ℕ →
      Program (List (PairMat T)) L.K (pairStackBits T) (pairValBits L)
  | pre, pre', [], _ => constant (pairStackBits T) (pairValBits L) (conj (T.coeff k' j pre') * T.coeff k i pre)
  | pre, pre', .inl a :: outs, m =>
      pairSumProgram L ((List.range (S.spin a)).map fun c : ℕ =>
        pairCoordProgram k k' i j (pre ++ [c]) (pre' ++ [c]) outs m)
  | pre, pre', .inr e :: outs, m =>
      pairSumProgram L ((List.finRange (T.edgeDim e)).map fun j₁ : Fin (T.edgeDim e) =>
        pairSumProgram L ((List.finRange (T.edgeDim e)).map fun j₂ : Fin (T.edgeDim e) =>
          pairMulProgram L
            (pairStackEntry T m (Fin.castLE (T.edgeDim_le_pairWidth e) j₁)
              (Fin.castLE (T.edgeDim_le_pairWidth e) j₂))
            (pairCoordProgram k k' i j (pre ++ [j₁.val]) (pre' ++ [j₂.val]) outs (m + 1))))

/-- A padded matrix codes a pairing value when they agree below the width. -/
def PairCodes (M : PairMat T) (v : PairValue L S T.edges) : Prop :=
  ∀ a b : Fin T.pairWidth, M a b = v.2.2 a b

/-- The sum of a mapped range list as a finite sum. -/
theorem sum_range_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ c ∈ Finset.range n, f c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- If dropping `m` elements gives `x :: r`, then position `m` is `x` and dropping `m + 1` gives
    `r`. -/
theorem drop_eq_cons_getElem? {α : Type} {l r : List α} {m : ℕ} {x : α} (h : l.drop m = x :: r) :
    l[m]? = some x ∧ l.drop (m + 1) = r := by
  refine ⟨?_, ?_⟩
  · have h0 : (l.drop m)[0]? = some x := by rw [h]; rfl
    rw [List.getElem?_drop] at h0
    simpa using h0
  · rw [← List.tail_drop, h]
    rfl

/-- **The program computes the pairing coordinate** when the stack entries read code the children. -/
theorem pairCoordProgram_run (k k' : Fin T.nodes) (i j : ℕ) :
    ∀ (outs : List (Fin S.types ⊕ Fin T.edges)) (pre pre' : List ℕ) (m : ℕ) (st : List (PairMat T))
      (Ps : List (PairValue L S T.edges)),
      List.Forall₂ (PairCodes T) ((st.drop m).take (outs.filter Sum.isRight).length) Ps →
      (pairCoordProgram T conj k k' i j pre pre' outs m).run st = pairCoordinates T conj k k' i j pre pre' outs Ps
  | [], _, _, _, _, _, _ => rfl
  | .inl a :: outs, pre, pre', m, st, Ps, h => by
    have h' : List.Forall₂ (PairCodes T) ((st.drop m).take (outs.filter Sum.isRight).length) Ps := by
      simpa [List.filter_cons] using h
    simp only [pairCoordProgram, pairSumProgram_run, List.map_map, Function.comp_def, pairCoordinates]
    rw [← sum_range_list]
    congr 1
    exact List.map_congr_left fun c _ => pairCoordProgram_run k k' i j outs (pre ++ [c]) (pre' ++ [c]) m st Ps h'
  | .inr e :: outs, pre, pre', m, st, Ps, h => by
    have hlen : ((Sum.inr e :: outs).filter Sum.isRight).length = (outs.filter Sum.isRight).length + 1 := by
      simp [List.filter_cons]
    rw [hlen] at h
    simp only [pairCoordProgram, pairSumProgram_run, List.map_map, Function.comp_def, pairMulProgram_run,
      pairStackEntry_run]
    rcases hd : st.drop m with _ | ⟨M, r⟩
    · rw [hd] at h
      have hPs : Ps = [] := by simpa using h.length_eq.symm
      subst hPs
      have hm : st[m]? = none := by
        rw [List.getElem?_eq_none_iff]
        exact List.drop_eq_nil_iff.mp hd
      simp [hm, pairCoordinates]
    · rw [hd, List.take_succ_cons] at h
      cases Ps with
      | nil => cases h
      | cons child rest =>
        obtain ⟨hM, hrest⟩ := List.forall₂_cons.mp h
        obtain ⟨hm, hdrop⟩ := drop_eq_cons_getElem? hd
        simp only [pairCoordinates, Fin.sum_univ_def, hm, Option.getD_some]
        congr 1
        refine List.map_congr_left fun j₁ _ => ?_
        congr 1
        refine List.map_congr_left fun j₂ _ => ?_
        rw [hM, Fin.val_castLE, Fin.val_castLE]
        congr 1
        apply pairCoordProgram_run k k' i j outs _ _ (m + 1) st rest
        rwa [hdrop]

/-- **The padded matrix of a pair of nodes**, from the stack. -/
def pairNodeMatProgram (k k' : Fin T.nodes) :
    Program (List (PairMat T)) (PairMat T) (pairStackBits T) (pairMatBits T) :=
  pairMatProgram L (fun a b => pairCoordProgram T conj k k' a.val b.val [] [] (T.outputs k) 0)
    (List.finRange T.pairWidth)

/-- The node matrix program computes the pair coordinates of the node pair. -/
theorem pairNodeMatProgram_run (k k' : Fin T.nodes) (st : List (PairMat T)) (a b : Fin T.pairWidth) :
    (pairNodeMatProgram T conj k k').run st a b =
      (pairCoordProgram T conj k k' a.val b.val [] [] (T.outputs k) 0).run st := by
  rw [pairNodeMatProgram, pairMatProgram_run]
  simp

/-- **One step for a pair of nodes**: the padded matrix of the pair replaces the entries of its children. -/
def pairNodeStackProgram (k k' : Fin T.nodes) :
    Program (List (PairMat T)) (List (PairMat T)) (pairStackBits T) (pairStackBits T) :=
  (consFramedList (pairMatBits T)).comp
    ((pairNodeMatProgram T conj k k').fanout (dropPrefixFramedList (pairMatBits T) (childCount T k)))

/-- The node stack program replaces the children of a node pair by its matrix. -/
theorem pairNodeStackProgram_run (k k' : Fin T.nodes) (st : List (PairMat T)) :
    (pairNodeStackProgram T conj k k').run st =
      (pairNodeMatProgram T conj k k').run st :: st.drop (childCount T k) := by
  simp [pairNodeStackProgram]

/-- **The stack client**: the step of the pair of node types read. -/
def pairClient : Program (List (PairMat T) × (Fin T.nodes × Fin T.nodes)) (List (PairMat T))
    (prodBitEncoding (pairStackBits T) (pairTokenBits T)) (pairStackBits T) :=
  (selectFiniteProgram (pairTokenBits T) (pairStackBits T) (pairStackBits T)
      (fun kk => pairNodeStackProgram T conj kk.1 kk.2) []).comp
    ((projectSecond (pairStackBits T) (pairTokenBits T)).fanout (projectFirst (pairStackBits T) (pairTokenBits T)))

/-- The client program runs the node stack program of the token. -/
theorem pairClient_run (st : List (PairMat T)) (kk : Fin T.nodes × Fin T.nodes) :
    (pairClient T conj).run (st, kk) = (pairNodeStackProgram T conj kk.1 kk.2).run st := by
  simp [pairClient]

/-! ## The coded stack follows the stack evaluation -/

/-- The client program follows the pairing step on coded stacks. -/
theorem pairStep_codes (st st₁ : List (PairValue L S T.edges)) (cst : List (PairMat T))
    (kk : Fin T.nodes × Fin T.nodes) (hc : List.Forall₂ (PairCodes T) cst st)
    (h : pairStep T conj (some st) kk = some st₁) :
    List.Forall₂ (PairCodes T) ((pairClient T conj).run (cst, kk)) st₁ := by
  simp only [pairStep, Option.bind_some] at h
  split_ifs at h with hcond
  · cases h
    rw [pairClient_run, pairNodeStackProgram_run]
    refine List.Forall₂.cons (fun a b => ?_) (List.forall₂_drop _ hc)
    rw [pairNodeMatProgram_run]
    apply pairCoordProgram_run
    simpa [childCount] using List.forall₂_take (childCount T kk.1) hc

/-- A failed pairing stays failed. -/
theorem foldl_pairStep_none (tokens : List (Fin T.nodes × Fin T.nodes)) :
    tokens.foldl (pairStep T conj) none = none := by
  induction tokens with
  | nil => rfl
  | cons kk tokens ih => simpa [List.foldl_cons, pairStep] using ih

/-- After a list of tokens, the coded stack of the client program codes the stack of the pairing. -/
theorem stateAfter_codes (tokens : List (Fin T.nodes × Fin T.nodes)) :
    ∀ (st st' : List (PairValue L S T.edges)) (cst : List (PairMat T)), List.Forall₂ (PairCodes T) cst st →
      tokens.foldl (pairStep T conj) (some st) = some st' →
      List.Forall₂ (PairCodes T) (stateAfter (pairClient T conj).run cst tokens) st' := by
  induction tokens with
  | nil =>
    intro st st' cst hc h
    cases h
    exact hc
  | cons kk tokens ih =>
    intro st st' cst hc h
    rw [List.foldl_cons] at h
    cases h₁ : pairStep T conj (some st) kk with
    | none =>
      rw [h₁, foldl_pairStep_none] at h
      cases h
    | some st₁ =>
      rw [h₁] at h
      exact ih st₁ st' _ (pairStep_codes T conj st st₁ cst kk hc h₁) h

/-! ## Heights of the stack entries -/

section Heights

open scoped Classical

/-- The fixed constants of the pairing coordinate of a pair of nodes. -/
def pairCoordConsts (k k' : Fin T.nodes) (i j : ℕ) :
    List ℕ → List ℕ → List (Fin S.types ⊕ Fin T.edges) → Finset L.K
  | pre, pre', [] => {conj (T.coeff k' j pre') * T.coeff k i pre}
  | pre, pre', .inl a :: outs =>
      (Finset.range (S.spin a)).biUnion fun c => pairCoordConsts k k' i j (pre ++ [c]) (pre' ++ [c]) outs
  | pre, pre', .inr e :: outs =>
      (Finset.univ : Finset (Fin (T.edgeDim e) × Fin (T.edgeDim e))).biUnion fun jj =>
        pairCoordConsts k k' i j (pre ++ [jj.1.val]) (pre' ++ [jj.2.val]) outs

/-- All the fixed constants of the contractions. -/
def pairConsts : Finset L.K :=
  (Finset.univ : Finset (Fin T.nodes × Fin T.nodes × Fin T.pairWidth × Fin T.pairWidth)).biUnion fun q =>
    pairCoordConsts T conj q.1 q.2.1 q.2.2.1.val q.2.2.2.val [] [] (T.outputs q.1)

/-- The rational coordinates of the fixed constants. -/
def pairConstCoords : Finset ℚ :=
  (pairConsts T conj).biUnion fun x => Finset.univ.image fun r : Fin (VP L).dimension => (VP L).coordinates x r

/-- The base of the denominators. -/
def pairDen : ℕ := commonDenominator (VP L).structureValues * commonDenominator (pairConstCoords T conj)

/-- The base of the numerator bounds. -/
def pairNum : ℕ :=
  pairDen T conj + commonNumeratorBound (pairConstCoords T conj) * commonDenominator (VP L).structureValues +
    Finset.univ.sup S.spin * pairDen T conj +
    T.pairWidth * T.pairWidth * ((VP L).dimension * (VP L).dimension * commonNumeratorBound (VP L).structureValues) *
      commonDenominator (pairConstCoords T conj)

/-- The pairing denominator is positive. -/
theorem pairDen_pos : 0 < pairDen T conj :=
  Nat.mul_pos (commonDenominator_pos _) (commonDenominator_pos _)

/-- The pairing denominator is at most the pairing numerator. -/
theorem pairDen_le_pairNum : pairDen T conj ≤ pairNum T conj := by
  unfold pairNum
  omega

/-- A stack entry has height `h`: its coordinates have denominator `D^h` and numerators at most `B^h`. -/
def PairHeight (M : PairMat T) (h : ℕ) : Prop :=
  ∀ a b, (VP L).CoordinateBound (pairDen T conj ^ h) (pairNum T conj ^ h) (M a b)

/-- Every pairing constant has coordinate bound given by the first powers of the denominator and
    numerator. -/
theorem pairConst_bound (x : L.K) (hx : x ∈ pairConsts T conj) :
    (VP L).CoordinateBound (pairDen T conj ^ 1) (pairNum T conj ^ 1) x := by
  have hbound : (VP L).CoordinateBound (commonDenominator (pairConstCoords T conj))
      (commonNumeratorBound (pairConstCoords T conj)) x := by
    refine ⟨commonDenominator_pos _, fun r => ?_⟩
    have hmem : (VP L).coordinates x r ∈ pairConstCoords T conj :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
    exact ⟨commonNumerator (pairConstCoords T conj) ((VP L).coordinates x r),
      (commonNumerator_eq _ hmem).symm, commonNumerator_natAbs_le _ hmem⟩
  have hs := hbound.scale_denominator (VP L) (commonDenominator (VP L).structureValues) (commonDenominator_pos _)
  rw [pow_one, pow_one, pairDen, Nat.mul_comm (commonDenominator (VP L).structureValues)]
  refine hs.mono_numerator (VP L) ?_
  unfold pairNum
  omega

/-- Every stack entry is bounded by the powers of the denominator and numerator at its height. -/
theorem pairStackEntry_height (st : List (PairMat T)) (hs : List ℕ) (hst : List.Forall₂ (PairHeight T conj) st hs)
    (m : ℕ) (a b : Fin T.pairWidth) :
    (VP L).CoordinateBound (pairDen T conj ^ hs.getD m 0) (pairNum T conj ^ hs.getD m 0)
      ((st[m]?.getD 0) a b) := by
  induction hst generalizing m with
  | nil => exact (VP L).coordinateBound_zero _ _ (pow_pos (pairDen_pos T conj) _)
  | cons hM _ ih =>
    cases m with
    | zero => exact hM a b
    | succ m => simpa using ih m

/-- The sum of `n + 1` entries from position `m` is the entry at `m` plus the sum of the next `n`. -/
theorem sum_take_succ_drop (hs : List ℕ) (m n : ℕ) :
    ((hs.drop m).take (n + 1)).sum = hs.getD m 0 + ((hs.drop (m + 1)).take n).sum := by
  rcases hd : hs.drop m with _ | ⟨h, r⟩
  · have hle : hs.length ≤ m := List.drop_eq_nil_iff.mp hd
    have h2 : hs.drop (m + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [h2]
    simp [List.getElem?_eq_none_iff.mpr hle]
  · obtain ⟨hm, h2⟩ := drop_eq_cons_getElem? hd
    rw [h2, List.take_succ_cons, List.sum_cons, List.getD_eq_getElem?_getD, hm]
    rfl

/-- **The height of a pairing coordinate**: one more than the number of outputs plus the heights of the children. -/
theorem pairCoordProgram_height (k k' : Fin T.nodes) (i j : ℕ) (st : List (PairMat T)) (hs : List ℕ)
    (hst : List.Forall₂ (PairHeight T conj) st hs) :
    ∀ (outs : List (Fin S.types ⊕ Fin T.edges)) (pre pre' : List ℕ) (m : ℕ),
      pairCoordConsts T conj k k' i j pre pre' outs ⊆ pairConsts T conj →
      (VP L).CoordinateBound
        (pairDen T conj ^ (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum))
        (pairNum T conj ^ (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum))
        ((pairCoordProgram T conj k k' i j pre pre' outs m).run st)
  | [], pre, pre', m, hsub => by
    have hx : conj (T.coeff k' j pre') * T.coeff k i pre ∈ pairConsts T conj :=
      hsub (by simp [pairCoordConsts])
    have hexp : 1 + ([] : List (Fin S.types ⊕ Fin T.edges)).length +
        ((hs.drop m).take (([] : List (Fin S.types ⊕ Fin T.edges)).filter Sum.isRight).length).sum = 1 := by
      simp
    rw [hexp]
    exact pairConst_bound T conj _ hx
  | .inl a :: outs, pre, pre', m, hsub => by
    have hfil : (Sum.inl a :: outs).filter Sum.isRight = outs.filter Sum.isRight := by simp
    rw [hfil]
    have hexp : 1 + (Sum.inl a :: outs).length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum =
        (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum) + 1 := by
      rw [List.length_cons]; omega
    rw [hexp]
    have hterm : ∀ x ∈ (List.range (S.spin a)).map (fun c => (pairCoordProgram T conj k k' i j (pre ++ [c])
        (pre' ++ [c]) outs m).run st), (VP L).CoordinateBound
          (pairDen T conj ^ (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum))
          (pairNum T conj ^ (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum)) x := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      refine pairCoordProgram_height k k' i j st hs hst outs (pre ++ [c]) (pre' ++ [c]) m (fun y hy => hsub ?_)
      simp only [pairCoordConsts, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨c, List.mem_range.mp hc, hy⟩
    have hsum := pairBound_list_sum _ _ _ (pow_pos (pairDen_pos T conj) _) hterm
    rw [List.length_map, List.length_range] at hsum
    have hscaled := hsum.scale_denominator (VP L) (pairDen T conj) (pairDen_pos T conj)
    simp only [pairCoordProgram, pairSumProgram_run, List.map_map, Function.comp_def]
    rw [pow_succ, pow_succ]
    refine hscaled.mono_numerator (VP L) ?_
    have hspin : S.spin a * pairDen T conj ≤ pairNum T conj := by
      have h1 : S.spin a ≤ Finset.univ.sup S.spin := Finset.le_sup (f := S.spin) (Finset.mem_univ a)
      have h2 := Nat.mul_le_mul_right (pairDen T conj) h1
      unfold pairNum
      omega
    calc S.spin a * pairNum T conj ^ (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum) *
          pairDen T conj =
        pairNum T conj ^ (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum) *
          (S.spin a * pairDen T conj) := by ring
      _ ≤ pairNum T conj ^ (1 + outs.length + ((hs.drop m).take (outs.filter Sum.isRight).length).sum) *
          pairNum T conj := Nat.mul_le_mul_left _ hspin
  | .inr e :: outs, pre, pre', m, hsub => by
    have hfil : ((Sum.inr e :: outs).filter Sum.isRight).length = (outs.filter Sum.isRight).length + 1 := by
      simp [List.filter_cons]
    rw [hfil, sum_take_succ_drop]
    generalize hh : hs.getD m 0 = h
    generalize hH : 1 + outs.length + ((hs.drop (m + 1)).take (outs.filter Sum.isRight).length).sum = H
    have hexp : 1 + (Sum.inr e :: outs).length +
        (h + ((hs.drop (m + 1)).take (outs.filter Sum.isRight).length).sum) = H + h + 1 := by
      rw [List.length_cons]; omega
    rw [hexp]
    have hterm : ∀ (j₁ j₂ : Fin (T.edgeDim e)), (VP L).CoordinateBound
        (pairDen T conj ^ h * pairDen T conj ^ H * commonDenominator (VP L).structureValues)
        ((VP L).dimension * (VP L).dimension * pairNum T conj ^ h * pairNum T conj ^ H *
          commonNumeratorBound (VP L).structureValues)
        ((st[m]?.getD 0) (Fin.castLE (T.edgeDim_le_pairWidth e) j₁) (Fin.castLE (T.edgeDim_le_pairWidth e) j₂) *
          (pairCoordProgram T conj k k' i j (pre ++ [j₁.val]) (pre' ++ [j₂.val]) outs (m + 1)).run st) := by
      intro j₁ j₂
      have hsub' : pairCoordConsts T conj k k' i j (pre ++ [j₁.val]) (pre' ++ [j₂.val]) outs ⊆
          pairConsts T conj := by
        intro y hy
        apply hsub
        simp only [pairCoordConsts, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨(j₁, j₂), hy⟩
      have hchild := pairStackEntry_height T conj st hs hst m (Fin.castLE (T.edgeDim_le_pairWidth e) j₁)
        (Fin.castLE (T.edgeDim_le_pairWidth e) j₂)
      have hrest := pairCoordProgram_height k k' i j st hs hst outs (pre ++ [j₁.val]) (pre' ++ [j₂.val]) (m + 1)
        hsub'
      rw [hh] at hchild
      rw [hH] at hrest
      exact hchild.mul (VP L) hrest
    have hpos : 0 < pairDen T conj ^ h * pairDen T conj ^ H * commonDenominator (VP L).structureValues :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (pairDen_pos T conj) h) (pow_pos (pairDen_pos T conj) H))
        (commonDenominator_pos _)
    have hinner : ∀ j₁ : Fin (T.edgeDim e), (VP L).CoordinateBound
        (pairDen T conj ^ h * pairDen T conj ^ H * commonDenominator (VP L).structureValues)
        (T.edgeDim e * ((VP L).dimension * (VP L).dimension * pairNum T conj ^ h * pairNum T conj ^ H *
          commonNumeratorBound (VP L).structureValues))
        (((List.finRange (T.edgeDim e)).map fun j₂ => (st[m]?.getD 0) (Fin.castLE (T.edgeDim_le_pairWidth e) j₁)
            (Fin.castLE (T.edgeDim_le_pairWidth e) j₂) *
          (pairCoordProgram T conj k k' i j (pre ++ [j₁.val]) (pre' ++ [j₂.val]) outs (m + 1)).run st).sum) := by
      intro j₁
      have hl := pairBound_map_sum (List.finRange (T.edgeDim e)) _ _ _ hpos fun j₂ _ => hterm j₁ j₂
      rwa [List.length_finRange] at hl
    have hsum := pairBound_map_sum (List.finRange (T.edgeDim e)) _ _ _ hpos fun j₁ _ => hinner j₁
    rw [List.length_finRange] at hsum
    have hscaled := hsum.scale_denominator (VP L) (commonDenominator (pairConstCoords T conj))
      (commonDenominator_pos _)
    simp only [pairCoordProgram, pairSumProgram_run, List.map_map, Function.comp_def, pairMulProgram_run,
      pairStackEntry_run]
    have hden : pairDen T conj ^ h * pairDen T conj ^ H * commonDenominator (VP L).structureValues *
        commonDenominator (pairConstCoords T conj) = pairDen T conj ^ (H + h + 1) := by
      rw [pow_succ, pow_add]
      unfold pairDen
      ring
    rw [← hden]
    refine hscaled.mono_numerator (VP L) ?_
    have hEW : T.edgeDim e ≤ T.pairWidth := T.edgeDim_le_pairWidth e
    have hcoef : T.edgeDim e * T.edgeDim e * ((VP L).dimension * (VP L).dimension *
        commonNumeratorBound (VP L).structureValues) * commonDenominator (pairConstCoords T conj) ≤
        pairNum T conj := by
      have h1 : T.edgeDim e * T.edgeDim e * ((VP L).dimension * (VP L).dimension *
          commonNumeratorBound (VP L).structureValues) * commonDenominator (pairConstCoords T conj) ≤
          T.pairWidth * T.pairWidth * ((VP L).dimension * (VP L).dimension *
            commonNumeratorBound (VP L).structureValues) * commonDenominator (pairConstCoords T conj) := by
        gcongr
      unfold pairNum
      omega
    calc T.edgeDim e * (T.edgeDim e * ((VP L).dimension * (VP L).dimension * pairNum T conj ^ h *
            pairNum T conj ^ H * commonNumeratorBound (VP L).structureValues)) *
          commonDenominator (pairConstCoords T conj) =
          (T.edgeDim e * T.edgeDim e * ((VP L).dimension * (VP L).dimension *
            commonNumeratorBound (VP L).structureValues) * commonDenominator (pairConstCoords T conj)) *
            (pairNum T conj ^ H * pairNum T conj ^ h) := by ring
      _ ≤ pairNum T conj * (pairNum T conj ^ H * pairNum T conj ^ h) := Nat.mul_le_mul_right _ hcoef
      _ = pairNum T conj ^ (H + h + 1) := by rw [pow_succ, pow_add]; ring

/-- The growth of the sum of the heights in one step. -/
def pairGrowth : ℕ := 1 + Finset.univ.sup fun k : Fin T.nodes => (T.outputs k).length

/-- The heights of the stack after a node step: the new entry has height one plus the output count
    plus the children's heights. -/
theorem pairNodeStack_heights (k k' : Fin T.nodes) (st : List (PairMat T)) (hs : List ℕ)
    (hst : List.Forall₂ (PairHeight T conj) st hs) :
    List.Forall₂ (PairHeight T conj) ((pairNodeStackProgram T conj k k').run st)
      ((1 + (T.outputs k).length + (hs.take (childCount T k)).sum) :: hs.drop (childCount T k)) := by
  rw [pairNodeStackProgram_run]
  refine List.Forall₂.cons (fun a b => ?_) (List.forall₂_drop _ hst)
  rw [pairNodeMatProgram_run]
  have hsub : pairCoordConsts T conj k k' a.val b.val [] [] (T.outputs k) ⊆ pairConsts T conj := fun x hx =>
    Finset.mem_biUnion.mpr ⟨(k, k', a, b), Finset.mem_univ _, hx⟩
  simpa [childCount] using pairCoordProgram_height T conj k k' a.val b.val st hs hst (T.outputs k) [] [] 0 hsub

/-- **The heights along the stack evaluation**: their sum grows by at most `pairGrowth` in each step. -/
theorem stateAfter_heights (tokens : List (Fin T.nodes × Fin T.nodes)) :
    ∀ (st : List (PairMat T)) (hs : List ℕ), List.Forall₂ (PairHeight T conj) st hs →
      ∃ hs', List.Forall₂ (PairHeight T conj) (stateAfter (pairClient T conj).run st tokens) hs' ∧
        hs'.sum ≤ hs.sum + pairGrowth T * tokens.length ∧
        (stateAfter (pairClient T conj).run st tokens).length ≤ st.length + tokens.length := by
  induction tokens with
  | nil =>
    intro st hs hst
    exact ⟨hs, hst, by simp, by simp [stateAfter]⟩
  | cons kk tokens ih =>
    intro st hs hst
    have hstep := pairNodeStack_heights T conj kk.1 kk.2 st hs hst
    rw [← pairClient_run] at hstep
    obtain ⟨hs', h1, h2, h3⟩ := ih _ _ hstep
    refine ⟨hs', h1, ?_, ?_⟩
    · have hout : (T.outputs kk.1).length ≤ Finset.univ.sup fun k : Fin T.nodes => (T.outputs k).length :=
        Finset.le_sup (f := fun k : Fin T.nodes => (T.outputs k).length) (Finset.mem_univ kk.1)
      have hsum : ((1 + (T.outputs kk.1).length + (hs.take (childCount T kk.1)).sum) ::
          hs.drop (childCount T kk.1)).sum = 1 + (T.outputs kk.1).length + hs.sum := by
        rw [List.sum_cons, ← List.sum_take_add_sum_drop hs (childCount T kk.1)]
        ring
      rw [hsum] at h2
      calc hs'.sum ≤ 1 + (T.outputs kk.1).length + hs.sum + pairGrowth T * tokens.length := h2
        _ ≤ hs.sum + pairGrowth T * (kk :: tokens).length := by
          rw [List.length_cons, Nat.mul_succ]
          unfold pairGrowth at *
          omega
    · have hlen : ((pairClient T conj).run (st, kk)).length ≤ st.length + 1 := by
        rw [pairClient_run, pairNodeStackProgram_run, List.length_cons, List.length_drop]
        omega
      change (stateAfter (pairClient T conj).run ((pairClient T conj).run (st, kk)) tokens).length ≤ _
      rw [List.length_cons]
      omega

/-- A coordinate bound at height `h` holds at every larger height. -/
theorem pairHeight_raise {x : L.K} {h H : ℕ}
    (hx : (VP L).CoordinateBound (pairDen T conj ^ h) (pairNum T conj ^ h) x) (hle : h ≤ H) :
    (VP L).CoordinateBound (pairDen T conj ^ H) (pairNum T conj ^ H) x := by
  have hs := hx.scale_denominator (VP L) (pairDen T conj ^ (H - h)) (pow_pos (pairDen_pos T conj) _)
  rw [← pow_add, Nat.add_sub_cancel' hle] at hs
  refine hs.mono_numerator (VP L) ?_
  calc pairNum T conj ^ h * pairDen T conj ^ (H - h) ≤ pairNum T conj ^ h * pairNum T conj ^ (H - h) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pairDen_le_pairNum T conj) _)
    _ = pairNum T conj ^ H := by rw [← pow_add, Nat.add_sub_cancel' hle]

/-- The constant of the bit size of one coordinate, per step. -/
def pairC0 : ℕ := pairGrowth T * (Nat.size (pairNum T conj) + Nat.size (pairDen T conj)) + 3

/-- The constant of the bit size of one entry, per step. -/
def pairC1 : ℕ := 2 * ((VP L).dimension * (3 * pairC0 T conj + 4) + 1)

/-- The constant of the bit size of one padded matrix, per step. -/
def pairC2 : ℕ := 2 * (T.pairWidth * (2 * (T.pairWidth * (pairC1 T conj + 1) + 1) + 1) + 1)

/-- The constant of the quadratic size bound of the stacks. -/
def pairCoef : ℕ := 2 * (pairC2 T conj + 2)

/-- **Every prefix stack has quadratic size in the source.** -/
theorem pair_prefix_bound (tokens consumed remaining : List (Fin T.nodes × Fin T.nodes))
    (hsplit : tokens = consumed ++ remaining) :
    (pairStackBits T).size (stateAfter (pairClient T conj).run [] consumed) ≤
      pairCoef T conj * ((listBitEncoding (pairTokenBits T)).size tokens + 1) ^ 2 := by
  obtain ⟨hs, hst, hsum, hlen⟩ := stateAfter_heights T conj consumed [] [] List.Forall₂.nil
  simp only [List.sum_nil, List.length_nil, Nat.zero_add] at hsum hlen
  generalize hu : (listBitEncoding (pairTokenBits T)).size tokens + 1 = u
  have hsu : consumed.length ≤ u := by
    have h1 : consumed.length ≤ tokens.length := by rw [hsplit, List.length_append]; omega
    have h2 := length_le_listBitEncodingSize (pairTokenBits T) tokens
    omega
  have hu1 : 1 ≤ u := by omega
  -- every entry of every matrix of the stack has height `pairGrowth T * consumed.length`
  have hmem : ∀ M ∈ stateAfter (pairClient T conj).run [] consumed, ∀ a b,
      (VP L).CoordinateBound (pairDen T conj ^ (pairGrowth T * consumed.length))
        (pairNum T conj ^ (pairGrowth T * consumed.length)) (M a b) := by
    have key : ∀ (l : List (PairMat T)) (hl : List ℕ), List.Forall₂ (PairHeight T conj) l hl →
        ∀ M ∈ l, ∃ h ∈ hl, PairHeight T conj M h := by
      intro l hl hrel
      induction hrel with
      | nil => intro M hM; simp at hM
      | cons hM' _ ih =>
        intro M hM
        rcases List.mem_cons.mp hM with rfl | hM
        · exact ⟨_, List.mem_cons_self, hM'⟩
        · obtain ⟨h, hh, hMh⟩ := ih M hM
          exact ⟨h, List.mem_cons_of_mem _ hh, hMh⟩
    intro M hM a b
    obtain ⟨h, hh, hMh⟩ := key _ hs hst M hM
    exact pairHeight_raise T conj (hMh a b) ((List.le_sum_of_mem hh).trans hsum)
  -- the bit size of one entry
  have hentry : ∀ M ∈ stateAfter (pairClient T conj).run [] consumed, ∀ a b,
      (VP L).bitEncoding.size (M a b) ≤ pairC1 T conj * u := by
    intro M hM a b
    have hf := (VP L).fieldSize_le_of_coordinateBound (hmem M hM a b)
    have hB := natSize_pow_le (pairNum T conj) (pairGrowth T * consumed.length)
    have hD := natSize_pow_le (pairDen T conj) (pairGrowth T * consumed.length)
    have hy : Nat.size (pairNum T conj ^ (pairGrowth T * consumed.length)) +
        Nat.size (pairDen T conj ^ (pairGrowth T * consumed.length)) + 1 ≤ pairC0 T conj * u := by
      have h1 : pairGrowth T * consumed.length * Nat.size (pairNum T conj) + 1 +
          (pairGrowth T * consumed.length * Nat.size (pairDen T conj) + 1) + 1 =
          pairGrowth T * (Nat.size (pairNum T conj) + Nat.size (pairDen T conj)) * consumed.length + 3 := by ring
      have h2 := squareAffine_le_mul (pairGrowth T * (Nat.size (pairNum T conj) + Nat.size (pairDen T conj))) 3 1
        consumed.length u hu1 (by omega)
      have h3 : (pairGrowth T * (Nat.size (pairNum T conj) + Nat.size (pairDen T conj)) * 1 + 3) * u =
          pairC0 T conj * u := by rw [Nat.mul_one]; rfl
      omega
    have l1 := squareAffine_le_mul 3 4 (pairC0 T conj) _ u hu1 hy
    have l2 := squareAffine_le_mul (VP L).dimension 1 (3 * pairC0 T conj + 4) _ u hu1 l1
    have l3 := squareAffine_le_mul 2 0 ((VP L).dimension * (3 * pairC0 T conj + 4) + 1) _ u hu1 l2
    calc (VP L).bitEncoding.size (M a b) ≤ _ := hf
      _ ≤ _ := Nat.le_add_right _ 0
      _ ≤ _ := l3
      _ = pairC1 T conj * u := by rw [Nat.add_zero]; rfl
  -- the bit size of one padded matrix
  have hmat : ∀ M ∈ stateAfter (pairClient T conj).run [] consumed, (pairMatBits T).size M ≤ pairC2 T conj * u := by
    intro M hM
    have hm := squareMatrixBits_size_le_of_entryBound (VP L) T.pairWidth M (pairC1 T conj * u) (hentry M hM)
    have heq : T.pairWidth * (pairC1 T conj * u + 1) + 1 = T.pairWidth * (pairC1 T conj * u) + (T.pairWidth + 1) := by
      ring
    have l1 := squareAffine_le_mul T.pairWidth (T.pairWidth + 1) (pairC1 T conj) (pairC1 T conj * u) u hu1 le_rfl
    have l2 := squareAffine_le_mul 2 1 (T.pairWidth * pairC1 T conj + (T.pairWidth + 1)) _ u hu1 l1
    have l3 := squareAffine_le_mul T.pairWidth 1 (2 * (T.pairWidth * pairC1 T conj + (T.pairWidth + 1)) + 1) _ u
      hu1 l2
    have l4 := squareAffine_le_mul 2 0
      (T.pairWidth * (2 * (T.pairWidth * pairC1 T conj + (T.pairWidth + 1)) + 1) + 1) _ u hu1 l3
    calc (pairMatBits T).size M
        ≤ 2 * (T.pairWidth * (2 * (T.pairWidth * (pairC1 T conj * u + 1) + 1) + 1) + 1) := hm
      _ = 2 * (T.pairWidth * (2 * (T.pairWidth * (pairC1 T conj * u) + (T.pairWidth + 1)) + 1) + 1) := by
        rw [heq]
      _ ≤ _ := Nat.le_add_right _ 0
      _ ≤ _ := l4
      _ = pairC2 T conj * u := by unfold pairC2; ring
  have hlist := listBitEncoding_size_le (pairMatBits T) _ (pairC2 T conj * u) hmat
  have hl : (stateAfter (pairClient T conj).run [] consumed).length ≤ u := hlen.trans hsu
  have h1 : (stateAfter (pairClient T conj).run [] consumed).length * (pairC2 T conj * u + 1) ≤
      u * (pairC2 T conj * u + u) := Nat.mul_le_mul hl (by omega)
  have h2 : 1 ≤ u * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  calc (pairStackBits T).size (stateAfter (pairClient T conj).run [] consumed)
      ≤ 2 * ((stateAfter (pairClient T conj).run [] consumed).length * (pairC2 T conj * u + 1) + 1) := hlist
    _ ≤ 2 * (u * (pairC2 T conj * u + u) + u * u) := by omega
    _ = pairCoef T conj * u ^ 2 := by unfold pairCoef; ring

end Heights

/-- **The reading of the root pairing matrix**: `Σ_{i,j < dim R} reading i j` times its entries. -/
def pairReadProgram (reading : ℕ → ℕ → L.K) : Program (List (PairMat T)) L.K (pairStackBits T) (pairValBits L) :=
  pairSumProgram L ((List.finRange (T.edgeDim T.root)).map fun i : Fin (T.edgeDim T.root) =>
    pairSumProgram L ((List.finRange (T.edgeDim T.root)).map fun j : Fin (T.edgeDim T.root) =>
      pairMulProgram L (constant (pairStackBits T) (pairValBits L) (reading i j))
        (pairStackEntry T 0 (Fin.castLE (T.edgeDim_le_pairWidth T.root) i)
          (Fin.castLE (T.edgeDim_le_pairWidth T.root) j))))

/-- The reading program pairs the root matrix against the reading coefficients. -/
theorem pairReadProgram_run (reading : ℕ → ℕ → L.K) (st : List (PairMat T)) :
    (pairReadProgram T reading).run st = ∑ i : Fin (T.edgeDim T.root), ∑ j : Fin (T.edgeDim T.root),
      reading i j * (st[0]?.getD (0 : PairMat T)) (Fin.castLE (T.edgeDim_le_pairWidth T.root) i)
        (Fin.castLE (T.edgeDim_le_pairWidth T.root) j) := by
  simp only [pairReadProgram, pairSumProgram_run, List.map_map, Function.comp_def, pairMulProgram_run,
    pairStackEntry_run, Fin.sum_univ_def]
  rfl

end Generic

/-! ## The program on tree inputs -/

section Phys

variable {F : PhaseFrame} (T : TreeAlphabet L F.phys) (conj : L.K →+* L.K)

/-- **The tokens of a tree input**: the pairs of node types of the two preorders, read from the right. -/
def pairTokensProgram (m : ℕ) :
    Program (PhysTreeInput T m) (List (Fin T.nodes × Fin T.nodes)) (physTreeInputBits T m)
      (listBitEncoding (pairTokenBits T)) :=
  if h : 0 < T.nodes then
    (reverseFramedList (pairTokenBits T)).comp
      ((zipFramedListsWithDefault (finBitEncoding T.nodes) (finBitEncoding T.nodes) ⟨0, h⟩).comp
        ((projectFirst (listBitEncoding (finBitEncoding T.nodes))
            (prodBitEncoding (listBitEncoding (finBitEncoding T.nodes)) (rawProductPairBits F.sites m))).fanout
          ((projectFirst (listBitEncoding (finBitEncoding T.nodes)) (rawProductPairBits F.sites m)).comp
            (projectSecond (listBitEncoding (finBitEncoding T.nodes))
              (prodBitEncoding (listBitEncoding (finBitEncoding T.nodes)) (rawProductPairBits F.sites m))))))
  else constant (physTreeInputBits T m) (listBitEncoding (pairTokenBits T)) []

/-- The tokens program returns the reversed zip of the two preorders. -/
theorem pairTokensProgram_run (m : ℕ) (raw : PhysTreeInput T m) (hlen : raw.1.length = raw.2.1.length)
    (hne : raw.1 ≠ []) : (pairTokensProgram T m).run raw = (raw.1.zip raw.2.1).reverse := by
  have h : 0 < T.nodes := by
    obtain ⟨x, _⟩ := List.exists_mem_of_ne_nil raw.1 hne
    exact Fin.pos x
  unfold pairTokensProgram
  split_ifs
  change ((zipFramedListsWithDefault (finBitEncoding T.nodes) (finBitEncoding T.nodes) ⟨0, h⟩).run
    (raw.1, raw.2.1)).reverse = _
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hlen]

/-- **The pairing of two trees of the same shape as a program** (Lemmas 15.23 and 15.24): from the two trees in
preorder, `Σ_{i,j < dim R} reading i j` times the root entry of the stack evaluation of their pairing matrices. It
computes `physTreeCoefficient` on the valid pairs of two trees of one shape. -/
def treePairProgram (reading : ℕ → ℕ → L.K) (m : ℕ) :
    Program (PhysTreeInput T m) L.K (physTreeInputBits T m) L.toValueCodecPresentation.bitEncoding :=
  (pairReadProgram T reading).comp
    ((cappedRecordStackProgram (pairTokenBits T) (pairMatBits T) (pairClient T conj) (pairCoef T conj) 2).comp
      (pairTokensProgram T m))

/-- **On two well-typed trees of the same shape** the program returns `Σ_{i,j < dim R} reading i j` times the
pairing matrix of the two trees. -/
theorem treePairProgram_run_preorder (reading : ℕ → ℕ → L.K) (m : ℕ) (raw : PhysTreeInput T m)
    (t t' : PTree (Fin T.nodes)) (h1 : raw.1 = PTree.preorder t) (h2 : raw.2.1 = PTree.preorder t')
    (h : SameShape T t t') (ht : PWT T t) (ht' : PWT T t') :
    (treePairProgram T conj reading m).run raw = ∑ i : Fin (T.edgeDim T.root), ∑ j : Fin (T.edgeDim T.root),
      reading i j * (pairValue T conj t t').2.2 i j := by
  obtain ⟨hfold, hlen⟩ := fold_pair_preorder T conj [] t t' h ht ht'
  have hne : raw.1 ≠ [] := by
    rw [h1]
    cases t
    simp [PTree.preorder]
  have htok := pairTokensProgram_run T m raw (by rw [h1, h2]; exact hlen) hne
  rw [h1, h2] at htok
  have hcap := cappedRecordStackProgram_run_of_prefixBound (pairTokenBits T) (pairMatBits T) (pairClient T conj)
    (pairCoef T conj) 2 ((PTree.preorder t).zip (PTree.preorder t')).reverse
    (pair_prefix_bound T conj ((PTree.preorder t).zip (PTree.preorder t')).reverse)
  have hcodes := stateAfter_codes T conj ((PTree.preorder t).zip (PTree.preorder t')).reverse [] _ []
    List.Forall₂.nil hfold
  obtain ⟨M, l, hM, hl, hst⟩ := List.forall₂_cons_right_iff.mp hcodes
  have hl' : l = [] := List.forall₂_nil_right_iff.mp hl
  subst hl'
  unfold treePairProgram
  rw [Program.comp_run, Program.comp_run, htok, hcap, hst, pairReadProgram_run]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [List.getElem?_cons_zero, Option.getD_some, hM, Fin.val_castLE, Fin.val_castLE]

end Phys

end SymPlGH.Evaluation.Odd.Phase

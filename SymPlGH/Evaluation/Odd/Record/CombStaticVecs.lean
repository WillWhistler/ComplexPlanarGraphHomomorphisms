module

public import SymPlGH.Evaluation.Odd.Record.CombStaticKeys

/-!
# The vectors of the combs over words

See Section 14.

Along the comb of a word (`combTT`) the vectors of a node are the ambient vectors of a list of labels read on the
prefix (`vec_combTT`): at the empty leaf the unit, at the join with a letter the chain composite with the vector of the
position of the letter at the code of the entry of the label (`combCoeff`), the letter carrying all vectors of its
position (`letterTrack`, independent of the labels and of the position). The carried vectors `G ⊗ 1 · v` split at
every join by `trackScheme` (`VTrack.vSchemeSplits`). The vectors of the static data of a comb of words of length at
most `N` (`combVops`): those of the track below `N`, the ambient vectors of the labels at `N` (the first block of the
track, `take_vops_combTT`), none above, with the schemes `combVsch` (`combVsch_splits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-! ## Linearity of chain composites -/

/-- The chain on two words is homogeneous in its second argument `X₂`. -/
theorem chainOn_smul_right (A B : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K) (c : L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    chainOn A B X₁ (c • X₂) = c • chainOn A B X₁ X₂ := by
  unfold chainOn
  rw [chainComp_smul_right]
  rfl

/-- The chain with zero first argument `X₁` is zero. -/
theorem chainOn_zero_left (A B : List (Fin V.pieces))
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    chainOn A B (0 : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K) X₂ = 0 := by
  have h := chainComp_smul_left (R := R) (0 : L.K)
    (0 : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K) X₂
  rw [zero_smul, zero_smul] at h
  unfold chainOn
  rw [h]
  rfl

/-- The chain with zero second argument `X₂` is zero. -/
theorem chainOn_zero_right (A B : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K) :
    chainOn A B X₁ (0 : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) = 0 := by
  have h := chainOn_smul_right A B X₁ (0 : L.K)
    (0 : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
  rwa [zero_smul, zero_smul] at h

/-- The chain is additive over sums in its second argument `X₂`. -/
theorem chainOn_sum_right (A B : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K) {ι : Type} (s : Finset ι)
    (X₂ : ι → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    chainOn A B X₁ (∑ i ∈ s, X₂ i) = ∑ i ∈ s, chainOn A B X₁ (X₂ i) := by
  unfold chainOn
  rw [chainComp_sum_right]
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

variable (V)

/-! ## The track of a comb -/

/-- **The track of a letter as a right child**: all vectors of its position. -/
def letterTrack (b : Fin V.pieces) : V.VTrack (.leaf [b]) :=
  .leaf [b] (V.posDimU [b]) fun e q => if q = e then 1 else 0

variable (labs : List (List (ℕ × ℕ)))

/-- **The coefficients of the join of a prefix of length `n` with the letter `b`**: the vector `i` of the join is the
chain composite of the vector `i` of the prefix with the vector of the position of `b` at the code of the entry `n`
of the label `i`. -/
def combCoeff (b : Fin V.pieces) (n : ℕ) : ℕ → ℕ → ℕ → L.K :=
  fun i c₁ c₂ => if c₁ = i then V.ambLeafCoeff [b] ((labs.getD i []).drop n) c₂ else 0

/-- One letter of the comb with its track. -/
def combStep (x : Σ t : ITree V.pieces, V.VTrack t) (y : Fin V.pieces) : Σ t : ITree V.pieces, V.VTrack t :=
  ⟨.node x.1 (.leaf [y]), .node x.2 (V.letterTrack y) labs.length (V.combCoeff labs y x.1.word.length)⟩

/-- **The comb of a word with the track of the ambient vectors of the labels.** -/
def combTT (A : List (Fin V.pieces)) : Σ t : ITree V.pieces, V.VTrack t :=
  A.foldl (V.combStep labs) ⟨.leaf [], .leaf [] labs.length fun _ q => R.regAt R.unit q⟩

/-- The tree of a folded comb step is the comb folded from the tree. -/
theorem fst_foldl_combStep : ∀ (A : List (Fin V.pieces)) (x : Σ t : ITree V.pieces, V.VTrack t),
    (A.foldl (V.combStep labs) x).1 = A.foldl (fun t y => .node t (.leaf [y])) x.1
  | [], _ => rfl
  | y :: A, x => fst_foldl_combStep A (V.combStep labs x y)

/-- The tree of the comb with its track is the comb tree. -/
theorem fst_combTT (A : List (Fin V.pieces)) : (V.combTT labs A).1 = ITree.combTree A :=
  V.fst_foldl_combStep labs A _

/-- The word of the comb with its track is `A`. -/
theorem word_combTT (A : List (Fin V.pieces)) : (V.combTT labs A).1.word = A := by
  rw [fst_combTT, ITree.word_combTree]

/-- The comb with its track over `A ++ [b]` is one comb step by `b` after the comb over `A`. -/
theorem combTT_append_single (A : List (Fin V.pieces)) (b : Fin V.pieces) :
    V.combTT labs (A ++ [b]) = V.combStep labs (V.combTT labs A) b := by
  rw [combTT, List.foldl_append]
  rfl

/-- The invariant of the track of a comb: as many vectors as labels, the ambient vectors of the labels. -/
def CombVecs (x : Σ t : ITree V.pieces, V.VTrack t) : Prop :=
  x.2.dim = labs.length ∧
    ∀ i < labs.length, x.2.vec i = ambVec laws (x.1.word.map V.base) (labs.getD i [])

/-- The vectors of the track of a letter are its position vectors. -/
theorem vec_letterTrack (b : Fin V.pieces) {e : ℕ} (he : e < V.posDimU [b]) :
    (V.letterTrack b).vec e = V.posVec [b] e := by
  change ∑ q ∈ Finset.range (V.posDimU [b]), (if q = e then (1 : L.K) else 0) • V.posVec [b] q = V.posVec [b] e
  rw [Finset.sum_eq_single e (fun q _ hq => by rw [ite_eq_right hq, zero_smul])
    (fun h => absurd (Finset.mem_range.mpr he) h), ite_eq_left rfl, one_smul]

/-- The comb vectors are kept by one comb step. -/
theorem combVecs_step {x : Σ t : ITree V.pieces, V.VTrack t} (hx : V.CombVecs labs x) (y : Fin V.pieces) :
    V.CombVecs labs (V.combStep labs x y) := by
  obtain ⟨hdim, hvec⟩ := hx
  refine ⟨rfl, fun i hi => ?_⟩
  change (VTrack.node x.2 (V.letterTrack y) labs.length (V.combCoeff labs y x.1.word.length)).vec i = _
  rw [VTrack.vec_node_range, hdim]
  change ∑ c₁ ∈ Finset.range labs.length, ∑ c₂ ∈ Finset.range (V.letterTrack y).dim,
      V.combCoeff labs y x.1.word.length i c₁ c₂ • chainOn x.1.word [y] (x.2.vec c₁) ((V.letterTrack y).vec c₂) =
    ambVec laws ((x.1.word ++ [y]).map V.base) (labs.getD i [])
  have hs1 : ∀ c₁ ∈ Finset.range labs.length, c₁ ≠ i →
      ∑ c₂ ∈ Finset.range (V.letterTrack y).dim, V.combCoeff labs y x.1.word.length i c₁ c₂ •
        chainOn x.1.word [y] (x.2.vec c₁) ((V.letterTrack y).vec c₂) = 0 := fun c₁ _ hc =>
    Finset.sum_eq_zero fun c₂ _ => by simp [combCoeff, hc]
  rw [Finset.sum_eq_single i hs1 (fun h => absurd (Finset.mem_range.mpr hi) h), hvec i hi]
  have hl : ∀ c₂ ∈ Finset.range (V.letterTrack y).dim, V.combCoeff labs y x.1.word.length i i c₂ •
      chainOn x.1.word [y] (ambVec laws (x.1.word.map V.base) (labs.getD i [])) ((V.letterTrack y).vec c₂) =
      chainOn x.1.word [y] (ambVec laws (x.1.word.map V.base) (labs.getD i []))
        (V.ambLeafCoeff [y] ((labs.getD i []).drop x.1.word.length) c₂ • V.posVec [y] c₂) := by
    intro c₂ hc₂
    rw [chainOn_smul_right, V.vec_letterTrack y (Finset.mem_range.mp hc₂)]
    simp [combCoeff]
  rw [Finset.sum_congr rfl hl, ← chainOn_sum_right]
  have hleaf := V.leafVecs_ambLeafCoeff [y] ((labs.getD i []).drop x.1.word.length) (by simp)
  change chainOn x.1.word [y] _ (∑ q ∈ Finset.range (V.posDimU [y]),
    V.ambLeafCoeff [y] ((labs.getD i []).drop x.1.word.length) q • V.posVec [y] q) = _
  rw [show (∑ q ∈ Finset.range (V.posDimU [y]),
      V.ambLeafCoeff [y] ((labs.getD i []).drop x.1.word.length) q • V.posVec [y] q) =
      ambVec laws ([y].map V.base) ((labs.getD i []).drop x.1.word.length) from hleaf,
    ambVec_chainOn_drop]

/-- The comb vectors are kept by folding comb steps. -/
theorem combVecs_foldl : ∀ (A : List (Fin V.pieces)) (x : Σ t : ITree V.pieces, V.VTrack t), V.CombVecs labs x →
    V.CombVecs labs (A.foldl (V.combStep labs) x)
  | [], _, h => h
  | y :: A, x, h => combVecs_foldl A (V.combStep labs x y) (V.combVecs_step labs h y)

/-- **The vectors of the comb of a word are the ambient vectors of the labels** on the word. -/
theorem combVecs_combTT (A : List (Fin V.pieces)) : V.CombVecs labs (V.combTT labs A) := by
  refine V.combVecs_foldl labs A _ ⟨rfl, fun i _ => ?_⟩
  change V.leafVecs [] (fun _ q => R.regAt R.unit q) i = ambVec laws (([] : List (Fin V.pieces)).map V.base) _
  exact V.leafVecs_ambLeafCoeff [] [] (by simp)

/-! ## The vectors of the static data -/

/-- A list of vectors on a word, transported along an equality of words. -/
def castVecs {w w' : List (Fin V.pieces)} (h : w = w')
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (w.map V.base)) (R.Reg × Unit) L.K)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (w'.map V.base)) (R.Reg × Unit) L.K) :=
  h ▸ l

/-- **The vectors of the comb of a word** in the static data of the combs of words of length at most `N`: the carried
vectors of the track below `N`, the ambient vectors of the labels at `N`, none above. -/
def combVops (N : ℕ) (A : List (Fin V.pieces)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K) :=
  if A.length = N then labs.map (ambVec laws (A.map V.base))
  else if A.length < N then V.castVecs (V.word_combTT labs A) ((V.combTT labs A).2.vops ([1] ++ lineUnits R))
  else []

/-- **The vectors of a letter as a right child**: the carried vectors of all vectors of its position. -/
def letterVops (b : Fin V.pieces) : List (Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K) :=
  (V.letterTrack b).vops ([1] ++ lineUnits R)

/-- **The vector schemes of the join of a prefix `A` with a letter `b`**: the scheme of the track below `N`, its first
block at `N`, none above. -/
def combVsch (N : ℕ) (A : List (Fin V.pieces)) (b : Fin V.pieces) : List (List (VTerm L.K)) :=
  if A.length + 1 = N then
    (trackScheme ([1] ++ lineUnits R).length 1 (Fintype.card R.Reg) labs.length labs.length (V.posDimU [b])
      (V.combCoeff labs b A.length)).take labs.length
  else if A.length + 1 < N then
    trackScheme ([1] ++ lineUnits R).length 1 (Fintype.card R.Reg) labs.length labs.length (V.posDimU [b])
      (V.combCoeff labs b A.length)
  else []

variable {V}
open VerificationData (vlinePair_zero_right)

/-- The vector scheme splits on cast vectors. -/
theorem vSchemeSplits_castVecs {l r : ITree V.pieces} {A B : List (Fin V.pieces)} (hl : l.word = A)
    (hr : r.word = B) (h : (ITree.node l r).word = A ++ B)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((ITree.node l r).word.map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hs : V.VSchemeSplits l.word r.word vops vops₁ vops₂ vsch) :
    V.VSchemeSplits A B (V.castVecs h vops) (V.castVecs hl vops₁) (V.castVecs hr vops₂) vsch := by
  subst hl hr
  exact hs

/-- The vector scheme splits of a truncation. -/
theorem vSchemeSplits_take {A B : List (Fin V.pieces)}
    {vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K)}
    {vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)}
    {vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)}
    {vsch : List (List (VTerm L.K))} (hs : V.VSchemeSplits A B vops vops₁ vops₂ vsch) (n : ℕ) :
    V.VSchemeSplits A B (vops.take n) vops₁ vops₂ (vsch.take n) := by
  refine ⟨by rw [List.length_take, List.length_take, hs.1], fun o X₁ X₂ t t' => ?_⟩
  by_cases ho : o < n
  · have e1 : (vops.take n).getD o 0 = vops.getD o 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ho, ← List.getD_eq_getElem?_getD]
    have e2 : (vsch.take n).getD o [] = vsch.getD o [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ho, ← List.getD_eq_getElem?_getD]
    rw [e1, e2]
    exact hs.2 o X₁ X₂ t t'
  · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
      List.getD_eq_default _ _ (by rw [List.length_take]; omega), vlinePair_zero_right]
    rfl

/-- The vector scheme splits with empty second part. -/
theorem vSchemeSplits_nil (A B : List (Fin V.pieces))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)) :
    V.VSchemeSplits A B [] vops₁ vops₂ [] :=
  ⟨rfl, fun o X₁ X₂ t t' => by rw [List.getD_nil, List.getD_nil, vlinePair_zero_right]; rfl⟩

variable (V)

/-- The cast vector operations are invariant under equality of tracked trees. -/
theorem castVecs_vops_congr {x x' : Σ t : ITree V.pieces, V.VTrack t} (hx : x = x') {w : List (Fin V.pieces)}
    (h : x.1.word = w) (h' : x'.1.word = w) (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) :
    V.castVecs h (x.2.vops Γ) = V.castVecs h' (x'.2.vops Γ) := by
  subst hx
  rfl

/-- **The carried vectors of the comb of a word extended by a letter split by the scheme of the track** (Section 15). -/
theorem vSchemeSplits_combTT (A : List (Fin V.pieces)) (b : Fin V.pieces) :
    V.VSchemeSplits A [b] (V.castVecs (V.word_combTT labs (A ++ [b])) ((V.combTT labs (A ++ [b])).2.vops ([1] ++ lineUnits R)))
      (V.castVecs (V.word_combTT labs A) ((V.combTT labs A).2.vops ([1] ++ lineUnits R))) (V.letterVops b)
      (trackScheme ([1] ++ lineUnits R).length 1 (Fintype.card R.Reg) labs.length labs.length (V.posDimU [b])
        (V.combCoeff labs b A.length)) := by
  have hw : (ITree.node (V.combTT labs A).1 (.leaf [b])).word = A ++ [b] := by
    rw [ITree.word_node, V.word_combTT labs A, ITree.word_leaf]
  rw [V.castVecs_vops_congr (V.combTT_append_single labs A b) _ hw]
  have hdim := (V.combVecs_combTT labs A).1
  have hs := VTrack.vSchemeSplits (V := V) [1] (V.combTT labs A).2 (V.letterTrack b) labs.length
    (V.combCoeff labs b (V.combTT labs A).1.word.length)
  have e : trackScheme ([1] ++ lineUnits R).length
      ([1] : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)).length (Fintype.card R.Reg) labs.length
      (V.combTT labs A).2.dim (V.letterTrack b).dim (V.combCoeff labs b (V.combTT labs A).1.word.length) =
      trackScheme ([1] ++ lineUnits R).length 1 (Fintype.card R.Reg) labs.length labs.length (V.posDimU [b])
        (V.combCoeff labs b A.length) := by
    rw [hdim, V.word_combTT labs A]
    rfl
  rw [e] at hs
  exact vSchemeSplits_castVecs (V.word_combTT labs A) rfl hw _ _ _ _ hs

/-- **The first block of the carried vectors of a comb is the list of the ambient vectors of the labels.** -/
theorem take_vops_combTT (A : List (Fin V.pieces)) :
    (V.castVecs (V.word_combTT labs A) ((V.combTT labs A).2.vops ([1] ++ lineUnits R))).take labs.length =
      labs.map (ambVec laws (A.map V.base)) := by
  have key : ∀ (x : Σ t : ITree V.pieces, V.VTrack t) (hx : x.1.word = A), V.CombVecs labs x →
      (V.castVecs hx (x.2.vops ([1] ++ lineUnits R))).take labs.length = labs.map (ambVec laws (A.map V.base)) := by
    intro x hx hc
    subst hx
    obtain ⟨hd, hv⟩ := hc
    show (x.2.vops ([1] ++ lineUnits R)).take labs.length = labs.map (ambVec laws (x.1.word.map V.base))
    have hsplit : x.2.vops ([1] ++ lineUnits R) =
        List.ofFn (fun b : Fin x.2.dim =>
          R.lineInsert (W := WordIdx R.letterDim (x.1.word.map V.base)) (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) *
            x.2.vec b) ++ (lineUnits R).flatMap fun G => List.ofFn fun b : Fin x.2.dim =>
          R.lineInsert (W := WordIdx R.letterDim (x.1.word.map V.base)) G * x.2.vec b := by
      unfold VTrack.vops
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hsplit, List.take_left' (by rw [List.length_ofFn, hd])]
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_map, hd]
    · intro i h1 h2
      rw [List.getElem_ofFn, List.getElem_map]
      simp only [lineInsert_one, Matrix.one_mul]
      rw [List.length_map] at h2
      rw [hv i h2, List.getD_eq_getElem _ _ h2]
  exact key _ _ (V.combVecs_combTT labs A)

/-- **The vector schemes of the static data split the vectors of the combs** (Section 15): below `N` by the scheme of
the track, at `N` by its first block onto the ambient vectors of the labels, above `N` trivially. -/
theorem combVsch_splits (N : ℕ) (A : List (Fin V.pieces)) (b : Fin V.pieces) :
    V.VSchemeSplits A [b] (V.combVops labs N (A ++ [b])) (V.combVops labs N A) (V.letterVops b)
      (V.combVsch labs N A b) := by
  have hlen : (A ++ [b]).length = A.length + 1 := by rw [List.length_append, List.length_singleton]
  rcases Nat.lt_trichotomy (A.length + 1) N with h | h | h
  · have h1 : (A ++ [b]).length ≠ N := by omega
    have h2 : (A ++ [b]).length < N := by omega
    have h3 : A.length ≠ N := by omega
    have h4 : A.length < N := by omega
    have h5 : A.length + 1 ≠ N := by omega
    simp only [combVops, combVsch, h1, h2, h3, h4, h5, h, ite_false, ite_true]
    exact V.vSchemeSplits_combTT labs A b
  · have h1 : (A ++ [b]).length = N := by omega
    have h3 : A.length ≠ N := by omega
    have h4 : A.length < N := by omega
    simp only [combVops, combVsch, h1, h3, h4, h, ite_false, ite_true]
    rw [← V.take_vops_combTT labs (A ++ [b])]
    exact vSchemeSplits_take (V.vSchemeSplits_combTT labs A b) labs.length
  · have h1 : (A ++ [b]).length ≠ N := by omega
    have h2 : ¬ (A ++ [b]).length < N := by omega
    have h5 : A.length + 1 ≠ N := by omega
    have h6 : ¬ A.length + 1 < N := by omega
    simp only [combVops, combVsch, h1, h2, h5, h6, ite_false]
    exact vSchemeSplits_nil A [b] _ _

end VerShared

end SymPlGH.Evaluation.Odd.Record

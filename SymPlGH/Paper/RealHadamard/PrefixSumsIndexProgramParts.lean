module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageFormula
public import SymPlGH.Paper.RealHadamard.PrefixSumsIndexOrders

/-!
# The index stage as lists

The closed form of the index stage (`indexValue`) is rewritten over lists, in the form a program
computes it (`indexValue_eq_indexList`): the product over the flat edges of the label factors of
the keys read at their ends, times the product over the flat vertices of one sum per vertex over
the colours of its shore. A vertex reads its word bits, the block of its label digits and the
block of its index digits; a colour agrees with the node when its word and label digits are those
read and the index block read is a prefix of its index digits (`blockOK_iff_prefix`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open scoped BigOperators

/-! ### Blocks read by a node -/

/-- What a node says about a block of `b` digits is that the block read is a prefix of it. -/
theorem blockOK_iff_prefix {b : ℕ} (hb : 0 < b) (u : List Bool) (i : ℕ) {c : List Bool}
    (hc : c.length = b) : BlockOK b u i c ↔ c.take (chunkOf b u i).length = chunkOf b u i := by
  unfold BlockOK
  split_ifs with h1 h2
  · rw [chunkOf_length b h1, ← hc, List.take_length]
  · subst h2
    have hlen : (u.drop (u.length / b * b)).length = u.length % b := by
      rw [List.length_drop]
      have := Nat.div_add_mod' u.length b
      omega
    have hlt : u.length % b < b := Nat.mod_lt _ hb
    have hch : chunkOf b u (u.length / b) = u.drop (u.length / b * b) := by
      unfold chunkOf
      exact List.take_of_length_le (by omega)
    rw [hch, hlen]
  · have hgt : u.length / b < i := by omega
    have hle : u.length ≤ i * b := by
      have h3 := Nat.lt_mul_div_succ u.length hb
      have h4 : b * (u.length / b + 1) ≤ i * b := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hgt
      omega
    have hch : chunkOf b u i = [] := by
      unfold chunkOf
      rw [List.drop_eq_nil_of_le hle, List.take_nil]
    simp [hch]

/-! ### What a vertex reads -/

/-- The word bits of vertex `v` read by a node whose word stage is complete. -/
def wordList (e : ℕ) (u : List Bool) (oW : List ℕ) (N v : ℕ) : List Bool :=
  List.ofFn fun ν : Fin e => u.getD (ν.val * N + oW.idxOf v) false

/-- The block of label digits of vertex `v`. -/
def labelChunk (e q : ℕ) (u : List Bool) (oC : List ℕ) (N v : ℕ) : List Bool :=
  chunkOf (q + 1) (u.drop (e * N)) (oC.idxOf v)

/-- The block of index digits of vertex `v`. -/
def indexChunk (e q b : ℕ) (u : List Bool) (N v : ℕ) : List Bool :=
  chunkOf b (u.drop (e * N + N * (q + 1))) v

/-- Whether a colour with word `w`, label `c` and index `i` agrees with the blocks read. -/
def agrees {e : ℕ} (q b : ℕ) (wl ch ich : List Bool) (w : Fin e → Bool) (c i : ℕ) : Bool :=
  (wl == List.ofFn w) && (ch == digits (q + 1) c) && ((digits b i).take ich.length == ich)

/-- The sum at a vertex over the colours of a shore agreeing with the blocks read. -/
def shoreTerm {K : Type} [Field K] {n e q : ℕ} (Lb : ShoreLabels n e q) (ph : Fin n → K) (b : ℕ)
    (wl ch ich : List Bool) (d : ℕ) : K :=
  ((List.finRange n).map fun x =>
    if agrees q b wl ch ich (Lb.word x) (Lb.label x) (Lb.index x) then ph x ^ d else 0).sum

/-- The key (word and class) of the blocks read at a vertex. -/
def keyOf {e q : ℕ} (c₀ : Fin q) (wl ch : List Bool) : (Fin e → Bool) × Fin q :=
  (fun ν => wl.getD ν false, if h : bitsValue ch < q then ⟨_, h⟩ else c₀)

variable {F : ExactFieldPresentation} {l r l' r' e q : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e)

/-- The term of a flat vertex. -/
def vertexTerm (u : List Bool) (oW oC : List ℕ) (nL N : ℕ) (ends : List ℕ) (v : ℕ) : F.K :=
  if v < nL then
    shoreTerm S.left S.leftPhase (l + r + 1) (wordList e u oW N v) (labelChunk e q u oC N v)
      (indexChunk e q (l + r + 1) u N v) (ends.filter fun x => decide (x = v)).length
  else
    shoreTerm S.right S.rightPhase (l + r + 1) (wordList e u oW N v) (labelChunk e q u oC N v)
      (indexChunk e q (l + r + 1) u N v) (ends.filter fun x => decide (x = v)).length

/-- The term of a flat edge: the label factor of the keys read at its ends. -/
def edgeTerm (c₀ : Fin q) (u : List Bool) (oW oC : List ℕ) (N : ℕ) (p : ℕ × ℕ) : F.K :=
  keyFactor S (keyOf c₀ (wordList e u oW N p.1) (labelChunk e q u oC N p.1))
    (keyOf c₀ (wordList e u oW N p.2) (labelChunk e q u oC N p.2))

/-- The endpoints of a list of edges. -/
def endsOf (edges : List (ℕ × ℕ)) : List ℕ := edges.flatMap fun p => [p.1, p.2]

/-- **The index stage over lists.** -/
def indexList (c₀ : Fin q) (g : PlaneInput) (u : List Bool) : F.K :=
  ((flatCode g.val).edges.map (edgeTerm S c₀ u (orderW g) (orderC g)
      (g.val.leftVertices + g.val.rightVertices))).prod *
    ((List.range (g.val.leftVertices + g.val.rightVertices)).map
      (vertexTerm S u (orderW g) (orderC g) g.val.leftVertices
        (g.val.leftVertices + g.val.rightVertices) (endsOf (flatCode g.val).edges))).prod

/-! ### The comparison -/

variable (g : PlaneInput)

theorem sideKey_eq (c₀ : Fin q) (u : List Bool) (v : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices) :
    sideKey (e := e) g c₀ u v = keyOf c₀
      (wordList e u (orderW g) (g.val.leftVertices + g.val.rightVertices)
        (Sum.elim (fun a => (Fin.castAdd g.val.rightVertices a).val)
          (fun b => (Fin.natAdd g.val.leftVertices b).val) v))
      (labelChunk e q u (orderC g) (g.val.leftVertices + g.val.rightVertices)
        (Sum.elim (fun a => (Fin.castAdd g.val.rightVertices a).val)
          (fun b => (Fin.natAdd g.val.leftVertices b).val) v)) := by
  unfold sideKey keyOf labelRead
  refine Prod.ext (funext fun ν => ?_) rfl
  cases v <;> simp [sideWord, wordList, fullBit, List.getD_eq_getElem?_getD]

theorem sideDegree_eq (v : Fin (g.val.leftVertices + g.val.rightVertices)) :
    sideDegree g (flatVertexEquiv g v) =
      ((endsOf (flatCode g.val).edges).filter fun x => decide (x = v.val)).length := by
  unfold sideDegree
  rw [degree_flat, SymPlGH.GHStatement.publicDegree_eq_mixedDegree]
  unfold PlanarHom.GraphDegreeMachines.degree PlanarHom.GraphDegreeMachines.endpoints endsOf
  simp only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode, List.flatMap_map]

theorem agrees_iff (b : ℕ) (hb : 0 < b) (u : List Bool) (oW oC : List ℕ) (N v : ℕ) (w : Fin e → Bool)
    (c : Fin q) (i : ℕ) :
    agrees q b (wordList e u oW N v) (labelChunk e q u oC N v) (indexChunk e q b u N v) w c i = true ↔
      IndexOK oW oC N (q + 1) b u v w c i := by
  unfold agrees IndexOK
  simp only [Bool.and_eq_true, beq_iff_eq]
  rw [and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · unfold wordList fullBit
    constructor
    · intro h ν
      have := congrArg (fun l : List Bool => l.getD ν false) h
      simpa [List.getD_eq_getElem?_getD] using this.symm
    · intro h
      exact congrArg List.ofFn (funext fun ν => (h ν).symm)
  · unfold labelChunk
    exact eq_comm
  · unfold indexChunk
    exact (blockOK_iff_prefix hb _ _ (length_digits b i)).symm

theorem prod_map_range {M : Type} [CommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).prod = ∏ i : Fin n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_map_range f n,
      Fin.prod_univ_castSucc]
    simp

theorem shoreTerm_eq {K : Type} [Field K] {n : ℕ} (Lb : ShoreLabels n e q) (ph : Fin n → K)
    (u : List Bool) (oW oC : List ℕ) (N v d : ℕ) :
    shoreTerm Lb ph (l + r + 1) (wordList e u oW N v) (labelChunk e q u oC N v)
        (indexChunk e q (l + r + 1) u N v) d =
      ∑ x ∈ Finset.univ.filter (fun x => IndexOK oW oC N (q + 1) (l + r + 1) u v
        (Lb.word x) (Lb.label x) (Lb.index x)), ph x ^ d := by
  unfold shoreTerm
  rw [← Fin.sum_univ_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact if_congr (agrees_iff (l + r + 1) (by omega) u oW oC N v _ _ _) rfl rfl

open Classical in
/-- **The index stage over lists** equals its closed form. -/
theorem indexValue_eq_indexList (c₀ : Fin q) (u : List Bool) :
    indexValue S g (e := e) c₀ u = indexList S c₀ g u := by
  unfold indexValue indexList
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [List.map_map, ← Fin.prod_univ_fun_getElem]
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [sideKey_eq, sideKey_eq]
    rfl
  · rw [prod_map_range, Fin.prod_univ_add]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => ?_)
      (Finset.prod_congr rfl fun b _ => ?_)
    · unfold vertexTerm
      rw [ite_eq_left (by simp), shoreTerm_eq, ← sideDegree_eq, flatVertexEquiv,
        finSumFinEquiv_symm_apply_castAdd]
    · unfold vertexTerm
      rw [ite_eq_right (by simp), shoreTerm_eq, ← sideDegree_eq, flatVertexEquiv,
        finSumFinEquiv_symm_apply_natAdd]

end SymPlGH.Paper.RealHadamard

module

public import SymPlGH.Even.Direct.TrackElimSize
public import SymPlGH.Encoding.ListSizeMonotone
public import SymPlGH.Core.ListSumAffine

/-!
# The prefix bounds of the inner folds of the tracking elimination

Lemmas 14.34 and 14.37: besides the steps of the elimination, three passes
of the tracking elimination are folds: the rotations of a node one port at a time (`rotStepR`, whose fold over `k`
copies of a context is `rotKR`), the closing tensor product of the remaining nodes (`closeStepR`, whose fold over the
reversed nodes is `closeR`) and the stack pass of the top label of a token list (`rootStep`). Every prefix state of
each is bounded by a monomial in the size of the input of the fold (`rotKt_prefixBound`, `closeKt_prefixBound`,
`rootKt_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound stateAfter inputEncoding)
open SymPlGH.Record.Direct.CompileProg (PB RB TB ctxAddr tblAddr)

namespace CutGraph

/-! ## The rotations one port at a time -/

/-- **One tracked rotation on tokens** with the context of a move; a node without ports is not rotated. -/
def rotStepR (x : RNode) (c : CompileProg.Ctx) : RNode :=
  match x with
  | ([], k) => ([], k)
  | (q :: row, k) => (row ++ [q], rotNodeR c.1 (ctxAddr c) q row k)

/-- Iterated rotation of a node with an empty row leaves it unchanged. -/
theorem rotKR_nil (e0 : ℕ) (addr : ℕ → ℕ) : ∀ (k : ℕ) (c : KtRep), rotKR e0 addr k ([], c) = ([], c)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Folding the rotation step on an empty row leaves it unchanged. -/
theorem foldl_rotStepR_nil : ∀ (cs : List CompileProg.Ctx) (k : KtRep), cs.foldl rotStepR ([], k) = ([], k)
  | [], _ => rfl
  | _ :: cs, k => foldl_rotStepR_nil cs k

/-- **`k` rotations are the fold of `k` single rotations** with one context. -/
theorem foldl_rotStepR_replicate (c : CompileProg.Ctx) : ∀ (k : ℕ) (x : RNode),
    (List.replicate k c).foldl rotStepR x = rotKR c.1 (ctxAddr c) k x
  | 0, _ => rfl
  | k + 1, ([], k') => by
      rw [List.replicate_succ, List.foldl_cons]
      exact (foldl_rotStepR_nil _ k').trans (rotKR_nil _ _ (k + 1) k').symm
  | k + 1, (q :: row, k') => by
      rw [List.replicate_succ, List.foldl_cons, rotKR]
      exact foldl_rotStepR_replicate c k _

variable {E T : ℕ}

/-- **The rotations one port at a time keep the bounds**, raised once per rotation as for `rotKR`. -/
theorem foldl_rotStepR_bound : ∀ (cs : List CompileProg.Ctx) (x : RNode) (M A : ℕ), 9 ≤ M → 1 ≤ A →
    (∀ c ∈ cs, c.1 ≤ M ∧ ∀ e, ctxAddr c e ≤ M) → x.2.1.length + cs.length * (2 * x.1.length + 12) ≤ T →
    NodeOK M A E x →
    NodeOK (M + cs.length * (T + 3)) (A + cs.length * (3 * T + 4)) E (cs.foldl rotStepR x) ∧
      nodeCount (cs.foldl rotStepR x) ≤ nodeCount x + cs.length * (2 * x.1.length + 15)
  | [], x, M, A, _, _, _, _, h => ⟨by simpa using h, by simp⟩
  | c :: cs, ([], k), M, A, _, _, _, _, h => by
      rw [List.foldl_cons]
      simp only [rotStepR]
      rw [foldl_rotStepR_nil]
      exact ⟨h.mono (by omega) (by omega) le_rfl, by omega⟩
  | c :: cs, (q :: row, k), M, A, h9, hA, hc, hT, h => by
      rw [List.foldl_cons]
      simp only [rotStepR]
      have hc0 := hc c List.mem_cons_self
      have hT' : k.1.length ≤ T := by
        simp only [List.length_cons] at hT
        have : 0 ≤ (cs.length + 1) * (2 * (row.length + 1) + 12) := Nat.zero_le _
        omega
      have h1 := nodeOK_rotNodeR (T := T) h9 hc0.1 hc0.2 hA hT' h
      have hn := nodeCount_rotNodeR c.1 (ctxAddr c) q row k
      obtain ⟨i1, i2⟩ := foldl_rotStepR_bound cs (row ++ [q], rotNodeR c.1 (ctxAddr c) q row k) (M + T + 3)
        (A + 3 * T + 4) (by omega) (by omega)
        (fun c' hc' => ⟨((hc c' (List.mem_cons_of_mem c hc')).1).trans (by omega),
          fun e => ((hc c' (List.mem_cons_of_mem c hc')).2 e).trans (by omega)⟩) (by
          simp only [rotNodeR, CompileProg.length_rotNodeT, List.length_append, List.length_singleton]
          simp only [List.length_cons] at hT
          have e1 : (cs.length + 1) * (2 * (row.length + 1) + 12) =
              cs.length * (2 * (row.length + 1) + 12) + (2 * row.length + 14) := by ring
          omega) h1
      have hl : (row ++ [q], rotNodeR c.1 (ctxAddr c) q row k).1.length = row.length + 1 := by simp
      rw [hl] at i2
      refine ⟨?_, ?_⟩
      · refine i1.mono ?_ ?_ le_rfl
        · simp only [List.length_cons]; ring_nf; omega
        · simp only [List.length_cons]; ring_nf; omega
      · simp only [List.length_cons]
        have e2 : (cs.length + 1) * (2 * (row.length + 1) + 15) =
            cs.length * (2 * (row.length + 1) + 15) + (2 * row.length + 17) := by ring
        omega

/-- A context of bit size at most `n` has its base and addresses at most `2 ^ n`. -/
theorem ctx_of_size {n : ℕ} {c : CompileProg.Ctx} (h : CompileProg.CtxB.size c ≤ n) :
    c.1 ≤ 2 ^ n ∧ ∀ e, ctxAddr c e ≤ 2 ^ n := by
  rw [prodBitEncoding_size, prodBitEncoding_size] at h
  have e0 : CompileProg.NB.size c.1 = natBitEncoding.size c.1 := rfl
  refine ⟨le_pow_of_size (by omega), fun e => ?_⟩
  show c.2.2[c.2.1.idxOf e]?.getD 0 ≤ 2 ^ n
  cases hg : c.2.2[c.2.1.idxOf e]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    have := elementSize_le_listBitEncodingSize natBitEncoding (List.mem_of_getElem? hg)
    have e1 : CompileProg.LNB.size c.2.2 = (listBitEncoding natBitEncoding).size c.2.2 := rfl
    exact le_pow_of_size (by omega)

/-- The constant of the prefix bound of the rotations. -/
def rotKtConstant : ℕ := 500 * 51 * 30 * 18

/-- An arithmetic bound used for the rotation fold. -/
theorem rotKt_arith (n i : ℕ) (hi : i ≤ n) :
    500 * unitW (2 ^ n + 9 + i * (n + n * (2 * n + 12) + 3)) (n + 1 + i * (3 * (n + n * (2 * n + 12)) + 4)) n *
      (n + i * (2 * n + 15) + 1) ≤ rotKtConstant * (n + 1) ^ 12 := by
  have hT : n + n * (2 * n + 12) ≤ 15 * (n + 1) ^ 2 := by nlinarith
  generalize n + n * (2 * n + 12) = T at *
  have hX3 : (n + 1) * (n + 1) ^ 2 = (n + 1) ^ 3 := by ring
  have hX2 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hX1 : n + 1 ≤ (n + 1) ^ 3 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : i * (T + 3) ≤ 18 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul (show i ≤ n + 1 by omega) (show T + 3 ≤ 15 * (n + 1) ^ 2 + 3 by omega)
    have e : (n + 1) * (15 * (n + 1) ^ 2 + 3) = 15 * (n + 1) ^ 3 + 3 * (n + 1) := by ring
    omega
  have h2 : i * (3 * T + 4) ≤ 49 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul (show i ≤ n + 1 by omega) (show 3 * T + 4 ≤ 45 * (n + 1) ^ 2 + 4 by omega)
    have e : (n + 1) * (45 * (n + 1) ^ 2 + 4) = 45 * (n + 1) ^ 3 + 4 * (n + 1) := by ring
    omega
  have h3 : i * (2 * n + 15) ≤ 17 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul (show i ≤ n + 1 by omega) (show 2 * n + 15 ≤ 15 * (n + 1) by omega)
    have e : (n + 1) * (15 * (n + 1)) = 15 * (n + 1) ^ 2 := by ring
    omega
  have e12 : (n + 1) ^ 12 = (n + 1) ^ 3 * (n + 1) ^ 3 * (n + 1) ^ 3 * (n + 1) ^ 3 := by ring
  rw [e12]
  generalize (n + 1) ^ 3 = X at *
  have fA : n + 1 + i * (3 * T + 4) + 1 ≤ 51 * X := by omega
  have fE : n + 1 ≤ X := by omega
  have fM : natBitEncoding.size (2 ^ n + 9 + i * (T + 3)) + 1 ≤ 30 * X := by
    have := size_pow_add_le n (9 + i * (T + 3))
    rw [Nat.add_assoc]
    omega
  have fS : n + i * (2 * n + 15) + 1 ≤ 18 * X := by omega
  unfold unitW rotKtConstant
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul fA fE) fM) fS
  calc 500 * ((n + 1 + i * (3 * T + 4) + 1) * (n + 1) * (natBitEncoding.size (2 ^ n + 9 + i * (T + 3)) + 1)) *
        (n + i * (2 * n + 15) + 1)
      = 500 * ((n + 1 + i * (3 * T + 4) + 1) * (n + 1) * (natBitEncoding.size (2 ^ n + 9 + i * (T + 3)) + 1) *
        (n + i * (2 * n + 15) + 1)) := by ring
    _ ≤ 500 * (51 * X * X * (30 * X) * (18 * X)) := Nat.mul_le_mul_left _ hprod
    _ = 500 * 51 * 30 * 18 * (X * X * X * X) := by ring

/-- **The prefix bound of the rotations one port at a time.** -/
theorem rotKt_prefixBound :
    IntermediateStateSizeBound rnodeBits CompileProg.CtxB (fun x => rotStepR x.1 x.2)
      (monomialMajorant rotKtConstant 12) := by
  intro x entries consumed remaining hsplit
  have hin : (inputEncoding rnodeBits CompileProg.CtxB).size (x, entries) =
      2 * rnodeBits.size x + 1 + (listBitEncoding CompileProg.CtxB).size entries := prodBitEncoding_size _ _ _
  generalize (inputEncoding rnodeBits CompileProg.CtxB).size (x, entries) = n at hin ⊢
  rw [monomialMajorant_eval]
  have hmem : ∀ c ∈ consumed, c ∈ entries := fun c hc => by rw [hsplit]; exact List.mem_append_left _ hc
  have hJ : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize CompileProg.CtxB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hc : ∀ c ∈ consumed, c.1 ≤ 2 ^ n + 9 ∧ ∀ e, ctxAddr c e ≤ 2 ^ n + 9 := fun c hc' => by
    have := ctx_of_size (n := n) ((elementSize_le_listBitEncodingSize CompileProg.CtxB (hmem c hc')).trans (by omega))
    exact ⟨this.1.trans (by omega), fun e => (this.2 e).trans (by omega)⟩
  have hx : NodeOK (2 ^ n + 9) (n + 1) n x := (nodeOK_of_size (by omega)).mono (by omega) (by omega) le_rfl
  have hcount := nodeCount_le_size x
  have hrow := row_le_nodeCount x
  have htok := tok_le_nodeCount x
  have hstate : stateAfter (fun x => rotStepR x.1 x.2) x consumed = consumed.foldl rotStepR x := rfl
  rw [hstate]
  have hTb : x.2.1.length + consumed.length * (2 * x.1.length + 12) ≤ n + n * (2 * n + 12) := by
    have := Nat.mul_le_mul hJ (show 2 * x.1.length + 12 ≤ 2 * n + 12 by omega)
    omega
  obtain ⟨h1, h2⟩ := foldl_rotStepR_bound (E := n) (T := n + n * (2 * n + 12)) consumed x (2 ^ n + 9) (n + 1)
    (Nat.le_add_left 9 _) (Nat.le_add_left 1 n) hc hTb hx
  have hsize := size_rnode_le h1
  have hS : nodeCount (consumed.foldl rotStepR x) + 1 ≤ n + consumed.length * (2 * n + 15) + 1 := by
    have := Nat.mul_le_mul_left consumed.length (show 2 * x.1.length + 15 ≤ 2 * n + 15 by omega)
    omega
  calc rnodeBits.size (consumed.foldl rotStepR x)
      ≤ 500 * unitW (2 ^ n + 9 + consumed.length * (n + n * (2 * n + 12) + 3))
          (n + 1 + consumed.length * (3 * (n + n * (2 * n + 12)) + 4)) n *
          (nodeCount (consumed.foldl rotStepR x) + 1) := hsize
    _ ≤ 500 * unitW (2 ^ n + 9 + consumed.length * (n + n * (2 * n + 12) + 3))
          (n + 1 + consumed.length * (3 * (n + n * (2 * n + 12)) + 4)) n *
          (n + consumed.length * (2 * n + 15) + 1) := Nat.mul_le_mul_left _ hS
    _ ≤ rotKtConstant * (n + 1) ^ 12 := rotKt_arith n consumed.length hJ

/-! ## The closing tensor product -/

/-- **One step of the closure on tokens**: a node in front of the closure of the nodes after it. -/
def closeStepR (acc : KtRep) (x : RNode) : KtRep := tensorR x.2 acc

/-- The closure is the fold of its steps over the reversed nodes. -/
theorem closeR_eq_foldl (e0 : ℕ) (nodes : List RNode) :
    closeR e0 nodes = nodes.reverse.foldl closeStepR ([idTok (e0, false)], [], [], [], []) := by
  rw [List.foldl_reverse]
  induction nodes with
  | nil => rfl
  | cons x rest ih => rw [closeR, List.foldr_cons, ih]; rfl

/-- Dropping the row keeps the node bound. -/
theorem NodeOK.drop_row {M A E : ℕ} {r : List (ℕ × Bool)} {k : KtRep} (h : NodeOK M A E (r, k)) :
    NodeOK M A E ([], k) :=
  ⟨fun _ hq => absurd hq List.not_mem_nil, h.tok, h.pre, h.key, h.ent, h.off⟩

/-- Folding the close step keeps the node bound. -/
theorem foldl_closeStepR_bound {A E : ℕ} : ∀ (xs : List RNode) (acc : KtRep) (M : ℕ), 9 ≤ M →
    (∀ x ∈ xs, NodeOK M A E x ∧ x.2.1.length ≤ T) → NodeOK M A E ([], acc) →
    NodeOK (M + xs.length * T) A E ([], xs.foldl closeStepR acc) ∧
      nodeCount ([], xs.foldl closeStepR acc) ≤ nodeCount ([], acc) + (xs.map fun x => nodeCount x + 1).sum
  | [], acc, M, _, _, h => ⟨by simpa using h, by simp⟩
  | x :: xs, acc, M, h9, hx, h => by
      rw [List.foldl_cons]
      have hx0 := hx x List.mem_cons_self
      have h1 := (nodeOK_tensorR (T := T) h9 hx0.2 hx0.1 h).drop_row
      have hn := nodeCount_tensorR x.1 [] x.2 acc
      obtain ⟨i1, i2⟩ := foldl_closeStepR_bound xs (tensorR x.2 acc) (M + T) (by omega)
        (fun y hy => ⟨((hx y (List.mem_cons_of_mem x hy)).1).mono (by omega) le_rfl le_rfl,
          (hx y (List.mem_cons_of_mem x hy)).2⟩) h1
      refine ⟨i1.mono (by simp only [List.length_cons]; ring_nf; omega) le_rfl le_rfl, ?_⟩
      have hn' : nodeCount ([], tensorR x.2 acc) ≤ nodeCount x + nodeCount ([], acc) + 1 := by
        unfold nodeCount at hn ⊢
        simp only [List.append_nil, List.length_nil] at hn ⊢
        omega
      simp only [List.map_cons, List.sum_cons]
      unfold closeStepR at i2 ⊢
      omega

/-- Adding one to every entry adds the length to the sum. -/
theorem sum_map_add_one {α : Type} (f : α → ℕ) :
    ∀ l : List α, (l.map fun x => f x + 1).sum = (l.map f).sum + l.length := fun l => by
  rw [SymPlGH.Core.sum_map_add_const, Nat.one_mul]

/-- The constant of the prefix bound of the closing. -/
def closeKtConstant : ℕ := 500 * 7 * 6 * 17 * 7

/-- If `i ≤ n`, then `500 * unitW (2 ^ (n + 5) + 9 + i * n) (n + 6) (n + 5) * (n + 5 + n + 1)` is
    at most `closeKtConstant * (n + 1) ^ 8`. -/
theorem closeKt_arith (n i : ℕ) (hi : i ≤ n) :
    500 * unitW (2 ^ (n + 5) + 9 + i * n) (n + 6) (n + 5) * (n + 5 + n + 1) ≤ closeKtConstant * (n + 1) ^ 8 := by
  have hX : n + 1 ≤ (n + 1) ^ 2 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hin : i * n ≤ (n + 1) ^ 2 := by
    have := Nat.mul_le_mul (show i ≤ n + 1 by omega) (show n ≤ n + 1 by omega)
    have e : (n + 1) * (n + 1) = (n + 1) ^ 2 := by ring
    omega
  have e8 : (n + 1) ^ 8 = (n + 1) ^ 2 * (n + 1) ^ 2 * (n + 1) ^ 2 * (n + 1) ^ 2 := by ring
  rw [e8]
  generalize (n + 1) ^ 2 = X at *
  have fA : n + 6 + 1 ≤ 7 * X := by omega
  have fE : n + 5 + 1 ≤ 6 * X := by omega
  have fM : natBitEncoding.size (2 ^ (n + 5) + 9 + i * n) + 1 ≤ 17 * X := by
    have := size_pow_add_le (n + 5) (9 + i * n)
    rw [Nat.add_assoc]
    omega
  have fS : n + 5 + n + 1 ≤ 7 * X := by omega
  unfold unitW closeKtConstant
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul fA fE) fM) fS
  calc 500 * ((n + 6 + 1) * (n + 5 + 1) * (natBitEncoding.size (2 ^ (n + 5) + 9 + i * n) + 1)) * (n + 5 + n + 1)
      = 500 * ((n + 6 + 1) * (n + 5 + 1) * (natBitEncoding.size (2 ^ (n + 5) + 9 + i * n) + 1) *
        (n + 5 + n + 1)) := by ring
    _ ≤ 500 * (7 * X * (6 * X) * (17 * X) * (7 * X)) := Nat.mul_le_mul_left _ hprod
    _ = 500 * 7 * 6 * 17 * 7 * (X * X * X * X) := by ring

/-- **The prefix bound of the closing tensor product.** -/
theorem closeKt_prefixBound :
    IntermediateStateSizeBound ktRepBits rnodeBits (fun x => closeStepR x.1 x.2)
      (monomialMajorant closeKtConstant 8) := by
  intro acc entries consumed remaining hsplit
  have hin : (inputEncoding ktRepBits rnodeBits).size (acc, entries) =
      2 * ktRepBits.size acc + 1 + (listBitEncoding rnodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (inputEncoding ktRepBits rnodeBits).size (acc, entries) = n at hin ⊢
  rw [monomialMajorant_eval]
  have hmem : ∀ x ∈ consumed, x ∈ entries := fun x hx => by rw [hsplit]; exact List.mem_append_left _ hx
  have hJ : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize rnodeBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hacc0 : rnodeBits.size ([], acc) = 5 + ktRepBits.size acc := by
    rw [prodBitEncoding_size]
    have : RB.size ([] : List (ℕ × Bool)) = 2 := by simp [listBitEncoding_size, listEncodingTokenCount]
    simp only
    omega
  have hacc : NodeOK (2 ^ (n + 5) + 9) (n + 6) (n + 5) ([], acc) :=
    (nodeOK_of_size (n := n + 5) (by omega)).mono (by omega) (by omega) le_rfl
  have hxs : ∀ x ∈ consumed, NodeOK (2 ^ (n + 5) + 9) (n + 6) (n + 5) x ∧ x.2.1.length ≤ n := fun x hx => by
    have hs := (elementSize_le_listBitEncodingSize rnodeBits (hmem x hx)).trans (show _ ≤ n by omega)
    refine ⟨(nodeOK_of_size hs).mono ?_ (by omega) (by omega), (tok_le_nodeCount x).trans
      ((nodeCount_le_size x).trans hs)⟩
    have : 2 ^ n ≤ 2 ^ (n + 5) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hstate : stateAfter (fun x => closeStepR x.1 x.2) acc consumed = consumed.foldl closeStepR acc := rfl
  rw [hstate]
  obtain ⟨h1, h2⟩ := foldl_closeStepR_bound (T := n) consumed acc (2 ^ (n + 5) + 9) (Nat.le_add_left 9 _) hxs hacc
  have hsum : (consumed.map fun x => nodeCount x + 1).sum ≤ n := by
    have h3 := CompileProg.sum_le_listSize rnodeBits nodeCount nodeCount_le_size consumed
    have h4 := sum_map_add_one nodeCount consumed
    have h5 : (listBitEncoding rnodeBits).size consumed ≤ (listBitEncoding rnodeBits).size entries := by
      rw [hsplit]
      exact listBitEncoding_size_le_of_sublist _ (List.sublist_append_left _ _)
    omega
  have hc0 : nodeCount ([], acc) ≤ n + 5 := (nodeCount_le_size _).trans (by omega)
  have hsize := size_rnode_le h1
  have hk : ktRepBits.size (consumed.foldl closeStepR acc) ≤
      rnodeBits.size ([], consumed.foldl closeStepR acc) :=
    prod_snd_size_le RB ktRepBits ([], consumed.foldl closeStepR acc)
  calc ktRepBits.size (consumed.foldl closeStepR acc)
      ≤ 500 * unitW (2 ^ (n + 5) + 9 + consumed.length * n) (n + 6) (n + 5) *
          (nodeCount ([], consumed.foldl closeStepR acc) + 1) := hk.trans hsize
    _ ≤ 500 * unitW (2 ^ (n + 5) + 9 + consumed.length * n) (n + 6) (n + 5) * (n + 5 + n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
    _ ≤ closeKtConstant * (n + 1) ^ 8 := closeKt_arith n consumed.length hJ

/-! ## The stack pass of the top label -/

/-- The encoding of the state of the stack pass: the stack of terms and the number of variables passed. -/
abbrev rootStateBits : BitEncoding (List AccTerm × ℕ) := prodBitEncoding (listBitEncoding accTermBits) natBitEncoding

/-- **The invariant of the stack pass from any state**: at most `S` tokens and `K` terms on the stack, its indices and
the number of variables at most `B`. -/
def RootG (S K B : ℕ) (s : List AccTerm × ℕ) : Prop :=
  (s.1.map fun P => P.tokens.length).sum ≤ S ∧ s.1.length ≤ K ∧ (∀ P ∈ s.1, ∀ t ∈ P.tokens, t.1 ≤ 4 ∧ t.2 ≤ B) ∧
    s.2 ≤ B

/-- One root step keeps the root growth bound with increased bounds. -/
theorem rootG_step {S K B : ℕ} {s : List AccTerm × ℕ} (h : RootG S K B s) (t : CToken) :
    RootG (S + 3) (K + 1) (B + 1) (rootStep s t) := by
  obtain ⟨h1, hK, h2, h3⟩ := h
  have hmem : ∀ u ∈ (s.1.headD .one).tokens ++ (s.1.tail.headD .one).tokens ++ [(3, 0)], u.1 ≤ 4 ∧ u.2 ≤ B + 1 := by
    intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (hu | hu) | rfl
    · rcases mem_headD_tokens hu with rfl | ⟨P, hP, hu⟩
      · simp
      · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
    · rcases mem_tail_headD_tokens hu with rfl | ⟨P, hP, hu⟩
      · simp
      · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
    · simp
  have hold : ∀ P ∈ s.1.tail.tail, ∀ u ∈ P.tokens, u.1 ≤ 4 ∧ u.2 ≤ B + 1 := fun P hP u hu =>
    have hP' : P ∈ s.1 := List.mem_of_mem_tail (List.mem_of_mem_tail hP)
    ⟨(h2 P hP' u hu).1, (h2 P hP' u hu).2.trans (by omega)⟩
  have hs := sum_headD_tail s.1
  have hl : s.1.tail.tail.length ≤ s.1.length := by simp; omega
  unfold rootStep
  split_ifs with t0 t1 t7 t8 t9
  · refine ⟨by simp [AccTerm.tokens]; omega, by simp; omega, fun P hP u hu => ?_, by simp; omega⟩
    rcases List.mem_cons.mp hP with rfl | hP
    · simp [AccTerm.tokens] at hu; subst hu; simp; omega
    · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
  · refine ⟨by simp [AccTerm.tokens]; omega, by simp; omega, fun P hP u hu => ?_, by simp; omega⟩
    rcases List.mem_cons.mp hP with rfl | hP
    · simp [AccTerm.tokens] at hu; subst hu; simp
    · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
  · exact ⟨by simp only at h1 ⊢; omega, by simp only at hK ⊢; omega,
      fun P hP u hu => ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩, by simp; omega⟩
  · refine ⟨?_, by simp; omega, fun P hP u hu => ?_, by simp; omega⟩
    · simp only [List.map_cons, List.sum_cons, AccTerm.tokens, List.length_append, List.length_singleton]
      omega
    · rcases List.mem_cons.mp hP with rfl | hP
      · exact hmem u (by simpa [AccTerm.tokens] using hu)
      · exact hold P hP u hu
  · refine ⟨?_, by simp; omega, fun P hP u hu => ?_, by simp; omega⟩
    · simp only [List.map_cons, List.sum_cons, AccTerm.tokens, List.length_append, List.length_singleton]
      omega
    · rcases List.mem_cons.mp hP with rfl | hP
      · simp only [AccTerm.tokens, List.mem_append, List.mem_singleton] at hu
        exact hmem u (by simp only [List.mem_append, List.mem_singleton]; tauto)
      · exact hold P hP u hu
  · refine ⟨by simp [AccTerm.tokens]; omega, by simp; omega, fun P hP u hu => ?_, by simp; omega⟩
    rcases List.mem_cons.mp hP with rfl | hP
    · simp [AccTerm.tokens] at hu; subst hu; simp
    · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩

/-- Folding the root step keeps the root growth bound with increased bounds. -/
theorem rootG_foldl : ∀ (ts : List CToken) (S K B : ℕ) (s : List AccTerm × ℕ), RootG S K B s →
    RootG (S + 3 * ts.length) (K + ts.length) (B + ts.length) (ts.foldl rootStep s)
  | [], S, K, B, s, h => by simpa using h
  | t :: ts, S, K, B, s, h => by
      rw [List.foldl_cons]
      have := rootG_foldl ts (S + 3) (K + 1) (B + 1) _ (rootG_step h t)
      simp only [List.length_cons]
      refine ⟨this.1.trans (by omega), this.2.1.trans (by omega), fun P hP u hu =>
        ⟨(this.2.2.1 P hP u hu).1, (this.2.2.1 P hP u hu).2.trans (by omega)⟩, this.2.2.2.trans (by omega)⟩

/-- The bit size of a stack of bounded terms is bounded. -/
theorem size_stack_le {M : ℕ} : ∀ st : List AccTerm, (∀ P ∈ st, ∀ t ∈ P.tokens, t.1 ≤ M ∧ t.2 ≤ M) →
    (listBitEncoding accTermBits).size st ≤
      2 * (2 * (3 * natBitEncoding.size M + 2) * (st.map fun P => P.tokens.length).sum + 3 * st.length + 1)
  | [], _ => by simp [listBitEncoding_size, listEncodingTokenCount]
  | P :: st, h => by
      have ih := size_stack_le st fun Q hQ => h Q (List.mem_cons_of_mem P hQ)
      have hP := size_accTerm_le (M := M) (A := P.tokens.length) ⟨le_rfl, h P List.mem_cons_self⟩
      rw [listBitEncoding_size] at ih ⊢
      simp only [listEncodingTokenCount, List.map_cons, List.sum_cons, List.length_cons]
      have e1 : 2 * (3 * natBitEncoding.size M + 2) * (P.tokens.length + (st.map fun P => P.tokens.length).sum) =
          2 * (3 * natBitEncoding.size M + 2) * P.tokens.length +
            2 * (3 * natBitEncoding.size M + 2) * (st.map fun P => P.tokens.length).sum := by ring
      have e2 : 2 * (P.tokens.length * (3 * natBitEncoding.size M + 2) + 1) =
          2 * (3 * natBitEncoding.size M + 2) * P.tokens.length + 2 := by ring
      rw [e1]
      omega

/-- The constant of the prefix bound of the stack pass. -/
def rootKtConstant : ℕ := 1000

/-- An arithmetic bound used for the root fold. -/
theorem rootKt_arith (n : ℕ) :
    2 * (2 * (2 * (3 * natBitEncoding.size (2 ^ n + n + 4) + 2) * (n + 3 * n) + 3 * (n + n) + 1)) + 1 +
      natBitEncoding.size (2 ^ n + n + 4) ≤ rootKtConstant * (n + 1) ^ 2 := by
  have hs : natBitEncoding.size (2 ^ n + n + 4) ≤ 2 * n + 5 := by
    have := size_pow_add_le n (n + 4)
    rw [Nat.add_assoc]
    omega
  generalize natBitEncoding.size (2 ^ n + n + 4) = s at *
  have h1 : 2 * (3 * s + 2) * (n + 3 * n) ≤ 2 * (6 * n + 17) * (4 * n) := by
    have := Nat.mul_le_mul_left (n + 3 * n) (show 2 * (3 * s + 2) ≤ 2 * (6 * n + 17) by omega)
    nlinarith
  unfold rootKtConstant
  nlinarith

/-- **The prefix bound of the stack pass of the top label.** -/
theorem rootKt_prefixBound :
    IntermediateStateSizeBound rootStateBits ctokenBits (fun x => rootStep x.1 x.2)
      (monomialMajorant rootKtConstant 2) := by
  intro s entries consumed remaining hsplit
  have hin : (inputEncoding rootStateBits ctokenBits).size (s, entries) =
      2 * rootStateBits.size s + 1 + (listBitEncoding ctokenBits).size entries := prodBitEncoding_size _ _ _
  generalize (inputEncoding rootStateBits ctokenBits).size (s, entries) = n at hin ⊢
  rw [monomialMajorant_eval]
  have hJ : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize ctokenBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hs1 : rootStateBits.size s = 2 * (listBitEncoding accTermBits).size s.1 + 1 + natBitEncoding.size s.2 :=
    prodBitEncoding_size _ _ _
  have hS : (s.1.map fun P => P.tokens.length).sum ≤ n := by
    have := CompileProg.sum_le_listSize accTermBits (fun P => P.tokens.length)
      (fun P => by rw [accTermBits_size]; exact length_le_listBitEncodingSize _ _) s.1
    omega
  have hK : s.1.length ≤ n := (length_le_listBitEncodingSize accTermBits s.1).trans (by omega)
  have h0 : RootG n n (2 ^ n) s := by
    refine ⟨hS, hK, fun P hP t ht => ⟨AccTerm.tag_le_four P t ht, ?_⟩, le_pow_of_size (by omega)⟩
    have h1 := (elementSize_le_listBitEncodingSize accTermBits hP)
    rw [accTermBits_size] at h1
    have h2 := (elementSize_le_listBitEncodingSize accTokBits ht).trans h1
    have h3 : accTokBits.size t = (prodBitEncoding natBitEncoding natBitEncoding).size t := rfl
    exact le_pow_of_size ((prod_snd_size_le natBitEncoding natBitEncoding t).trans (by omega))
  have hstate : stateAfter (fun x => rootStep x.1 x.2) s consumed = consumed.foldl rootStep s := rfl
  rw [hstate]
  obtain ⟨g1, g2, g3, g4⟩ := rootG_foldl consumed n n (2 ^ n) s h0
  have hsz := size_stack_le (M := 2 ^ n + n + 4) (consumed.foldl rootStep s).1 fun P hP t ht =>
    ⟨(g3 P hP t ht).1.trans (by omega), (g3 P hP t ht).2.trans (by omega)⟩
  have hnv : natBitEncoding.size (consumed.foldl rootStep s).2 ≤ natBitEncoding.size (2 ^ n + n + 4) :=
    natBitEncoding_size_mono (by omega)
  have hb : rootStateBits.size (consumed.foldl rootStep s) =
      2 * (listBitEncoding accTermBits).size (consumed.foldl rootStep s).1 + 1 +
        natBitEncoding.size (consumed.foldl rootStep s).2 := prodBitEncoding_size _ _ _
  have hS' : ((consumed.foldl rootStep s).1.map fun P => P.tokens.length).sum ≤ n + 3 * n := by omega
  have hK' : (consumed.foldl rootStep s).1.length ≤ n + n := by omega
  have hm := Nat.mul_le_mul_left (2 * (3 * natBitEncoding.size (2 ^ n + n + 4) + 2)) hS'
  calc rootStateBits.size (consumed.foldl rootStep s)
      ≤ 2 * (2 * (2 * (3 * natBitEncoding.size (2 ^ n + n + 4) + 2) * (n + 3 * n) + 3 * (n + n) + 1)) + 1 +
          natBitEncoding.size (2 ^ n + n + 4) := by omega
    _ ≤ rootKtConstant * (n + 1) ^ 2 := rootKt_arith n

end CutGraph

end SymPlGH.Record.Direct

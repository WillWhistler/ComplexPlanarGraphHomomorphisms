module

public import SymPlGH.Even.Direct.Compile.CompileProgramMoves
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic.Linarith

/-!
# The size of the states of the elimination

Lemmas 14.23 and 14.37. One step of the
elimination never adds a node or a port, and adds at most `8 (P + 5)²` tokens, `P` the number of
ports; every new token carries a tag at most `9`, the address `e0` or an address of the ribbon table
(`elimStepT_bounds`). Hence after `j` steps from a list of nodes with `P` ports and `T` tokens there
are at most `T + j · 8 (P + 5)²` tokens, each of bit size linear in the input, and the encoded state
is bounded by a polynomial of degree four in the size of the input of the fold
(`elimStep_prefixBound`). The elimination is the threaded fold of `elimStepProgram` over the
contexts of its steps (`eliminateProgram`, whose run is `eliminateT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct


/-- The numbers of a token have at most `m` bits. -/
def TokOK (m : ℕ) (t : CToken) : Prop :=
  natBitEncoding.size t.1 ≤ m ∧ natBitEncoding.size t.2.1 ≤ m ∧ natBitEncoding.size t.2.2.1.1 ≤ m ∧ natBitEncoding.size t.2.2.2.1 ≤ m

/-- All tokens of a list have numbers of at most `m` bits. -/
def TokListOK (m : ℕ) (l : List CToken) : Prop := ∀ t ∈ l, TokOK m t

/-- The empty token list is bounded. -/
@[simp] theorem tokListOK_nil (m : ℕ) : TokListOK m [] := fun _ h => absurd h List.not_mem_nil

/-- A token list headed by `t` is bounded exactly when `t` and the rest are. -/
@[simp] theorem tokListOK_cons (m : ℕ) (t : CToken) (l : List CToken) :
    TokListOK m (t :: l) ↔ TokOK m t ∧ TokListOK m l := by
  simp [TokListOK]

/-- A concatenation of token lists is bounded exactly when both parts are. -/
@[simp] theorem tokListOK_append (m : ℕ) (l l' : List CToken) :
    TokListOK m (l ++ l') ↔ TokListOK m l ∧ TokListOK m l' := by
  simp [TokListOK, or_imp, forall_and]

/-- The context of a move has numbers of at most `m` bits. -/
def MoveOK (m e0 : ℕ) (addr : ℕ → ℕ) : Prop := natBitEncoding.size 9 ≤ m ∧ natBitEncoding.size e0 ≤ m ∧ ∀ e, natBitEncoding.size (addr e) ≤ m

/-- Under a move bound, every number up to `9` has bit size at most `m`. -/
theorem MoveOK.small {m e0 : ℕ} {addr : ℕ → ℕ} (h : MoveOK m e0 addr) {t : ℕ} (ht : t ≤ 9) : natBitEncoding.size t ≤ m :=
  (natBitEncoding_size_mono ht).trans h.1

/-- Under a move bound, a token with a small tag at the address of a port is bounded. -/
theorem MoveOK.tok {m e0 : ℕ} {addr : ℕ → ℕ} (h : MoveOK m e0 addr) {t : ℕ} (ht : t ≤ 9) (p : ℕ × Bool) :
    TokOK m (t,0,portAt addr p,(0,false)) :=
  ⟨h.small ht,h.small (t := 0) (by omega),h.2.2 p.1,h.small (t := 0) (by omega)⟩

/-- Under a move bound, a token with a small tag at the mate of a port is bounded. -/
theorem MoveOK.tok_mate {m e0 : ℕ} {addr : ℕ → ℕ} (h : MoveOK m e0 addr) {t : ℕ} (ht : t ≤ 9) (p : ℕ × Bool) :
    TokOK m (t,0,mate (portAt addr p),(0,false)) :=
  ⟨h.small ht,h.small (t := 0) (by omega),h.2.2 p.1,h.small (t := 0) (by omega)⟩

/-- Under a move bound, a constant token with a small tag is bounded. -/
theorem MoveOK.const {m e0 : ℕ} {addr : ℕ → ℕ} (h : MoveOK m e0 addr) {t : ℕ} (ht : t ≤ 9) :
    TokOK m (t,0,(0,false),(0,false)) :=
  ⟨h.small ht,h.small (t := 0) (by omega),h.small (t := 0) (by omega),h.small (t := 0) (by omega)⟩

/-! ## One move -/

section Moves

variable {m e0 : ℕ} {addr : ℕ → ℕ}

/-- The tokens of an identity row are bounded. -/
theorem idRowT_ok (h : MoveOK m e0 addr) (row : List (ℕ × Bool)) : TokListOK m (idRowT e0 addr row) := by
  intro t ht
  simp only [idRowT, List.mem_append, List.mem_map, List.mem_cons, List.mem_replicate] at ht
  rcases ht with ⟨p,_,rfl⟩ | rfl | ⟨_,rfl⟩
  · exact h.tok (by omega) p
  · exact ⟨h.small (t := 3) (by omega),h.small (t := 0) (by omega),h.2.1,h.small (t := 0) (by omega)⟩
  · exact h.const (by omega)

/-- An identity row has two tokens per port plus one. -/
theorem length_idRowT (row : List (ℕ × Bool)) : (idRowT e0 addr row).length = 2 * row.length + 1 := by
  simp [idRowT]
  omega

/-- Rotating a node keeps its tokens bounded. -/
theorem rotNodeT_ok (h : MoveOK m e0 addr) (p : ℕ × Bool) (row : List (ℕ × Bool)) {t : List CToken}
    (ht : TokListOK m t) : TokListOK m (rotNodeT e0 addr p row t) := by
  have a1 : TokOK m (cupTok (mate (portAt addr p))) := h.tok_mate (by omega) p
  have a2 : TokOK m (idTok (mate (portAt addr p))) := h.tok_mate (by omega) p
  have a3 : TokOK m (idTok (portAt addr p)) := h.tok (by omega) p
  have a4 : TokOK m (capTok (portAt addr p)) := h.tok (by omega) p
  have a5 : TokOK m tensTok := h.const (by omega)
  have a6 : TokOK m compTok := h.const (by omega)
  have a7 := idRowT_ok h row
  simp only [rotNodeT, tokListOK_append, tokListOK_cons, tokListOK_nil, and_true, a1, a2, a3, a4, a5, a6, a7, ht]

/-- Rotating a node adds two tokens per port plus twelve. -/
theorem length_rotNodeT (p : ℕ × Bool) (row : List (ℕ × Bool)) (t : List CToken) :
    (rotNodeT e0 addr p row t).length = t.length + 2 * row.length + 12 := by
  simp [rotNodeT, length_idRowT]
  omega

variable (e0 addr) in
/-- Rotating a node permutes its row and adds a bounded number of tokens per step. -/
theorem rotKT_props : ∀ (k : ℕ) (row : List (ℕ × Bool)) (t : List CToken),
    (rotKT e0 addr k (row,t)).1.Perm row ∧
      (rotKT e0 addr k (row,t)).2.length ≤ t.length + k * (2 * row.length + 10)
  | 0, row, t => by simp [rotKT]
  | k + 1, [], t => by simp [rotKT]
  | k + 1, p :: r, t => by
    obtain ⟨h1,h2⟩ := rotKT_props k (r ++ [p]) (rotNodeT e0 addr p r t)
    rw [rotKT]
    refine ⟨h1.trans (List.perm_append_singleton p r),?_⟩
    rw [length_rotNodeT] at h2
    simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢
    nlinarith

/-- Iterated rotation keeps the tokens bounded. -/
theorem rotKT_ok (h : MoveOK m e0 addr) : ∀ (k : ℕ) (row : List (ℕ × Bool)) (t : List CToken),
    TokListOK m t → TokListOK m (rotKT e0 addr k (row,t)).2
  | 0, row, t, ht => ht
  | k + 1, [], t, ht => ht
  | k + 1, p :: r, t, ht => by
    rw [rotKT]
    exact rotKT_ok h k (r ++ [p]) _ (rotNodeT_ok h p r ht)

/-- Capping a node keeps its tokens bounded. -/
theorem capNodeT_ok (h : MoveOK m e0 addr) (p : ℕ × Bool) (row : List (ℕ × Bool)) {t : List CToken}
    (ht : TokListOK m t) : TokListOK m (capNodeT e0 addr p row t) := by
  have a4 : TokOK m (capTok (portAt addr p)) := h.tok (by omega) p
  have a5 : TokOK m tensTok := h.const (by omega)
  have a6 : TokOK m compTok := h.const (by omega)
  have a7 := idRowT_ok h row
  simp only [capNodeT, tokListOK_append, tokListOK_cons, tokListOK_nil, and_true, a4, a5, a6, a7, ht]

/-- Capping a node adds two tokens per port plus four. -/
theorem length_capNodeT (p : ℕ × Bool) (row : List (ℕ × Bool)) (t : List CToken) :
    (capNodeT e0 addr p row t).length = t.length + 2 * row.length + 4 := by
  simp [capNodeT, length_idRowT]
  omega

/-- The growth of the tokens in one step, for `P` ports. -/
def stepGrowth (P : ℕ) : ℕ := 8 * (P + 5) ^ 2

/-- The step growth is monotone. -/
theorem stepGrowth_mono {P Q : ℕ} (h : P ≤ Q) : stepGrowth P ≤ stepGrowth Q := by
  unfold stepGrowth
  have : (P + 5) ^ 2 ≤ (Q + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

variable (e0 addr) in
/-- Fusing two nodes takes ports from both, does not increase the ports, and adds a bounded number
of tokens. -/
theorem fuseNodesT_bounds (e : ℕ) (b : Bool) (x y : TNode) :
    (∀ q ∈ (fuseNodesT e0 addr e b x y).1, q ∈ x.1 ∨ q ∈ y.1) ∧
      (fuseNodesT e0 addr e b x y).1.length ≤ x.1.length + y.1.length ∧
      (fuseNodesT e0 addr e b x y).2.length ≤ x.2.length + y.2.length + stepGrowth (x.1.length + y.1.length) := by
  obtain ⟨xr,xt⟩ := x
  obtain ⟨yr,yt⟩ := y
  obtain ⟨px,lx⟩ := rotKT_props e0 addr (xr.idxOf (e,b) + 1) xr xt
  obtain ⟨py,ly⟩ := rotKT_props e0 addr (yr.idxOf (e,!b)) yr yt
  set x' := rotKT e0 addr (xr.idxOf (e,b) + 1) (xr,xt) with hx'
  set y' := rotKT e0 addr (yr.idxOf (e,!b)) (yr,yt) with hy'
  obtain ⟨pt,lt⟩ := rotKT_props e0 addr (x'.1.length - 1) (x'.1 ++ y'.1) (x'.2 ++ y'.2 ++ [tensTok])
  have ix : xr.idxOf (e,b) ≤ xr.length := List.idxOf_le_length
  have iy : yr.idxOf (e,!b) ≤ yr.length := List.idxOf_le_length
  have lx1 : x'.1.length = xr.length := px.length_eq
  have ly1 : y'.1.length = yr.length := py.length_eq
  simp only [fuseNodesT, ← hx', ← hy']
  set t := rotKT e0 addr (x'.1.length - 1) (x'.1 ++ y'.1,x'.2 ++ y'.2 ++ [tensTok])
  have lt1 : t.1.length = xr.length + yr.length := by rw [pt.length_eq, List.length_append, lx1, ly1]
  refine ⟨fun q hq => ?_,?_,?_⟩
  · have hq' := (pt.mem_iff).mp (List.mem_of_mem_drop hq)
    rcases List.mem_append.mp hq' with hq'' | hq''
    · exact Or.inl ((px.mem_iff).mp hq'')
    · exact Or.inr ((py.mem_iff).mp hq'')
  · simp only [List.length_drop, lt1]
    omega
  · rw [length_capNodeT]
    simp only [List.length_drop, lt1, List.length_append, List.length_cons, List.length_nil, lx1, ly1] at lt ⊢
    unfold stepGrowth
    have a1 : (xr.idxOf (e,b) + 1) * (2 * xr.length + 10) ≤ (xr.length + yr.length + 1) * (2 * (xr.length + yr.length) + 10) :=
      Nat.mul_le_mul (by omega) (by omega)
    have a2 : yr.idxOf (e,!b) * (2 * yr.length + 10) ≤ (xr.length + yr.length + 1) * (2 * (xr.length + yr.length) + 10) :=
      Nat.mul_le_mul (by omega) (by omega)
    have a3 : (xr.length - 1) * (2 * (xr.length + yr.length) + 10) ≤
        (xr.length + yr.length + 1) * (2 * (xr.length + yr.length) + 10) := Nat.mul_le_mul (by omega) (le_refl _)
    have hd : xr.length + yr.length - 2 ≤ xr.length + yr.length := Nat.sub_le _ _
    have hq : 3 * ((xr.length + yr.length + 1) * (2 * (xr.length + yr.length) + 10)) + 2 * (xr.length + yr.length) + 5 ≤
        8 * (xr.length + yr.length + 5) ^ 2 := by nlinarith
    generalize (xr.length + yr.length + 1) * (2 * (xr.length + yr.length) + 10) = Q at a1 a2 a3 hq
    generalize 8 * (xr.length + yr.length + 5) ^ 2 = G at hq ⊢
    generalize (xr.idxOf (e,b) + 1) * (2 * xr.length + 10) = u at a1 lx
    generalize yr.idxOf (e,!b) * (2 * yr.length + 10) = v at a2 ly
    generalize (xr.length - 1) * (2 * (xr.length + yr.length) + 10) = w at a3 lt
    omega

/-- Fusing two nodes keeps their tokens bounded. -/
theorem fuseNodesT_ok (h : MoveOK m e0 addr) (e : ℕ) (b : Bool) (x y : TNode) (hx : TokListOK m x.2)
    (hy : TokListOK m y.2) : TokListOK m (fuseNodesT e0 addr e b x y).2 := by
  simp only [fuseNodesT]
  refine capNodeT_ok h _ _ (rotKT_ok h _ _ _ ?_)
  simp only [tokListOK_append, tokListOK_cons, tokListOK_nil, and_true]
  exact ⟨⟨rotKT_ok h _ _ _ hx,rotKT_ok h _ _ _ hy⟩,h.const (by omega)⟩

variable (e0 addr) in
/-- Capping a loop takes ports from the node, does not increase them, and adds a bounded number of
tokens. -/
theorem capLoopT_bounds (e : ℕ) (b : Bool) (x : TNode) :
    (∀ q ∈ (capLoopT e0 addr e b x).1, q ∈ x.1) ∧ (capLoopT e0 addr e b x).1.length ≤ x.1.length ∧
      (capLoopT e0 addr e b x).2.length ≤ x.2.length + stepGrowth x.1.length := by
  obtain ⟨xr,xt⟩ := x
  obtain ⟨px,lx⟩ := rotKT_props e0 addr (xr.idxOf (e,b)) xr xt
  have ix : xr.idxOf (e,b) ≤ xr.length := List.idxOf_le_length
  have lx1 := px.length_eq
  simp only [capLoopT]
  refine ⟨fun q hq => (px.mem_iff).mp (List.mem_of_mem_drop hq),?_,?_⟩
  · simp only [List.length_drop, lx1]
    omega
  · rw [length_capNodeT]
    simp only [List.length_drop, lx1] at lx ⊢
    unfold stepGrowth
    have a1 : xr.idxOf (e,b) * (2 * xr.length + 10) ≤ (xr.length + 1) * (2 * xr.length + 10) :=
      Nat.mul_le_mul (by omega) (le_refl _)
    have hq : (xr.length + 1) * (2 * xr.length + 10) + 2 * xr.length + 4 ≤ 8 * (xr.length + 5) ^ 2 := by nlinarith
    generalize (xr.length + 1) * (2 * xr.length + 10) = Q at a1 hq
    generalize 8 * (xr.length + 5) ^ 2 = G at hq ⊢
    generalize xr.idxOf (e,b) * (2 * xr.length + 10) = u at a1 lx
    omega

/-- Capping a loop keeps the tokens bounded. -/
theorem capLoopT_ok (h : MoveOK m e0 addr) (e : ℕ) (b : Bool) (x : TNode) (hx : TokListOK m x.2) :
    TokListOK m (capLoopT e0 addr e b x).2 :=
  capNodeT_ok h _ _ (rotKT_ok h _ _ _ hx)

end Moves

/-! ## One step -/

/-- The number of ports of a list of nodes. -/
def portCount (s : List TNode) : ℕ := (s.map fun x => x.1.length).sum

/-- The number of tokens of a list of nodes. -/
def tokCount (s : List TNode) : ℕ := (s.map fun x => x.2.length).sum

/-- The invariant of the states: ports and tokens with numbers of at most `m` bits. -/
def StateOK (m : ℕ) (s : List TNode) : Prop :=
  (∀ x ∈ s, ∀ q ∈ x.1, natBitEncoding.size q.1 ≤ m) ∧ ∀ x ∈ s, TokListOK m x.2

/-- An elimination step keeps the state bounded, does not increase the nodes, and bounds the growth
of ports and tokens. -/
theorem elimStepT_bounds {m e0 : ℕ} {addr : ℕ → ℕ} (h : MoveOK m e0 addr) (s : List TNode) (hs : StateOK m s) :
    StateOK m (elimStepT e0 addr s) ∧ (elimStepT e0 addr s).length ≤ s.length ∧
      portCount (elimStepT e0 addr s) ≤ portCount s ∧
      tokCount (elimStepT e0 addr s) ≤ tokCount s + stepGrowth (portCount s) := by
  unfold elimStepT
  cases hf : fuseSplit s with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    simp only
    obtain ⟨perm,-,-⟩ := fuseSplit_spec hf
    obtain ⟨mem,lr,lt⟩ := fuseNodesT_bounds e0 addr p.1 p.2 x y
    have hpc : portCount s = x.1.length + y.1.length + portCount rest := by
      unfold portCount; rw [(perm.map _).sum_eq]; simp; omega
    have htc : tokCount s = x.2.length + y.2.length + tokCount rest := by
      unfold tokCount; rw [(perm.map _).sum_eq]; simp; omega
    have hm : ∀ z, z ∈ x :: y :: rest → z ∈ s := fun z hz => perm.symm.mem_iff.mp hz
    refine ⟨⟨fun z hz q hq => ?_,fun z hz => ?_⟩,?_,?_,?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · rcases mem q hq with hq | hq
        · exact hs.1 x (hm x (by simp)) q hq
        · exact hs.1 y (hm y (by simp)) q hq
      · exact hs.1 z (hm z (by simp [hz])) q hq
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact fuseNodesT_ok h _ _ x y (hs.2 x (hm x (by simp))) (hs.2 y (hm y (by simp)))
      · exact hs.2 z (hm z (by simp [hz]))
    · rw [perm.length_eq]; simp
    · rw [hpc]; unfold portCount; simp only [List.map_cons, List.sum_cons]; omega
    · rw [htc, hpc]; unfold tokCount; simp only [List.map_cons, List.sum_cons]
      have := stepGrowth_mono (P := x.1.length + y.1.length) (Q := x.1.length + y.1.length + portCount rest) (by omega)
      omega
  | none =>
    simp only
    cases hc : capSplit s with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      simp only
      obtain ⟨perm,-,-⟩ := capSplit_spec hc
      obtain ⟨mem,lr,lt⟩ := capLoopT_bounds e0 addr p.1 p.2 x
      have hpc : portCount s = x.1.length + portCount rest := by
        unfold portCount; rw [(perm.map _).sum_eq]; simp
      have htc : tokCount s = x.2.length + tokCount rest := by
        unfold tokCount; rw [(perm.map _).sum_eq]; simp
      have hm : ∀ z, z ∈ x :: rest → z ∈ s := fun z hz => perm.symm.mem_iff.mp hz
      refine ⟨⟨fun z hz q hq => ?_,fun z hz => ?_⟩,?_,?_,?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hs.1 x (hm x (by simp)) q (mem q hq)
        · exact hs.1 z (hm z (by simp [hz])) q hq
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact capLoopT_ok h _ _ x (hs.2 x (hm x (by simp)))
        · exact hs.2 z (hm z (by simp [hz]))
      · rw [perm.length_eq]; simp
      · rw [hpc]; unfold portCount; simp only [List.map_cons, List.sum_cons]; omega
      · have e1 : tokCount (capLoopT e0 addr p.1 p.2 x :: rest) = (capLoopT e0 addr p.1 p.2 x).2.length +
            tokCount rest := by simp [tokCount]
        rw [e1, htc, hpc]
        have := stepGrowth_mono (P := x.1.length) (Q := x.1.length + portCount rest) (by omega)
        omega
    | none => simp only; exact ⟨hs,le_refl _,le_refl _,Nat.le_add_right _ _⟩

/-! ## Contexts and the fold -/

/-- The numbers of a context have at most `m` bits. -/
def CtxOK (m : ℕ) (c : Ctx) : Prop := natBitEncoding.size 9 ≤ m ∧ natBitEncoding.size c.1 ≤ m ∧ ∀ v ∈ c.2.2, natBitEncoding.size v ≤ m

/-- A bounded context gives a move bound. -/
theorem CtxOK.move {m : ℕ} {c : Ctx} (h : CtxOK m c) : MoveOK m c.1 (ctxAddr c) := by
  refine ⟨h.1,h.2.1,fun e => ?_⟩
  unfold ctxAddr tblAddr
  cases hv : c.2.2[c.2.1.idxOf e]? with
  | none => exact (natBitEncoding_size_mono (Nat.zero_le 9)).trans h.1
  | some v => exact h.2.2 v (List.mem_of_getElem? hv)

/-- The step growth times the number of steps is monotone in both. -/
theorem stepGrowth_mul_mono {j j' P P' : ℕ} (hj : j ≤ j') (hP : P ≤ P') : j * stepGrowth P ≤ j' * stepGrowth P' :=
  Nat.mul_le_mul hj (stepGrowth_mono hP)

/-- The steps of the elimination along a list of contexts. -/
def elimFoldT (cs : List Ctx) (s : List TNode) : List TNode := cs.foldl (fun s c => elimStepT c.1 (ctxAddr c) s) s

/-- Folding the elimination step keeps the state bounded and bounds its growth. -/
theorem fold_bounds {m : ℕ} : ∀ (cs : List Ctx) (s : List TNode), (∀ c ∈ cs, CtxOK m c) → StateOK m s →
    StateOK m (elimFoldT cs s) ∧ (elimFoldT cs s).length ≤ s.length ∧ portCount (elimFoldT cs s) ≤ portCount s ∧
      tokCount (elimFoldT cs s) ≤ tokCount s + cs.length * stepGrowth (portCount s)
  | [], s, _, hs => ⟨hs,le_refl _,le_refl _,by simp [elimFoldT]⟩
  | c :: cs, s, hc, hs => by
    obtain ⟨h1,h2,h3,h4⟩ := elimStepT_bounds (hc c (by simp)).move s hs
    obtain ⟨g1,g2,g3,g4⟩ := fold_bounds cs _ (fun c' hc' => hc c' (by simp [hc'])) h1
    have e : elimFoldT (c :: cs) s = elimFoldT cs (elimStepT c.1 (ctxAddr c) s) := rfl
    rw [e]
    refine ⟨g1,g2.trans h2,g3.trans h3,?_⟩
    have := stepGrowth_mul_mono (j := cs.length) (le_refl _) h3
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## Bit sizes -/

/-- The bit size of a list is at most twice the sum of the bounds on its entries plus its length
plus one. -/
theorem listSize_le_sum {α : Type} (e : BitEncoding α) (f : α → ℕ) (hf : ∀ a, e.size a ≤ f a) :
    ∀ l : List α, (listBitEncoding e).size l ≤ 2 * ((l.map f).sum + l.length + 1)
  | [] => by simp [listBitEncoding_size, listEncodingTokenCount]
  | a :: l => by
    have ih := listSize_le_sum e f hf l
    rw [listBitEncoding_size] at ih ⊢
    simp only [listEncodingTokenCount, List.map_cons, List.sum_cons, List.length_cons]
    have := hf a
    omega

/-- The sum of lower bounds on the entries plus the length is at most the bit size of the list. -/
theorem sum_le_listSize {α : Type} (e : BitEncoding α) (f : α → ℕ) (hf : ∀ a, f a ≤ e.size a) :
    ∀ l : List α, (l.map f).sum + l.length ≤ (listBitEncoding e).size l
  | [] => by simp
  | a :: l => by
    have ih := sum_le_listSize e f hf l
    rw [listBitEncoding_size] at ih ⊢
    simp only [listEncodingTokenCount, List.map_cons, List.sum_cons, List.length_cons]
    have := hf a
    omega

/-- A bounded token has bit size at most `10 m + 9`. -/
theorem tokSize_le {m : ℕ} {t : CToken} (h : TokOK m t) : ctokenBits.size t ≤ 10 * m + 9 := by
  obtain ⟨a,b,⟨c,d⟩,⟨e,f⟩⟩ := t
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only at h1 h2 h3 h4
  simp only [prodBitEncoding_size, boolBitEncoding_size]
  omega

/-- A node with bounded ports and tokens has size linear in its numbers of ports and tokens. -/
theorem nodeSize_le {m : ℕ} (x : TNode) (hp : ∀ q ∈ x.1, natBitEncoding.size q.1 ≤ m) (ht : TokListOK m x.2) :
    NodeB.size x ≤ (20 * m + 20) * (x.1.length + x.2.length + 1) := by
  have hr : RB.size x.1 ≤ 2 * (x.1.length * (2 * m + 2 + 1) + 1) := listBitEncoding_size_le _ _ _ (by
    intro q hq
    obtain ⟨a,b⟩ := q
    simp only [prodBitEncoding_size, boolBitEncoding_size]
    have := hp (a,b) hq
    simp only at this
    omega)
  have ht' : TB.size x.2 ≤ 2 * (x.2.length * (10 * m + 9 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun t h => tokSize_le (ht t h)
  have hx : NodeB.size x = 2 * RB.size x.1 + 1 + TB.size x.2 := prodBitEncoding_size _ _ _
  rw [hx]
  nlinarith

/-- A bounded state has size linear in its numbers of ports, tokens and nodes. -/
theorem stateSize_le {m : ℕ} (s : List TNode) (hs : StateOK m s) :
    nodesB.size s ≤ (40 * m + 42) * (portCount s + tokCount s + s.length + 1) := by
  have key : ∀ l : List TNode, (∀ x ∈ l, ∀ q ∈ x.1, natBitEncoding.size q.1 ≤ m) → (∀ x ∈ l, TokListOK m x.2) →
      (l.map NodeB.size).sum ≤ (20 * m + 20) * (portCount l + tokCount l + l.length) := by
    intro l h1 h2
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := nodeSize_le x (h1 x (by simp)) (h2 x (by simp))
      have := ih (fun y hy => h1 y (by simp [hy])) (fun y hy => h2 y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, portCount, tokCount, List.length_cons] at this hx ⊢
      nlinarith
  have hl : nodesB.size s ≤ 2 * ((s.map NodeB.size).sum + s.length + 1) :=
    listSize_le_sum NodeB NodeB.size (fun _ => le_refl _) s
  have := key s hs.1 hs.2
  have e : (40 * m + 42) * (portCount s + tokCount s + s.length + 1) =
      2 * ((20 * m + 20) * (portCount s + tokCount s + s.length)) + 2 * (portCount s + tokCount s + s.length) +
        40 * m + 42 := by ring
  rw [e]
  omega

/-! ## The prefix bound and the fold -/

/-- The inputs of the elimination fold: the nodes and the contexts of the steps. -/
abbrev elimInputB : BitEncoding (List TNode × List Ctx) := TM2ThreadedListFold.inputEncoding nodesB CtxB

/-- A state of bit size at most `n` is bounded by `n`. -/
theorem stateOK_input (s : List TNode) {n : ℕ} (hn : nodesB.size s ≤ n) : StateOK n s := by
  refine ⟨fun x hx q hq => ?_,fun x hx t ht => ?_⟩
  · have h1 : NodeB.size x ≤ nodesB.size s := elementSize_le_listBitEncodingSize NodeB hx
    have h2 : PB.size q ≤ RB.size x.1 := elementSize_le_listBitEncodingSize PB hq
    have h3 : NodeB.size x = 2 * RB.size x.1 + 1 + TB.size x.2 := prodBitEncoding_size _ _ _
    have h4 : PB.size q = 2 * natBitEncoding.size q.1 + 1 + boolBitEncoding.size q.2 := prodBitEncoding_size _ _ _
    omega
  · have h1 : NodeB.size x ≤ nodesB.size s := elementSize_le_listBitEncodingSize NodeB hx
    have h2 : ctokenBits.size t ≤ TB.size x.2 := elementSize_le_listBitEncodingSize ctokenBits ht
    have h3 : NodeB.size x = 2 * RB.size x.1 + 1 + TB.size x.2 := prodBitEncoding_size _ _ _
    obtain ⟨a,b,⟨c,d⟩,⟨e,f⟩⟩ := t
    have h4 : ctokenBits.size (a,b,(c,d),(e,f)) = 2 * natBitEncoding.size a + 1 + (2 * natBitEncoding.size b + 1 + (2 * (2 * natBitEncoding.size c + 1 + 1) + 1 +
        (2 * natBitEncoding.size e + 1 + 1))) := by
      simp only [prodBitEncoding_size, boolBitEncoding_size]
    refine ⟨?_,?_,?_,?_⟩ <;> simp only <;> omega

/-- The numbers of ports, tokens and nodes are at most the bit size of the state. -/
theorem counts_input (s : List TNode) : portCount s + tokCount s + s.length ≤ nodesB.size s := by
  have h : (s.map fun x => x.1.length + x.2.length).sum + s.length ≤ nodesB.size s :=
    sum_le_listSize NodeB (fun x => x.1.length + x.2.length) (fun x => by
      have h1 : x.1.length ≤ RB.size x.1 := length_le_listBitEncodingSize PB x.1
      have h2 : x.2.length ≤ TB.size x.2 := length_le_listBitEncodingSize ctokenBits x.2
      have h3 : NodeB.size x = 2 * RB.size x.1 + 1 + TB.size x.2 := prodBitEncoding_size _ _ _
      omega) s
  have e : (s.map fun x => x.1.length + x.2.length).sum = portCount s + tokCount s := by
    unfold portCount tokCount
    rw [← List.sum_map_add]
  omega

/-- The bit size of `9` is at most ten. -/
theorem size_nine_le : natBitEncoding.size 9 ≤ 10 := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr (by norm_num)

/-- A context in an input list of bit size at most `n` is bounded by `n + 10`. -/
theorem ctxOK_input {cs : List Ctx} {c : Ctx} (hc : c ∈ cs) {n : ℕ} (hn : (listBitEncoding CtxB).size cs ≤ n) :
    CtxOK (n + 10) c := by
  have h1 : CtxB.size c ≤ (listBitEncoding CtxB).size cs := elementSize_le_listBitEncodingSize CtxB hc
  have h2 : CtxB.size c = 2 * natBitEncoding.size c.1 + 1 + (2 * LNB.size c.2.1 + 1 + LNB.size c.2.2) := by
    simp only [prodBitEncoding_size]
  have h9 := size_nine_le
  refine ⟨by omega,by omega,fun v hv => ?_⟩
  have : natBitEncoding.size v ≤ LNB.size c.2.2 := elementSize_le_listBitEncodingSize NB hv
  omega

/-- The constant of the prefix bound. -/
def elimConstant : ℕ := 204 * 482

/-- **The prefix bound of the elimination fold.** -/
theorem elimStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound nodesB CtxB elimStepProgram.run
      (monomialMajorant elimConstant 4) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding nodesB CtxB).size (s,entries) =
      2 * nodesB.size s + 1 + (listBitEncoding CtxB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding nodesB CtxB).size (s,entries) = n at hin ⊢
  have hS : StateOK (n + 10) s := by
    have := stateOK_input s (n := nodesB.size s) (le_refl _)
    exact ⟨fun x hx q hq => by have := this.1 x hx q hq; omega,
      fun x hx t ht => by
        obtain ⟨a,b,c,d⟩ := this.2 x hx t ht
        exact ⟨by omega,by omega,by omega,by omega⟩⟩
  have hC : ∀ c ∈ consumed, CtxOK (n + 10) c := fun c hc =>
    ctxOK_input (cs := entries) (by rw [hsplit]; exact List.mem_append_left _ hc) (by omega)
  have run : TM2ThreadedListFold.stateAfter elimStepProgram.run s consumed = elimFoldT consumed s := by
    simp only [TM2ThreadedListFold.stateAfter, elimStepProgram_run, elimFoldT]
  rw [run]
  obtain ⟨g1,g2,g3,g4⟩ := fold_bounds consumed s hC hS
  have hsize := stateSize_le _ g1
  have hc0 := counts_input s
  have hlen : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize CtxB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hP : portCount s ≤ n := by omega
  have hG : consumed.length * stepGrowth (portCount s) ≤ (n + 1) * (8 * (5 * (n + 1)) ^ 2) := by
    unfold stepGrowth
    apply Nat.mul_le_mul (by omega)
    have : (portCount s + 5) ^ 2 ≤ (5 * (n + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hsum : portCount (elimFoldT consumed s) + tokCount (elimFoldT consumed s) + (elimFoldT consumed s).length + 1 ≤
      204 * (n + 1) ^ 3 := by
    have e : (n + 1) * (8 * (5 * (n + 1)) ^ 2) = 200 * (n + 1) ^ 3 := by ring
    have hG' : consumed.length * stepGrowth (portCount s) ≤ 200 * (n + 1) ^ 3 := e ▸ hG
    have h3 : n + 1 ≤ (n + 1) ^ 3 :=
      calc (n + 1) = (n + 1) ^ 1 := (pow_one (n + 1)).symm
        _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    generalize (n + 1) ^ 3 = X at hG' h3 ⊢
    generalize consumed.length * stepGrowth (portCount s) = Y at hG' g4
    omega
  have hm : 40 * (n + 10) + 42 ≤ 482 * (n + 1) := by omega
  calc nodesB.size (elimFoldT consumed s)
      ≤ (40 * (n + 10) + 42) * (portCount (elimFoldT consumed s) + tokCount (elimFoldT consumed s) +
          (elimFoldT consumed s).length + 1) := hsize
    _ ≤ (482 * (n + 1)) * (204 * (n + 1) ^ 3) := Nat.mul_le_mul hm hsum
    _ = 204 * 482 * (n + 1) ^ 4 := by ring
    _ = (monomialMajorant elimConstant 4).eval n := by rw [monomialMajorant_eval, elimConstant]


/-- **The elimination**: the threaded fold of one step over the contexts of the steps. -/
def eliminateFold : Program (List TNode × List Ctx) (List TNode) elimInputB nodesB :=
  threadedListFold nodesB CtxB elimStepProgram elimConstant 4 elimStep_prefixBound

/-- Running the program `eliminateFold` on `(s,List.replicate k c)` returns `eliminateT c.1 (ctxAddr
c) k s`. -/
theorem eliminateFold_run (s : List TNode) (c : Ctx) (k : ℕ) :
    eliminateFold.run (s,List.replicate k c) = eliminateT c.1 (ctxAddr c) k s := by
  simp only [eliminateFold, threadedListFold_run, TM2ThreadedListFold.foldWords]
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, elimStepProgram_run, ih]
    rfl

end SymPlGH.Record.Direct.CompileProg

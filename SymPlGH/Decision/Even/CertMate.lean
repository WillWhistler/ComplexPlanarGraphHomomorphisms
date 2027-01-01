module

public import SymPlGH.Decision.Even.CertWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mate of a passage as entry identities

Theorem 42.1, test 2 (coordinate duals with blocks `h^∨_{ki} = (h_{ik})^t`, and
likewise for `j`), with Section 14 (the genuine mate of `p` is the passage through `X^∨` that makes the cups of
`X` natural). The passage through a dual letter is stored in its own slot `Q`; its blocks are the blocks of
the passage `P` through the letter with the colours and the letter indices exchanged,
`h^{X^∨}_{ji}(a, b) = h^X_{ij}(b, a)`. With unit columns `w a` of the letter's dimension this is one entry
identity per colours and indices (`mateIds`, `mate_of_ids`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- The token expression reading `X` between the slots `ku` and `kv` evaluates to the `1 × 1`
    product of the adjoint of the matrix in `ku`, `X` and the matrix in `kv`. -/
theorem ev_entryToks {ku kv r c : ℕ} {kX' : List MTok} {X : FM} (hu : rows ku = r ∧ cols ku = 1)
    (hX : Ev (fOps mat) rows cols kX' (r, c, X)) (hv : rows kv = c ∧ cols kv = 1) :
    Ev (fOps mat) rows cols (bin (bin (slotTok ku ++ [(4, 0, 0)]) kX' 2) (slotTok kv) 2)
      (1, 1, fmul 1 c 1 (fmul 1 r c (fadj r 1 (mat ku)) X) (mat kv)) := by
  have e1 := Ev.mul (Ev.adj (ev_slot (o := fOps mat) (rows := rows) (cols := cols) ku)) hX
    (by simp only; rw [hu.1])
  have e2 := Ev.mul e1 (ev_slot (o := fOps mat) (rows := rows) (cols := cols) kv) (by simp only; rw [hv.1])
  refine e2.congr ?_
  simp [hu.1, hu.2, hv.2, fOps]

variable (d P Q q : ℕ) (u w : ℕ → ℕ)

/-- The tokens of the entry `(a, b)` of a token expression. -/
def entT (X : List MTok) (a b : ℕ) : List MTok := bin (bin (slotTok (w a) ++ [(4, 0, 0)]) X 2) (slotTok (w b)) 2

/-- **The mate identities** of the passages `P` (letter) and `Q` (dual letter). -/
def mateIds : List (List MTok × List MTok) :=
  (List.range q).flatMap fun j => (List.range q).flatMap fun i => (List.range d).flatMap fun a =>
    (List.range d).map fun b =>
      (entT w (blockToks d Q (u j) (u i)) a b, entT w (blockToks d P (u i) (u j)) b a)

variable {d P Q q u w}

/-- **The mate identities give the mate law**: the blocks through the dual letter are the blocks through the
letter with the colours and the indices exchanged. -/
theorem mate_of_ids (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hw : ∀ a < d, rows (w a) = d ∧ cols (w a) = 1 ∧ mat (w a) = unitCol d a)
    (hP : rows P = d * q ∧ cols P = q * d) (hQ : rows Q = d * q ∧ cols Q = q * d)
    (h : ∀ e ∈ mateIds d P Q q u w, PairAt mat rows cols e) :
    ∀ j i a b, passBlock (mat Q) q d j i a b = passBlock (mat P) q d i j b a := by
  intro j i a b
  by_cases hc : j < q ∧ i < q ∧ a < d ∧ b < d
  · obtain ⟨hj, hi, ha, hb⟩ := hc
    rw [passBlock_eq hj hi, passBlock_eq hi hj]
    have eQ := ev_entryToks ⟨(hw a ha).1, (hw a ha).2.1⟩
      (ev_blockToks hj hi (hu j hj) (hu i hi) hQ) ⟨(hw b hb).1, (hw b hb).2.1⟩
    have eP := ev_entryToks ⟨(hw b hb).1, (hw b hb).2.1⟩
      (ev_blockToks hi hj (hu i hi) (hu j hj) hP) ⟨(hw a ha).1, (hw a ha).2.1⟩
    have hm : (entT w (blockToks d Q (u j) (u i)) a b, entT w (blockToks d P (u i) (u j)) b a) ∈
        mateIds d P Q q u w :=
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
        List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩⟩⟩⟩
    have := pairAt_eq eQ eP (h _ hm)
    have e := congrFun (congrFun this 0) 0
    simp only [fbox, zero_lt_one, and_self, ↓reduceIte, (hw a ha).2.2, (hw b hb).2.2] at e
    rw [entryToks_apply ha hb, entryToks_apply hb ha] at e
    exact e
  · have c2 : ¬ (i < q ∧ j < q ∧ b < d ∧ a < d) := fun h' => hc ⟨h'.2.1, h'.1, h'.2.2.2, h'.2.2.1⟩
    simp only [passBlock, hc, c2, ↓reduceIte]

/-! ### The cube of a letter -/

/-- The tokens of the entry `(r, c)` of the slot `S` with unit columns `v`. -/
def entS (v : ℕ → ℕ) (S r c : ℕ) : List MTok := bin (bin (slotTok (v r) ++ [(4, 0, 0)]) (slotTok S) 2) (slotTok (v c)) 2

/-- One side of the cube: `Σ_{f,c} σ(f, c; y, x) h^1_{k f} h^2_{l c}`, summed over `z = f q + c`. -/
def cubeSide (d q : ℕ) (u v : ℕ → ℕ) (S A B y x k l : ℕ) : List MTok :=
  sumToks ((List.range (q * q)).map fun z =>
    bin (entS v S z (y * q + x)) (bin (blockToks d A (u k) (u (z / q))) (blockToks d B (u l) (u (z % q))) 2) 3)

/-- The other side of the cube: `Σ_{v,k'} σ(k, l; v, k') h^1_{v y} h^2_{k' x}`, summed over `z = v q + k'`. -/
def cubeSideR (d q : ℕ) (u v : ℕ → ℕ) (S A B k l y x : ℕ) : List MTok :=
  sumToks ((List.range (q * q)).map fun z =>
    bin (entS v S (k * q + l) z) (bin (blockToks d A (u (z / q)) (u y)) (blockToks d B (u (z % q)) (u x)) 2) 3)

/-- **The cube identities of a letter** (Theorems 14.1 and 42.1 test 2, the source-1 cube): with the
passages `L`, `R` of the two strands through the letter and the crossings `Sa`, `Sb` at the two ends of its
source path, `Σ_{f,c} σa(f,c;y,x) h^L_{kf} h^R_{lc} = Σ_{v,k'} σb(k,l;v,k') h^R_{vy} h^L_{k'x}`. -/
def cubeIds (d q : ℕ) (u v : ℕ → ℕ) (L R Sa Sb : ℕ) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun y => (List.range q).flatMap fun x => (List.range q).flatMap fun k =>
    (List.range q).map fun l => (cubeSide d q u v Sa L R y x k l, cubeSideR d q u v Sb R L k l y x)

/-- The Kronecker product of a `1 × 1` matrix `X` with a boxed `V` is `X₀₀ • V`. -/
theorem fkron_one {r c : ℕ} {X V : FM} (hV : Boxed r c V) :
    fkron 1 1 r c X V = X 0 0 • V :=
  fkron_one_one hV

/-- The entry program of a matrix at `(r, c)` evaluates to that entry. -/
theorem ev_entS {v : ℕ → ℕ} {S n r c : ℕ} (hr : r < n) (hc : c < n)
    (hv : ∀ a < n, rows (v a) = n ∧ cols (v a) = 1 ∧ mat (v a) = unitCol n a) (hS : rows S = n ∧ cols S = n) :
    ∃ X : FM, Ev (fOps mat) rows cols (entS v S r c) (1, 1, X) ∧ X 0 0 = mat S r c := by
  have eS : Ev (fOps mat) rows cols (slotTok S) (n, n, mat S) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) S
    rw [hS.1, hS.2] at this
    exact this
  refine ⟨_, ev_entryToks ⟨(hv r hr).1, (hv r hr).2.1⟩ eS ⟨(hv c hc).1, (hv c hc).2.1⟩, ?_⟩
  rw [(hv r hr).2.2, (hv c hc).2.2]
  exact entryToks_apply hr hc _

/-- The sum of a `flatMap` is the sum of the sums. -/
theorem list_sum_flatMap' {M : Type*} [AddCommMonoid M] (l : List ℕ) (f : ℕ → List M) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

variable {u v : ℕ → ℕ} {d q : ℕ}

/-- The value of one side of the cube. -/
def cubeVal (mat : ℕ → FM) (d q S A B y x k l : ℕ) : FM :=
  ((List.range (q * q)).map fun z => mat S z (y * q + x) •
    fmul d d d (blockOf (mat A) q d k (z / q)) (blockOf (mat B) q d l (z % q))).sum

/-- The left cube side token expression evaluates to the cube value. -/
theorem ev_cubeSide (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    {S A B : ℕ} (hS : rows S = q * q ∧ cols S = q * q) (hA : rows A = d * q ∧ cols A = q * d)
    (hB : rows B = d * q ∧ cols B = q * d) {y x k l : ℕ} (hy : y < q) (hx : x < q) (hk : k < q) (hl : l < q) :
    Ev (fOps mat) rows cols (cubeSide d q u v S A B y x k l) (d, d, cubeVal mat d q S A B y x k l) := by
  have hyx : y * q + x < q * q := by nlinarith
  unfold cubeSide cubeVal
  refine ev_sumToks (fun _ _ _ _ => rfl) (r := d) (c := d)
    (F := fun z => mat S z (y * q + x) • fmul d d d (blockOf (mat A) q d k (z / q)) (blockOf (mat B) q d l (z % q)))
    (fun z => boxed_smul _ (boxed_fmul _ _ _ _ _)) _ (by simp; positivity) ?_
  intro z hz
  have hz' := List.mem_range.1 hz
  have hzq : z / q < q := by rw [Nat.div_lt_iff_lt_mul hq]; exact hz'
  have hzm : z % q < q := Nat.mod_lt _ hq
  obtain ⟨X, eX, hX0⟩ := ev_entS hz' hyx hv hS
  have eM := Ev.mul (ev_blockToks hk hzq (hu k hk) (hu _ hzq) hA) (ev_blockToks hl hzm (hu l hl) (hu _ hzm) hB) rfl
  refine (Ev.kron eX eM).congr ?_
  simp only [one_mul, fOps]
  rw [fkron_one (boxed_fmul _ _ _ _ _), hX0]

/-- The sum of `g` over `List.range n` is the sum over `Finset.range n`. -/
theorem list_map_range_sum (n : ℕ) (g : ℕ → ℂ) :
    ((List.range n).map g).sum = ∑ z ∈ Finset.range n, g z := by
  rw [sum_range_fin, Fin.sum_univ_eq_sum_range]

/-- The value of the other side of the cube. -/
def cubeValR (mat : ℕ → FM) (d q S A B k l y x : ℕ) : FM :=
  ((List.range (q * q)).map fun z => mat S (k * q + l) z •
    fmul d d d (blockOf (mat A) q d (z / q) y) (blockOf (mat B) q d (z % q) x)).sum

/-- The right cube side token expression evaluates to the right cube value. -/
theorem ev_cubeSideR (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    {S A B : ℕ} (hS : rows S = q * q ∧ cols S = q * q) (hA : rows A = d * q ∧ cols A = q * d)
    (hB : rows B = d * q ∧ cols B = q * d) {y x k l : ℕ} (hy : y < q) (hx : x < q) (hk : k < q) (hl : l < q) :
    Ev (fOps mat) rows cols (cubeSideR d q u v S A B k l y x) (d, d, cubeValR mat d q S A B k l y x) := by
  have hkl : k * q + l < q * q := by nlinarith
  unfold cubeSideR cubeValR
  refine ev_sumToks (fun _ _ _ _ => rfl) (r := d) (c := d)
    (F := fun z => mat S (k * q + l) z • fmul d d d (blockOf (mat A) q d (z / q) y) (blockOf (mat B) q d (z % q) x))
    (fun z => boxed_smul _ (boxed_fmul _ _ _ _ _)) _ (by simp; positivity) ?_
  intro z hz
  have hz' := List.mem_range.1 hz
  have hzq : z / q < q := by rw [Nat.div_lt_iff_lt_mul hq]; exact hz'
  have hzm : z % q < q := Nat.mod_lt _ hq
  obtain ⟨X, eX, hX0⟩ := ev_entS hkl hz' hv hS
  have eM := Ev.mul (ev_blockToks hzq hy (hu _ hzq) (hu y hy) hA) (ev_blockToks hzm hx (hu _ hzm) (hu x hx) hB) rfl
  refine (Ev.kron eX eM).congr ?_
  simp only [one_mul, fOps]
  rw [fkron_one (boxed_fmul _ _ _ _ _), hX0]

/-- The entries of the right cube value are the listed sums of products. -/
theorem cubeValR_entry {mat : ℕ → FM} {d q S A B y x k l i j : ℕ} (hq : 0 < q) (hy : y < q) (hx : x < q)
    (hi : i < d) (hj : j < d) :
    cubeValR mat d q S A B k l y x i j = ∑ f : Fin q, ∑ c : Fin q, mat S (k * q + l) (f * q + c) *
      ∑ m : Fin d, passBlock (mat A) q d f y i m * passBlock (mat B) q d c x m j := by
  unfold cubeValR
  rw [list_sum_apply, list_map_range_sum, sum_range_mul, Finset.sum_range]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ((f : ℕ) * q + c) / q = f := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt c.isLt, zero_add]
  have h2 : ((f : ℕ) * q + c) % q = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  simp only [Pi.smul_apply, smul_eq_mul, h1, h2, fmul_entry hi hj]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [passBlock_eq f.isLt hy, passBlock_eq c.isLt hx]

/-- The entries of the cube value are the listed sums of products. -/
theorem cubeVal_entry {mat : ℕ → FM} {d q S A B y x k l i j : ℕ} (hq : 0 < q) (hk : k < q) (hl : l < q)
    (hi : i < d) (hj : j < d) :
    cubeVal mat d q S A B y x k l i j = ∑ f : Fin q, ∑ c : Fin q, mat S (f * q + c) (y * q + x) *
      ∑ m : Fin d, passBlock (mat A) q d k f i m * passBlock (mat B) q d l c m j := by
  unfold cubeVal
  rw [list_sum_apply, list_map_range_sum, sum_range_mul, Finset.sum_range]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ((f : ℕ) * q + c) / q = f := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt c.isLt, zero_add]
  have h2 : ((f : ℕ) * q + c) % q = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  simp only [Pi.smul_apply, smul_eq_mul, h1, h2, fmul_entry hi hj]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [passBlock_eq hk f.isLt, passBlock_eq hl c.isLt]

/-- **The cube identities give the cube of the letter** (`LetterCube` for the blocks of the two passages and
the crossings `σ(f, c; y, x) = S(f q + c, y q + x)`). -/
theorem cube_of_ids (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    {L R Sa Sb : ℕ} (hL : rows L = d * q ∧ cols L = q * d) (hR : rows R = d * q ∧ cols R = q * d)
    (hSa : rows Sa = q * q ∧ cols Sa = q * q) (hSb : rows Sb = q * q ∧ cols Sb = q * q)
    (h : ∀ e ∈ cubeIds d q u v L R Sa Sb, PairAt mat rows cols e) :
    ∀ y x k l : Fin q, ∀ i j, i < d → j < d →
      ∑ f : Fin q, ∑ c : Fin q, mat Sa (f * q + c) (y * q + x) *
          ∑ m : Fin d, passBlock (mat L) q d k f i m * passBlock (mat R) q d l c m j =
        ∑ v' : Fin q, ∑ k' : Fin q, mat Sb (k * q + l) (v' * q + k') *
          ∑ m : Fin d, passBlock (mat R) q d v' y i m * passBlock (mat L) q d k' x m j := by
  intro y x k l i j hi hj
  have hm : (cubeSide d q u v Sa L R y x k l, cubeSideR d q u v Sb R L k l y x) ∈ cubeIds d q u v L R Sa Sb :=
    List.mem_flatMap.2 ⟨y, List.mem_range.2 y.isLt, List.mem_flatMap.2 ⟨x, List.mem_range.2 x.isLt,
      List.mem_flatMap.2 ⟨k, List.mem_range.2 k.isLt, List.mem_map.2 ⟨l, List.mem_range.2 l.isLt, rfl⟩⟩⟩⟩
  have e1 := ev_cubeSide hq hu hv hSa hL hR y.isLt x.isLt k.isLt l.isLt
  have e2 := ev_cubeSideR hq hu hv hSb hR hL y.isLt x.isLt k.isLt l.isLt
  have := pairAt_eq e1 e2 (h _ hm)
  have b1 : Boxed d d (cubeVal mat d q Sa L R y x k l) :=
    boxed_list_sum _ fun G hG => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hG
      exact boxed_smul _ (boxed_fmul _ _ _ _ _)
  have b2 : Boxed d d (cubeValR mat d q Sb R L k l y x) :=
    boxed_list_sum _ fun G hG => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hG
      exact boxed_smul _ (boxed_fmul _ _ _ _ _)
  rw [fbox_of_boxed b1, fbox_of_boxed b2] at this
  have e := congrFun (congrFun this i) j
  rw [cubeVal_entry hq k.isLt l.isLt hi hj, cubeValR_entry hq y.isLt x.isLt hi hj] at e
  exact e

end SymPlGH.Decision.Even.Cert

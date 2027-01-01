module

public import SymPlGH.Even.Direct.PassageTable
public import SymPlGH.Util.SharedFacts

/-!
# The passage of a whole old word is a magic array

See Section 14.
The blocks of the ordered passage of a word of old letters (`wordBlock`) inherit the magic
laws of the letter blocks:

* `wordBlock_column`: every column `Σ_j h^W_{j i}` is the identity;
* `wordBlock_orthogonal`: `h^W_{j i} h^W_{k i} = [j = k] h^W_{j i}` (the blocks of one column
  are orthogonal projections);
* `wordBlock_append`: the passage of `U V` is the passage of `U` followed by that of `V`,
  the intermediate colour summed (Theorem 14.1).

The orthogonality is the computation of the proof of Lemma 14.7: a passage followed by a COPY
of its strand is the sequential passage through the legs of the COPY.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The dimensions of the alphabet are those of the old alphabet. -/
theorem ReplayTable.dim_old {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {n : ℕ}
    (old : n ∈ T.oldLetters) : T.alphabet.dim n = T.old.dim n := by
  have notL : n ≠ T.L.strandL := fun h => T.physicalLetters.1 (h ▸ old)
  have notR : n ≠ T.L.strandR := fun h => T.physicalLetters.2.1 (h ▸ old)
  have notH : n ≠ T.L.host := fun h => T.physicalLetters.2.2 (h ▸ old)
  simp [ReplayTable.alphabet,physicalAlphabet,notL,notR,notH]

namespace MagicBlocks

/-- A conditional with a false condition is its second branch. -/
alias if_neg' := SymPlGH.Shared.ite_of_not_2

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}
  (M : MagicBlocks dim letters n h)

/-- A word of the listed letters. -/
def OnWord (letters : List ℕ) (W : Word) : Prop := ∀ a ∈ W, a.1 ∈ letters

/-- The block of a word. -/
abbrev block (n : ℕ) (h : Blocks K) (W : Word) (j i : ℕ) (y' y : List ℕ) : K := wordBlock n h W j i y' y

omit [StarRing K] in
/-- The block of the empty word is the Kronecker delta. -/
theorem block_nil (j i : ℕ) : block n h [] j i [] [] = if j = i then 1 else 0 := rfl

omit [StarRing K] in
/-- The block of a word headed by `x` is the summed product of the block of `x` with the block of
the rest. -/
theorem block_cons (x : Letter) (W : Word) (j i a' a : ℕ) (y' y : List ℕ) :
    block n h (x :: W) j i (a' :: y') (a :: y) = ∑ k : Fin n, h x k.val i a' a * block n h W j k.val y' y := rfl

include M in
/-- **Every column of the passage of a word is a resolution of the identity.** -/
theorem wordBlock_column (W : Word) (old : OnWord letters W) (i : ℕ) (hi : i < n) (y' y : List ℕ)
    (v' : Valid dim W y') (v : Valid dim W y) :
    ∑ j : Fin n, block n h W j.val i y' y = if y' = y then 1 else 0 := by
  induction W generalizing i y' y with
  | nil =>
      cases v'; cases v
      simp only [block_nil,ite_true]
      rw [sum_fin_delta_right hi (fun _ => (1 : K))]
  | cons x W ih =>
      cases v' with
      | cons ha' v'' =>
      cases v with
      | cons ha v''' =>
      rename_i a' r' a r
      have oldx : x.1 ∈ letters := old x List.mem_cons_self
      have oldW : OnWord letters W := fun b hb => old b (List.mem_cons_of_mem x hb)
      simp only [block_cons]
      rw [Finset.sum_comm]
      have inner : ∀ k : Fin n, (∑ j : Fin n, h x k.val i a' a * block n h W j.val k.val r' r) =
          h x k.val i a' a * (if r' = r then 1 else 0) := by
        intro k
        rw [← Finset.mul_sum,ih oldW k.val k.isLt r' r v'' v''']
      simp only [inner]
      by_cases same : r' = r
      · simp only [same,ite_true,mul_one]
        rw [M.column x oldx i hi a' a ha' ha]
        simp
      · simp [same]

include M in
/-- **The blocks of one column of the passage of a word are orthogonal projections**
(Theorem 14.1; the computation of Lemma 14.7). -/
theorem wordBlock_orthogonal (W : Word) (old : OnWord letters W) (i j k : ℕ) (hi : i < n)
    (a b : List ℕ) (va : Valid dim W a) (vb : Valid dim W b) :
    sumOver dim W (fun c => block n h W j i a c * block n h W k i c b) =
      if j = k then block n h W j i a b else 0 := by
  induction W generalizing i a b with
  | nil =>
      cases va; cases vb
      simp only [sumOver,block_nil]
      by_cases h1 : j = i
      · by_cases h2 : k = i
        · simp [h1,h2]
        · have : ¬i = k := fun h => h2 h.symm
          simp [h1,h2,this]
      · simp [h1]
  | cons x W ih =>
      cases va with
      | cons ha va' =>
      cases vb with
      | cons hb vb' =>
      rename_i a₀ a' b₀ b'
      have oldx : x.1 ∈ letters := old x List.mem_cons_self
      have oldW : OnWord letters W := fun b hb => old b (List.mem_cons_of_mem x hb)
      simp only [sumOver,block_cons]
      -- expand the product of the two sums over the intermediate colours
      have expand : ∀ (c₀ : Fin (dim x.1)),
          sumOver dim W (fun c' =>
            (∑ m : Fin n, h x m.val i a₀ c₀.val * block n h W j m.val a' c') *
              ∑ m' : Fin n, h x m'.val i c₀.val b₀ * block n h W k m'.val c' b') =
          ∑ m : Fin n, ∑ m' : Fin n, (h x m.val i a₀ c₀.val * h x m'.val i c₀.val b₀) *
            sumOver dim W (fun c' => block n h W j m.val a' c' * block n h W k m'.val c' b') := by
        intro c₀
        simp_rw [Finset.sum_mul_sum]
        rw [sumOver_finset_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sumOver_finset_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [← sumOver_mul_left]
        refine sumOver_congr _ _ fun c' _ => ?_
        ring
      simp only [expand]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun (m : Fin n) _ => Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      -- the sum over the letter index: idempotence and orthogonality of the letter blocks
      have letter : ∀ m m' : Fin n, (∑ c₀ : Fin (dim x.1),
          h x m.val i a₀ c₀.val * h x m'.val i c₀.val b₀) =
            if m = m' then h x m.val i a₀ b₀ else 0 := by
        intro m m'
        by_cases same : m = m'
        · subst same
          simp only [ite_true]
          exact M.idempotent x oldx m.val i m.isLt hi a₀ b₀ ha hb
        · simp only [same,ite_false]
          exact M.orthogonal x oldx m.val m'.val i m.isLt m'.isLt hi (fun e => same (Fin.ext e)) a₀ b₀ ha hb
      simp only [letter,ite_mul,zero_mul]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      have byIH : ∀ m' : Fin n, h x m'.val i a₀ b₀ *
          sumOver dim W (fun c' => block n h W j m'.val a' c' * block n h W k m'.val c' b') =
          if j = k then h x m'.val i a₀ b₀ * block n h W j m'.val a' b' else 0 := by
        intro m'
        rw [ih oldW m'.val m'.isLt a' b' va' vb']
        split_ifs <;> simp
      simp only [byIH]
      by_cases same : j = k
      · simp only [same,ite_true]
      · simp only [same,ite_false,Finset.sum_const_zero]

include M in
/-- **The blocks of one row of the passage of a word are orthogonal projections**:
`h^W_{j i} h^W_{j k} = [i = k] h^W_{j i}` (Theorem 14.1; the bent form of Lemma 14.7). -/
theorem wordBlock_rowOrthogonal (W : Word) (old : OnWord letters W) (j i k : ℕ) (hi : i < n)
    (hk : k < n) (a b : List ℕ) (va : Valid dim W a) (vb : Valid dim W b) :
    sumOver dim W (fun c => block n h W j i a c * block n h W j k c b) =
      if i = k then block n h W j i a b else 0 := by
  induction W generalizing i k a b with
  | nil =>
      cases va; cases vb
      simp only [sumOver,block_nil]
      by_cases h1 : j = i
      · by_cases h2 : j = k
        · subst h1; subst h2; simp
        · have : ¬i = k := fun e => h2 (h1.trans e)
          simp [h1,this]
      · by_cases h2 : i = k
        · subst h2; simp [h1]
        · simp [h1,h2]
  | cons x W ih =>
      cases va with
      | cons ha va' =>
      cases vb with
      | cons hb vb' =>
      rename_i a₀ a' b₀ b'
      have oldx : x.1 ∈ letters := old x List.mem_cons_self
      have oldW : OnWord letters W := fun b hb => old b (List.mem_cons_of_mem x hb)
      simp only [sumOver,block_cons]
      have expand : ∀ (c₀ : Fin (dim x.1)),
          sumOver dim W (fun c' =>
            (∑ m : Fin n, h x m.val i a₀ c₀.val * block n h W j m.val a' c') *
              ∑ m' : Fin n, h x m'.val k c₀.val b₀ * block n h W j m'.val c' b') =
          ∑ m : Fin n, ∑ m' : Fin n, (h x m.val i a₀ c₀.val * h x m'.val k c₀.val b₀) *
            sumOver dim W (fun c' => block n h W j m.val a' c' * block n h W j m'.val c' b') := by
        intro c₀
        simp_rw [Finset.sum_mul_sum]
        rw [sumOver_finset_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sumOver_finset_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [← sumOver_mul_left]
        refine sumOver_congr _ _ fun c' _ => ?_
        ring
      simp only [expand]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun (m : Fin n) _ => Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have byIH : ∀ m m' : Fin n,
          sumOver dim W (fun c' => block n h W j m.val a' c' * block n h W j m'.val c' b') =
            if m = m' then block n h W j m.val a' b' else 0 := by
        intro m m'
        rw [ih oldW m.val m'.val m.isLt m'.isLt a' b' va' vb']
        by_cases same : m = m'
        · simp [same]
        · have : m.val ≠ m'.val := fun e => same (Fin.ext e)
          simp [same,this]
      simp only [byIH,mul_ite,mul_zero]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      have letter : ∀ m : Fin n, (∑ c₀ : Fin (dim x.1), h x m.val i a₀ c₀.val * h x m.val k c₀.val b₀) =
          if i = k then h x m.val i a₀ b₀ else 0 :=
        fun m => M.rowOrthogonal x oldx m.val i k m.isLt hi hk a₀ b₀ ha hb
      simp only [letter,ite_mul,zero_mul]
      by_cases same : i = k
      · simp only [same,ite_true]
      · simp only [same,ite_false,Finset.sum_const_zero]

omit [StarRing K] in
/-- Summing a Kronecker delta over the assignments of a word. -/
theorem sumOver_delta (dim : ℕ → ℕ) (W : Word) (y' : List ℕ) (valid : Valid dim W y') (f : List ℕ → K) :
    sumOver dim W (fun m => (if y' = m then 1 else 0) * f m) = f y' := by
  induction W generalizing y' f with
  | nil => cases valid; simp [sumOver]
  | cons x W ih =>
      cases y' with
      | nil => cases valid
      | cons a r =>
      cases valid with
      | cons ha rest =>
      simp only [sumOver]
      have each : ∀ c : Fin (dim x.1), sumOver dim W (fun m => (if a :: r = c.val :: m then 1 else 0) * f (c.val :: m)) =
          if a = c.val then f (a :: r) else 0 := by
        intro c
        obtain ⟨c,hc⟩ := c
        by_cases same : a = c
        · subst same
          have := ih r rest (fun m => f (a :: m))
          simpa using this
        · have zero : ∀ m, (if a :: r = c :: m then (1 : K) else 0) * f (c :: m) = 0 * f (c :: m) := by
            intro m
            have ne : ¬(a :: r = c :: m) := fun e => same (List.cons.inj e).1
            simp [ne]
          simp only [zero]
          rw [sumOver_mul_left]
          simp [same]
      simp only [each]
      rw [sum_fin_delta_left ha]

/-- The sequential product of the blocks of one row `j` along a chain of colours: the
travelling word crosses the legs in order, the first colour first. -/
def chainBlock (dim : ℕ → ℕ) (n : ℕ) (h : Blocks K) (W : Word) (j : ℕ) : List ℕ → List ℕ → List ℕ → K
  | [], y', y => if y' = y then 1 else 0
  | c :: cs, y', y => sumOver dim W (fun m => chainBlock dim n h W j cs y' m * block n h W j c m y)

/-- The sequential product of the blocks of one row `j` along a chain of colours, read from the
output end (the inverse passages of a chain of strips whose COPY-side legs carry `j` on the leg in). -/
def chainBlockR (dim : ℕ → ℕ) (n : ℕ) (h : Blocks K) (W : Word) (j : ℕ) : List ℕ → List ℕ → List ℕ → K
  | [], y, y' => if y = y' then 1 else 0
  | c :: cs, y, y' => sumOver dim W (fun m => block n h W j c y m * chainBlockR dim n h W j cs m y')

include M in
/-- **The row chain read from the output end collapses** (Lemma 14.7, the bent form for the inverse
passage): crossing the legs with outer colours `c:: cs` in order gives `h^W_{j c}` when all colours
agree and zero otherwise. -/
theorem chainBlockR_collapse (W : Word) (old : OnWord letters W) (j c : ℕ) (cs : List ℕ) (hc : c < n)
    (hcs : ∀ d ∈ cs, d < n) (y y' : List ℕ) (v : Valid dim W y) (v' : Valid dim W y') :
    chainBlockR dim n h W j (c :: cs) y y' = if ∀ d ∈ cs, d = c then block n h W j c y y' else 0 := by
  induction cs generalizing c y with
  | nil =>
      simp only [chainBlockR]
      have := sumOver_delta dim W y' v' (fun m => block n h W j c y m)
      rw [← this]
      refine sumOver_congr dim W fun m _ => ?_
      by_cases e : m = y'
      · simp [e]
      · simp [e,Ne.symm e]
  | cons d rest ih =>
      have hd : d < n := hcs d List.mem_cons_self
      have hrest : ∀ e ∈ rest, e < n := fun e he => hcs e (List.mem_cons_of_mem d he)
      change sumOver dim W (fun m => block n h W j c y m * chainBlockR dim n h W j (d :: rest) m y') = _
      have step : ∀ m, Valid dim W m → block n h W j c y m * chainBlockR dim n h W j (d :: rest) m y' =
          (if ∀ e ∈ rest, e = d then 1 else 0) * (block n h W j c y m * block n h W j d m y') := by
        intro m vm
        rw [ih d hd hrest m vm]
        split_ifs <;> ring
      rw [sumOver_congr dim W step,sumOver_mul_left,wordBlock_rowOrthogonal M W old j c d hc hd y y' v v']
      by_cases all : ∀ e ∈ rest, e = d
      · by_cases dc : c = d
        · subst dc
          have : ∀ e ∈ c :: rest, e = c := by
            intro e he; rcases List.mem_cons.mp he with rfl | he; rfl; exact all e he
          simp [all,this]
        · have : ¬∀ e ∈ d :: rest, e = c := fun h => dc (h d List.mem_cons_self).symm
          rw [if_neg' dc,if_neg' this,mul_zero]
      · have : ¬∀ e ∈ d :: rest, e = c := by
          intro h; apply all; intro e he
          rw [h e (List.mem_cons_of_mem d he),h d List.mem_cons_self]
        rw [if_neg' all,if_neg' this,zero_mul]

include M in
/-- **(Section 14) for the inverse passage read towards the root** (bent form, on values). -/
theorem copyPassageR (W : Word) (old : OnWord letters W) (j c : ℕ) (cs : List ℕ) (hc : c < n)
    (hcs : ∀ d ∈ cs, d < n) (y y' : List ℕ) (v : Valid dim W y) (v' : Valid dim W y') :
    ∑ i : Fin n, (if c = i.val ∧ ∀ d ∈ cs, d = i.val then 1 else 0) * block n h W j i.val y y' =
      chainBlockR dim n h W j (c :: cs) y y' := by
  rw [chainBlockR_collapse M W old j c cs hc hcs y y' v v']
  have rewrite : ∀ i : Fin n, (if c = i.val ∧ ∀ d ∈ cs, d = i.val then (1 : K) else 0) * block n h W j i.val y y' =
      if c = i.val then (if ∀ d ∈ cs, d = c then block n h W j c y y' else 0) else 0 := by
    intro i
    by_cases ci : c = i.val
    · subst ci
      by_cases all : ∀ d ∈ cs, d = i.val <;> simp [all]
    · simp [ci]
  simp only [rewrite]
  rw [sum_fin_delta_left hc (fun _ => if ∀ d ∈ cs, d = c then block n h W j c y y' else 0)]

end MagicBlocks

end SymPlGH.Record.Direct

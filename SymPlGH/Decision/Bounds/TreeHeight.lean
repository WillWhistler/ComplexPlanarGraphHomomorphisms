module

public import SymPlGH.Decision.Bounds.Tree
public import SymPlGH.Algorithm.Language.Search

/-!
# Computing the height of the tree of leading monomials

See Lemma 43.8. The height `b` is computed by search for the first
empty level. A level is tested by a program of the embedded
language (`levelProgram`): enumerate the lists whose `j`-th entry is a vector
of `k` naturals with coordinate sum at most `B j`, and test for a list with no
increasing pair. The program decides nonemptiness of the level
(`levelNonempty_iff`). The least empty level, found by unbounded search, is
`treeHeight` (`treeHeight_computable`); the search terminates by
`exists_no_valid_list`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounds

open SymPlGH.Algorithm.Language Expr

/-! ### The level test on lists -/

/-- All lists of length `k` with entries at most `b`. -/
def vecsUpTo (k b : ℕ) : List (List ℕ) :=
  (List.range k).foldl (fun acc _ => acc.flatMap fun v => (List.range (b + 1)).map fun x => v ++ [x]) [[]]

/-- The candidate lists: `j`-th entry a vector of length `k` with sum at most `Bl[j]`. -/
def candidates (k : ℕ) (Bl : List ℕ) : List (List (List ℕ)) :=
  Bl.foldl (fun acc bj => acc.flatMap fun L =>
    ((vecsUpTo k bj).filter fun v => decide (v.sum ≤ bj)).map fun v => L ++ [v]) [[]]

/-- No earlier vector is coordinatewise at most a later one. -/
def noIncr (k : ℕ) (L : List (List ℕ)) : Bool :=
  (List.range L.length).all fun j => (List.range j).all fun i =>
    !((List.range k).all fun c => decide ((L.getD i []).getD c 0 ≤ (L.getD j []).getD c 0))

/-- The level contains a valid list. -/
def levelNonempty (k : ℕ) (Bl : List ℕ) : Bool := (candidates k Bl).any (noIncr k)

/-- An invariant preserved by each `flatMap` step describes the members of the left fold. -/
theorem mem_foldl_flatMap {α β : Type} (f : β → α → List α) (bs : List β) (acc : List α)
    (P : List β → α → Prop) (h0 : ∀ a, a ∈ acc ↔ P [] a)
    (hstep : ∀ bs' b a', P bs' a' → ∀ a, a ∈ f b a' → P (bs' ++ [b]) a)
    (hback : ∀ bs' b a, P (bs' ++ [b]) a → ∃ a', P bs' a' ∧ a ∈ f b a') :
    ∀ a, a ∈ bs.foldl (fun acc b => acc.flatMap (f b)) acc ↔ P bs a := by
  induction bs using List.reverseRecOn with
  | nil => exact h0
  | append_singleton bs b ih =>
    intro a
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_flatMap]
    constructor
    · rintro ⟨a', ha', ha⟩
      exact hstep bs b a' ((ih a').1 ha') a ha
    · intro hP
      obtain ⟨a', hP', ha⟩ := hback bs b a hP
      exact ⟨a', (ih a').2 hP', ha⟩

/-- A list lies in `vecsUpTo k b` exactly when it has length `k` and entries at most `b`. -/
theorem mem_vecsUpTo (k b : ℕ) (v : List ℕ) :
    v ∈ vecsUpTo k b ↔ v.length = k ∧ ∀ x ∈ v, x ≤ b := by
  have h := mem_foldl_flatMap (fun (_ : ℕ) v => (List.range (b + 1)).map fun x => v ++ [x])
    (List.range k) [[]] (fun bs v => v.length = bs.length ∧ ∀ x ∈ v, x ≤ b)
    (fun a => by
      simp only [List.mem_singleton, List.length_nil]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h)
    (fun bs' c a' ⟨hl, hx⟩ a ha => by
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨x, hx', rfl⟩ := ha
      refine ⟨by simp [hl], fun y hy => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hx y hy
      · omega)
    (fun bs' c a ⟨hl, hx⟩ => by
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨a', x, rfl⟩ : ∃ a' x, a = a' ++ [x] := by
        rcases List.eq_nil_or_concat a with h | ⟨a', x, h⟩
        · subst h; simp at hl
        · exact ⟨a', x, h.trans List.concat_eq_append⟩
      refine ⟨a', ⟨by simpa using hl, fun y hy => hx y (by simp [hy])⟩, ?_⟩
      simp only [List.mem_map, List.mem_range]
      exact ⟨x, by have := hx x (by simp); omega, rfl⟩)
  unfold vecsUpTo
  rw [h v, List.length_range]

/-- Membership in the candidate lists. -/
theorem mem_candidates (k : ℕ) (Bl : List ℕ) (L : List (List ℕ)) :
    L ∈ candidates k Bl ↔ L.length = Bl.length ∧
      ∀ j (hj : j < L.length), (L[j]).length = k ∧ (L[j]).sum ≤ Bl.getD j 0 := by
  have h := mem_foldl_flatMap (fun bj L => ((vecsUpTo k bj).filter fun v => decide (v.sum ≤ bj)).map
      fun v => L ++ [v]) Bl [[]]
    (fun bs L => L.length = bs.length ∧
      ∀ j (hj : j < L.length), (L[j]).length = k ∧ (L[j]).sum ≤ bs.getD j 0)
    (fun a => by
      simp only [List.mem_singleton, List.length_nil]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h)
    (fun bs' bj L' ⟨hl, hx⟩ L hL => by
      simp only [List.mem_map, List.mem_filter, mem_vecsUpTo, decide_eq_true_eq] at hL
      obtain ⟨v, ⟨⟨hvl, -⟩, hvs⟩, rfl⟩ := hL
      refine ⟨by simp [hl], fun j hj => ?_⟩
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hjl : j < L'.length
      · rw [List.getElem_append_left hjl]
        obtain ⟨h1, h2⟩ := hx j hjl
        refine ⟨h1, ?_⟩
        rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
      · have hjeq : j = L'.length := by omega
        subst hjeq
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        refine ⟨hvl, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
        simpa using hvs)
    (fun bs' bj L ⟨hl, hx⟩ => by
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨L', v, rfl⟩ : ∃ L' v, L = L' ++ [v] := by
        rcases List.eq_nil_or_concat L with h | ⟨L', v, h⟩
        · subst h; simp at hl
        · exact ⟨L', v, h.trans List.concat_eq_append⟩
      simp only [List.length_append, List.length_singleton] at hl
      refine ⟨L', ⟨by omega, fun j hj => ?_⟩, ?_⟩
      · have := hx j (by simp; omega)
        rw [List.getElem_append_left hj] at this
        refine ⟨this.1, ?_⟩
        have h2 := this.2
        rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD] at h2
      · have := hx L'.length (by simp)
        rw [List.getElem_append_right (by omega)] at this
        simp only [Nat.sub_self, List.getElem_cons_zero] at this
        simp only [List.mem_map, List.mem_filter, mem_vecsUpTo, decide_eq_true_eq]
        have hsum : v.sum ≤ bj := by
          have h2 := this.2
          rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            show L'.length - bs'.length = 0 by omega] at h2
        refine ⟨v, ⟨⟨this.1, fun x hx' => le_trans (List.le_sum_of_mem hx') hsum⟩, hsum⟩, rfl⟩)
  unfold candidates
  exact h L

/-- The test `noIncr k L` passes exactly when no earlier vector of `L` is coordinatewise at most a
    later one. -/
theorem noIncr_iff (k : ℕ) (L : List (List ℕ)) :
    noIncr k L = true ↔ ∀ i j, i < j → j < L.length →
      ¬ ∀ c < k, (L.getD i []).getD c 0 ≤ (L.getD j []).getD c 0 := by
  simp only [noIncr, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h i j hij hj hall
    have := h j hj i hij
    simp only [List.all_eq_false, List.mem_range, decide_eq_false_iff_not] at this
    obtain ⟨c, hc, hn⟩ := this
    exact hn (decide_eq_true (hall c hc))
  · intro h j hj i hij
    simp only [List.all_eq_false, List.mem_range, decide_eq_false_iff_not]
    by_contra hcon
    push Not at hcon
    exact h i j hij hj fun c hc => of_decide_eq_true (hcon c hc)

/-- **The level test** decides whether the level of length `ℓ` is nonempty. -/
theorem levelNonempty_iff (k : ℕ) (B : ℕ → ℕ) (ℓ : ℕ) :
    levelNonempty k ((List.range ℓ).map B) = true ↔ Nonempty (ValidList k B ℓ) := by
  classical
  unfold levelNonempty
  rw [List.any_eq_true]
  constructor
  · rintro ⟨L, hL, hn⟩
    rw [mem_candidates] at hL
    obtain ⟨hl, hx⟩ := hL
    simp only [List.length_map, List.length_range] at hl
    have hlen (j : Fin ℓ) : j.1 < L.length := by omega
    refine ⟨⟨fun j c => (L.getD j []).getD c 0, ?_, ?_⟩⟩
    · intro i j hij hle
      exact (noIncr_iff k L).1 hn i j hij (hlen j) fun c hc => hle ⟨c, hc⟩
    · intro j
      obtain ⟨h1, h2⟩ := hx j (hlen j)
      have hget : L.getD j [] = L[j.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen j)]; rfl
      show ∑ c : Fin k, (L.getD j []).getD c 0 ≤ B j
      rw [hget]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
        Option.map_some, Option.getD_some] at h2
      calc ∑ c : Fin k, (L[j.1]).getD c 0 = (L[j.1]).sum := by
            rw [← h1, ← List.sum_ofFn]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi _
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
        _ ≤ B j := by simpa using h2
  · rintro ⟨v⟩
    refine ⟨List.ofFn fun j : Fin ℓ => List.ofFn (v.1 j), ?_, ?_⟩
    · rw [mem_candidates]
      refine ⟨by simp, fun j hj => ?_⟩
      simp only [List.getElem_ofFn, List.length_ofFn]
      refine ⟨by simp, ?_⟩
      simp only [List.length_ofFn] at hj
      rw [List.sum_ofFn]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_range hj] using v.2.2 ⟨j, hj⟩
    · rw [noIncr_iff]
      intro i j hij hj hall
      simp only [List.length_ofFn] at hj
      apply v.2.1 ⟨i, by omega⟩ ⟨j, hj⟩ hij
      intro c
      have := hall c c.2
      simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i < ℓ by omega, hj] using this

/-! ### The program -/

/-- Append two lists. -/
def appendE {Γ : List Ty} {α : Ty} : Expr Γ (.list α) → Expr Γ (.list α) → Expr Γ (.list α) :=
  prim₂ (α := .list α) (β := .list α) (τ := .list α) (· ++ ·) Primrec.list_append

/-- The program `appendE` evaluates to `(a.eval env ++ b.eval env : List α.denote)`. -/
@[simp] theorem eval_appendE {Γ : List Ty} {α : Ty} (a b : Expr Γ (.list α)) (env : Env Γ) :
    (appendE a b).eval env = (a.eval env ++ b.eval env : List α.denote) := rfl

/-- `l.flatMap f`. -/
def flatMapE {Γ : List Ty} {σ τ : Ty} (l : Expr Γ (.list σ)) (f : Expr (σ :: Γ) (.list τ)) :
    Expr Γ (.list τ) :=
  .fold l (.const ([] : List τ.denote)) (appendE v1 f.weaken1)

/-- Folding by appending `f x` to an accumulator is appending the `flatMap` of `f`. -/
theorem foldl_append_eq {γ δ : Type} (f : γ → List δ) (acc : List δ) (l : List γ) :
    l.foldl (fun acc x => acc ++ f x) acc = acc ++ l.flatMap f := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, List.flatMap_cons, List.append_assoc]

/-- The program `flatMapE` evaluates to `(l.eval env : List σ.denote).flatMap fun x => f.eval (x,
    env)`. -/
@[simp] theorem eval_flatMapE {Γ : List Ty} {σ τ : Ty} (l : Expr Γ (.list σ))
    (f : Expr (σ :: Γ) (.list τ)) (env : Env Γ) :
    (flatMapE l f).eval env = (l.eval env : List σ.denote).flatMap fun x => f.eval (x, env) := by
  simp only [flatMapE, eval_fold, eval_appendE, eval_v1, eval_weaken1, eval_const]
  rw [foldl_append_eq]
  rfl

/-- `l.filter p`. -/
def filterE {Γ : List Ty} {σ : Ty} (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) :
    Expr Γ (.list σ) :=
  flatMapE l (.cond p (cons v0 (.const [])) (.const []))

/-- The program `filterE` evaluates to `(l.eval env : List σ.denote).filter fun x => p.eval (x,
    env)`. -/
@[simp] theorem eval_filterE {Γ : List Ty} {σ : Ty} (l : Expr Γ (.list σ))
    (p : Expr (σ :: Γ) .bool) (env : Env Γ) :
    (filterE l p).eval env = (l.eval env : List σ.denote).filter fun x => p.eval (x, env) := by
  simp only [filterE, eval_flatMapE, eval_cond, eval_cons, eval_v0, eval_const]
  induction (l.eval env : List σ.denote) with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases p.eval (x, env) <;> rfl

/-- The sum of a list of naturals. -/
def sumE {Γ : List Ty} (l : Expr Γ (.list .nat)) : Expr Γ .nat :=
  .fold l (.const (0 : ℕ)) (natAdd v1 v0)

/-- Folding addition over a list of naturals from `a` gives `a` plus the sum. -/
theorem foldl_add_eq {l : List ℕ} (a : ℕ) : l.foldl (fun acc x => acc + x) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- The program `sumE` evaluates to `(l.eval env : List ℕ).sum`. -/
@[simp] theorem eval_sumE {Γ : List Ty} (l : Expr Γ (.list .nat)) (env : Env Γ) :
    (sumE l).eval env = (l.eval env : List ℕ).sum := by
  simp only [sumE, eval_fold, eval_natAdd, eval_v1, eval_v0, eval_const]
  rw [foldl_add_eq, Nat.zero_add]

/-- Natural order test `a ≤ b`. -/
def natLe {Γ : List Ty} (a b : Expr Γ .nat) : Expr Γ .bool :=
  prim₂ (α := .nat) (β := .nat) (τ := .bool) (fun a b : ℕ => decide (a ≤ b)) Primrec.nat_le.decide a b

/-- The program `natLe` evaluates to `decide ((a.eval env : ℕ) ≤ b.eval env)`. -/
@[simp] theorem eval_natLe {Γ : List Ty} (a b : Expr Γ .nat) (env : Env Γ) :
    (natLe a b).eval env = decide ((a.eval env : ℕ) ≤ b.eval env) := rfl

/-- A left fold over `range k` is the recursion on `k`. -/
theorem foldl_range_eq_rec {γ : Type} (s : γ → ℕ → γ) (z : γ) (k : ℕ) :
    Nat.rec (motive := fun _ => γ) z (fun i acc => s acc i) k = (List.range k).foldl s z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl

variable {Γ : List Ty}

/-- The vectors of length `k` with entries at most `b`, as a program. -/
def vecsE (b k : Expr Γ .nat) : Expr Γ (.list (.list .nat)) :=
  .natRec k (.const [([] : List ℕ)])
    (flatMapE (τ := .list .nat) v1 (map (τ := .list .nat)
      (range (natAdd b.weaken.weaken.weaken (.const 1))) (concat (α := .nat) v1 v0)))

/-- The program `vecsE` evaluates to `vecsUpTo (k.eval env) (b.eval env)`. -/
@[simp] theorem eval_vecsE (b k : Expr Γ .nat) (env : Env Γ) :
    (vecsE b k).eval env = vecsUpTo (k.eval env) (b.eval env) := by
  simp only [vecsE, vecsUpTo, eval_natRec, eval_const, eval_flatMapE, eval_map, eval_range,
    eval_natAdd, eval_weaken, eval_concat, eval_v0, eval_v1]
  rw [foldl_range_eq_rec]

/-- The candidate lists, as a program. -/
def candidatesE (k : Expr Γ .nat) (Bl : Expr Γ (.list .nat)) : Expr Γ (.list (.list (.list .nat))) :=
  .fold Bl (.const [([] : List (List ℕ))])
    (flatMapE (τ := .list (.list .nat)) v1
      (map (τ := .list (.list .nat))
        (filterE (vecsE v1 k.weaken.weaken.weaken) (natLe (sumE v0) v2))
        (concat (α := .list .nat) v1 v0)))

/-- The program `candidatesE` evaluates to `candidates (k.eval env) (Bl.eval env)`. -/
@[simp] theorem eval_candidatesE (k : Expr Γ .nat) (Bl : Expr Γ (.list .nat)) (env : Env Γ) :
    (candidatesE k Bl).eval env = candidates (k.eval env) (Bl.eval env) := by
  simp only [candidatesE, candidates, eval_fold, eval_const, eval_flatMapE, eval_map, eval_filterE,
    eval_vecsE, eval_weaken, eval_natLe, eval_sumE, eval_concat, eval_v0, eval_v1, eval_v2]

/-- The test for no increasing pair, as a program. -/
def noIncrE (k : Expr Γ .nat) (L : Expr Γ (.list (.list .nat))) : Expr Γ .bool :=
  all (range (length L)) (all (range v0) (not (all (range k.weaken.weaken)
    (natLe (getD (getD L.weaken.weaken.weaken v1 []) v0 0)
      (getD (getD L.weaken.weaken.weaken v2 []) v0 0)))))

/-- The program `noIncrE` evaluates to `noIncr (k.eval env) (L.eval env)`. -/
@[simp] theorem eval_noIncrE (k : Expr Γ .nat) (L : Expr Γ (.list (.list .nat))) (env : Env Γ) :
    (noIncrE k L).eval env = noIncr (k.eval env) (L.eval env) := by
  simp only [noIncrE, noIncr, eval_all, eval_range, eval_length, eval_not, eval_natLe, eval_getD,
    eval_weaken, eval_v0, eval_v1, eval_v2]

/-- `l.any p`. -/
def anyE {σ : Ty} (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) : Expr Γ .bool :=
  not (all l (not p))

/-- The program `anyE` evaluates to `(l.eval env : List σ.denote).any fun x => p.eval (x, env)`. -/
@[simp] theorem eval_anyE {σ : Ty} (l : Expr Γ (.list σ)) (p : Expr (σ :: Γ) .bool) (env : Env Γ) :
    (anyE l p).eval env = (l.eval env : List σ.denote).any fun x => p.eval (x, env) := by
  simp only [anyE, eval_not, eval_all]
  induction (l.eval env : List σ.denote) with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, List.any_cons, ← ih, Bool.not_and]

/-- **The level test as a program.** -/
def levelE (k : Expr Γ .nat) (Bl : Expr Γ (.list .nat)) : Expr Γ .bool :=
  anyE (candidatesE k Bl) (noIncrE k.weaken v0)

/-- The program `levelE` evaluates to `levelNonempty (k.eval env) (Bl.eval env)`. -/
@[simp] theorem eval_levelE (k : Expr Γ .nat) (Bl : Expr Γ (.list .nat)) (env : Env Γ) :
    (levelE k Bl).eval env = levelNonempty (k.eval env) (Bl.eval env) := by
  simp only [levelE, levelNonempty, eval_anyE, eval_candidatesE, eval_noIncrE, eval_weaken, eval_v0]

/-- The level program is total when its arguments are. -/
theorem isTotal_levelE_aux (k : Expr Γ .nat) (Bl : Expr Γ (.list .nat))
    (hk : k.isTotal = true) (hB : Bl.isTotal = true) : (levelE k Bl).isTotal = true := by
  simp [levelE, anyE, candidatesE, noIncrE, vecsE, flatMapE, filterE, sumE, natLe, all, map,
    Expr.not, range, natAdd, concat, appendE, cons, length, getD, prim₂, Expr.isTotal, hk, hB,
    isTotal_weaken, Expr.weaken1, Expr.weaken2, Expr.isTotal_rename, Expr.and, Expr.or]

/-! ### The height -/

section Height

/-- The trial at level `b`: the level is empty. -/
def emptyTrial {σ : Ty} (k : σ.denote → ℕ) (B : σ.denote → ℕ → ℕ) (hk : Computable k)
    (hB : Computable₂ B) : Expr [.nat, σ] .bool :=
  Expr.not (levelE (.comp k hk v1)
    (map (range v0) (.comp (σ := .prod .nat σ) (τ := .nat) (fun p => B p.2 p.1)
      (hB.comp Computable.snd Computable.fst) (.pair v0 v2))))

/-- The program `emptyTrial` evaluates to `!levelNonempty (k a) ((List.range b).map (B a))`. -/
theorem eval_emptyTrial {σ : Ty} (k : σ.denote → ℕ) (B : σ.denote → ℕ → ℕ) (hk : Computable k)
    (hB : Computable₂ B) (b : ℕ) (a : σ.denote) :
    (emptyTrial k B hk hB).eval ((b, a, ()) : Env [.nat, σ]) =
      !levelNonempty (k a) ((List.range b).map (B a)) := by
  simp only [emptyTrial, eval_not, eval_levelE, eval_map, eval_range, eval_v0, eval_v1, eval_v2]
  rfl

/-- The empty-level trial program is total. -/
theorem isTotal_emptyTrial {σ : Ty} (k : σ.denote → ℕ) (B : σ.denote → ℕ → ℕ) (hk : Computable k)
    (hB : Computable₂ B) : (emptyTrial k B hk hB).isTotal = true := by
  simp only [emptyTrial, Expr.not, Expr.isTotal]
  apply isTotal_levelE_aux
  · rfl
  · simp [map, all, range, concat, prim₂, Expr.isTotal, isTotal_weaken, Expr.weaken1,
      Expr.isTotal_rename]

/-- **The height is computable** (Lemma 43.8: the first empty level, by search). -/
theorem treeHeight_computable {σ : Ty} (k : σ.denote → ℕ) (B : σ.denote → ℕ → ℕ)
    (hk : Computable k) (hB : Computable₂ B) : Computable fun a => treeHeight (k a) (B a) := by
  classical
  refine computable_of_peval (Γ := [σ]) (.rfind (emptyTrial k B hk hB)) (fun a => (a, ()))
    (Computable.id.pair (Computable.const ())) id Computable.id fun a => ?_
  refine (Part.map_id' (f := id) (fun _ => rfl) _).trans ?_
  rw [Part.eq_some_iff]
  change treeHeight (k a) (B a) ∈ Nat.rfind fun n => (emptyTrial k B hk hB).peval (n, a, ())
  have hp : ∀ n, (emptyTrial k B hk hB).peval ((n, a, ()) : Env [.nat, σ]) =
      Part.some (!levelNonempty (k a) ((List.range n).map (B a))) := fun n => by
    rw [Expr.peval_eq_some _ (isTotal_emptyTrial k B hk hB), eval_emptyTrial]
  refine Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩
  · rw [hp]
    have h : levelNonempty (k a) ((List.range (treeHeight (k a) (B a))).map (B a)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [levelNonempty_iff] at h
      exact (treeHeight_spec (k a) (B a)).false h.some
    rw [h]
    exact Part.mem_some _
  · rw [hp]
    have h : levelNonempty (k a) ((List.range m).map (B a)) = true := by
      rw [levelNonempty_iff]
      by_contra h
      rw [not_nonempty_iff] at h
      have := Nat.find_min (exists_no_valid_list (k a) (B a)) (show m < Nat.find _ by
        unfold treeHeight at hm; convert hm)
      exact this h
    rw [h]
    exact Part.mem_some _

end Height

end SymPlGH.Decision.Bounds

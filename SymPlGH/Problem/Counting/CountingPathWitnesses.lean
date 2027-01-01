module

public import SymPlGH.Problem.Counting.CountingPathCoordinates
public import SymPlGH.Problem.Counting.CountingBlockWords

/-!
# Counting the witnesses of an integer path sum

See Theorem 39.5. A witness of `L * c` bits is read as `L` blocks of width `c` (`blockValues`): the colours of
the `n` vertices, the indices `p₁, …, p_l` of a path `j = p₀, p₁, …, p_l`, one residue for each of its `l + 1`
integer factors, and zero blocks after them. The test `acceptCore` accepts when the colours and indices are in
range, every residue is below the absolute value of its factor, the remaining blocks are zero, and the number of
negative factors has the parity `s`. The number of accepted witnesses is the sum, over the assignments and paths
whose number of negative factors has parity `s`, of the absolute value of the product of the factors
(`card_acceptCore`). The products of the factors are the path weights (`prod_pathFactorList`), and the two parities
give the path sum (`sum_parity_natAbs`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open PlanarCounting.Statement SymPlGH
open scoped BigOperators

section Lists

theorem getD_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (i : ℕ) (d : α) :
    (List.ofFn f).getD i d = if h : i < k then f ⟨i, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

theorem zipWith_ofFn {α β γ : Type} {k : ℕ} (g : α → β → γ) (f : Fin k → α) (h : Fin k → β) :
    List.zipWith g (List.ofFn f) (List.ofFn h) = List.ofFn fun i => g (f i) (h i) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.ofFn_succ, ih]

theorem all_ofFn {α : Type} {k : ℕ} (p : α → Bool) (f : Fin k → α) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  rw [List.all_eq_true]
  simp [List.mem_ofFn]

theorem getD_cons_ofFn {d : ℕ} {l : ℕ} (j : Fin d) (p : Fin l → Fin d) (t : Fin (l + 1)) :
    ((j.val :: List.ofFn fun i => (p i).val).getD t.val 0) = ((Fin.cons j p : Fin (l + 1) → Fin d) t).val := by
  refine Fin.cases ?_ (fun i => ?_) t
  · simp
  · simp

end Lists

variable {q : ℕ} (P : Presentation q)

/-- The integer transition table at natural indices, zero out of range. -/
def natTable (a b i k : ℕ) : ℤ :=
  if h : a < q ∧ b < q ∧ i < P.field.dimension ∧ k < P.field.dimension then
    intTable P ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨i, h.2.2.1⟩ ⟨k, h.2.2.2⟩ else 0

/-- The integer start vector at a natural index, zero out of range. -/
def natUnit (i : ℕ) : ℤ :=
  if h : i < P.field.dimension then intUnit P ⟨i, h⟩ else 0

/-- The factor `t` of the path `j = p₀, p₁, …` at the colours `col` and the edge ends `srcs`, `dsts`: a table entry
for `t < l`, the start vector at the end of the path for `t = l`. -/
def factorAt (col srcs dsts : List ℕ) (j : ℕ) (path : List ℕ) (l t : ℕ) : ℤ :=
  if t < l then
    natTable P (col.getD (srcs.getD t 0) 0) (col.getD (dsts.getD t 0) 0) ((j :: path).getD t 0)
      ((j :: path).getD (t + 1) 0)
  else natUnit P ((j :: path).getD l 0)

/-- The witness test at the decoded input `n j s l srcs dsts` and the block values `ws` of the witness. -/
def acceptCore (n j s l : ℕ) (srcs dsts ws : List ℕ) : Bool :=
  let col := ws.take n
  let path := (ws.drop n).take l
  let res := (ws.drop (n + l)).take (l + 1)
  let tail := ws.drop (n + l + (l + 1))
  let fac := List.ofFn fun t : Fin (l + 1) => factorAt P col srcs dsts j path l t
  decide (j < P.field.dimension) && col.all (fun v => decide (v < q)) &&
    path.all (fun v => decide (v < P.field.dimension)) && (res.length == l + 1) &&
    (List.zipWith (fun r f => decide (r < f.natAbs)) res fac).all id && tail.all (fun v => v == 0) &&
    (fac.countP (fun f => decide (f < 0)) % 2 == s)

/-- The integer factors of a vertex assignment and a path ending at the start vector. -/
def pathFactorList (n l : ℕ) (src dst : Fin l → Fin n) (j : Fin P.field.dimension) (σ : Fin n → Fin q)
    (p : Fin l → Fin P.field.dimension) : List ℤ :=
  List.ofFn fun t : Fin (l + 1) =>
    if h : t.val < l then
      intTable P (σ (src ⟨t, h⟩)) (σ (dst ⟨t, h⟩)) ((Fin.cons j p : Fin (l + 1) → Fin P.field.dimension) t)
        ((Fin.cons j p : Fin (l + 1) → Fin P.field.dimension) (Fin.succ ⟨t, h⟩))
    else intUnit P ((Fin.cons j p : Fin (l + 1) → Fin P.field.dimension) (Fin.last l))

theorem prod_pathFactorList (n l : ℕ) (src dst : Fin l → Fin n) (j : Fin P.field.dimension) (σ : Fin n → Fin q)
    (p : Fin l → Fin P.field.dimension) :
    (pathFactorList P n l src dst j σ p).prod = pathWeight P n l src dst j σ p := by
  rw [pathFactorList, List.prod_ofFn, Fin.prod_univ_castSucc, pathWeight]
  simp

section Sums

variable {M : Type} [AddCommMonoid M]

theorem sum_fin_append {X : Type} [Fintype X] (a b : ℕ) (f : (Fin (a + b) → X) → M) :
    ∑ V, f V = ∑ A : Fin a → X, ∑ B : Fin b → X, f (Fin.append A B) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun x =>
    congrArg f (funext fun i => (Fin.appendEquiv_apply a b x i).symm)).symm

theorem ofFn_val_append {N a b : ℕ} (A : Fin a → Fin N) (B : Fin b → Fin N) :
    (List.ofFn fun k => ((Fin.append A B k : Fin N) : ℕ)) =
      (List.ofFn fun k => (A k : ℕ)) ++ List.ofFn fun k => (B k : ℕ) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [Fin.append_left, Fin.append_right]

theorem sum_fin_lt (N m : ℕ) (hm : m ≤ N) : ∑ x : Fin N, (if (x : ℕ) < m then 1 else 0 : ℕ) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < m then 1 else 0) N, Finset.sum_boole]
  have : (Finset.range N).filter (fun x => x < m) = Finset.range m := by
    ext x; simp; omega
  simp [this]

theorem sum_pi_lt (N k : ℕ) (m : Fin k → ℕ) (hm : ∀ t, m t ≤ N) :
    ∑ R : Fin k → Fin N, (if ∀ t, (R t : ℕ) < m t then 1 else 0 : ℕ) = ∏ t, m t := by
  have e : ∀ R : Fin k → Fin N, (if ∀ t, (R t : ℕ) < m t then 1 else 0 : ℕ) =
      ∏ t, (if (R t : ℕ) < m t then 1 else 0 : ℕ) := fun R => by
    rw [Finset.prod_boole]; simp
  simp only [e]
  rw [← Fintype.prod_sum (fun t (x : Fin N) => (if (x : ℕ) < m t then 1 else 0 : ℕ))]
  exact Finset.prod_congr rfl fun t _ => sum_fin_lt N (m t) (hm t)

theorem sum_pi_restrict (N m k : ℕ) (hm : m ≤ N) (G : (Fin k → ℕ) → M) :
    ∑ A : Fin k → Fin N, (if ∀ i, (A i : ℕ) < m then G (fun i => A i) else 0) =
      ∑ σ : Fin k → Fin m, G (fun i => σ i) := by
  have e : ∀ A : Fin k → Fin N, (if ∀ i, (A i : ℕ) < m then G (fun i => A i) else 0) =
      ∑ σ : Fin k → Fin m, if A = fun i => Fin.castLE hm (σ i) then G (fun i => σ i) else 0 := by
    intro A
    by_cases h : ∀ i, (A i : ℕ) < m
    · have hA : A = fun i => Fin.castLE hm ((fun i => (⟨A i, h i⟩ : Fin m)) i) := funext fun i => Fin.ext rfl
      simp only [h, implies_true, ↓reduceIte]
      rw [Finset.sum_eq_single (fun i => ⟨A i, h i⟩)]
      · simp only [← hA, ↓reduceIte]
      · intro σ _ hσ
        have hne : ¬ A = fun i => Fin.castLE hm (σ i) := by
          rintro rfl
          exact hσ (funext fun i => Fin.ext rfl)
        simp only [hne, ↓reduceIte]
      · simp
    · simp only [h, ↓reduceIte]
      refine (Finset.sum_eq_zero fun σ _ => ?_).symm
      have hne : ¬ A = fun i => Fin.castLE hm (σ i) := by
        rintro rfl
        exact h fun i => (σ i).isLt
      simp only [hne, ↓reduceIte]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_ite_eq']
  simp

end Sums

theorem acceptCore_blocks (n j s l e z : ℕ) (srcs dsts : List ℕ) (a : Fin n → ℕ) (b : Fin l → ℕ)
    (r : Fin (l + 1) → ℕ) (t : Fin e → ℕ) :
    acceptCore P n j s l srcs dsts
        (List.ofFn a ++ (List.ofFn b ++ (List.ofFn r ++ (List.ofFn t ++ List.replicate z 0)))) = true ↔
      j < P.field.dimension ∧ (∀ i, a i < q) ∧ (∀ i, b i < P.field.dimension) ∧
        (∀ u, r u < (factorAt P (List.ofFn a) srcs dsts j (List.ofFn b) l u).natAbs) ∧ (∀ i, t i = 0) ∧
        (List.ofFn fun u : Fin (l + 1) => factorAt P (List.ofFn a) srcs dsts j (List.ofFn b) l u).countP
          (fun f => decide (f < 0)) % 2 = s := by
  have h1 : (List.ofFn a ++ (List.ofFn b ++ (List.ofFn r ++ (List.ofFn t ++ List.replicate z 0)))).take n =
      List.ofFn a := List.take_left' (List.length_ofFn (f := a))
  have h2 : ((List.ofFn a ++ (List.ofFn b ++ (List.ofFn r ++ (List.ofFn t ++ List.replicate z 0)))).drop n).take l =
      List.ofFn b := by
    rw [List.drop_left' (List.length_ofFn (f := a))]
    exact List.take_left' (List.length_ofFn (f := b))
  have h3 : ((List.ofFn a ++ (List.ofFn b ++ (List.ofFn r ++ (List.ofFn t ++ List.replicate z 0)))).drop
      (n + l)).take (l + 1) = List.ofFn r := by
    rw [show n + l = n + l from rfl, ← List.drop_drop (i := l) (j := n), List.drop_left' (List.length_ofFn (f := a)),
      List.drop_left' (List.length_ofFn (f := b))]
    exact List.take_left' (List.length_ofFn (f := r))
  have h4 : (List.ofFn a ++ (List.ofFn b ++ (List.ofFn r ++ (List.ofFn t ++ List.replicate z 0)))).drop
      (n + l + (l + 1)) = List.ofFn t ++ List.replicate z 0 := by
    rw [← List.drop_drop (i := l + 1) (j := n + l), ← List.drop_drop (i := l) (j := n),
      List.drop_left' (List.length_ofFn (f := a)),
      List.drop_left' (List.length_ofFn (f := b)), List.drop_left' (List.length_ofFn (f := r))]
  simp only [acceptCore, h1, h2, h3, h4, zipWith_ofFn, Bool.and_eq_true, decide_eq_true_eq,
    List.length_ofFn, beq_self_eq_true, and_true, List.all_append, List.all_eq_true, List.mem_replicate,
    beq_iff_eq, id_eq, List.forall_mem_ofFn_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hj, ha⟩, hb⟩, hr⟩, ht, -⟩, hs⟩
    exact ⟨hj, ha, hb, hr, ht, hs⟩
  · rintro ⟨hj, ha, hb, hr, ht, hs⟩
    exact ⟨⟨⟨⟨⟨hj, ha⟩, hb⟩, hr⟩, ht, fun x hx => hx.2⟩, hs⟩

theorem factorAt_eq (n l : ℕ) (src dst : Fin l → Fin n) (j : Fin P.field.dimension) (σ : Fin n → Fin q)
    (p : Fin l → Fin P.field.dimension) (u : Fin (l + 1)) :
    factorAt P (List.ofFn fun i => (σ i : ℕ)) (List.ofFn fun t => (src t : ℕ)) (List.ofFn fun t => (dst t : ℕ))
        j (List.ofFn fun i => (p i : ℕ)) l u =
      if h : u.val < l then
        intTable P (σ (src ⟨u, h⟩)) (σ (dst ⟨u, h⟩)) ((Fin.cons j p : Fin (l + 1) → Fin P.field.dimension) u)
          ((Fin.cons j p : Fin (l + 1) → Fin P.field.dimension) (Fin.succ ⟨u, h⟩))
      else intUnit P ((Fin.cons j p : Fin (l + 1) → Fin P.field.dimension) (Fin.last l)) := by
  unfold factorAt
  by_cases h : u.val < l
  · simp only [h, ↓reduceIte, ↓reduceDIte, getD_ofFn, (src ⟨u, h⟩).isLt, (dst ⟨u, h⟩).isLt]
    have e1 := getD_cons_ofFn j p u
    have e2 := getD_cons_ofFn j p (Fin.succ ⟨u, h⟩)
    simp only [Fin.val_succ] at e2
    rw [e1, e2]
    simp [natTable]
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have e := getD_cons_ofFn j p (Fin.last l)
    simp only [Fin.val_last] at e
    rw [e]
    simp [natUnit]

theorem sum_res_tail (N l e : ℕ) (hN : 0 < N) (J CA CB PAR : Prop) [Decidable J] [Decidable CA] [Decidable CB]
    [Decidable PAR] (hJ : J) (m : Fin (l + 1) → ℕ) (hm : ∀ u, m u ≤ N) :
    ∑ R : Fin (l + 1) → Fin N, ∑ T : Fin e → Fin N,
      (if J ∧ CA ∧ CB ∧ (∀ u, (R u : ℕ) < m u) ∧ (∀ i, (T i : ℕ) = 0) ∧ PAR then 1 else 0 : ℕ) =
      if CA ∧ CB ∧ PAR then ∏ u, m u else 0 := by
  by_cases h : CA ∧ CB ∧ PAR
  · have e1 : ∀ (R : Fin (l + 1) → Fin N) (T : Fin e → Fin N),
        (if J ∧ CA ∧ CB ∧ (∀ u, (R u : ℕ) < m u) ∧ (∀ i, (T i : ℕ) = 0) ∧ PAR then 1 else 0 : ℕ) =
          (if ∀ u, (R u : ℕ) < m u then 1 else 0) * (if ∀ i, (T i : ℕ) < 1 then 1 else 0) := by
      intro R T
      simp only [Nat.lt_one_iff]
      by_cases hR : ∀ u, (R u : ℕ) < m u <;> by_cases hT : ∀ i, (T i : ℕ) = 0 <;> simp [hJ, h, hR, hT]
    rw [Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T _ => e1 R T, ← Finset.sum_mul_sum,
      sum_pi_lt N (l + 1) m hm, sum_pi_lt N e (fun _ => 1) (fun _ => hN)]
    simp [h]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun T _ => ?_
    have hne : ¬ (J ∧ CA ∧ CB ∧ (∀ u, (R u : ℕ) < m u) ∧ (∀ i, (T i : ℕ) = 0) ∧ PAR) := by
      rintro ⟨-, hA, hB, -, -, hP⟩
      exact h ⟨hA, hB, hP⟩
    simp only [hne, ↓reduceIte]

theorem sum_two_restrict (N n l q d : ℕ) (hq : q ≤ N) (hd : d ≤ N) (Q : (Fin n → ℕ) → (Fin l → ℕ) → Prop)
    [∀ a b, Decidable (Q a b)] (H : (Fin n → ℕ) → (Fin l → ℕ) → ℕ) :
    ∑ A : Fin n → Fin N, ∑ B : Fin l → Fin N,
      (if (∀ i, (A i : ℕ) < q) ∧ (∀ i, (B i : ℕ) < d) ∧ Q (fun i => A i) (fun i => B i) then
        H (fun i => A i) (fun i => B i) else 0) =
      ∑ σ : Fin n → Fin q, ∑ p : Fin l → Fin d,
        (if Q (fun i => σ i) (fun i => p i) then H (fun i => σ i) (fun i => p i) else 0) := by
  have e1 : ∀ A : Fin n → Fin N, (∑ B : Fin l → Fin N,
      (if (∀ i, (A i : ℕ) < q) ∧ (∀ i, (B i : ℕ) < d) ∧ Q (fun i => A i) (fun i => B i) then
        H (fun i => A i) (fun i => B i) else 0)) =
      if ∀ i, (A i : ℕ) < q then (fun a => ∑ B : Fin l → Fin N,
        (if ∀ i, (B i : ℕ) < d then (if Q a (fun i => B i) then H a (fun i => B i) else 0) else 0))
          (fun i => A i) else 0 := by
    intro A
    by_cases hA : ∀ i, (A i : ℕ) < q
    · simp only [hA, implies_true, true_and, ↓reduceIte]
      exact Finset.sum_congr rfl fun B _ => ite_and _ _ _ _
    · simp [hA]
  rw [Finset.sum_congr rfl fun A _ => e1 A]
  refine (sum_pi_restrict (M := ℕ) N q n hq (fun a => ∑ B : Fin l → Fin N,
    (if ∀ i, (B i : ℕ) < d then (if Q a (fun i => B i) then H a (fun i => B i) else 0) else 0))).trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact sum_pi_restrict (M := ℕ) N d l hd (fun b => if Q (fun i => σ i) b then H (fun i => σ i) b else 0)

theorem natAbs_factorAt_le (c : ℕ) (hT : ∀ a b i k, (intTable P a b i k).natAbs ≤ 2 ^ c)
    (hU : ∀ i, (intUnit P i).natAbs ≤ 2 ^ c) (col srcs dsts : List ℕ) (j : ℕ) (path : List ℕ) (l t : ℕ) :
    (factorAt P col srcs dsts j path l t).natAbs ≤ 2 ^ c := by
  unfold factorAt natTable natUnit
  split_ifs <;> simp_all

/-- **The number of accepted witnesses** of `(n + l + (l + 1) + e) * c` bits is the sum, over the assignments and
paths whose number of negative factors has parity `s`, of the absolute value of the product of the factors. -/
theorem card_acceptCore (c n l e : ℕ) (hc : 0 < c) (hq : q ≤ 2 ^ c) (hd : P.field.dimension ≤ 2 ^ c)
    (hT : ∀ a b i k, (intTable P a b i k).natAbs ≤ 2 ^ c) (hU : ∀ i, (intUnit P i).natAbs ≤ 2 ^ c)
    (src dst : Fin l → Fin n) (j : Fin P.field.dimension) (s : ℕ) :
    ∑ w : Fin ((n + l + (l + 1) + e) * c) → Bool,
      (if acceptCore P n j s l (List.ofFn fun t => (src t : ℕ)) (List.ofFn fun t => (dst t : ℕ))
          (blockValues c (List.ofFn w)) then 1 else 0 : ℕ) =
    ∑ σ : Fin n → Fin q, ∑ p : Fin l → Fin P.field.dimension,
      if (pathFactorList P n l src dst j σ p).countP (fun f => decide (f < 0)) % 2 = s then
        ((pathFactorList P n l src dst j σ p).map Int.natAbs).prod else 0 := by
  -- the witness as the values of its blocks
  let E : (Fin ((n + l + (l + 1) + e) * c) → Bool) ≃ (Fin (n + l + (l + 1) + e) → Fin (2 ^ c)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      ((Equiv.curry (Fin (n + l + (l + 1) + e)) (Fin c) Bool).trans
        (Equiv.arrowCongr (Equiv.refl _) (blockValueEquiv c)))
  have hE : ∀ (w : Fin ((n + l + (l + 1) + e) * c) → Bool) (k : Fin (n + l + (l + 1) + e)),
      ((E w k : Fin (2 ^ c)) : ℕ) = littleEndianValue (List.ofFn fun i : Fin c => w ⟨k * c + i, by
          have := k.isLt; have := i.isLt; nlinarith⟩) := by
    intro w k
    simp only [E, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.curry_apply, Equiv.refl_symm, Equiv.refl_apply,
      Function.comp_def, blockValueEquiv_apply_val]
    congr 2
    funext i
    exact congrArg w (Fin.ext (by simp [finProdFinEquiv_apply_val]; ring))
  simp only [blockValues_ofFn c _ hc]
  rw [Fintype.sum_equiv E _ (fun V => (if acceptCore P n j s l (List.ofFn fun t => (src t : ℕ))
      (List.ofFn fun t => (dst t : ℕ)) (List.ofFn (fun k => (V k : ℕ)) ++
        List.replicate ((n + l + (l + 1) + e) * c - (n + l + (l + 1) + e)) 0) then 1 else 0 : ℕ))
    (fun w => by simp only [hE])]
  -- split the blocks into colours, path, residues and the rest
  rw [sum_fin_append (n + l + (l + 1)) e]
  rw [sum_fin_append (n + l) (l + 1)]
  rw [sum_fin_append n l]
  simp only [ofFn_val_append, List.append_assoc, acceptCore_blocks]
  have hN : 0 < 2 ^ c := pow_pos (by norm_num) c
  have inner := fun (A : Fin n → Fin (2 ^ c)) (B : Fin l → Fin (2 ^ c)) =>
    sum_res_tail (2 ^ c) l e hN (j.val < P.field.dimension) (∀ i, (A i : ℕ) < q)
      (∀ i, (B i : ℕ) < P.field.dimension)
      ((List.ofFn fun u : Fin (l + 1) => factorAt P (List.ofFn fun k => (A k : ℕ)) (List.ofFn fun t => (src t : ℕ))
          (List.ofFn fun t => (dst t : ℕ)) j (List.ofFn fun k => (B k : ℕ)) l u).countP
        (fun f => decide (f < 0)) % 2 = s) j.isLt
      (fun u => (factorAt P (List.ofFn fun k => (A k : ℕ)) (List.ofFn fun t => (src t : ℕ))
          (List.ofFn fun t => (dst t : ℕ)) j (List.ofFn fun k => (B k : ℕ)) l u).natAbs)
      (fun u => natAbs_factorAt_le P c hT hU _ _ _ _ _ _ _)
  simp only [inner]
  rw [sum_two_restrict (2 ^ c) n l q P.field.dimension hq hd
    (fun a b => (List.ofFn fun u : Fin (l + 1) => factorAt P (List.ofFn a) (List.ofFn fun t => (src t : ℕ))
          (List.ofFn fun t => (dst t : ℕ)) j (List.ofFn b) l u).countP (fun f => decide (f < 0)) % 2 = s)
    (fun a b => ∏ u : Fin (l + 1), (factorAt P (List.ofFn a) (List.ofFn fun t => (src t : ℕ))
          (List.ofFn fun t => (dst t : ℕ)) j (List.ofFn b) l u).natAbs)]
  have hlist : ∀ (σ : Fin n → Fin q) (p : Fin l → Fin P.field.dimension),
      pathFactorList P n l src dst j σ p = List.ofFn fun u : Fin (l + 1) =>
        factorAt P (List.ofFn fun i => (σ i : ℕ)) (List.ofFn fun t => (src t : ℕ)) (List.ofFn fun t => (dst t : ℕ))
          j (List.ofFn fun i => (p i : ℕ)) l u := by
    intro σ p
    unfold pathFactorList
    congr 1
    funext u
    rw [factorAt_eq]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
  rw [hlist, List.map_ofFn, List.prod_ofFn]
  rfl

end SymPlGH.GHStatement.CountingEvaluation

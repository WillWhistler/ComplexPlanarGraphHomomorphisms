module

public import SymPlGH.Decision.Bounded.ExtBound
public import SymPlGH.Decision.Compile.Bal.Shape
public import SymPlGH.Decision.Spaces.Fibres.Statement
public import SymPlGH.Decision.Spaces.Pair.Relabelling

/-!
# Sizes of bounded lists, for the finite list of Theorem 44.4

The size `tyNorm` of a value of a code type (Theorem 45.2) is bounded through the lists that rule (VB1) of
Section 41.4 bounds: a list of at most `n` members, each of size at most `m`, has size at most `n (m + 1)`
(`tyNorm_list_le_mul`), and a member of a list has at most the size of the list (`tyNorm_le_of_mem`). The largest
value of a computable function over a computable list is computable (`computable_foldr_max`). A word of exchangeable wires
in its token form has size at most `6 k + 1` at `k` wires (`tyNorm_encW_canonL`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded SymPlGH.Decision.Compile.Bal

/-! ### Lists -/

/-- The size of a list is the sum of the sizes of its members plus its length. -/
theorem tyNorm_list (a : Ty) (l : List a.denote) :
    tyNorm (.list a) l = (l.map fun y => tyNorm a y + 1).sum := rfl

/-- **A member of a list has at most the size of the list.** -/
theorem tyNorm_le_of_mem {a : Ty} {l : List a.denote} {x : a.denote} (h : x ∈ l) :
    tyNorm a x ≤ tyNorm (.list a) l :=
  (le_sum_map_succ (tyNorm a) l).2 x h

/-- **The length of a list is at most its size.** -/
theorem length_le_tyNorm {a : Ty} (l : List a.denote) : l.length ≤ tyNorm (.list a) l :=
  (le_sum_map_succ (tyNorm a) l).1

/-- **A list of at most `n` members, each of size at most `m`, has size at most `n (m + 1)`.** -/
theorem tyNorm_list_le_mul {a : Ty} {l : List a.denote} {n m : ℕ} (hl : l.length ≤ n)
    (hm : ∀ x ∈ l, tyNorm a x ≤ m) : tyNorm (.list a) l ≤ n * (m + 1) := by
  rw [tyNorm_list]
  have h1 : (l.map fun y => tyNorm a y + 1).sum ≤ (l.map fun _ => m + 1).sum :=
    List.sum_le_sum fun y hy => Nat.succ_le_succ (hm y hy)
  have h2 : (l.map fun _ => m + 1).sum = l.length * (m + 1) := by
    simp [List.map_const', List.sum_replicate]
  rw [h2] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hl)

/-- **A list of at most `n` members of a list `A` has size at most `n (|A| + 1)`**, with `|A|` the size of `A`. -/
theorem tyNorm_le_of_listIn {a : Ty} {A l : List a.denote} {n : ℕ} (hl : l.length ≤ n) (hA : ∀ x ∈ l, x ∈ A) :
    tyNorm (.list a) l ≤ n * (tyNorm (.list a) A + 1) :=
  tyNorm_list_le_mul hl fun x hx => tyNorm_le_of_mem (hA x hx)

/-- A list without repetitions whose members lie in `A` has at most `|A|` members. -/
theorem length_le_of_nodup_sub {α : Type} [DecidableEq α] {l A : List α} (hn : l.Nodup) (hA : ∀ x ∈ l, x ∈ A) :
    l.length ≤ A.length :=
  (hn.subperm hA).length_le

/-! ### The largest value over the values of bounded size -/

section Comp

variable {α : Type} [Primcodable α]

/-- The largest member of the first `k` entries of a list. -/
theorem foldr_max_take_succ (l : List ℕ) (k : ℕ) :
    (l.take (k + 1)).foldr max 0 = max ((l.take k).foldr max 0) (l[k]?.getD 0) := by
  induction l generalizing k with
  | nil => simp
  | cons y l ih =>
    rcases k with _ | k
    · simp
    · rw [List.take_succ_cons, List.foldr_cons, ih k, List.take_succ_cons, List.foldr_cons]
      simp only [List.getElem?_cons_succ]
      omega

/-- **The largest value of a computable function over a computable list is computable.** -/
theorem computable_foldr_max {β : Type} [Primcodable β] {f : α → List β} {g : α → β → ℕ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a => ((f a).map (g a)).foldr max 0 := by
  have hstep : Computable₂ fun (a : α) (p : ℕ × ℕ) => max p.2 ((((f a)[p.1]?).map (g a)).getD 0) := by
    have ho : Computable fun x : α × ℕ × ℕ => ((f x.1)[x.2.1]?).map (g x.1) :=
      Computable.option_map (Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd)) (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)
    exact (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.option_getD ho (Computable.const 0))).to₂
  have hrec := Computable.nat_rec (f := fun a => (f a).length) (g := fun _ : α => (0 : ℕ))
    (h := fun a p => max p.2 ((((f a)[p.1]?).map (g a)).getD 0)) (Computable.list_length.comp hf)
    (Computable.const 0) hstep
  refine hrec.of_eq fun a => ?_
  have key : ∀ k, Nat.rec (motive := fun _ => ℕ) 0
      (fun y IH => max IH ((((f a)[y]?).map (g a)).getD 0)) k = (((f a).map (g a)).take k).foldr max 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [foldr_max_take_succ, ← ih]
      simp [List.getElem?_map]
  rw [key, ← List.length_map (f := g a), List.take_length]

end Comp

/-! ### Words of exchangeable wires -/

/-- The number of letters of the right-nested word on a list. -/
theorem wlen_wmap_canonL {β γ : Type} (σ : β → γ) : ∀ l : List β,
    SymPlGH.Decision.Spaces.Fibres.wlen (SymPlGH.Decision.Spaces.Pair.wmap σ (canonL l)) = l.length
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    show 1 + SymPlGH.Decision.Spaces.Fibres.wlen (SymPlGH.Decision.Spaces.Pair.wmap σ (canonL (b :: l))) = _
    rw [wlen_wmap_canonL σ (b :: l)]
    simp only [List.length_cons]
    omega

/-- **The tokens of the right-nested word on letters `0`, `1`** have size at most `6 k + 1` at `k` letters. -/
theorem tyNorm_encW_canonL : ∀ l : List Bool,
    tyNorm (.list .nat) (encW (SymPlGH.Decision.Spaces.Pair.wmap Bool.toNat (canonL l))) ≤ 6 * l.length + 1
  | [] => by decide
  | [b] => by cases b <;> decide
  | a :: b :: l => by
    have ih := tyNorm_encW_canonL (b :: l)
    show tyNorm (.list .nat) (encW (.letter a.toNat) ++
      encW (SymPlGH.Decision.Spaces.Pair.wmap Bool.toNat (canonL (b :: l))) ++ [1]) ≤ _
    rw [tyNorm_list, List.map_append, List.map_append, List.sum_append, List.sum_append, ← tyNorm_list,
      ← tyNorm_list] at *
    have ha : tyNorm (.list .nat) (encW (.letter a.toNat)) ≤ 4 := by cases a <;> decide
    have h1 : (List.map (fun y => tyNorm Ty.nat y + 1) [1]).sum = 2 := rfl
    simp only [List.length_cons] at ih ⊢
    rw [h1]
    omega

/-- The number of wires of the tokens of a right-nested word on a list of exchangeable letters. -/
theorem wlen_decW_encW_canonL (l : List Bool) :
    SymPlGH.Decision.Spaces.Fibres.wlen (decW (encW (SymPlGH.Decision.Spaces.Pair.wmap Bool.toNat (canonL l)))) =
      l.length := by
  rw [decW_encW, wlen_wmap_canonL]

end SymPlGH.Paper.PrintedRows

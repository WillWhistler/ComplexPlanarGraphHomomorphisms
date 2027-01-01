module

public import SymPlGH.Algorithm.Language.Core
public import Mathlib.Computability.Primrec.List
public import SymPlGH.Algorithm.Language.IntPrimrec

/-!
# Bounded enumeration of code values

Theorem 45.2: a shape specifies the sizes, index sets, words, incidences, decomposition
trees, diagrams, integer parameters and finite lists used by the selected check, and ill-typed descriptions are
discarded. Every certificate of the decision procedure is a value of a code
type of the embedded language (`Ty`). `tyNorm τ x` is the size of such a value: the sum of its natural
numbers and absolute values of its integers, plus one for every list cell and every `some`.
`tyEnum τ n` is a list containing every value of size at most `n` (`mem_tyEnum`), and it is a
primitive recursive function of `n` (`tyEnum_primrec`). So for a computable size bound the shapes
below the bound form a computable finite list.
-/

@[expose] public section

namespace SymPlGH.Decision.Bounded

open SymPlGH.Algorithm.Language SymPlGH.Decision

/-- **The size of a value of a code type.** -/
def tyNorm : (τ : Ty) → τ.denote → ℕ
  | .nat, n => n
  | .bool, _ => 0
  | .int, z => z.natAbs
  | .unit, _ => 0
  | .prod a b, x => tyNorm a x.1 + tyNorm b x.2
  | .list a, l => (l.map fun y => tyNorm a y + 1).sum
  | .option a, o => o.elim 0 fun y => tyNorm a y + 1

/-- The lists of length at most `k` with entries in `L`. -/
def listsLe {α : Type} (L : List α) (k : ℕ) : List (List α) :=
  Nat.rec [[]] (fun _ acc => [] :: L.flatMap fun x => acc.map (x :: ·)) k

/-- Every list of length at most `k` with all entries in `L` occurs in the enumeration `listsLe L
    k`. -/
theorem mem_listsLe {α : Type} (L : List α) :
    ∀ (k : ℕ) (l : List α), l.length ≤ k → (∀ x ∈ l, x ∈ L) → l ∈ listsLe L k
  | 0, l, hl, _ => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; simp [listsLe]
  | k + 1, [], _, _ => by simp [listsLe]
  | k + 1, x :: l, hl, hx => by
    have ih := mem_listsLe L k l (by simp at hl; omega) fun y hy => hx y (by simp [hy])
    show x :: l ∈ [] :: L.flatMap fun z => (listsLe L k).map (z :: ·)
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx x (by simp), List.mem_map.2 ⟨l, ih, rfl⟩⟩)

/-- **A list of all values of size at most `n`** (with further values). -/
def tyEnum : (τ : Ty) → ℕ → List τ.denote
  | .nat, n => List.range (n + 1)
  | .bool, _ => [false, true]
  | .int, n => (List.range (n + 1)).flatMap fun k : ℕ => [(k : ℤ), -(k : ℤ)]
  | .unit, _ => [()]
  | .prod a b, n => (tyEnum a n).flatMap fun x => (tyEnum b n).map fun y => (x, y)
  | .list a, n => listsLe (tyEnum a n) n
  | .option a, n => none :: (tyEnum a n).map some

/-- For any list, its length and each value `f y` of its members are bounded by the sum of the
    values `f y + 1`. -/
theorem le_sum_map_succ {α : Type} (f : α → ℕ) :
    ∀ l : List α, l.length ≤ (l.map fun y => f y + 1).sum ∧ ∀ y ∈ l, f y ≤ (l.map fun y => f y + 1).sum
  | [] => by simp
  | x :: l => by
    obtain ⟨h1, h2⟩ := le_sum_map_succ f l
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · have := h2 y hy; omega

/-- **Every value of size at most `n` is listed.** -/
theorem mem_tyEnum : ∀ (τ : Ty) (x : τ.denote) (n : ℕ), tyNorm τ x ≤ n → x ∈ tyEnum τ n
  | .nat, x, n, h => by
    show x ∈ List.range (n + 1)
    exact List.mem_range.2 (by simp only [tyNorm] at h; omega)
  | .bool, x, _, _ => by
    show x ∈ [false, true]
    cases (x : Bool) <;> simp
  | .int, x, n, h => by
    show x ∈ (List.range (n + 1)).flatMap fun k : ℕ => [(k : ℤ), -(k : ℤ)]
    simp only [tyNorm] at h
    refine List.mem_flatMap.2 ⟨(x : ℤ).natAbs, List.mem_range.2 (by omega), ?_⟩
    rcases Int.natAbs_eq (x : ℤ) with e | e
    · exact List.mem_cons.2 (Or.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.2 e)
  | .unit, x, _, _ => by
    show x ∈ [()]
    cases (x : Unit); simp
  | .prod a b, x, n, h => by
    show x ∈ (tyEnum a n).flatMap fun x => (tyEnum b n).map fun y => (x, y)
    simp only [tyNorm] at h
    exact List.mem_flatMap.2 ⟨x.1, mem_tyEnum a x.1 n (by omega),
      List.mem_map.2 ⟨x.2, mem_tyEnum b x.2 n (by omega), rfl⟩⟩
  | .list a, x, n, h => by
    show x ∈ listsLe (tyEnum a n) n
    simp only [tyNorm] at h
    obtain ⟨h1, h2⟩ := le_sum_map_succ (α := a.denote) (tyNorm a) x
    exact mem_listsLe _ n x (by omega) fun y hy => mem_tyEnum a y n ((h2 y hy).trans h)
  | .option a, x, n, h => by
    show x ∈ none :: (tyEnum a n).map some
    rcases (x : Option a.denote) with _ | y
    · simp
    · simp only [tyNorm, Option.elim] at h
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, mem_tyEnum a y n (by omega), rfl⟩)

/-- `listsLe` is primitive recursive in its arguments. -/
theorem listsLe_primrec {α : Type} [Primcodable α] {E : ℕ → List α} (hE : Primrec E) :
    Primrec fun n => listsLe (E n) n := by
  have hh : Primrec₂ fun (n : ℕ) (p : ℕ × List (List α)) =>
      ([] : List α) :: (E n).flatMap fun x => p.2.map (x :: ·) :=
    (Primrec.list_cons.comp (Primrec.const ([] : List α))
      (Primrec.list_flatMap (hE.comp Primrec.fst)
        (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)).to₂
  exact (Primrec.nat_rec' Primrec.id (Primrec.const ([[]] : List (List α))) hh).of_eq fun n => rfl

/-- **The bounded list is primitive recursive in the bound.** -/
theorem tyEnum_primrec : ∀ τ : Ty, Primrec (tyEnum τ)
  | .nat => Primrec.list_range.comp Primrec.succ
  | .bool => Primrec.const _
  | .int => Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
      (Primrec.list_cons.comp (intNatCast_primrec.comp Primrec.snd)
        (Primrec.list_cons.comp (intNeg_primrec.comp (intNatCast_primrec.comp Primrec.snd))
          (Primrec.const ([] : List ℤ)))).to₂
  | .unit => Primrec.const _
  | .prod a b => by
      have ha := tyEnum_primrec a
      have hb := tyEnum_primrec b
      exact Primrec.list_flatMap ha
        (Primrec.list_map (hb.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst)
          Primrec.snd).to₂).to₂
  | .list a => listsLe_primrec (tyEnum_primrec a)
  | .option a => Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map (tyEnum_primrec a) (Primrec.option_some.comp Primrec.snd).to₂)

/-- The bounded enumeration of the values of a code type is computable. -/
theorem tyEnum_computable (τ : Ty) : Computable (tyEnum τ) := (tyEnum_primrec τ).to_comp

end SymPlGH.Decision.Bounded

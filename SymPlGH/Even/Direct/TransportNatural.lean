module

public import SymPlGH.Even.Direct.TransportLabel
public import SymPlGH.Even.Direct.WordPassages
public import SymPlGH.Even.Direct.CompressedNaturality

/-!
# The transport label is natural through a word based at the source one

See Section 14. Through a letter `y` with source path `a → u` the
transport `β_{y,M}` carries a current read at `u → u` to one read at `a → a` (Section 14): for every passage
it intertwines the passage of `y ⊗ M`, the current read with the blocks `hc u M`, with the passage of
`N ⊗ y`, the transported current read with the blocks `hc a N` (`StepNatural`). Along a word chained from
the source `src` to the source one the fold of the letter transports intertwines the passage of `X ⊗ M`, the
current read at one, with that of `N ⊗ X`, the transported current read at `src` (`foldNatural`). At
`src = 1`, where the blocks of a current are those of the table, the fold is a natural map
`X ++ [(M, false)] → (N, false) :: X` (`isNaturalMap_transportFold`), and bent along its output it is a natural
state on the type of the transport (`isNaturalState_transportLabelEntry`, the field `transportNatural`).

* `StepNatural`, `FoldNatural`, `foldNatural`.
* `isNaturalMap_transportFold`, `isNaturalState_transportLabelEntry`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace TransportLabel

variable {K : Type} [Field K] (dim : ℕ → ℕ) (tr : Letter → ℕ → ℕ)
  (β : Letter → ℕ → ℕ → ℕ → ℕ → ℕ → K) (q : ℕ) (h : Blocks K) (hc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
  (path : ℕ → ℕ × ℕ) (L : Set ℕ)

/-- **The letter transports are natural** (for Lemma 14.13): for a letter `y` with source path `a → u` and a current
`M`, `β_{y,M}` intertwines `Σ_k h^y_{k i} ⊗ hc u M_{j k}` with `Σ_k hc a (tr y M)_{k i} ⊗ h^y_{j k}`. -/
def StepNatural : Prop :=
  ∀ y : Letter, y.1 ∈ L → ∀ M ∈ L, ∀ i j, i < q → j < q → ∀ n' b'' b a, n' < dim (tr y M) → b'' < dim y.1 →
    b < dim y.1 → a < dim M →
    ∑ n0 : Fin (dim (tr y M)), ∑ b0 : Fin (dim y.1),
        (∑ k : Fin q, hc (letterPathOf path y).1 (tr y M) k.val i n' n0.val * h y j k.val b'' b0.val) *
          β y M n0.val b0.val b a =
      ∑ b0 : Fin (dim y.1), ∑ a0 : Fin (dim M), β y M n' b'' b0.val a0.val *
        ∑ k : Fin q, h y k.val i b0.val b * hc (letterPathOf path y).2 M j k.val a0.val a

/-- The transport through `X` intertwines the passage of `X ⊗ M`, `M` read at the source one, with the passage
of `N ⊗ X`, `N` read at the source `p`. -/
def FoldNatural (X : Word) (M p : ℕ) : Prop :=
  ∀ i j, i < q → j < q → ∀ n' x'', n' < dim (trW tr X M) → Valid dim X x'' → ∀ x a, Valid dim X x → a < dim M →
    ∑ n0 : Fin (dim (trW tr X M)), sumOver dim X (fun x0 =>
        (∑ k : Fin q, hc p (trW tr X M) k.val i n' n0.val * wordBlock q h X j k.val x'' x0) *
          transportFold dim tr β X M (n0.val :: x0) (x ++ [a])) =
      sumOver dim X (fun x0 => ∑ a0 : Fin (dim M), transportFold dim tr β X M (n' :: x'') (x0 ++ [a0.val]) *
        ∑ k : Fin q, wordBlock q h X k.val i x0 x * hc 1 M j k.val a0.val a)

/-- Summing a function against a left delta picks its value. -/
theorem fin_delta_left {n : ℕ} (c : ℕ) (hc' : c < n) (f : ℕ → K) :
    ∑ m : Fin n, (if c = m.val then 1 else 0) * f m.val = f c := by
  rw [Finset.sum_eq_single ⟨c, hc'⟩]
  · simp
  · intro m _ hm
    have : ¬ c = m.val := fun e => hm (Fin.ext e.symm)
    simp [this]
  · simp

/-- Summing a function against a right delta picks its value. -/
theorem fin_delta_right {n : ℕ} (c : ℕ) (hc' : c < n) (f : ℕ → K) :
    ∑ m : Fin n, f m.val * (if m.val = c then 1 else 0) = f c := by
  rw [← fin_delta_left c hc' f]
  exact Finset.sum_congr rfl fun m _ => by
    by_cases e : m.val = c
    · simp [e]
    · simp [e, Ne.symm e]

section Sums

variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]

/-- A fourfold sum over `a, b, c, d` equals the sum in the order `c, d, a, b`. -/
theorem sum_comm_22 (f : A → B → C → D → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- A fivefold sum over `a, b, c, d, e` equals the sum in the order `c, d, e, b, a`. -/
theorem sum_comm_23 (f : A → B → C → D → E → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ d, ∑ e, ∑ b, ∑ a, f a b c d e := by
  calc
    _ = ∑ a, ∑ c, ∑ d, ∑ e, ∑ b, f a b c d e := by
        refine Finset.sum_congr rfl fun a _ => ?_
        calc
          _ = ∑ c, ∑ b, ∑ d, ∑ e, f a b c d e := Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ b, ∑ e, f a b c d e := Finset.sum_congr rfl fun c _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ e, ∑ b, f a b c d e := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ e, ∑ b, f a b c d e := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_comm

/-- A threefold sum over `a, b, c` equals the sum in the order `b, c, a`. -/
theorem sum_comm_12 (f : A → B → C → K) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- A fourfold sum over `a, b, c, d` equals the sum in the order `c, a, d, b`. -/
theorem sum_comm_31 (f : A → B → C → D → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm

end Sums

/-- The fold is natural on the empty word. -/
theorem foldNatural_nil (M : ℕ) : FoldNatural dim tr β q h hc [] M 1 := by
  intro i j hi hj n' x'' hn' vx'' x a vx ha
  cases vx''; cases vx
  change ∑ n0 : Fin (dim M), (∑ k : Fin q, hc 1 M k.val i n' n0.val * wordBlock q h [] j k.val [] []) *
      transportFold dim tr β [] M [n0.val] [a] =
    ∑ a0 : Fin (dim M), transportFold dim tr β [] M [n'] [a0.val] *
      ∑ k : Fin q, wordBlock q h [] k.val i [] [] * hc 1 M j k.val a0.val a
  have hn : n' < dim M := hn'
  simp only [wordBlock, transportFold_nil]
  have l : ∀ n0 : ℕ, (∑ k : Fin q, hc 1 M k.val i n' n0 * (if j = k.val then 1 else 0)) = hc 1 M j i n' n0 := by
    intro n0
    rw [← fin_delta_left j hj (fun k => hc 1 M k i n' n0)]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have r' : ∀ a0 : ℕ, (∑ k : Fin q, (if k.val = i then 1 else 0) * hc 1 M j k.val a0 a) = hc 1 M j i a0 a := by
    intro a0
    rw [← fin_delta_left i hi (fun k => hc 1 M j k a0 a)]
    exact Finset.sum_congr rfl fun k _ => by
      by_cases e : k.val = i
      · simp [e]
      · simp [e, Ne.symm e]
  simp only [l, r']
  rw [fin_delta_right a ha (fun n0 => hc 1 M j i n' n0), fin_delta_left n' hn (fun a0 => hc 1 M j i a0 a)]

/-- The fold is natural on a cons, with the letter path of the head. -/
theorem foldNatural_cons (step : StepNatural dim tr β q h hc path L) (y : Letter) (X : Word) (M : ℕ)
    (hy : y.1 ∈ L) (hN : trW tr X M ∈ L)
    (ih : FoldNatural dim tr β q h hc X M (letterPathOf path y).2) :
    FoldNatural dim tr β q h hc (y :: X) M (letterPathOf path y).1 := by
  intro i j hi hj n' x'' hn' vx'' x a vx ha
  obtain ⟨b'', x'', rfl⟩ : ∃ b r, x'' = b :: r := by
    cases vx'' with
    | cons _ _ => exact ⟨_, _, rfl⟩
  obtain ⟨b, x, rfl⟩ : ∃ b r, x = b :: r := by
    cases vx with
    | cons _ _ => exact ⟨_, _, rfl⟩
  obtain ⟨hb'', vx''⟩ := List.forall₂_cons.mp vx''
  obtain ⟨hb, vx⟩ := List.forall₂_cons.mp vx
  have hn'' : n' < dim (tr y (trW tr X M)) := hn'
  change ∑ n0 : Fin (dim (tr y (trW tr X M))), ∑ b0 : Fin (dim y.1), sumOver dim X (fun x0 =>
      (∑ k : Fin q, hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val *
        ∑ l : Fin q, h y l.val k.val b'' b0.val * wordBlock q h X j l.val x'' x0) *
      ∑ m : Fin (dim (trW tr X M)), β y (trW tr X M) n0.val b0.val b m.val *
        transportFold dim tr β X M (m.val :: x0) (x ++ [a])) =
    ∑ b0 : Fin (dim y.1), sumOver dim X (fun x1 => ∑ a1 : Fin (dim M),
      (∑ a0 : Fin (dim (trW tr X M)), β y (trW tr X M) n' b'' b0.val a0.val *
        transportFold dim tr β X M (a0.val :: x'') (x1 ++ [a1.val])) *
      ∑ k : Fin q, (∑ k' : Fin q, h y k'.val i b0.val b * wordBlock q h X k.val k'.val x1 x) * hc 1 M j k.val a1.val a)
  -- the left side as a sum over the colour `l` between `y` and `X` and the running current `m`
  have left : ∀ (n0 : Fin (dim (tr y (trW tr X M)))) (b0 : Fin (dim y.1)),
      sumOver dim X (fun x0 =>
        (∑ k : Fin q, hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val *
          ∑ l : Fin q, h y l.val k.val b'' b0.val * wordBlock q h X j l.val x'' x0) *
        ∑ m : Fin (dim (trW tr X M)), β y (trW tr X M) n0.val b0.val b m.val *
          transportFold dim tr β X M (m.val :: x0) (x ++ [a])) =
      ∑ l : Fin q, ∑ m : Fin (dim (trW tr X M)),
        ((∑ k : Fin q, hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val * h y l.val k.val b'' b0.val) *
          β y (trW tr X M) n0.val b0.val b m.val) *
        sumOver dim X (fun x0 => wordBlock q h X j l.val x'' x0 * transportFold dim tr β X M (m.val :: x0) (x ++ [a])) := by
    intro n0 b0
    have pt : ∀ x0, (∑ k : Fin q, hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val *
          ∑ l : Fin q, h y l.val k.val b'' b0.val * wordBlock q h X j l.val x'' x0) *
        ∑ m : Fin (dim (trW tr X M)), β y (trW tr X M) n0.val b0.val b m.val *
          transportFold dim tr β X M (m.val :: x0) (x ++ [a]) =
        ∑ l : Fin q, ∑ m : Fin (dim (trW tr X M)),
          ((∑ k : Fin q, hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val * h y l.val k.val b'' b0.val) *
            β y (trW tr X M) n0.val b0.val b m.val) *
          (wordBlock q h X j l.val x'' x0 * transportFold dim tr β X M (m.val :: x0) (x ++ [a])) := by
      intro x0
      calc
        _ = ∑ m : Fin (dim (trW tr X M)), ∑ k : Fin q, ∑ l : Fin q,
              hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val * h y l.val k.val b'' b0.val *
                β y (trW tr X M) n0.val b0.val b m.val *
                (wordBlock q h X j l.val x'' x0 * transportFold dim tr β X M (m.val :: x0) (x ++ [a])) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin q, ∑ m : Fin (dim (trW tr X M)), ∑ k : Fin q,
              hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val * h y l.val k.val b'' b0.val *
                β y (trW tr X M) n0.val b0.val b m.val *
                (wordBlock q h X j l.val x'' x0 * transportFold dim tr β X M (m.val :: x0) (x ++ [a])) :=
          (sum_comm_12 _).trans (sum_comm_12 _)
        _ = _ := by
          simp only [Finset.sum_mul]
    rw [sumOver_congr dim X fun x0 _ => pt x0, sumOver_finset_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sumOver_finset_sum]
    exact Finset.sum_congr rfl fun m _ => sumOver_mul_left dim X _ _
  simp only [left]
  rw [sum_comm_22]
  -- the letter law at the colour `l`
  have stepL : ∀ (l : Fin q) (m : Fin (dim (trW tr X M))),
      ∑ n0 : Fin (dim (tr y (trW tr X M))), ∑ b0 : Fin (dim y.1),
          ((∑ k : Fin q, hc (letterPathOf path y).1 (tr y (trW tr X M)) k.val i n' n0.val * h y l.val k.val b'' b0.val) *
            β y (trW tr X M) n0.val b0.val b m.val) *
          sumOver dim X (fun x0 => wordBlock q h X j l.val x'' x0 * transportFold dim tr β X M (m.val :: x0) (x ++ [a])) =
        ∑ b0 : Fin (dim y.1), ∑ a0 : Fin (dim (trW tr X M)), ∑ k' : Fin q,
          (β y (trW tr X M) n' b'' b0.val a0.val * h y k'.val i b0.val b) *
          (hc (letterPathOf path y).2 (trW tr X M) l.val k'.val a0.val m.val *
            sumOver dim X (fun x0 => wordBlock q h X j l.val x'' x0 * transportFold dim tr β X M (m.val :: x0) (x ++ [a]))) := by
    intro l m
    rw [show ∀ (G : Fin (dim (tr y (trW tr X M))) → Fin (dim y.1) → K) (S : K),
        ∑ n0 : Fin (dim (tr y (trW tr X M))), ∑ b0 : Fin (dim y.1), G n0 b0 * S = (∑ n0, ∑ b0, G n0 b0) * S from
      fun G S => by simp only [Finset.sum_mul]]
    rw [step y hy _ hN i l.val hi l.isLt n' b'' b m.val hn'' hb'' hb m.isLt]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun k' _ => by ring
  simp only [stepL]
  rw [sum_comm_23]
  -- the fold through `X`
  have inner : ∀ (b0 : Fin (dim y.1)) (a0 : Fin (dim (trW tr X M))) (k' : Fin q),
      ∑ m : Fin (dim (trW tr X M)), ∑ l : Fin q,
          (β y (trW tr X M) n' b'' b0.val a0.val * h y k'.val i b0.val b) *
          (hc (letterPathOf path y).2 (trW tr X M) l.val k'.val a0.val m.val *
            sumOver dim X (fun x0 => wordBlock q h X j l.val x'' x0 * transportFold dim tr β X M (m.val :: x0) (x ++ [a]))) =
        (β y (trW tr X M) n' b'' b0.val a0.val * h y k'.val i b0.val b) *
          sumOver dim X (fun x1 => ∑ a1 : Fin (dim M), transportFold dim tr β X M (a0.val :: x'') (x1 ++ [a1.val]) *
            ∑ k : Fin q, wordBlock q h X k.val k'.val x1 x * hc 1 M j k.val a1.val a) := by
    intro b0 a0 k'
    rw [← ih k'.val j k'.isLt hj a0.val x'' a0.isLt vx'' x a vx ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← sumOver_congr dim X fun x0 _ => (Finset.sum_mul ..).symm]
    rw [sumOver_finset_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sumOver_mul_left]
    exact sumOver_congr dim X fun x0 _ => by ring
  simp only [inner]
  -- the right side
  refine Finset.sum_congr rfl fun b0 _ => ?_
  calc
    _ = ∑ a0 : Fin (dim (trW tr X M)), ∑ k' : Fin q, sumOver dim X (fun x1 => ∑ a1 : Fin (dim M), ∑ k : Fin q,
          (β y (trW tr X M) n' b'' b0.val a0.val * h y k'.val i b0.val b) *
          (transportFold dim tr β X M (a0.val :: x'') (x1 ++ [a1.val]) *
            (wordBlock q h X k.val k'.val x1 x * hc 1 M j k.val a1.val a))) := by
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [← sumOver_mul_left]
      refine sumOver_congr dim X fun x1 _ => ?_
      simp only [Finset.mul_sum]
    _ = sumOver dim X (fun x1 => ∑ a1 : Fin (dim M), ∑ a0 : Fin (dim (trW tr X M)), ∑ k : Fin q, ∑ k' : Fin q,
          (β y (trW tr X M) n' b'' b0.val a0.val * h y k'.val i b0.val b) *
          (transportFold dim tr β X M (a0.val :: x'') (x1 ++ [a1.val]) *
            (wordBlock q h X k.val k'.val x1 x * hc 1 M j k.val a1.val a))) := by
      simp only [← sumOver_finset_sum]
      refine sumOver_congr dim X fun x1 _ => ?_
      rw [sum_comm_31]
    _ = _ := by
      refine sumOver_congr dim X fun x1 _ => Finset.sum_congr rfl fun a1 _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm_12]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a0 _ => by ring

/-- **The transport through a word chained from `src` to the source one is natural** (for Lemma 14.13). -/
theorem foldNatural (step : StepNatural dim tr β q h hc path L) (closed : ∀ y M, M ∈ L → tr y M ∈ L) :
    ∀ (X : Word) (src M : ℕ), (∀ a ∈ X, a.1 ∈ L) → M ∈ L → PathChain path src X →
      FoldNatural dim tr β q h hc X M src
  | [], src, M, _, _, chain => by
      have e : src = 1 := chain
      subst e
      exact foldNatural_nil dim tr β q h hc M
  | y :: X, src, M, hX, hM, chain => by
      obtain ⟨e, chain⟩ := chain
      subst e
      exact foldNatural_cons dim tr β q h hc path L step y X M (hX y List.mem_cons_self)
        (trW_mem tr L closed X M hM)
        (foldNatural step closed X _ M (fun a ha => hX a (List.mem_cons_of_mem y ha)) hM chain)

/-- **At the source one the transport is a natural map** (for Lemma 14.13): where the blocks of a current read at
the source one are those of the passage, the fold intertwines the passages of `X ++ [(M, false)]` and
`(N, false) :: X`. -/
theorem isNaturalMap_transportFold (hc1 : ∀ M ∈ L, ∀ j i a' a, hc 1 M j i a' a = h (M, false) j i a' a)
    (X : Word) (M : ℕ) (hM : M ∈ L) (hN : trW tr X M ∈ L) (fn : FoldNatural dim tr β q h hc X M 1) :
    IsNaturalMap dim q h (X ++ [(M, false)]) ((trW tr X M, false) :: X) (transportFold dim tr β X M) := by
  intro i j hi hj y' x vy' vx
  obtain ⟨n', x'', rfl⟩ : ∃ n r, y' = n :: r := by
    cases vy' with
    | cons _ _ => exact ⟨_, _, rfl⟩
  obtain ⟨hn', vx''⟩ := List.forall₂_cons.mp vy'
  obtain ⟨x2, w, rfl, vx2, vw⟩ : ∃ x2 w, x = x2 ++ w ∧ Valid dim X x2 ∧ Valid dim [(M, false)] w :=
    ⟨x.take X.length, x.drop X.length, by simp, valid_take_of_append vx, valid_drop_of_append vx⟩
  obtain ⟨a, rfl, ha⟩ : ∃ a, w = [a] ∧ a < dim M := by
    rcases vw with _ | ⟨ha, rest⟩
    cases rest
    exact ⟨_, rfl, ha⟩
  have e := fn i j hi hj n' x'' hn' vx'' x2 a vx2 ha
  change ∑ n0 : Fin (dim (trW tr X M)), sumOver dim X (fun x0 =>
      (∑ k : Fin q, h (trW tr X M, false) k.val i n' n0.val * wordBlock q h X j k.val x'' x0) *
        transportFold dim tr β X M (n0.val :: x0) (x2 ++ [a])) = _
  simp only [← hc1 _ hN] at e ⊢
  rw [e, sumOver_append_words]
  refine sumOver_congr dim X fun x0 vx0 => ?_
  simp only [sumOver]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [wordBlock_append q h _ j _ _ X i _ _ hi (valid_length vx0) (valid_length vx2)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wordBlock_single, hc1 M hM]
  simp [hj]

/-- **The transport label is natural through a word based at the source one** (Lemma 14.13, the field
`transportNatural`): for a magic array of blocks on the letters with the mates on the dual letters, the
letter transports natural with the blocks `hc p` of the currents read at `p → p` (`hc 1` the table blocks),
the label read on `transportWord X M N` is a natural state. -/
theorem isNaturalState_transportLabelEntry [StarRing K] (letters : List ℕ) (magic : MagicBlocks dim letters q h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    (step : StepNatural dim tr β q h hc path {x | x ∈ letters})
    (closed : ∀ y M, M ∈ letters → tr y M ∈ letters)
    (hc1 : ∀ M ∈ letters, ∀ j i a' a, hc 1 M j i a' a = h (M, false) j i a' a)
    (X : Word) (M : ℕ) (hX : ∀ a ∈ X, a.1 ∈ letters) (hM : M ∈ letters) (based : PathChain path 1 X) :
    IsNaturalState dim q h (transportWord X M (trW tr X M))
      (transportLabelEntry dim tr β (transportWord X M (trW tr X M))) := by
  have hN : trW tr X M ∈ letters := trW_mem tr {x | x ∈ letters} closed X M hM
  have fn := foldNatural dim tr β q h hc path {x | x ∈ letters} step closed X 1 M hX hM based
  have nat := isNaturalMap_transportFold dim tr β q h hc {x | x ∈ letters} hc1 X M hM hN fn
  have st := isNaturalState_bend magic mate (X ++ [(M, false)]) ((trW tr X M, false) :: X)
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hX a ha
      · simp only [List.mem_singleton] at ha; subst ha; exact hM)
    (fun a ha => by
      rcases List.mem_cons.mp ha with ha | ha
      · subst ha; exact hN
      · exact hX a ha)
    (transportFold dim tr β X M) nat
  have w : transportWord X M (trW tr X M) = X ++ [(M, false)] ++ WordNode.dualWord ((trW tr X M, false) :: X) := by
    simp [transportWord, dualWord_cons]
  rw [w]
  have ent : transportLabelEntry dim tr β (X ++ [(M, false)] ++ WordNode.dualWord ((trW tr X M, false) :: X)) =
      bendState (X ++ [(M, false)]) (transportFold dim tr β X M) := by
    funext idx
    rw [← w, transportLabelEntry_word]
  rw [ent]
  exact st

end TransportLabel

end SymPlGH.Record.Direct

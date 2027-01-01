module

public import SymPlGH.Evaluation.Odd.Record.BlockTransport
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTransport
public import SymPlGH.Evaluation.Odd.Overlap.SignComplex

/-!
# Inserting a block in a product of block spinors

Theorem 15.20 (the density of a tree state with a state inserted in a gap is
the product of the densities, the blocks ordered by their positions with the Koszul sign),
Lemma 13.27.

* `blkProd_insert`: a product of block coordinates on `a c` with a block put on the positions of `b`
  in the gap is the product on `a b c`, with the Koszul sign of carrying `b` past `c`.
* `insertSpinor_nats`, `spinPar_eq`: the spinor with `ξ` put in the gap, in coordinates.
* `transportSpinor_nats`: the passage unitaries on a prefix are the matrices at its positions.
* `spinorDensity_phase`: a spinor and its multiple by a unit have the same density.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

/-- The complex sign of a sum in `ZMod 2` is the product of the signs. -/
alias sgnC_add := SymPlGH.Evaluation.Odd.Record.sgn_add

/-- The Koszul exponent of a concatenation: the two exponents and the pairs across. -/
theorem invSum_append_cross (par : ℕ → ZMod 2) : ∀ o₁ o₂ : List ℕ,
    invSum par (o₁ ++ o₂) = invSum par o₁ + invSum par o₂ +
      (o₁.map fun x => (o₂.map fun y => if y < x then par x * par y else 0).sum).sum
  | [], o₂ => by simp [invSum_nil]
  | x :: o₁, o₂ => by
    rw [List.cons_append, invSum_cons, invSum_cons, invSum_append_cross par o₁ o₂, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons]
    ring

/-- The inversion sum of an increasing range of positions is zero. -/
theorem invSum_range' (par : ℕ → ZMod 2) : ∀ L m : ℕ, invSum par (List.range' L m) = 0
  | _, 0 => invSum_nil par
  | L, m + 1 => by
    rw [List.range'_succ, invSum_cons, invSum_range' par (L + 1) m]
    have : ((List.range' (L + 1) m).map fun y => if y < L then par L * par y else 0) =
        (List.range' (L + 1) m).map fun _ => (0 : ZMod 2) := by
      refine List.map_congr_left fun y hy => ?_
      have := (List.mem_range'_1.mp hy).1
      simp [show ¬ y < L by omega]
    rw [this]
    simp

/-- The Koszul exponent of an order moved by an increasing map. -/
theorem invSum_map_mono (par : ℕ → ZMod 2) (f : ℕ → ℕ) (hf : ∀ a b, f a < f b ↔ a < b) :
    ∀ o : List ℕ, invSum par (o.map f) = invSum (fun q => par (f q)) o
  | [] => by simp [invSum_nil]
  | x :: o => by
    rw [List.map_cons, invSum_cons, invSum_cons, invSum_map_mono par f hf o, List.map_map]
    congr 1
    congr 1
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply, hf]

/-- The move of the positions at and after the gap `L` by `m`. -/
def gapMove (L m : ℕ) (q : ℕ) : ℕ := if L ≤ q then q + m else q

/-- Moving positions past a gap preserves and reflects the strict order. -/
theorem gapMove_lt_iff (L m a b : ℕ) : gapMove L m a < gapMove L m b ↔ a < b := by
  unfold gapMove
  split_ifs <;> omega

/-- Reading `a ++ b ++ c` at a position moved past the gap of length `|b|` reads `a ++ c` at the original position. -/
theorem getD_gapMove (a b c : List ℕ) (q : ℕ) :
    (a ++ b ++ c).getD (gapMove a.length b.length q) 0 = (a ++ c).getD q 0 := by
  unfold gapMove
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    congr 2
    omega
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

/-- For a permutation `o` of `0, …, L + R - 1`, summing `g` over the entries of `o` at least `L` equals summing `g (L
+ i)` for `i < R`. -/
theorem sum_perm_range_ge {M : Type} [AddCommMonoid M] (o : List ℕ) (L R : ℕ)
    (ho : o.Perm (List.range (L + R))) (g : ℕ → M) :
    (o.map fun x => if L ≤ x then g x else 0).sum = ((List.range R).map fun i => g (L + i)).sum := by
  rw [(ho.map _).sum_eq, List.range_eq_range', ← List.range'_append_1 (s := 0) (m := L) (n := R),
    List.map_append, List.sum_append, Nat.zero_add]
  have h1 : ((List.range' 0 L).map fun x => if L ≤ x then g x else 0).sum = 0 := by
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have := (List.mem_range'_1.mp hx).2
    simp [show ¬ L ≤ x by omega]
  rw [h1, zero_add, List.range_eq_range', List.range'_eq_map_range, List.range'_eq_map_range, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp

/-- **A block put in the gap**: the product of the blocks `bl` (positions those of `a c`) moved past
the gap, followed by the block `H` on the positions of `b`, at `a b c`, is the product of `bl` at
`a c` times `H b`, with the Koszul sign of `b` past `c`. -/
theorem blkProd_insert (Pmid Pnew : ℕ → ℕ → ZMod 2) (bl : List ((List ℕ → ℂ) × List ℕ))
    (H : List ℕ → ℂ) (a b c : List ℕ)
    (hperm : (bl.flatMap Prod.snd).Perm (List.range (a.length + c.length)))
    (hP1 : ∀ q, q < a.length → ∀ i, Pnew q i = Pmid q i)
    (hP2 : ∀ q, a.length ≤ q → ∀ i, Pnew (q + b.length) i = Pmid q i) :
    blkProd Pnew (bl.map (fun B => (B.1, B.2.map (gapMove a.length b.length))) ++
        [(H, List.range' a.length b.length)]) (a ++ b ++ c) =
      sgn ℂ (((List.range b.length).map fun i => Pnew (a.length + i) (b.getD i 0)).sum *
          ((List.range c.length).map fun i => Pmid (a.length + i) (c.getD i 0)).sum) *
        (blkProd Pmid bl (a ++ c) * H b) := by
  set mv := gapMove a.length b.length
  have hlt : ∀ q ∈ bl.flatMap Prod.snd, q < a.length + c.length := fun q hq =>
    List.mem_range.mp (hperm.subset hq)
  have hord : (bl.map (fun B => (B.1, B.2.map mv)) ++ [(H, List.range' a.length b.length)]).flatMap Prod.snd =
      (bl.flatMap Prod.snd).map mv ++ List.range' a.length b.length := by
    simp [List.flatMap_map, List.map_flatMap]
  have hpar : ∀ q ∈ bl.flatMap Prod.snd, Pnew (mv q) ((a ++ b ++ c).getD (mv q) 0) =
      Pmid q ((a ++ c).getD q 0) := by
    intro q hq
    rw [getD_gapMove a b c q]
    simp only [mv, gapMove]
    split_ifs with h
    · exact hP2 q h _
    · exact hP1 q (by omega) _
  have hcross : (((bl.flatMap Prod.snd).map mv).map fun x => ((List.range' a.length b.length).map fun y =>
      if y < x then Pnew x ((a ++ b ++ c).getD x 0) * Pnew y ((a ++ b ++ c).getD y 0) else 0).sum).sum =
      ((List.range b.length).map fun i => Pnew (a.length + i) (b.getD i 0)).sum *
        ((List.range c.length).map fun i => Pmid (a.length + i) (c.getD i 0)).sum := by
    rw [List.map_map]
    have hy : ∀ y ∈ List.range' a.length b.length, (a ++ b ++ c).getD y 0 = b.getD (y - a.length) 0 := by
      intro y hy
      have := List.mem_range'_1.mp hy
      simp only [List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    have hinner : ∀ x ∈ bl.flatMap Prod.snd, ((List.range' a.length b.length).map fun y =>
        if y < mv x then Pnew (mv x) ((a ++ b ++ c).getD (mv x) 0) * Pnew y ((a ++ b ++ c).getD y 0)
          else 0).sum =
        if a.length ≤ x then Pmid x ((a ++ c).getD x 0) *
          ((List.range b.length).map fun i => Pnew (a.length + i) (b.getD i 0)).sum else 0 := by
      intro x hx
      rw [hpar x hx]
      by_cases h : a.length ≤ x
      · simp only [h, ↓reduceIte]
        rw [List.range'_eq_map_range, List.map_map, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.mp hi
        have hlt' : a.length + i < mv x := by simp only [mv, gapMove, h, ↓reduceIte]; omega
        simp only [Function.comp_apply, hlt', ↓reduceIte]
        rw [hy _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]
      · simp only [h, ↓reduceIte]
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hz
        have := (List.mem_range'_1.mp hy').1
        simp [mv, gapMove, h, show ¬ y < x by omega]
    simp only [Function.comp_def]
    rw [List.map_congr_left (fun x hx => hinner x hx), sum_perm_range_ge _ _ _ hperm
      (fun x => Pmid x ((a ++ c).getD x 0) * ((List.range b.length).map fun i =>
        Pnew (a.length + i) (b.getD i 0)).sum), List.sum_map_mul_right, mul_comm]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  unfold blkProd
  rw [hord, invSum_append_cross, invSum_map_mono _ mv (gapMove_lt_iff _ _), invSum_range',
    invSum_congr _ hpar, hcross, add_zero, sgnC_add, List.map_append, List.prod_append, List.map_map]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hprod : ∀ B ∈ bl, B.1 (B.2.map fun q => (a ++ b ++ c).getD (mv q) 0) =
      B.1 (B.2.map fun q => (a ++ c).getD q 0) := by
    intro B _
    exact congrArg B.1 (List.map_congr_left fun q _ => getD_gapMove a b c q)
  have hH : (List.range' a.length b.length).map (fun q => (a ++ b ++ c).getD q 0) = b := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range', List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by simp at h1; omega)]
    simp [List.getElem?_eq_getElem h2]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left hprod, hH]
  ring

namespace VerificationData

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The matrix of a passage unitary, as a function of indices, zero outside the spin ranges. -/
def wExt {g : R.Perms} (W : (p : Fin V.pieces) → Matrix (Fin (V.spin (V.pieceTw g p))) (Fin (V.spin p)) ℂ)
    (p : Fin V.pieces) (i j : ℕ) : ℂ :=
  if h : i < V.spin (V.pieceTw g p) then if h' : j < V.spin p then W p ⟨i, h⟩ ⟨j, h'⟩ else 0 else 0

end VerificationData

end SymPlGH.Evaluation.Odd.Record

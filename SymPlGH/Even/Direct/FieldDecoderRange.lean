module

public import SymPlGH.Even.Direct.RecipeRanges
public import SymPlGH.Even.Direct.ActualMaps
public import SymPlGH.Even.Direct.Table.TableDualChain

/-!
# A decoder placed on the ranges is actual at its table type

See Section 14. The input of a map placed on the ranges bends to the left of its output, by the cup of the dual
input word (`RangeMap.bendInputLeft`). A state placed on the ranges whose coordinate matrix is the coupon of a label at
a type is actual at that type (`RangeMap.actualAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
  {current : ℕ → List R.PortCurrent}

/-- **The input of a map placed on the ranges bends to the left of its output** (Theorem 14.1): a map `U → V` gives a
state of `U^v V`, the assignment of `U^v` read reversed. -/
theorem RangeMap.bendInputLeft {dim : ℕ → ℕ} {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n)
    (iso : ∀ n ∈ letters, ∀ a b, a < dim n → b < dim n →
      ∑ c : Fin (fine n).length → (Fin q ⊕ Fin q), star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) =
        if a = b then 1 else 0)
    {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ letters) (hV : ∀ a ∈ V, a.1 ∈ letters) {M : List ℕ → List ℕ → K'}
    (h : RangeMap R ι fine embed current dim U V M) :
    RangeMap R ι fine embed current dim [] (WordNode.dualWord U ++ V)
      (fun o _ => M (o.drop U.length) ((o.take U.length).reverse)) := by
  have hUv : ∀ a ∈ WordNode.dualWord U, a.1 ∈ letters := fun a ha => by
    obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
    exact e ▸ hU b hb
  have lenUv : (WordNode.dualWord U).length = U.length := by simp [WordNode.dualWord]
  have Cp := RangeMap.cup empty currentLength projection (WordNode.dualWord U) hUv
  rw [dualWord_dualWord] at Cp
  have Par := RangeMap.parallel currentLength hUv hUv hU hV
    (RangeMap.projector empty currentLength projection _ hUv) h
  have S := RangeMap.series iso (fun a ha => by
    rcases List.mem_append.mp ha with h' | h'
    exacts [hUv a h', hU a h']) Cp Par
  refine S.congr_valid fun o i vo vi => ?_
  have hi : i = [] := by cases vi; rfl
  subst hi
  obtain ⟨a, b, rfl, va, vb⟩ : ∃ a b, o = a ++ b ∧ Valid dim (WordNode.dualWord U) a ∧ Valid dim V b :=
    ⟨o.take (WordNode.dualWord U).length, o.drop (WordNode.dualWord U).length, (List.take_append_drop _ _).symm,
      vo.take_append, vo.drop_append⟩
  have la : a.length = U.length := by rw [← lenUv]; exact va.length_eq.symm
  simp only [List.take_left' la, List.drop_left' la, lenUv]
  rw [sumOver_append_word]
  refine (sumOver_congr _ _ fun x vx => ?_).trans (MagicBlocks.sumOver_delta dim _ a va (fun x => M b x.reverse))
  have lx : x.length = U.length := by rw [← lenUv]; exact vx.length_eq.symm
  have vxr : Valid dim U x.reverse := (valid_dualWord_iff U x).mp vx
  simp only [List.take_left' lx, List.drop_left' lx, true_and]
  rw [← MagicBlocks.sumOver_delta dim U x.reverse vxr (fun x' => (if a = x then (1 : K') else 0) * M b x')]
  refine sumOver_congr _ _ fun x' _ => ?_
  by_cases e : x' = x.reverse
  · subst e; simp
  · have e' : ¬ x.reverse = x' := fun h => e h.symm
    simp [e, e']

/-- The compression of the physical kernel of a coordinate matrix is the matrix, the coordinates being orthonormal. -/
theorem compress_rangeKernel {dim : ℕ → ℕ} {letters : List ℕ}
    (iso : ∀ n ∈ letters, ∀ a b, a < dim n → b < dim n →
      ∑ c : Fin (fine n).length → (Fin q ⊕ Fin q), star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) =
        if a = b then 1 else 0)
    {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ letters) (hV : ∀ a ∈ V, a.1 ∈ letters) (M : List ℕ → List ℕ → K')
    (o i : List ℕ) (vo : Valid dim V o) (vi : Valid dim U i) :
    ∑ y : Fin (wordFine fine V).length → (Fin q ⊕ Fin q), ∑ x : Fin (wordFine fine U).length → (Fin q ⊕ Fin q),
      star (wordEmbed fine embed V o (List.ofFn y)) * rangeKernel fine embed dim U V M (List.ofFn y) (List.ofFn x) *
        wordEmbed fine embed U i (List.ofFn x) = M o i := by
  have isoV := wordEmbed_isometry iso V hV
  have isoU := wordEmbed_isometry iso U hU
  unfold rangeKernel
  simp only [const_mul_sumOver_distrib, sumOver_mul_const_distrib]
  calc
    _ = sumOver dim V fun o' => sumOver dim U fun i' =>
          (∑ y : Fin (wordFine fine V).length → (Fin q ⊕ Fin q),
            star (wordEmbed fine embed V o (List.ofFn y)) * wordEmbed fine embed V o' (List.ofFn y)) * M o' i' *
          (∑ x : Fin (wordFine fine U).length → (Fin q ⊕ Fin q),
            star (wordEmbed fine embed U i' (List.ofFn x)) * wordEmbed fine embed U i (List.ofFn x)) := by
      simp only [← sumOver_finset_sum]
      refine sumOver_congr _ _ fun o' _ => sumOver_congr _ _ fun i' _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = M o i := by
      refine (sumOver_congr _ _ fun o' vo' => sumOver_congr _ _ fun i' vi' => by
        rw [isoV o o' vo vo', isoU i' i vi' vi]).trans ?_
      have inner : ∀ o' : List ℕ, (sumOver dim U fun i' =>
          (if o = o' then (1 : K') else 0) * M o' i' * (if i' = i then 1 else 0)) =
          (if o = o' then 1 else 0) * M o' i := fun o' => by
        rw [← MagicBlocks.sumOver_delta dim U i vi (fun i' => (if o = o' then (1 : K') else 0) * M o' i')]
        refine sumOver_congr _ _ fun i' _ => ?_
        by_cases e2 : i = i'
        · subst e2; simp
        · have e2' : ¬ i' = i := fun h => e2 h.symm
          simp [e2, e2']
      rw [sumOver_congr _ _ fun o' _ => inner o']
      exact MagicBlocks.sumOver_delta dim V o vo (fun o' => M o' i)

/-- **A coupon placed on the ranges is actual at its type** (Theorem 14.1): in the coordinates of the table with the
strands, a map placed on the ranges whose coordinate matrix is the coupon of a label at a type makes the label actual
there. -/
theorem RangeMap.actualAt {T : ReplayTable K'} {letters : List ℕ}
    (iso : ∀ n ∈ letters, ∀ a b, a < T.alphabet.dim n → b < T.alphabet.dim n →
      ∑ c : Fin (tableRailFine T.L fine n).length → (Fin q ⊕ Fin q),
        star (tableRailEmbed T.L embed n a (List.ofFn c)) * tableRailEmbed T.L embed n b (List.ofFn c) =
          if a = b then 1 else 0)
    {l : ℕ} {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ letters) (hV : ∀ a ∈ V, a.1 ∈ letters) {M : List ℕ → List ℕ → K'}
    (h : RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim U V M)
    (hM : ∀ o i, Valid T.alphabet.dim V o → Valid T.alphabet.dim U i → T.alphabet.coupon l U V o i = M o i) :
    T.ActualAt R ι fine embed current l (U, V) := by
  obtain ⟨G, c, hc, hG⟩ := h
  refine ⟨G, c⁻¹, inv_ne_zero hc, fun o i vo vi => ?_⟩
  rw [hM o i vo vi]
  unfold compress
  simp only [hG]
  rw [← compress_rangeKernel iso hU hV M o i vo vi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

end SymPlGH.Record.Direct

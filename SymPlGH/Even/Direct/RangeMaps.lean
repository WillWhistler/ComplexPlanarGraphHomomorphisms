module

public import SymPlGH.Even.Direct.PlacedMaps
public import SymPlGH.Even.Direct.BentCoupons
public import SymPlGH.Even.Direct.Network
public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.IslandSwap
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# Placed maps between the ranges of words of letters

Section 14 (every generator is realised at a fixed boundary by retaining
the range projections). A map `M` between the coordinates of two words of letters `U`, `V` is **placed on the
ranges** when the physical map `Σ_(o, i) E^V_o M(o, i) conj(E^U_i)` (`E` the coordinates of the words) is a placed
map between their physical words (`RangeMap`). On the ranges, placed maps compose by the product of their coordinate
matrices (`RangeMap.series`, from the orthonormality of the coordinates of the middle word) and in parallel by the
product of the two matrices on the two parts (`RangeMap.parallel`). A placed map read between two range projections is
placed on the ranges with its compression (`RangeMap.sandwich`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K')
  (current : ℕ → List R.PortCurrent) (dim : ℕ → ℕ)

local notation "Colour" => Fin q ⊕ Fin q

/-- The physical kernel of a map between the coordinates of two words: `Σ_(o, i) E^V_o(Y) M(o, i) conj(E^U_i(Z))`. -/
def rangeKernel (U V : Word) (M : List ℕ → List ℕ → K') (Y Z : List Colour) : K' :=
  sumOver dim V fun o => sumOver dim U fun i =>
    wordEmbed fine embed V o Y * M o i * star (wordEmbed fine embed U i Z)

/-- **A map placed on the ranges of two words of letters** (Theorem 14.1). -/
def RangeMap (U V : Word) (M : List ℕ → List ℕ → K') : Prop :=
  PlacedMap R ι (wordFine fine U) (wordFine fine V) (wordCurrent R current U) (wordCurrent R current V)
    (rangeKernel fine embed dim U V M)

section Sums

variable {M' : Type} [CommRing M'] (d : ℕ → ℕ)

/-- Multiplying a sum over assignments by a constant distributes. -/
theorem sumOver_mul_const_distrib (U : Word) (f : List ℕ → M') (c : M') :
    sumOver d U f * c = sumOver d U fun a => f a * c :=
  (sumOver_mul_right U f c).symm

/-- A constant times a sum over assignments distributes. -/
theorem const_mul_sumOver_distrib (U : Word) (f : List ℕ → M') (c : M') :
    c * sumOver d U f = sumOver d U fun a => c * f a :=
  (sumOver_mul_left d U c f).symm

/-- A product of two sums over assignments is a double sum. -/
theorem sumOver_mul_sumOver (U V : Word) (f g : List ℕ → M') :
    sumOver d U f * sumOver d V g = sumOver d U fun a => sumOver d V fun b => f a * g b := by
  rw [sumOver_mul_const_distrib]
  exact sumOver_congr _ _ fun a _ => const_mul_sumOver_distrib _ _ _ _

end Sums

variable {R ι fine embed current dim}

/-- **Maps placed on the ranges compose in series** (Theorem 14.1): the coordinate matrices multiply, the coordinates of
the middle word being orthonormal. -/
theorem RangeMap.series {letters : List ℕ}
    (iso : ∀ n ∈ letters, ∀ a b, a < dim n → b < dim n → ∑ c : Fin (fine n).length → Colour,
      star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) = if a = b then 1 else 0)
    {U V W : Word} (hV : ∀ a ∈ V, a.1 ∈ letters) {M N : List ℕ → List ℕ → K'}
    (hM : RangeMap R ι fine embed current dim U V M) (hN : RangeMap R ι fine embed current dim V W N) :
    RangeMap R ι fine embed current dim U W (fun o i => sumOver dim V fun m => N o m * M m i) := by
  refine (PlacedMap.series hM hN).congr fun Y Z _ _ => ?_
  have hiso := wordEmbed_isometry iso V hV
  unfold rangeKernel
  calc
    _ = ∑ m : Fin (wordFine fine V).length → Colour, sumOver dim W fun o => sumOver dim V fun b => sumOver dim V fun c =>
          sumOver dim U fun i => wordEmbed fine embed W o Y * N o b * M c i * star (wordEmbed fine embed U i Z) *
            (star (wordEmbed fine embed V b (List.ofFn m)) * wordEmbed fine embed V c (List.ofFn m)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sumOver_mul_sumOver]
      refine sumOver_congr _ _ fun o _ => ?_
      rw [sumOver_congr _ _ fun c _ => sumOver_mul_sumOver _ _ _ _ _, sumOver_comm]
      refine sumOver_congr _ _ fun b _ => sumOver_congr _ _ fun c _ => sumOver_congr _ _ fun i _ => ?_
      ring
    _ = sumOver dim W fun o => sumOver dim V fun b => sumOver dim V fun c =>
          sumOver dim U fun i => wordEmbed fine embed W o Y * N o b * M c i * star (wordEmbed fine embed U i Z) *
            (if b = c then 1 else 0) := by
      rw [← sumOver_finset_sum]
      refine sumOver_congr _ _ fun o _ => ?_
      rw [← sumOver_finset_sum]
      refine sumOver_congr _ _ fun b vb => ?_
      rw [← sumOver_finset_sum]
      refine sumOver_congr _ _ fun c vc => ?_
      rw [← sumOver_finset_sum]
      refine sumOver_congr _ _ fun i _ => ?_
      rw [← Finset.mul_sum, hiso b c vb vc]
    _ = sumOver dim W fun o => sumOver dim V fun b => sumOver dim U fun i =>
          wordEmbed fine embed W o Y * N o b * M b i * star (wordEmbed fine embed U i Z) := by
      refine sumOver_congr _ _ fun o _ => sumOver_congr _ _ fun b vb => ?_
      rw [sumOver_comm]
      refine sumOver_congr _ _ fun i _ => ?_
      rw [← MagicBlocks.sumOver_delta dim V b vb (fun c => wordEmbed fine embed W o Y * N o b * M c i *
        star (wordEmbed fine embed U i Z))]
      exact sumOver_congr _ _ fun c _ => mul_comm _ _
    _ = _ := by
      refine sumOver_congr _ _ fun o _ => ?_
      rw [sumOver_comm]
      refine sumOver_congr _ _ fun i _ => ?_
      simp only [sumOver_mul_const_distrib, const_mul_sumOver_distrib]
      exact sumOver_congr _ _ fun b _ => by ring

/-- The current word has the length of the fine word, for words of known letters. -/
theorem wordCurrent_length {letters : List ℕ} (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length) :
    ∀ U : Word, (∀ a ∈ U, a.1 ∈ letters) → (wordCurrent R current U).length = (wordFine fine U).length
  | [], _ => rfl
  | a :: U, h => by
      have ha := currentLength a.1 (h a List.mem_cons_self)
      have rest := wordCurrent_length currentLength U fun b hb => h b (List.mem_cons_of_mem a hb)
      simp only [wordCurrent, wordFine, List.flatMap_cons, List.length_append] at rest ⊢
      rw [rest]
      congr 1
      rcases a with ⟨n, o⟩
      cases o <;> simp [orCurrent, orFine, ha]

/-- **Maps placed on the ranges compose in parallel** (Theorem 14.1): on concatenated words the coordinate matrix is the
product of the two matrices on the two parts. -/
theorem RangeMap.parallel {letters : List ℕ} (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    {U V U' V' : Word} (hU : ∀ a ∈ U, a.1 ∈ letters) (hV : ∀ a ∈ V, a.1 ∈ letters) (hU' : ∀ a ∈ U', a.1 ∈ letters)
    (hV' : ∀ a ∈ V', a.1 ∈ letters) {M M' : List ℕ → List ℕ → K'}
    (hM : RangeMap R ι fine embed current dim U V M) (hM' : RangeMap R ι fine embed current dim U' V' M') :
    RangeMap R ι fine embed current dim (U ++ U') (V ++ V')
      (fun o i => M (o.take V.length) (i.take U.length) * M' (o.drop V.length) (i.drop U.length)) := by
  have h := PlacedMap.parallel hM hM' (wordCurrent_length currentLength U hU) (wordCurrent_length currentLength V hV)
    (wordCurrent_length currentLength U' hU') (wordCurrent_length currentLength V' hV')
  unfold RangeMap
  rw [wordFine_append, wordFine_append, wordCurrent_append, wordCurrent_append]
  refine h.congr fun Y Z hY hZ => ?_
  simp only [List.length_append] at hY hZ
  unfold rangeKernel
  symm
  rw [sumOver_append_word, sumOver_mul_sumOver]
  refine sumOver_congr _ _ fun o vo => ?_
  have eY : ∀ o o', Valid dim V o → wordEmbed fine embed (V ++ V') (o ++ o') Y =
      wordEmbed fine embed V o (Y.take (wordFine fine V).length) *
        wordEmbed fine embed V' o' (Y.drop (wordFine fine V).length) := by
    intro o o' vo
    conv_lhs => rw [← List.take_append_drop (wordFine fine V).length Y]
    exact wordEmbed_append_length V V' o o' _ _ vo.length_eq.symm (by simp [hY])
  have eZ : ∀ i i', Valid dim U i → wordEmbed fine embed (U ++ U') (i ++ i') Z =
      wordEmbed fine embed U i (Z.take (wordFine fine U).length) *
        wordEmbed fine embed U' i' (Z.drop (wordFine fine U).length) := by
    intro i i' vi
    conv_lhs => rw [← List.take_append_drop (wordFine fine U).length Z]
    exact wordEmbed_append_length U U' i i' _ _ vi.length_eq.symm (by simp [hZ])
  refine sumOver_congr _ _ fun o' _ => ?_
  rw [sumOver_append_word, sumOver_mul_sumOver]
  refine sumOver_congr _ _ fun i vi => sumOver_congr _ _ fun i' _ => ?_
  rw [eY o o' vo, eZ i i' vi]
  dsimp only
  rw [List.take_left' vo.length_eq.symm, List.drop_left' vo.length_eq.symm,
    List.take_left' vi.length_eq.symm, List.drop_left' vi.length_eq.symm, star_mul']
  ring

variable (fine embed) in
/-- The compression of a map between physical words by the coordinates of two words of letters. -/
def compressMap (U V : Word) (F : List Colour → List Colour → K') (o i : List ℕ) : K' :=
  ∑ y : Fin (wordFine fine V).length → Colour, ∑ z : Fin (wordFine fine U).length → Colour,
    star (wordEmbed fine embed V o (List.ofFn y)) * F (List.ofFn y) (List.ofFn z) * wordEmbed fine embed U i (List.ofFn z)

/-- The range kernel of the identity at `Y` and `Z` is the sum, over the assignments `o` of `U`, of
    the word embedding at `Y` times the conjugate word embedding at `Z`. -/
theorem rangeKernel_delta (U : Word) (Y Z : List Colour) :
    rangeKernel fine embed dim U U (fun o i => if o = i then 1 else 0) Y Z =
      sumOver dim U fun o => wordEmbed fine embed U o Y * star (wordEmbed fine embed U o Z) := by
  unfold rangeKernel
  refine sumOver_congr _ _ fun o vo => ?_
  rw [← MagicBlocks.sumOver_delta dim U o vo (fun i => wordEmbed fine embed U o Y * star (wordEmbed fine embed U i Z))]
  exact sumOver_congr _ _ fun i _ => by split_ifs <;> simp_all

/-- **A placed map between two range projections is placed on the ranges** (Theorem 14.1), with its compression by the
coordinates of the two words. -/
theorem RangeMap.sandwich {U V : Word} {F : List Colour → List Colour → K'}
    (hF : PlacedMap R ι (wordFine fine U) (wordFine fine V) (wordCurrent R current U) (wordCurrent R current V) F)
    (hU : RangeMap R ι fine embed current dim U U (fun o i => if o = i then 1 else 0))
    (hV : RangeMap R ι fine embed current dim V V (fun o i => if o = i then 1 else 0)) :
    RangeMap R ι fine embed current dim U V (compressMap fine embed U V F) := by
  refine (PlacedMap.series (PlacedMap.series hU hF) hV).congr fun Y Z _ _ => ?_
  simp only [rangeKernel_delta]
  unfold rangeKernel compressMap
  simp only [Finset.mul_sum, Finset.sum_mul, sumOver_mul_const_distrib, const_mul_sumOver_distrib, ← sumOver_finset_sum]
  rw [sumOver_comm]
  exact sumOver_congr _ _ fun o _ => sumOver_congr _ _ fun i _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The range projection of a word of letters is placed on its range** with the identity matrix (Theorem 14.1). -/
theorem RangeMap.projector {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n)
    (W : Word) (old : ∀ a ∈ W, a.1 ∈ letters) :
    RangeMap R ι fine embed current dim W W (fun o i => if o = i then 1 else 0) := by
  obtain ⟨c, hc, G, hG⟩ := (placedWordProjector empty currentLength projection W old).exact
  exact ⟨G, c, hc, fun y z => by rw [hG, rangeKernel_delta]; rfl⟩

/-- A map placed on the ranges is placed with every matrix agreeing with it at the valid assignments. -/
theorem RangeMap.congr_valid {U V : Word} {M M' : List ℕ → List ℕ → K'} (h : RangeMap R ι fine embed current dim U V M)
    (e : ∀ o i, Valid dim V o → Valid dim U i → M o i = M' o i) : RangeMap R ι fine embed current dim U V M' :=
  PlacedMap.congr h fun Y Z _ _ => sumOver_congr _ _ fun o vo => sumOver_congr _ _ fun i vi => by rw [e o i vo vi]

/-- A nonzero multiple of a map placed on the ranges is placed on the ranges. -/
theorem RangeMap.smul {U V : Word} {M : List ℕ → List ℕ → K'} (h : RangeMap R ι fine embed current dim U V M)
    {a : K'} (ha : a ≠ 0) : RangeMap R ι fine embed current dim U V (fun o i => a * M o i) := by
  obtain ⟨G, c, hc, hG⟩ := h
  refine ⟨G, c / a, div_ne_zero hc ha, fun y z => ?_⟩
  rw [hG]
  unfold rangeKernel
  simp only [const_mul_sumOver_distrib]
  field_simp

/-- **The compression of a placed operator between two words of letters is placed on their ranges** (Theorem 14.1):
the operator read between the range projections. -/
theorem RangeMap.ofCompress {U V : Word}
    (G : MarkedRectangularOperator R (wordFine fine U).get (wordFine fine V).get
      (currentAt R (wordCurrent R current U)) (currentAt R (wordCurrent R current V)))
    (hU : RangeMap R ι fine embed current dim U U (fun o i => if o = i then 1 else 0))
    (hV : RangeMap R ι fine embed current dim V V (fun o i => if o = i then 1 else 0)) :
    RangeMap R ι fine embed current dim U V (compress ι fine embed U V G.table) :=
  (RangeMap.sandwich (PlacedMap.of_operator (ι := ι) G) hU hV).congr_valid fun o i _ _ => by
    unfold compressMap compress
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by rw [readTable_ofFn]

end SymPlGH.Record.Direct

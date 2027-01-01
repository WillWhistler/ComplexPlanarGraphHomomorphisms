module

public import SymPlGH.Paper.Section14LeafF8Strands
public import SymPlGH.Even.Direct.FieldDecoderColumn
public import SymPlGH.Even.Direct.Route.RouteDatumAt

/-!
# The readout of the constant weight of `F₈` at the half-degree one (Section 14)

For the Fourier matrix `F₈ = (ζ^{xy})` and the constant weight `f = 1` of the right side, Step 5 of the proof of
Lemma 14.13 with the exponents `a = 3`, `b = 1` gives for every right colour `y` the same matrix `V_y = T`, the
permutation matrix of `x ↦ 3x`; so the weight has one class.

* `requestedRows_F8`: the rows of the weight at the exponents `3, 1` are `T` at every colour.
* `stringLabel_one`: the carrier of the string of grade one is `W^{(3)}`, the label of power one from the source `3` to
  the source `1`; its mate, the dual carrier, runs from `1` to `3`.
* `columnPlaced_F8`: the readout at a colour `y` is the carrier read at `y` times `T` on the pins of the current: at
  `λ ⊗ X` it is `λ(y) tr(TᵀX)`.
* `routeDecoder_F8`: at the route, the decoder of the weight `f = 1` at the half-degree one reads the word
  `W^{(3)∨} · M̂_f` (the key of the dual carrier and the field current of a label of `Bank_L` whose carried chart
  contains the range of `T`), and its coupon at `λ ⊗ X` and the colour `y` is `λ(y) tr(TᵀX)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle Complex
open scoped Matrix

section Rows

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (fourier : ∀ x y : Fin 8, embed (P.block x y) = e (x.val * y.val))

include compatible fourier in
/-- **The matrices of the constant weight at the exponents `3, 1`** (Step 5 of the proof of Lemma 14.13): for the
weight `f = 1` the matrix `V_y` of every right colour `y` is `T`, the permutation matrix of `x ↦ 3x`. -/
theorem requestedRows_F8 {period : ℕ} (f : Fin 8 → P.field.K) (hf : ∀ k, embed (f k) = 1) (a b : Fin period)
    (ha : a.val = 3) (hb : b.val = 1) (y x z : Fin 8) :
    embed (rightRequestedRows conj f a b y (x, z)) = matT x z := by
  have hsum : ∑ k : Fin 8, e ((3 * (x.val : ZMod 8) - z.val) * (k.val : ZMod 8)) =
      if 3 * (x.val : ZMod 8) - z.val = 0 then 8 else 0 := by
    rw [← sum_e_mul]
    exact Fintype.sum_equiv (finCongr rfl) _ _
      (fun k => by rw [show ((k.val : ℕ) : ZMod 8) = k from ZMod.natCast_zmod_val (n := 8) k]; rfl)
  simp only [rightRequestedRows, fieldCurrentHost, fieldCurrent, fieldCycleTable, map_mul, map_sum, map_inv₀,
    map_natCast, Fintype.card_fin]
  have term : ∀ k : Fin 8, embed (f k) * (embed ((Matrix.of fun x y => P.block x y ^ a.val) x k) *
      embed (((Matrix.of fun x y => P.block x y ^ b.val).map conj) z k)) =
      e ((3 * (x.val : ZMod 8) - z.val) * (k.val : ZMod 8)) := by
    intro k
    simp only [Matrix.map_apply, Matrix.of_apply, map_pow, hf, compatible, fourier, ha, hb, e_pow,
      star_e, ← e_add, one_mul, pow_one]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => term k, hsum]
  simp only [Matrix.map_apply, Matrix.of_apply, map_pow, compatible, fourier, ha, hb, e_pow, star_e, pow_one]
  have hT : matT x z = if 3 * (x.val : ZMod 8) - z.val = 0 then 1 else 0 := by
    simp only [matT, c0]
    congr 1
    apply propext
    constructor
    · intro h
      rw [h, ← mul_assoc, show (3 : ZMod 8) * 3 = 1 by decide, one_mul, sub_self]
    · intro h
      have h' : (z.val : ZMod 8) = 3 * x.val := (sub_eq_zero.mp h).symm
      rw [h', ← mul_assoc, show (3 : ZMod 8) * 3 = 1 by decide, one_mul]
  rw [hT]
  split_ifs with h
  · have h' : (z.val : ZMod 8) = 3 * x.val := (sub_eq_zero.mp h).symm
    have hz : ((3 : ℕ) : ZMod 8) * -((x.val : ZMod 8) * y.val) + (z.val : ZMod 8) * y.val = 0 := by
      rw [h']; push_cast; ring
    rw [mul_assoc, ← e_add, hz, e_zero]
    norm_num
  · simp

end Rows

section Readout

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Decision.Even.Exist

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **The carrier of the string of grade one** is `W^{(3)}`: power one, from the source `3` to the source `1`; its mate
(the dual carrier) has the power `-1` and runs from the source `1` to the source `3`. -/
theorem stringLabel_one (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (hp : 3 < period) :
    (stringLabel C divides twoPower 1).power.val = 1 ∧ (stringLabel C divides twoPower 1).start.val.val = 3 ∧
      (stringLabel C divides twoPower 1).finish = nativeSourceOne C.large ∧
      (stringLabel C divides twoPower 1).mate.power.val = period - 1 ∧
      (stringLabel C divides twoPower 1).mate.start = nativeSourceOne C.large ∧
      (stringLabel C divides twoPower 1).mate.finish.val.val = 3 := by
  have h1 : (stringLabel C divides twoPower 1).power.val = 1 := by
    change 1 % period = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (stringLabel C divides twoPower 1).start.val.val = 3 := by
    change (2 * 1 + 1) % period = 3
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h1, h3, rfl, ?_, rfl, h3⟩
  rw [RightCarryLabel.mate_power, h1]
  exact Nat.mod_eq_of_lt (by omega)

variable (compatible : ∀ z, D.presentation.field.complexEmbedding (DR.control.conjugate z) =
    star (D.presentation.field.complexEmbedding z))
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

/-- The pins of the left current: a pair of left colours as a physical colouring of two pins. -/
abbrev leftPins (p : Fin 8 × Fin 8) : Fin 2 → Fin 8 ⊕ Fin 8 :=
  physicalChannelNumbering (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) p

/-- **The readout of the constant weight at a colour** (Section 14, "A leaf with two lists"): for rows equal to `T` at
every colour, the placed matrix of the column decoder at the carry `tag` and the colour `y`, read at a colouring of the
pin of the carrier and the two pins of the current, is the range projector of the carrier read at `y` (the value
`λ(y)` of the vector `λ` of the carrier wire) times the entry of `T` at the two pins (the value `tr(TᵀX)` at the matrix
unit `X` of the pins). -/
theorem columnPlaced_F8 (tag : RightCarryLabel period phasePeriod)
    (rows : Fin 8 → Fin 8 × Fin 8 → D.presentation.field.K)
    (hrows : ∀ y x z, D.presentation.field.complexEmbedding (rows y (x, z)) = matT x z)
    (y : Fin 8) (c : Fin (1 + 2) → Fin 8 ⊕ Fin 8) :
    D.presentation.field.complexEmbedding (columnPlaced DL C tag rows y c) =
      ((D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
          (C.coarse tag.power)).carryChart * (C.packetAt DL.control tag).val.cut.chartᴴ) y
          (fun i => c (Fin.castAdd 2 i)) *
        ∑ p : Fin 8 × Fin 8, if (fun i => c (Fin.natAdd 1 i)) = leftPins p then matT p.1 p.2 else 0 := by
  unfold columnPlaced
  rw [map_mul, carryProjector_read, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · exact hrows y p.1 p.2
  · exact map_zero _

open scoped Classical in
include compatible fourier in
/-- **The readout of the constant weight at the half-degree one, at the route** (Section 14, "A leaf with two lists";
Step 5 of the proof of Lemma 14.13 with `a = 3`, `b = 1`). At an entrance of the route of an `F₈` datum, let `m` be the
normalized state of the shore `R` of a weight `f` that is `1` at every colour, at the grade one (the half-degree one).
Then the decoder of `m` in the replay table of the route is the column decoder of a label `x` of `Bank_L` such that:
* its rows are `V_y = T` at every colour `y` (the weight has one class), with mass `8`;
* the carried atom chart of `x` contains the class range of the rows (the range of `T`);
* its input word is the dual carrier (the mate of the carrier `W^{(3)}` of the string of grade one, from the source `1`
  to the source `3`) followed by the field current of `x` on the path `3 → 1`;
* its coupon at an index `z` of the word and a colour `y` is the sum over the colourings of the pins of the placed
  matrix, read against the letters of the word, and the placed matrix at `y` is the carrier read at `y` times `T` on
  the pins of the current: `k_{f,y}(λ ⊗ X) = λ(y) tr(TᵀX)`. -/
theorem routeDecoder_F8 (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)] (hp : 3 < period) (m : NormalState D period true) (hm : m.1.2.val = 0)
    (hf : ∀ k, D.presentation.field.complexEmbedding (D.presentation.rightFields.get
      ⟨m.1.1.val, lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)⟩ k) = 1) :
    ∃ (x : DL.Label) (rows : Fin 8 → Fin 8 × Fin 8 → D.presentation.field.K) (mass : ℕ)
      (inst : Fintype (FieldReaderClass rows)) (chart : FieldReaderClassChart DR.control.conjugate rows mass)
      (positive : 0 < mass)
      (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
          (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
            fieldRangeInclusion D.presentation.field.complexEmbedding rows mass =
          fieldRangeInclusion D.presentation.field.complexEmbedding rows mass),
      stringLabel C X.divides X.twoPower (m.1.2.val + 1) = stringLabel C X.divides X.twoPower 1 ∧
      mass = 8 ∧ (∀ y u w, D.presentation.field.complexEmbedding (rows y (u, w)) = matT u w) ∧
      (letI := inst
       routeDD X true m = (routeLetters X).columnDatum (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate.power
        (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).start (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate.property
        ((routeLetters X).columnFieldLetter x _) chart positive contained) ∧
      (routeDD X true m).word =
        [(tableLetterIndex D DL DR (.inl (.inl (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate)), false),
          (tableLetterIndex D DL DR (fieldCurrentKey D DL DR false x (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).start),
            false)] ∧
      (∀ (z : List ℕ) (y : Fin 8), (routeDD X true m).entry (z ++ [y.val]) =
        ∑ c : Fin (1 + 2) → Fin 8 ⊕ Fin 8,
          (routeLetters X).ι (columnPlaced DL C (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate rows y c) *
            wordEmbed (routeLetters X).fine (routeLetters X).embed (routeDD X true m).word z.reverse (List.ofFn c)) ∧
      ∀ (y : Fin 8) (c : Fin (1 + 2) → Fin 8 ⊕ Fin 8),
        D.presentation.field.complexEmbedding
            (columnPlaced DL C (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate rows y c) =
          ((D.rightCarryChartForControl (half := (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate.power.val) DR.control
              C.positive C.hadamard C.fine (C.coarse (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate.power)).carryChart *
            (C.packetAt DL.control (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate).val.cut.chartᴴ) y
            (fun i => c (Fin.castAdd 2 i)) *
          ∑ p : Fin 8 × Fin 8, if (fun i => c (Fin.natAdd 1 i)) = leftPins p then matT p.1 p.2 else 0 := by
  obtain ⟨x, rows, mass, inst, chart, positive, contained, hrows, hmass, hdd⟩ := routeDD_shaped X m
  have hg : m.1.2.val + 1 = 1 := by omega
  have htag : stringLabel C X.divides X.twoPower (m.1.2.val + 1) = stringLabel C X.divides X.twoPower 1 := by
    rw [hg]
  obtain ⟨-, h3, -, -, -, -⟩ := stringLabel_one (C := C) X.divides X.twoPower hp
  have h3' : (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).start.val.val = 3 := by rw [htag]; exact h3
  have rowsT : ∀ y u w, D.presentation.field.complexEmbedding (rows y (u, w)) = matT u w := by
    intro y u w
    rw [hrows]
    exact requestedRows_F8 _ _ compatible fourier _ hf _ _ h3' rfl y u w
  refine ⟨x, rows, mass, inst, chart, positive, contained, htag, ?_, rowsT, hdd, ?_, ?_, ?_⟩
  · rw [hmass]
    have : ∀ k : Fin 8, D.presentation.rightFields.get
        ⟨m.1.1.val, lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)⟩ k ≠ 0 := fun k h => by
      have := hf k
      rw [h, map_zero] at this
      exact zero_ne_one this
    rw [Finset.filter_true_of_mem fun k _ => this k]
    rfl
  · rw [hdd]
    change [(tableLetterIndex D DL DR (.inl (.inl (columnCarry C.large _ _ _))), false),
      (tableLetterIndex D DL DR ((routeLetters X).columnFieldLetter x _).key, false)] = _
    rw [EvenTableLetters.columnFieldLetter_key]
    rfl
  · intro z y
    rw [hdd]
    exact (routeLetters X).placedDecoderEntry_read _ (1 + 2)
      (columnPlaced DL C (stringLabel C X.divides X.twoPower (m.1.2.val + 1)).mate rows) z y
  · intro y c
    exact columnPlaced_F8 _ rows rowsT y c

end Readout

end SymPlGH.Paper.LeafF8

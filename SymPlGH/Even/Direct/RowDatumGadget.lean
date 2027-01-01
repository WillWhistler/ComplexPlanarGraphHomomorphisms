module

public import SymPlGH.Even.Direct.RowDatum
public import SymPlGH.Even.Direct.Even.EvenFieldDecoderPlaced
public import SymPlGH.Even.Direct.ColumnReaderGadget

/-!
# The row decoder datum placed by a square gadget

See Theorem 14.1 and Lemmas 14.13 and 14.20. A letter `W` of power one is read at the colour `x` of
`A_L` by the square `H_(x c)^2` of the right colour
`c` of its port and vanishes on a left colour (`rowLetterPlaced_pin`): the reading `Λ = H^(∘2) J` composed with the
chart of the carry is `H^(∘2)` itself (`rowCarry_square`). So the placed matrix of a row decoder input is the product
of the squares of its letter ports times the placed field reading of its last two ports (`rowChainPlaced_inputAt`). A
gadget on the physical word of the input whose table at `x` is a nonzero multiple of the product of the squares times
the field rows read at the exchanged pins realizes the row decoder datum, which is then placed on the ranges of its
input word and of `A_L` (`EvenTableInputs.rowDatumRange_of_gadget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

/-- A word of colours read by position, the colour `d` past its end. -/
def inputAt {m : ℕ} {α : Type} (z : Fin m → α) (d : α) (i : ℕ) : α := if h : i < m then z ⟨i, h⟩ else d

/-- The input at an index in range is the entry there. -/
theorem inputAt_eq {m : ℕ} {α : Type} (z : Fin m → α) (d : α) (k : ℕ) (hk : k < m) : inputAt z d k = z ⟨k, hk⟩ := by
  unfold inputAt
  rw [dite_eq_left hk]

/-- The input of the shifted family is the input at the shifted index. -/
theorem inputAt_natAdd {n m : ℕ} {α : Type} (z : Fin (n + m) → α) (d : α) (i : ℕ) :
    inputAt (fun j : Fin m => z (Fin.natAdd n j)) d i = inputAt z d (n + i) := by
  unfold inputAt
  by_cases h : i < m
  · rw [dite_eq_left h, dite_eq_left (by omega : n + i < n + m)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (by omega : ¬ n + i < n + m)]

/-- **A placed operator read on a word of another length**: the same table, the input read through the cast. -/
theorem _root_.SymPlGH.TwoSorted.MarkedRectangularOperator.exists_castInput {l r n n' m : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent}
    {s : Fin m → R.PortCurrent} (G : MarkedRectangularOperator R u v p s) (h : n' = n) :
    ∃ G' : MarkedRectangularOperator R (fun i => u (Fin.cast h i)) v (fun i => p (Fin.cast h i)) s,
      ∀ y z, G'.table y z = G.table y (fun j => z (Fin.cast h.symm j)) := by
  subst h
  exact ⟨G, fun _ _ => rfl⟩

/-- An appended family of values in `Q` has values in `Q`. -/
theorem append_forall {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (Q : α → Prop) (hu : ∀ j, Q (u j))
    (hv : ∀ j, Q (v j)) (i : Fin (m + n)) : Q (Fin.append u v i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hu j
  · rw [Fin.append_right]
    exact hv j

/-- Appending two constant families gives `a` before `m` and `b` after. -/
theorem append_const {α : Type} {m n : ℕ} (a b : α) (i : Fin (m + n)) :
    Fin.append (fun _ : Fin m => a) (fun _ : Fin n => b) i = if i.val < m then a else b := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, ite_eq_left (by simp)]
  · rw [Fin.append_right, ite_eq_right (by simp)]

/-- A matrix read against the conjugate pin chart at a pin is its column at the pinned colour. -/
theorem mul_pinChart_conjTranspose_pin {I B X : Type} [Fintype I] [DecidableEq I] [DecidableEq B] (f : I ↪ B)
    (M : Matrix X I ℂ) (x : X) (c : I) : (M * (physicalPinChart f)ᴴ) x (f c) = M x c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp [physicalPinChart, Matrix.conjTranspose_apply]
  · intro j _ hj
    simp only [Matrix.conjTranspose_apply, physicalPinChart, Matrix.of_apply]
    rw [ite_eq_right (fun h => hj (f.injective h.symm)), star_zero, mul_zero]
  · simp

/-- A matrix read against the conjugate pin chart off the pins vanishes. -/
theorem mul_pinChart_conjTranspose_off {I B X : Type} [Fintype I] [DecidableEq B] (f : I ↪ B)
    (M : Matrix X I ℂ) (x : X) (b : B) (off : ∀ j, b = f j → False) : (M * (physicalPinChart f)ᴴ) x b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, physicalPinChart, Matrix.of_apply]
  rw [ite_eq_right (off j), star_zero, mul_zero]

variable {q : ℕ} {P : Presentation q q}

/-- **The read of a letter port at the colour `x` of `A_L`**: the square `H_(x c)^2` at a right colour `c`, zero at a
left colour. -/
def squarePinRead (embed : P.field.K →+* ℂ) (x : Fin q) : Fin q ⊕ Fin q → ℂ
  | .inl _ => 0
  | .inr c => embed (P.block x c ^ 2)

variable [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2

omit [Nonempty (Fin q)] in
include C in
/-- A square column through its fine class: `H_(x c)^2` is the conjugate class phase of `c` times the square at the
representative. -/
theorem square_eq_finePhase (x c : Fin q) :
    embed (D.presentation.block x c ^ 2) = star (embed (fieldReaderPhase conj fineRows q c)) *
      embed (D.presentation.block x
        (fieldReaderRepresentative fineRows (fieldReaderClass fineRows c)) ^ 2) := by
  have row := congrArg embed (C.fine.row c x)
  simp only [rightPowerConjugateRows, map_mul, DR.control.compatible] at row
  have h := congrArg star row
  rw [star_star, star_mul', star_star] at h
  exact h

omit [Nonempty (Fin q)] in
include C in
/-- The fine phase has modulus one. -/
theorem finePhase_mul_star (c : Fin q) :
    embed (fieldReaderPhase conj fineRows q c) * star (embed (fieldReaderPhase conj fineRows q c)) = 1 := by
  have h := congrArg embed (C.fine.unit c)
  rwa [map_mul, DR.control.compatible, map_one] at h

omit [Nonempty (Fin q)] in
/-- **The reading of a letter `W` composed with the chart of the carry is the square** (Lemma 14.13):
`Σ_c' H_(x c')^2 (J J^*)(c', c) = H_(x c)^2`, `J` the fine class chart of the right carries. -/
theorem rowCarry_square (x c : Fin q) :
    (rowReading C * (rowCarryChart C)ᴴ) x c = embed (D.presentation.block x c ^ 2) := by
  have one : 1 % period = 1 := Nat.mod_eq_of_lt C.large
  have width : (C.fine.width : ℂ) * ((balancedCopyScale C.fine.width)⁻¹ * star (balancedCopyScale C.fine.width)⁻¹)
      = 1 := by
    have hpos : (0 : ℝ) < C.fine.width := by exact_mod_cast C.fine.width_pos
    have hs : (Real.sqrt (C.fine.width : ℝ) : ℂ) * (Real.sqrt (C.fine.width : ℝ) : ℂ) = (C.fine.width : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
    have hne : (Real.sqrt (C.fine.width : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    simp only [balancedCopyScale]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hs]
    field_simp
  have chartForm : rowCarryChart C = classDecoder (fieldReaderClass fineRows)
      (fun y => (balancedCopyScale C.fine.width)⁻¹ * embed (fieldReaderPhase conj fineRows q y ^ (1 % period))) := by
    ext a b
    rfl
  show (leftPowerSourceMatrix embed (2 * (1 % period)) * rowCarryChart C * (rowCarryChart C)ᴴ) x c = _
  rw [Matrix.mul_assoc, chartForm, Matrix.mul_apply]
  have term : ∀ c', leftPowerSourceMatrix embed (2 * (1 % period)) x c' *
      (classDecoder (fieldReaderClass fineRows)
          (fun y => (balancedCopyScale C.fine.width)⁻¹ * embed (fieldReaderPhase conj fineRows q y ^ (1 % period))) *
        (classDecoder (fieldReaderClass fineRows)
          (fun y => (balancedCopyScale C.fine.width)⁻¹ *
            embed (fieldReaderPhase conj fineRows q y ^ (1 % period))))ᴴ) c' c =
        if fieldReaderClass fineRows c' = fieldReaderClass fineRows c then
          ((balancedCopyScale C.fine.width)⁻¹ * star (balancedCopyScale C.fine.width)⁻¹) *
            (embed (D.presentation.block x (fieldReaderRepresentative fineRows (fieldReaderClass fineRows c)) ^ 2) *
              star (embed (fieldReaderPhase conj fineRows q c)))
        else 0 := by
    intro c'
    rw [classDecoder_gram_apply]
    split_ifs with same
    · simp only [leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply, one, mul_one, pow_one]
      rw [square_eq_finePhase (C := C) x c', same, star_mul']
      have u := finePhase_mul_star (C := C) c'
      calc star (embed (fieldReaderPhase conj fineRows q c')) *
            embed (D.presentation.block x (fieldReaderRepresentative fineRows (fieldReaderClass fineRows c)) ^ 2) *
            ((balancedCopyScale C.fine.width)⁻¹ * embed (fieldReaderPhase conj fineRows q c') *
              (star (balancedCopyScale C.fine.width)⁻¹ * star (embed (fieldReaderPhase conj fineRows q c))))
          = (embed (fieldReaderPhase conj fineRows q c') * star (embed (fieldReaderPhase conj fineRows q c'))) *
            (((balancedCopyScale C.fine.width)⁻¹ * star (balancedCopyScale C.fine.width)⁻¹) *
              (embed (D.presentation.block x
                (fieldReaderRepresentative fineRows (fieldReaderClass fineRows c)) ^ 2) *
                star (embed (fieldReaderPhase conj fineRows q c)))) := by ring
        _ = _ := by rw [u, one_mul]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun c' _ => term c', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have count : (Finset.univ.filter fun c' => fieldReaderClass fineRows c' = fieldReaderClass fineRows c).card =
      C.fine.width := by
    have h := C.fine.size c
    simp only [fieldReaderClassSize] at h
    exact h
  rw [count, square_eq_finePhase (C := C) x c, ← mul_assoc, width, one_mul, mul_comm]

omit [Nonempty (Fin q)] in
/-- **A letter `W` of power one read at a port** (Theorem 14.1 and Lemma 14.13): at the colour `x` of `A_L` the placed
reading of the letter is the square `H_(x c)^2` at the right colour `c` of the port and vanishes at a left colour. -/
theorem rowLetterPlaced_pin (s : NativeSourceUnit period phasePeriod) (x : Fin q) (w : Fin q ⊕ Fin q) :
    embed (EvenTableLetters.rowLetterPlaced (DL := DL) (C := C) (carryFrom divides twoPower s 1) x (fun _ => w)) =
      squarePinRead embed x w := by
  rw [EvenTableLetters.rowLetterPlaced_read divides twoPower s x (fun _ => w)]
  have chartRead : (C.packetAt DL.control (carryFrom divides twoPower s 1)).val.cut.chart =
      physicalPinChart (controlEmbedding q q) * rowCarryChart C := by
    rw [(C.packetAt DL.control (carryFrom divides twoPower s 1)).property]
    rfl
  rw [chartRead, Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
  cases w with
  | inl c =>
      exact mul_pinChart_conjTranspose_off _ _ x _ fun j h => by
        have := congrFun h 0
        simp [controlEmbedding, controlPins] at this
  | inr c =>
      exact (mul_pinChart_conjTranspose_pin (controlEmbedding q q) _ x c).trans (rowCarry_square x c)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The input word of a row decoder of grade `g` has `g + 2` ports: one per letter `W`, two for the field current. -/
theorem rowDecoderChain_arity (y : DR.Label) : ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod),
    (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).arity = g + 2
  | 0, _ => rfl
  | g + 1, s => by
      have h := rowDecoderChain_arity y g (carryFrom divides twoPower s 1).finish
      change 1 + (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
        (carryFrom divides twoPower s 1).finish).arity = g + 1 + 2
      omega

/-- Every port of the input word of a row decoder is on the right shore. -/
theorem rowDecoderChain_word (y : DR.Label) : ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod)
    (i : Fin (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).arity),
    (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).word i = true
  | 0, _, i => by
      change MarkedRectangularOperator.neutralChannelWord true i = true
      exact append_forall (m := 1) (n := 1) _ _ (fun b => b = true) (fun _ => rfl) (fun _ => rfl) i
  | g + 1, s, i => by
      change Fin.append (fun _ : Fin 1 => true) (E.rowDecoderChain divides twoPower (E.rowFieldIndex y)
        (E.rowFieldChain y) g (carryFrom divides twoPower s 1).finish).word i = true
      exact append_forall _ _ (fun b => b = true) (fun _ => rfl) (rowDecoderChain_word y g _) i

/-- The right residue of the current of a port of the input word of a row decoder: `-2` at a letter `W`, `0` at the
field current. -/
theorem rowDecoderChain_current (y : DR.Label) : ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod)
    (i : Fin (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).arity),
    ((E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).currents i).2 =
      if i.val < g then -((2 : ℕ) : ZMod D.residuePalette.rightOrder) else 0
  | 0, _, i => by
      change ((0 : Fin 2 → D.residuePalette.PortCurrent) i).2 = _
      rw [ite_eq_right (Nat.not_lt_zero _)]
      rfl
  | g + 1, s, i => by
      have one : 1 % period = 1 := Nat.mod_eq_of_lt C.large
      change (Fin.append (fun _ : Fin 1 =>
        -((2 * (carryFrom divides twoPower s 1).power.val : ℕ) : D.residuePalette.PortCurrent))
          (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
            (carryFrom divides twoPower s 1).finish).currents i).2 = _
      refine Fin.addCases (m := 1) (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, ite_eq_left (by simp)]
        simp only [carryFrom_power, one, Prod.snd_neg, Prod.snd_natCast, mul_one]
      · rw [Fin.append_right]
        refine (rowDecoderChain_current y g (carryFrom divides twoPower s 1).finish j).trans ?_
        simp only [Fin.val_natAdd]
        by_cases h : j.val < g
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **The placed matrix of a row decoder input read by position** (Theorem 14.1): the product of the
squares of its letter
ports times the placed field reading of its last two ports. -/
theorem rowChainPlaced_inputAt (y : DR.Label) (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (d : Fin q ⊕ Fin q) : ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod) (x : Fin q)
    (z : Fin (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).arity →
      Fin q ⊕ Fin q),
    embed (E.rowChainPlaced divides twoPower y ρ g s x z) =
      (∏ i : Fin g, squarePinRead embed x (inputAt z d i.val)) *
        embed (ρ x ![inputAt z d g, inputAt z d (g + 1)])
  | 0, s, x, z => by
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      change embed (ρ x z) = _
      congr 2
      funext i
      fin_cases i
      · exact (inputAt_eq z d 0 (by show 0 < 2; omega)).symm
      · exact (inputAt_eq z d 1 (by show 1 < 2; omega)).symm
  | g + 1, s, x, z => by
      change embed (rowLetterPlaced (DL := DL) (C := C) (carryFrom divides twoPower s 1) x
          (fun i => z (Fin.castAdd _ i)) * E.rowChainPlaced divides twoPower y ρ g
            (carryFrom divides twoPower s 1).finish x (fun i => z (Fin.natAdd 1 i))) = _
      have h2 : 0 < (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (g + 1) s).arity := by
        rw [rowDecoderChain_arity]
        omega
      have first : (fun i : Fin 1 => z (Fin.castAdd _ i)) = fun _ : Fin 1 => inputAt z d 0 := by
        funext i
        have hi : i.val < 1 := i.isLt
        rw [inputAt_eq z d 0 h2]
        congr 1
        ext
        simp only [Fin.val_castAdd]
        omega
      rw [map_mul, first, rowLetterPlaced_pin divides twoPower s x (inputAt z d 0),
        rowChainPlaced_inputAt y ρ d g, Fin.prod_univ_succ]
      simp only [inputAt_natAdd, Fin.val_succ, Fin.val_zero]
      rw [Finset.prod_congr rfl fun i _ => by rw [Nat.add_comm 1 i.val],
        show 1 + g = g + 1 by omega, show 1 + (g + 1) = g + 1 + 1 by omega, mul_assoc]

/-- **A square gadget realizes the row decoder datum** (Lemmas 14.13 and 14.20): a gadget from `g` right
letter ports and the two right field ports to one port of `A_L`, with the currents of the native left decoder, whose
table at the colour `x` of `A_L` is a nonzero multiple of the product of the squares `H_(x c_i)^2` of the letters times
field rows `rowsN` reading the rows of the placed field reading at the exchanged pins, is, recast on the input word of
the row decoder, a nonzero multiple of the placed matrix of the row decoder input. -/
theorem exists_rowChainGadget (y : DR.Label) (g : ℕ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (rowsD : Fin q → Fin q × Fin q → D.presentation.field.K)
    (hρ : ∀ x z, ρ x z = ∑ p : Fin q × Fin q,
      if z = physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q) p then rowsD x p else 0)
    (G : MarkedRectangularOperator D.residuePalette (Fin.append (fun _ : Fin g => true) (fun _ : Fin 2 => true))
      (fun _ : Fin 1 => false)
      (Fin.append (fun _ : Fin g => inverseSquareFundamentalCurrent D.residuePalette) 0) 0)
    (κ : ℂ) (hκ : κ ≠ 0) (rowsN : Fin q → Fin q × Fin q → D.presentation.field.K)
    (hrows : ∀ x p, rowsN x p = rowsD x p.swap)
    (table : ∀ (x : Fin q) (c : Fin g → Fin q) (p : Fin q × Fin q),
      embed (G.table (leftColourEmbedding q q x) (Sum.swap ∘ Fin.append (Sum.inl ∘ c) (outputEmbedding q q p))) =
        κ * ((∏ i, embed (D.presentation.block x (c i) ^ 2)) * embed (rowsN x p))) :
    ∃ (B : MarkedRectangularOperator D.residuePalette
        (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
          (nativeSourceOne C.large)).word (fun _ : Fin 1 => false)
        (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
          (nativeSourceOne C.large)).currents 0)
      (c : D.presentation.field.K), c ≠ 0 ∧ ∀ x z, B.table (fun _ => strandColour false x) z =
        c * E.rowChainPlaced divides twoPower y ρ g (nativeSourceOne C.large) x z := by
  have h := E.rowDecoderChain_arity divides twoPower y g (nativeSourceOne C.large)
  obtain ⟨G₁, hG₁⟩ := G.exists_castInput h
  have trueAt : ∀ j, Fin.append (fun _ : Fin g => true) (fun _ : Fin 2 => true) j = true :=
    fun j => append_forall _ _ (fun b => b = true) (fun _ => rfl) (fun _ => rfl) j
  have word : (fun i => Fin.append (fun _ : Fin g => true) (fun _ : Fin 2 => true) (Fin.cast h i)) =
      (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
        (nativeSourceOne C.large)).word := by
    funext i
    rw [trueAt, E.rowDecoderChain_word divides twoPower y g _ i]
  have source : ∀ i, if Fin.append (fun _ : Fin g => true) (fun _ : Fin 2 => true) (Fin.cast h i) then
      ((Fin.append (fun _ : Fin g => inverseSquareFundamentalCurrent D.residuePalette)
          (0 : Fin 2 → D.residuePalette.PortCurrent)) (Fin.cast h i)).2 =
        ((E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
          (nativeSourceOne C.large)).currents i).2
      else ((Fin.append (fun _ : Fin g => inverseSquareFundamentalCurrent D.residuePalette)
          (0 : Fin 2 → D.residuePalette.PortCurrent)) (Fin.cast h i)).1 =
        ((E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
          (nativeSourceOne C.large)).currents i).1 := by
    intro i
    rw [trueAt, ite_eq_left rfl, E.rowDecoderChain_current divides twoPower y g _ i]
    change (Fin.append (fun _ : Fin g => inverseSquareFundamentalCurrent D.residuePalette)
      (fun _ : Fin 2 => (0 : D.residuePalette.PortCurrent)) (Fin.cast h i)).2 = _
    rw [append_const, Fin.val_cast]
    by_cases lt : i.val < g
    · rw [ite_eq_left lt, ite_eq_left lt]
      simp [inverseSquareFundamentalCurrent]
    · rw [ite_eq_right lt, ite_eq_right lt]
      rfl
  let B := (G₁.withShoreResidues (s' := (0 : Fin 1 → D.residuePalette.PortCurrent)) source
    (fun _ => by simp)).castWordsAndCurrents word rfl rfl rfl
  have hB : ∀ yy z, B.table yy z = G.table yy (fun j => z (Fin.cast h.symm j)) := by
    intro yy z
    simp only [B, table_castWordsAndCurrents, table_withShoreResidues]
    exact hG₁ yy z
  have key : ∀ x z, embed (B.table (fun _ => strandColour false x) z) =
      κ * embed (E.rowChainPlaced divides twoPower y ρ g (nativeSourceOne C.large) x z) := by
    intro x z
    rw [hB, E.rowChainPlaced_inputAt divides twoPower y ρ (Sum.inl x) g _ x z]
    change embed (G.table (leftColourEmbedding q q x) (fun j => z (Fin.cast h.symm j))) = _
    have at' : ∀ (k : ℕ) (hk : k < g + 2), inputAt z (Sum.inl x) k = z (Fin.cast h.symm ⟨k, hk⟩) := by
      intro k hk
      exact inputAt_eq z _ k (by rw [h]; exact hk)
    by_cases typed : ∀ j, ∃ c, z (Fin.cast h.symm j) = Sum.inr c
    · choose cs hcs using typed
      let c : Fin g → Fin q := fun i => cs (Fin.castAdd 2 i)
      let p : Fin q × Fin q := (cs (Fin.natAdd g 1), cs (Fin.natAdd g 0))
      have hz : (fun j => z (Fin.cast h.symm j)) = Sum.swap ∘ Fin.append (Sum.inl ∘ c) (outputEmbedding q q p) := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Function.comp_apply, Fin.append_left]
          exact hcs (Fin.castAdd 2 i)
        · rw [Function.comp_apply, Fin.append_right]
          fin_cases i
          · exact hcs (Fin.natAdd g 0)
          · exact hcs (Fin.natAdd g 1)
      rw [hz, table x c p]
      congr 1
      have letters : ∀ i : Fin g, squarePinRead embed x (inputAt z (Sum.inl x) i.val) =
          embed (D.presentation.block x (c i) ^ 2) := by
        intro i
        rw [at' i.val (by omega)]
        have e := hcs (Fin.castAdd 2 i)
        have hi : (⟨i.val, by omega⟩ : Fin (g + 2)) = Fin.castAdd 2 i := Fin.ext rfl
        rw [hi, e]
        rfl
      rw [Finset.prod_congr rfl fun i _ => letters i]
      congr 1
      have f0 : inputAt z (Sum.inl x) g = Sum.inr p.2 := by
        rw [at' g (by omega)]
        exact hcs (Fin.natAdd g 0)
      have f1 : inputAt z (Sum.inl x) (g + 1) = Sum.inr p.1 := by
        rw [at' (g + 1) (by omega)]
        exact hcs (Fin.natAdd g 1)
      rw [f0, f1, hρ, hrows, Finset.sum_eq_single p.swap]
      · rw [ite_eq_left]
        funext i
        fin_cases i <;> rfl
      · intro p' _ hp'
        rw [ite_eq_right]
        intro e
        apply hp'
        have e0 := congrFun e 0
        have e1 := congrFun e 1
        simp only [physicalChannelNumbering, FieldReaderCycle.rightCarryColour, Function.Embedding.coeFn_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Sum.inr.injEq] at e0 e1
        exact Prod.ext e0.symm e1.symm
      · simp
    · push Not at typed
      obtain ⟨j, hj⟩ := typed
      obtain ⟨a, ha⟩ : ∃ a, z (Fin.cast h.symm j) = Sum.inl a := by
        cases hz : z (Fin.cast h.symm j) with
        | inl a => exact ⟨a, rfl⟩
        | inr c => exact absurd hz (hj c)
      rw [table_eq_zero_of_wrong_input G _ _ (fun all => by
        have e := all j
        rw [ha, trueAt] at e
        simp [shoreSide] at e), map_zero]
      have hplaced : (∏ i : Fin g, squarePinRead embed x (inputAt z (Sum.inl x) i.val)) *
          embed (ρ x ![inputAt z (Sum.inl x) g, inputAt z (Sum.inl x) (g + 1)]) = 0 := by
        by_cases lt : j.val < g
        · refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := ⟨j.val, lt⟩) (Finset.mem_univ _) ?_) _
          rw [at' j.val (by omega)]
          have hj' : (⟨j.val, by omega⟩ : Fin (g + 2)) = j := Fin.ext rfl
          rw [hj', ha]
          rfl
        · refine mul_eq_zero_of_right _ ?_
          rw [hρ, Finset.sum_eq_zero, map_zero]
          intro p' _
          rw [ite_eq_right]
          intro e
          have hjv : j.val = g ∨ j.val = g + 1 := by omega
          rcases hjv with hjv | hjv
          · have e0 := congrFun e 0
            rw [Matrix.cons_val_zero, at' g (by omega)] at e0
            have hj' : (⟨g, by omega⟩ : Fin (g + 2)) = j := Fin.ext hjv.symm
            rw [hj', ha] at e0
            simp [physicalChannelNumbering, FieldReaderCycle.rightCarryColour] at e0
          · have e1 := congrFun e 1
            rw [Matrix.cons_val_one, Matrix.cons_val_zero, at' (g + 1) (by omega)] at e1
            have hj' : (⟨g + 1, by omega⟩ : Fin (g + 2)) = j := Fin.ext hjv.symm
            rw [hj', ha] at e1
            simp [physicalChannelNumbering, FieldReaderCycle.rightCarryColour] at e1
      rw [hplaced, mul_zero]
  by_cases zero : ∀ x z, E.rowChainPlaced divides twoPower y ρ g (nativeSourceOne C.large) x z = 0
  · refine ⟨B, 1, one_ne_zero, fun x z => ?_⟩
    apply (embed).injective
    rw [key, zero x z, one_mul, map_zero, mul_zero]
  · push Not at zero
    obtain ⟨x₀, z₀, h₀⟩ := zero
    let c := B.table (fun _ => strandColour false x₀) z₀ /
      E.rowChainPlaced divides twoPower y ρ g (nativeSourceOne C.large) x₀ z₀
    have hc : embed c = κ := by
      simp only [c, map_div₀, key]
      field_simp [(map_ne_zero embed).mpr h₀]
    refine ⟨B, c, fun hz => hκ (by rw [← hc, hz, map_zero]), fun x z => ?_⟩
    apply (embed).injective
    rw [key, map_mul, hc]

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The row decoder datum is placed on the ranges** (Theorem 14.1 and Lemmas 14.13 and 14.20): a square gadget as
in `exists_rowChainGadget` places the row decoder datum on the ranges of its input word and of `A_L`. -/
theorem rowDatumRange_of_gadget (FD : I.FieldDecoderSquares) (typing : RouteTyping) (y : DR.Label) (g : ℕ)
    (κr : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρr : ∀ u x z, embed (ρ x z) = (κr * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z)
    (rowsD : Fin q → Fin q × Fin q → D.presentation.field.K)
    (hρ : ∀ x z, ρ x z = ∑ p : Fin q × Fin q,
      if z = physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q) p then rowsD x p else 0)
    (G : MarkedRectangularOperator D.residuePalette (Fin.append (fun _ : Fin g => true) (fun _ : Fin 2 => true))
      (fun _ : Fin 1 => false)
      (Fin.append (fun _ : Fin g => inverseSquareFundamentalCurrent D.residuePalette) 0) 0)
    (κ : ℂ) (hκ : κ ≠ 0) (rowsN : Fin q → Fin q × Fin q → D.presentation.field.K)
    (hrows : ∀ x p, rowsN x p = rowsD x p.swap)
    (table : ∀ (x : Fin q) (c : Fin g → Fin q) (p : Fin q × Fin q),
      embed (G.table (leftColourEmbedding q q x) (Sum.swap ∘ Fin.append (Sum.inl ∘ c) (outputEmbedding q q p))) =
        κ * ((∏ i, embed (D.presentation.block x (c i) ^ 2)) * embed (rowsN x p))) :
    RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
      (tableRailEmbed (I.replayTable FD typing).L E.embed)
      (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) (I.replayTable FD typing).alphabet.dim
      (E.rowDatum divides twoPower y g κr ρ hρr).word [((I.replayTable FD typing).L.strand false, false)]
      (fun o i => (E.rowDatum divides twoPower y g κr ρ hρr).entry (i.reverse ++ o)) := by
  obtain ⟨B, c, hc, hB⟩ := E.exists_rowChainGadget divides twoPower y g ρ rowsD hρ G κ hκ rowsN hrows table
  exact I.placedRange_of_gadget FD typing _ (E.rowDecoderWord_old divides twoPower y g _) _ _ _
    (E.rowChainPlaced_read divides twoPower y ρ κr hρr g _) false B c hc hB

end EvenTableInputs

end SymPlGH.Record.Direct

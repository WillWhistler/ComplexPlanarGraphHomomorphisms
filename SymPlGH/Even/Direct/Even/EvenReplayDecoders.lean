module

public import SymPlGH.Even.Direct.Even.EvenReplayLaws

/-!
# The decoder squares of the replay table of an even datum

See Section 14. The decoders of the coupon table of `EvenTableInputs` satisfy the own root square
and the opposite squares in the state form (the decoder contracted at the input index of the block): the decoders of
the bank currents by the squares of the folded decoders of the selected currents (TableBankDecoders), the constant
decoders by the unit laws of the crossing (DecoderLaws, BankDecoderTable), the field decoders by Lemma 14.21
(`FieldDecoderSquares`). Off its type a decoder is zero, and both sides of each square vanish.

* `FieldDecoderSquares`: the three squares of the field decoders on their input words.
* `EvenTableInputs.tableCoupon_ownSquare`, `tableCoupon_oppositeSquareR`, `tableCoupon_oppositeSquareL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

section Typed

variable {K : Type} [Field K] {dim : ℕ → ℕ} {q : ℕ} {h : Blocks K}

/-- **A decoder read at one type** satisfies its own square at every word when it does at its type. -/
theorem ownSquare_typed (Z₀ : Word) (st : Letter) (k : List ℕ → K) (kf : Word → List ℕ → K)
    (hk : ∀ V y, kf V y = if V = Z₀ ++ [st] then k y else 0)
    (sq : ∀ i j, i < q → j < q → ∀ z, Valid dim Z₀ z →
      sumOver dim Z₀ (fun z' => wordBlock q h Z₀ i j z z' * k (z' ++ [j])) = if i = j then k (z ++ [i]) else 0)
    (Z : Word) (i j : ℕ) (hi : i < q) (hj : j < q) (z : List ℕ) (vz : Valid dim Z z) :
    sumOver dim Z (fun z' => wordBlock q h Z i j z z' * kf (Z ++ [st]) (z' ++ [j])) =
      if i = j then kf (Z ++ [st]) (z ++ [i]) else 0 := by
  by_cases e : Z = Z₀
  · subst e
    simp only [hk, ite_true]
    exact sq i j hi hj z vz
  · have ne : Z ++ [st] ≠ Z₀ ++ [st] := fun h' => e (List.append_cancel_right h')
    simp only [hk, ne, ite_false, mul_zero]
    rw [show (fun _ : List ℕ => (0 : K)) = fun _ => (0 : K) * 0 by funext; simp, sumOver_mul_left]
    simp

/-- **A decoder read at one type** satisfies an opposite square (a sum over the colours against a sum over the
word) at every word when it does at its type. -/
theorem oppositeSquare_typed (Z₀ : Word) (st : Letter) (k : List ℕ → K) (kf : Word → List ℕ → K)
    (hk : ∀ V y, kf V y = if V = Z₀ ++ [st] then k y else 0) (σ : ℕ → K) (g : ℕ)
    (B : Word → List ℕ → List ℕ → K)
    (sq : ∀ z, Valid dim Z₀ z →
      ∑ x : Fin q, σ x.val * k (z ++ [x.val]) = sumOver dim Z₀ (fun z' => k (z' ++ [g]) * B Z₀ z z'))
    (Z : Word) (z : List ℕ) (vz : Valid dim Z z) :
    ∑ x : Fin q, σ x.val * kf (Z ++ [st]) (z ++ [x.val]) =
      sumOver dim Z (fun z' => kf (Z ++ [st]) (z' ++ [g]) * B Z z z') := by
  by_cases e : Z = Z₀
  · subst e
    simp only [hk, ite_true]
    exact sq z vz
  · have ne : Z ++ [st] ≠ Z₀ ++ [st] := fun h' => e (List.append_cancel_right h')
    simp only [hk, ne, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]
    rw [show (fun _ : List ℕ => (0 : K)) = fun _ => (0 : K) * 0 by funext; simp, sumOver_mul_left]
    simp

end Typed

/-- A decoder label is a field decoder, a vacuum decoder or the unit decoder. -/
theorem TableLabel.decoder_cases {Bank St : Bool → Type} {Cat : Type} [∀ s, Fintype (Bank s)] [∀ s, Fintype (St s)]
    [Fintype Cat] (s : Bool) (l : ℕ)
    (hl : l ∈ TableLabel.decoderList (Bank := Bank) (St := St) (Cat := Cat) s) :
    (∃ m : St s, l = TableLabel.number (TableLabel.fieldDecoder s m : TableLabel (Bank) St Cat)) ∨
    (∃ M : Bank s, l = TableLabel.number (TableLabel.vacuumDecoder s M : TableLabel (Bank) St Cat)) ∨
    l = TableLabel.number (TableLabel.unitDecoder s : TableLabel (Bank) St Cat) := by
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  rcases x with _ | _ | _ | _ | ⟨s', m⟩ | ⟨s', M⟩ | s' | _ | _
  all_goals simp only [TableLabel.IsDecoder, beq_iff_eq, Bool.false_eq_true] at hx
  · subst hx; exact Or.inl ⟨m, rfl⟩
  · subst hx; exact Or.inr (Or.inl ⟨M, rfl⟩)
  · subst hx; exact Or.inr (Or.inr rfl)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} (I : EvenTableInputs E St Cat)

/-- **The squares of the field decoders** (for Lemma 14.13), in the state form on their input words. -/
structure FieldDecoderSquares : Prop where
  own : ∀ s (m : St s), ∀ i j, i < q → j < q → ∀ z, Valid E.dim (I.fieldWord s m) z →
    sumOver E.dim (I.fieldWord s m) (fun z' => wordBlock q (E.pass s) (I.fieldWord s m) i j z z' *
      I.fieldEntry s m (z' ++ [j])) = if i = j then I.fieldEntry s m (z ++ [i]) else 0
  oppositeR : ∀ (m : St true), ∀ x f c, x < q → f < q → c < q → ∀ w, Valid E.dim (I.fieldWord true m) w →
    ∑ y : Fin q, star (crossingEntry E.H x y.val c f) * I.fieldEntry true m (w ++ [y.val]) =
      sumOver E.dim (I.fieldWord true m) (fun w' => I.fieldEntry true m (w' ++ [c]) *
        wordBlock q (E.pass false) (I.fieldWord true m) x f w w')
  oppositeL : ∀ (m : St false), ∀ y f c, y < q → f < q → c < q → ∀ z, Valid E.dim (I.fieldWord false m) z →
    ∑ x : Fin q, crossingEntry E.H f c y x.val * I.fieldEntry false m (z ++ [x.val]) =
      sumOver E.dim (I.fieldWord false m) (fun z' => I.fieldEntry false m (z' ++ [f]) *
        wordBlock q (E.pass true) (I.fieldWord false m) y c z z')

/-- The table entry of a field decoder is its field entry on the right word, and zero otherwise. -/
theorem tableEntry_fieldDecoder (s : Bool) (m : St s) (V : Word) (y : List ℕ) :
    I.tableEntry (.fieldDecoder s m) [] V y [] =
      if V = I.fieldWord s m ++ [(E.strandLetter s, false)] then I.fieldEntry s m y else 0 := by
  simp [tableEntry]

/-- The table entry of a vacuum decoder is its vacuum entry on the right word, and zero otherwise. -/
theorem tableEntry_vacuumDecoder (s : Bool) (M : TableBank DL DR s) (V : Word) (y : List ℕ) :
    I.tableEntry (.vacuumDecoder s M) [] V y [] =
      if V = [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, true)] ++
        [(E.strandLetter s, false)] then bankDecoderEntry E s M y else 0 := by
  simp [tableEntry]

/-- The table entry of the unit decoder is one on the strand letter, and zero otherwise. -/
theorem tableEntry_unitDecoder (s : Bool) (V : Word) (y : List ℕ) :
    I.tableEntry (.unitDecoder s) [] V y [] = if V = ([] : Word) ++ [(E.strandLetter s, false)] then 1 else 0 := by
  simp [tableEntry]

variable [∀ s, Fintype (St s)] [Fintype Cat]

/-- **The own root square of the decoders of the table** (for Lemma 14.13), in the
state form. -/
theorem tableCoupon_ownSquare (FD : I.FieldDecoderSquares) :
    ∀ s, ∀ l ∈ TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s, ∀ Z : Word,
      ∀ i j, i < q → j < q → ∀ z, Valid E.dim Z z →
      sumOver E.dim Z (fun z' => wordBlock q (E.pass s) Z i j z z' *
        I.tableCoupon l [] (Z ++ [(E.strandLetter s, false)]) (z' ++ [j]) []) =
      if i = j then I.tableCoupon l [] (Z ++ [(E.strandLetter s, false)]) (z ++ [i]) [] else 0 := by
  intro s l hl Z i j hi hj z vz
  rcases TableLabel.decoder_cases s l hl with ⟨m, rfl⟩ | ⟨M, rfl⟩ | rfl
  · rw [I.tableCoupon_number]
    exact ownSquare_typed (I.fieldWord s m) _ (I.fieldEntry s m) (fun V y => I.tableEntry _ [] V y [])
      (I.tableEntry_fieldDecoder s m) (FD.own s m) Z i j hi hj z vz
  · rw [I.tableCoupon_number]
    refine ownSquare_typed [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, true)] _
      (bankDecoderEntry E s M) (fun V y => I.tableEntry _ [] V y []) (I.tableEntry_vacuumDecoder s M)
      (fun i j hi hj z vz => ?_) Z i j hi hj z vz
    cases s
    · rw [E.bankDecoder_ownSquare_false M i j hi hj z vz]
      split_ifs with e
      · subst e; rfl
      · rfl
    · rw [E.bankDecoder_ownSquare_true M i j hi hj z vz]
      split_ifs with e
      · subst e; rfl
      · rfl
  · rw [I.tableCoupon_number]
    refine ownSquare_typed [] _ (fun _ => 1) (fun V y => I.tableEntry _ [] V y []) (I.tableEntry_unitDecoder s)
      (fun i j _ _ z vz => ?_) Z i j hi hj z vz
    cases vz
    exact unitDecoder_ownSquare (dim := E.dim) (h := E.pass s) i j

/-- **The opposite square of the decoders of `A_R`** (for Lemma 14.13), in the state form. -/
theorem tableCoupon_oppositeSquareR (FD : I.FieldDecoderSquares) :
    ∀ l ∈ TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat) true, ∀ W : Word,
      ∀ x f c, x < q → f < q → c < q → ∀ w, Valid E.dim W w →
      ∑ y : Fin q, star (crossingEntry E.H x y.val c f) *
          I.tableCoupon l [] (W ++ [(E.strandLetter true, false)]) (w ++ [y.val]) [] =
        sumOver E.dim W (fun w' => I.tableCoupon l [] (W ++ [(E.strandLetter true, false)]) (w' ++ [c]) [] *
          wordBlock q (E.pass false) W x f w w') := by
  intro l hl W x f c hx hf hc w vw
  rcases TableLabel.decoder_cases true l hl with ⟨m, rfl⟩ | ⟨M, rfl⟩ | rfl
  · rw [I.tableCoupon_number]
    exact oppositeSquare_typed (I.fieldWord true m) _ (I.fieldEntry true m) (fun V y => I.tableEntry _ [] V y [])
      (I.tableEntry_fieldDecoder true m) (fun t => star (crossingEntry E.H x t c f)) c (fun W w w' => wordBlock q (E.pass false) W x f w w')
      (FD.oppositeR m x f c hx hf hc) W w vw
  · rw [I.tableCoupon_number]
    refine oppositeSquare_typed [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true M, true)] _
      (bankDecoderEntry E true M) (fun V y => I.tableEntry _ [] V y []) (I.tableEntry_vacuumDecoder true M)
      (fun t => star (crossingEntry E.H x t c f)) c
      (fun W w w' => wordBlock q (E.pass false) W x f w w') (fun z vz => ?_) W w vw
    rw [E.bankDecoder_oppositeSquare_true M x c f hx hc hf z vz]
    exact sumOver_congr _ _ fun _ _ => mul_comm _ _
  · rw [I.tableCoupon_number]
    refine oppositeSquare_typed [] _ (fun _ => 1) (fun V y => I.tableEntry _ [] V y []) (I.tableEntry_unitDecoder true)
      (fun t => star (crossingEntry E.H x t c f)) c (fun W w w' => wordBlock q (E.pass false) W x f w w') (fun z vz => ?_) W w vw
    cases vz
    rw [unitDecoder_oppositeSquareR (dim := E.dim) (h := E.pass false) E.hadamard E.q_nonzero x f c hx hf hc]
    exact sumOver_congr _ _ fun _ _ => mul_comm _ _

/-- **The opposite square of the decoders of `A_L`** (for Lemma 14.13), in the state form. -/
theorem tableCoupon_oppositeSquareL (FD : I.FieldDecoderSquares) :
    ∀ l ∈ TableLabel.decoderList (Bank := TableBank DL DR) (St := St) (Cat := Cat) false, ∀ Z : Word,
      ∀ y f c, y < q → f < q → c < q → ∀ z, Valid E.dim Z z →
      ∑ x : Fin q, crossingEntry E.H f c y x.val *
          I.tableCoupon l [] (Z ++ [(E.strandLetter false, false)]) (z ++ [x.val]) [] =
        sumOver E.dim Z (fun z' => I.tableCoupon l [] (Z ++ [(E.strandLetter false, false)]) (z' ++ [f]) [] *
          wordBlock q (E.pass true) Z y c z z') := by
  intro l hl Z y f c hy hf hc z vz
  rcases TableLabel.decoder_cases false l hl with ⟨m, rfl⟩ | ⟨M, rfl⟩ | rfl
  · rw [I.tableCoupon_number]
    exact oppositeSquare_typed (I.fieldWord false m) _ (I.fieldEntry false m) (fun V y => I.tableEntry _ [] V y [])
      (I.tableEntry_fieldDecoder false m) (fun t => crossingEntry E.H f c y t) f (fun Z z z' => wordBlock q (E.pass true) Z y c z z')
      (FD.oppositeL m y f c hy hf hc) Z z vz
  · rw [I.tableCoupon_number]
    refine oppositeSquare_typed [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false M, true)] _
      (bankDecoderEntry E false M) (fun V y => I.tableEntry _ [] V y []) (I.tableEntry_vacuumDecoder false M)
      (fun t => crossingEntry E.H f c y t) f
      (fun Z z z' => wordBlock q (E.pass true) Z y c z z') (fun z vz => ?_) Z z vz
    rw [E.bankDecoder_oppositeSquare_false M y f c hy hf hc z vz]
    exact sumOver_congr _ _ fun _ _ => mul_comm _ _
  · rw [I.tableCoupon_number]
    refine oppositeSquare_typed [] _ (fun _ => 1) (fun V y => I.tableEntry _ [] V y []) (I.tableEntry_unitDecoder false)
      (fun t => crossingEntry E.H f c y t) f (fun Z z z' => wordBlock q (E.pass true) Z y c z z') (fun z vz => ?_) Z z vz
    cases vz
    rw [unitDecoder_oppositeSquareL (dim := E.dim) (h := E.pass true) E.hadamard E.q_nonzero f c y hf hc hy]
    exact sumOver_congr _ _ fun _ _ => mul_comm _ _

end EvenTableInputs

end SymPlGH.Record.Direct

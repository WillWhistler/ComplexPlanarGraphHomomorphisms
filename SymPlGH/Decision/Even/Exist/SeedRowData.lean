module

public import SymPlGH.Decision.Even.Exist.EntranceOfSeed
public import SymPlGH.Even.Direct.RowJunctionValue
public import SymPlGH.Even.Direct.RowVertexState
public import SymPlGH.Even.Direct.DualWordPath
public import SymPlGH.Even.Direct.RowStringVectors

/-!
# The row strings and row junctions of the seed in the table field

Section 14 (the junction `J_T(ω_B ⊗ ω_A)`) and Lemma 14.20. The row strings are based at the source
one, their vectors in the table field are the gauge
powers of the costates of the string reads (`rowStringVec_read`), and the compressed row junctions satisfy the junction
identity of the entrance up to a nonzero constant of the table field: the identity holds in `ℂ` with the payment of
the junction over the gauge (`rowJunction_contract`), and a constant between two functions with values in a field
embedded in `ℂ` is a constant of the field (`exists_fieldConstant`).

* `exists_fieldConstant`: a nonzero complex constant between field-valued functions is a constant of the field.
* `rowStringWord_based`: the row strings are based at the source one.
* `rowJunction_fieldLaw`, `rowZeroJunction_fieldLaw`: the junction identities of the row strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix

/-- **A nonzero complex constant between two functions with values in a field embedded in `ℂ` is a constant of the
field**: if `e (f x) = c · e (g x)` for all `x` with `c ≠ 0`, then `f = k · g` for a nonzero `k` of the field (any
nonzero `k` when `g` vanishes). -/
theorem exists_fieldConstant {K : Type} [Field K] (e : K →+* ℂ) {X : Type} (f g : X → K) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x, e (f x) = c * e (g x)) : ∃ k : K, k ≠ 0 ∧ ∀ x, f x = k * g x := by
  classical
  by_cases hg : ∃ x₀, g x₀ ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hg
    have he0 : e (g x₀) ≠ 0 := (map_ne_zero e).mpr hx₀
    have he : e (f x₀ / g x₀) = c := by
      rw [map_div₀, h x₀, mul_div_assoc, div_self he0, mul_one]
    refine ⟨f x₀ / g x₀, fun h0 => hc (by rw [← he, h0, map_zero]), fun x => e.injective ?_⟩
    rw [map_mul, he, h x]
  · simp only [not_exists, not_not] at hg
    refine ⟨1, one_ne_zero, fun x => e.injective ?_⟩
    rw [h x, hg x, map_zero, mul_zero, one_mul, map_zero]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

/-- **The row strings are based at the source one** (Section 14). -/
theorem rowStringWord_based : ∀ j, PathChain E.letterPath 1 (rowStringWord D DL DR C divides twoPower j)
  | 0 => by
      change (letterPathOf E.letterPath (tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), false)).1 =
          1 ∧
        (letterPathOf E.letterPath (tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), false)).2 = 1
      rw [E.letterPath_index]
      exact ⟨rfl, rfl⟩
  | j + 1 => by
      change (letterPathOf E.letterPath (tableLetterIndex D DL DR (rowPad D DL DR C divides twoPower), false)).1 = 1 ∧
        PathChain E.letterPath
          (letterPathOf E.letterPath (tableLetterIndex D DL DR (rowPad D DL DR C divides twoPower), false)).2
          ((tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower)), false) ::
            rowStringWord D DL DR C divides twoPower j)
      rw [E.letterPath_index]
      refine ⟨rfl, ?_⟩
      change (letterPathOf E.letterPath
          (tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower)), false)).1 = _ ∧
        PathChain E.letterPath (letterPathOf E.letterPath
          (tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower)), false)).2
          (rowStringWord D DL DR C divides twoPower j)
      rw [E.letterPath_index]
      exact ⟨rfl, rowStringWord_based j⟩

/-- **The junction identity of the row strings of degree `k + 1`** (Section 14), in the table field: the
compressed junction, contracted with the vector of the string of degree `k + 1`, is a nonzero constant times the vectors
of the strings of degrees one and `k`. -/
theorem rowJunction_fieldLaw (k : ℕ) :
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (rowStringWord D DL DR C divides twoPower 1) w →
      Valid E.dim (rowStringWord D DL DR C divides twoPower k) y'' →
      sumOver E.dim (rowStringWord D DL DR C divides twoPower (k + 1)) (fun y =>
        (E.rowJunctionPacket divides twoPower k).stateEntry (E.rowJunctionState divides twoPower k)
          (y ++ (w.reverse ++ y''.reverse)) * E.rowStringVec divides twoPower (k + 1) x y) =
        κ * (E.rowStringVec divides twoPower 1 x w * E.rowStringVec divides twoPower k x y'') := by
  set G : ℂ := ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) with hG
  have hG0 : G ≠ 0 := Units.ne_zero _
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.rowJunctionPacket divides twoPower k).packet.cut (E.rowJunctionState divides twoPower k).scale with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  let X := {p : ℕ × List ℕ × List ℕ // p.1 < q ∧ Valid E.dim (rowStringWord D DL DR C divides twoPower 1) p.2.1 ∧
    Valid E.dim (rowStringWord D DL DR C divides twoPower k) p.2.2}
  let f : X → E.K.K := fun p => sumOver E.dim (rowStringWord D DL DR C divides twoPower (k + 1)) (fun y =>
      (E.rowJunctionPacket divides twoPower k).stateEntry (E.rowJunctionState divides twoPower k)
        (y ++ (p.1.2.1.reverse ++ p.1.2.2.reverse)) * E.rowStringVec divides twoPower (k + 1) p.1.1 y)
  let g : X → E.K.K := fun p =>
    E.rowStringVec divides twoPower 1 p.1.1 p.1.2.1 * E.rowStringVec divides twoPower k p.1.1 p.1.2.2
  suffices key : ∀ p : X, E.K.complexEmbedding (f p) = mult * G⁻¹ * E.K.complexEmbedding (g p) by
    obtain ⟨κ, hκ, hk⟩ := exists_fieldConstant E.K.complexEmbedding f g (mult * G⁻¹)
      (mul_ne_zero hmult (inv_ne_zero hG0)) key
    exact ⟨κ, hκ, fun x hx w y'' vw vy => hk ⟨(x, w, y''), hx, vw, vy⟩⟩
  rintro ⟨⟨x, w, y''⟩, hx, vw, vy⟩
  obtain ⟨tb, rfl⟩ := exists_wordAssign_of_valid vw
  obtain ⟨ta, rfl⟩ := exists_wordAssign_of_valid vy
  have hidx : ∀ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower (k + 1)),
      WordAssign.toList _ t ++ ((WordAssign.toList _ tb).reverse ++ (WordAssign.toList _ ta).reverse) =
        WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))) := by
    intro t
    rw [toList_assignAppend_symm, WordAssign.toList_dualEquiv_symm, toList_assignAppend_symm, List.reverse_append]
  have contract := E.rowJunction_contract divides twoPower k ⟨x, hx⟩ ta tb
  have readK1 := fun t => E.rowStringVec_read divides twoPower (k + 1) ⟨x, hx⟩ t
  have read1 := E.rowStringVec_read divides twoPower 1 ⟨x, hx⟩ tb
  have readK := E.rowStringVec_read divides twoPower k ⟨x, hx⟩ ta
  simp only at contract readK1 read1 readK ⊢
  rw [map_sumOver, sumOver_eq_sum_wordAssign, map_mul, read1, readK]
  simp only [map_mul, hidx, readK1]
  rw [show (∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower (k + 1)),
      E.K.complexEmbedding ((E.rowJunctionPacket divides twoPower k).stateEntry (E.rowJunctionState divides twoPower k)
        (WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
        (G ^ (k + 1 + 1) * E.rowStringCostate divides twoPower ⟨x, hx⟩ (k + 1) t)) =
      G ^ (k + 1 + 1) * ∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower (k + 1)),
        E.K.complexEmbedding ((E.rowJunctionPacket divides twoPower k).stateEntry
          (E.rowJunctionState divides twoPower k) (WordAssign.toList _ ((assignAppend _ _).symm
            (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
          E.rowStringCostate divides twoPower ⟨x, hx⟩ (k + 1) t by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring, contract]
  field_simp
  ring

section Zero

variable (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]

omit [Nonempty (Fin q)] in
/-- The constant of the junction at grade zero is not zero. -/
theorem zeroJoinScale_ne_zero (n : ℕ) :
    EvenTableLetters.zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n ≠ 0 := by
  have hsq : nativeSquareRoot q C.fine.width ≠ 0 := by
    unfold nativeSquareRoot
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    have h1 := C.fine.width_pos
    have h2 := C.positive
    have h3 : 0 < q * C.fine.width := Nat.mul_pos h2 h1
    exact_mod_cast h3
  have hin : squareInScale C leftFine leftCoarse (DL := DL) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hout : squareOutScale C leftFine leftCoarse (DL := DL) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hb : balancedCopyScale leftFine.width ≠ 0 := balancedCopyScale_ne_zero _ leftFine.width_pos
  have hr : ∀ k, EvenTableLetters.leftReadScale leftFine leftCoarse (C := C) (DL := DL) k ≠ 0 := fun k => by
    unfold EvenTableLetters.leftReadScale
    exact mul_ne_zero (mul_ne_zero hin (inv_ne_zero hsq))
      (pow_ne_zero _ (mul_ne_zero hb (mul_ne_zero hin (inv_ne_zero hsq))))
  unfold EvenTableLetters.zeroJoinScale
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hout hsq) hb) (hr n)) (hr 0)

/-- **The junction identity of the row strings at grade zero** (Section 14 and Lemma 14.20), in the table
field: the compressed junction of degree one, contracted with the vector of the string of degree one, is a nonzero
constant times the vectors of the strings of degrees one and `n + 1`. -/
theorem rowZeroJunction_fieldLaw (n : ℕ) (hn : (leftPower n + 1) % period = 1 % period) :
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (rowStringWord D DL DR C divides twoPower 1) w →
      Valid E.dim (rowStringWord D DL DR C divides twoPower (n + 1)) y'' →
      sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun y =>
        (E.rowZeroJunctionPacket divides twoPower n).stateEntry
          (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn)
          (y ++ (w.reverse ++ y''.reverse)) * E.rowStringVec divides twoPower 1 x y) =
        κ * (E.rowStringVec divides twoPower 1 x w * E.rowStringVec divides twoPower (n + 1) x y'') := by
  set G : ℂ := ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) with hG
  have hG0 : G ≠ 0 := Units.ne_zero _
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.rowZeroJunctionPacket divides twoPower n).packet.cut
    (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn).scale with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  set Z := EvenTableLetters.zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n with hZ
  have hZ0 : Z ≠ 0 := zeroJoinScale_ne_zero leftFine leftCoarse n
  let X := {p : ℕ × List ℕ × List ℕ // p.1 < q ∧ Valid E.dim (rowStringWord D DL DR C divides twoPower 1) p.2.1 ∧
    Valid E.dim (rowStringWord D DL DR C divides twoPower (n + 1)) p.2.2}
  let f : X → E.K.K := fun p => sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun y =>
      (E.rowZeroJunctionPacket divides twoPower n).stateEntry
        (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn)
        (y ++ (p.1.2.1.reverse ++ p.1.2.2.reverse)) * E.rowStringVec divides twoPower 1 p.1.1 y)
  let g : X → E.K.K := fun p =>
    E.rowStringVec divides twoPower 1 p.1.1 p.1.2.1 * E.rowStringVec divides twoPower (n + 1) p.1.1 p.1.2.2
  suffices key : ∀ p : X, E.K.complexEmbedding (f p) = mult * Z * (G ^ (n + 1 + 1))⁻¹ * E.K.complexEmbedding (g p) by
    obtain ⟨κ, hκ, hk⟩ := exists_fieldConstant E.K.complexEmbedding f g (mult * Z * (G ^ (n + 1 + 1))⁻¹)
      (mul_ne_zero (mul_ne_zero hmult hZ0) (inv_ne_zero (pow_ne_zero _ hG0))) key
    exact ⟨κ, hκ, fun x hx w y'' vw vy => hk ⟨(x, w, y''), hx, vw, vy⟩⟩
  rintro ⟨⟨x, w, y''⟩, hx, vw, vy⟩
  obtain ⟨tb, rfl⟩ := exists_wordAssign_of_valid vw
  obtain ⟨ta, rfl⟩ := exists_wordAssign_of_valid vy
  have hidx : ∀ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
      WordAssign.toList _ t ++ ((WordAssign.toList _ tb).reverse ++ (WordAssign.toList _ ta).reverse) =
        WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))) := by
    intro t
    rw [toList_assignAppend_symm, WordAssign.toList_dualEquiv_symm, toList_assignAppend_symm, List.reverse_append]
  have contract := E.rowZeroJunction_contract divides twoPower leftFine leftCoarse n hn ⟨x, hx⟩ ta tb
  have read1t := fun t => E.rowStringVec_read divides twoPower 1 ⟨x, hx⟩ t
  have read1 := E.rowStringVec_read divides twoPower 1 ⟨x, hx⟩ tb
  have readN := E.rowStringVec_read divides twoPower (n + 1) ⟨x, hx⟩ ta
  simp only at contract read1t read1 readN ⊢
  rw [map_sumOver, sumOver_eq_sum_wordAssign, map_mul, read1, readN]
  simp only [map_mul, hidx, read1t]
  rw [show (∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
      E.K.complexEmbedding ((E.rowZeroJunctionPacket divides twoPower n).stateEntry
        (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn)
        (WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
        (G ^ (1 + 1) * E.rowStringCostate divides twoPower ⟨x, hx⟩ 1 t)) =
      G ^ (1 + 1) * ∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
        E.K.complexEmbedding ((E.rowZeroJunctionPacket divides twoPower n).stateEntry
          (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn) (WordAssign.toList _
            ((assignAppend _ _).symm (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
          E.rowStringCostate divides twoPower ⟨x, hx⟩ 1 t by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring, contract]
  field_simp
  ring

end Zero

end SymPlGH.Decision.Even.Exist

module

public import SymPlGH.Even.Direct.RowStringRead

/-!
# The junctions of the row strings as paid states

See Theorem 14.1 (the junction `J_T(ω_B ⊗ ω_A)`), Lemmas 14.13 and 14.20. The stored row string of
degree `k + 1` is the stored string of degree
`k` without its closing pad, followed by the stored string of degree one (`rowStringWord_succ`). So the join of the
strings of degrees `k` and `1` into the string of degree `k + 1` caps the closing pad of the first by its vacuum and is
the identity on every other letter. The junction of the row strings of degree `k + 1` is the bend of this join: an
actual
state on the word `E_(k+1) (E_k E_1)^v`. Read against the string reads, the join multiplies them.

* `EvenTableLetters.rowJoin`, `rowJoin_read`: the join of two stored row strings and its read.
* `EvenTableLetters.rowJunctionPacket`, `rowJunctionState`: the junction of the row strings as a paid state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

/-- A read that is a product over the two first factors, against a map that is the identity on them, collapses to the
read of the last factor: `Σ_w c(w₁) λ(w₂) R(w₃) δ(w₁, p) δ(w₂, f) J(w₃, t) = c(p) λ(f) Σ_s R(s) J(s, t)`. -/
theorem sum_prodRead_oneOne {Pd F S Tt : Type} [Fintype Pd] [DecidableEq Pd] [Fintype F] [DecidableEq F] [Fintype S]
    (c : Pd → ℂ) (l : F → ℂ) (R : S → ℂ) (J : S → Tt → ℂ) (p : Pd) (f : F) (t : Tt) :
    ∑ w : Pd × (F × S), c w.1 * (l w.2.1 * R w.2.2) *
        ((1 : Matrix Pd Pd ℂ) w.1 p * ((1 : Matrix F F ℂ) w.2.1 f * J w.2.2 t)) =
      c p * (l f * ∑ s, R s * J s t) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single f]
    · simp only [Matrix.one_apply_eq, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    · intro g _ hg
      simp [Matrix.one_apply_ne hg]
    · simp
  · intro g _ hg
    simp [Matrix.one_apply_ne hg]
  · simp

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The join of two stored row strings** (Lemmas 14.13 and 14.20): the stored string of degree `k` followed by the
stored string of degree one, read as the stored string of degree `k + 1`. The closing pad of the first string is capped
by its vacuum; every other letter is kept. The paid map comes with its matrix. -/
def rowJoin : (k : ℕ) →
    Σ f : Matrix (E.rowStringChain divides twoPower (k + 1)).Index
        ((E.rowStringChain divides twoPower k).Index × (E.rowStringChain divides twoPower 1).Index) ℂ,
      ((E.rowStringChain divides twoPower k).packet.cut.tensor
        (E.rowStringChain divides twoPower 1).packet.cut).PaidMap (E.rowStringChain divides twoPower (k + 1)).packet.cut
            f
  | 0 => ⟨_, (NativeBodyPort.Reindex.leftUnit (NativeBodyPort.ofPacket (I := Fin q)
      (E.rowStringChain divides twoPower 1).packet)).chart.output
        ((padLastR D DL DR C (rowLetter C divides twoPower)).capPaid.tensor
          (NativePacketCut.PaidMap.identity (E.rowStringChain divides twoPower 1).packet.cut))⟩
  | k + 1 =>
      let rest := rowJoin k
      let Pp := NativeBodyPort.ofPacket (I := Fin q)
        (orientedSegment D DL DR C (rowPad D DL DR C divides twoPower) false).packet
      let PL := NativeBodyPort.ofPacket (I := Fin q)
        (orientedSegment D DL DR C (carryKey D DL DR (rowLetter C divides twoPower)) false).packet
      let PS := NativeBodyPort.ofPacket (I := Fin q) (E.rowStringChain divides twoPower k).packet
      let P1 := NativeBodyPort.ofPacket (I := Fin q) (E.rowStringChain divides twoPower 1).packet
      let R := (NativeBodyPort.Reindex.assocRight Pp (PL.tensor PS) P1).trans
        ((NativeBodyPort.Reindex.refl Pp).tensor (NativeBodyPort.Reindex.assocRight PL PS P1))
      let F := (NativePacketCut.PaidMap.identity Pp.cut).tensor
        ((NativePacketCut.PaidMap.identity PL.cut).tensor rest.2)
      ⟨_, R.symm.chart.input F⟩

/-- The matrix of the join at degree zero: the costate of the closing pad and the identity. -/
theorem rowJoin_zero_apply (b : (E.rowStringChain divides twoPower 1).Index)
    (a : (E.rowStringChain divides twoPower 0).Index × (E.rowStringChain divides twoPower 1).Index) :
    (E.rowJoin divides twoPower 0).1 b a =
      star ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) *
        (1 : Matrix (E.rowStringChain divides twoPower 1).Index (E.rowStringChain divides twoPower 1).Index ℂ) b
            a.2 := by
  change ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuumᴴ ⊗ₖ
    (1 : Matrix (E.rowStringChain divides twoPower 1).Index (E.rowStringChain divides twoPower 1).Index ℂ)) ((), b) a =
        _
  simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

/-- The matrix of the join at degree `k + 1`: the identity on the first pad and letter, and the join of degree `k`. -/
theorem rowJoin_succ_apply (k : ℕ) (b : (E.rowStringChain divides twoPower (k + 2)).Index)
    (a : (E.rowStringChain divides twoPower (k + 1)).Index × (E.rowStringChain divides twoPower 1).Index) :
    (E.rowJoin divides twoPower (k + 1)).1 b a =
      (1 : Matrix (entranceTableSegment D DL DR C (rowPad D DL DR C divides twoPower)).Index
          (entranceTableSegment D DL DR C (rowPad D DL DR C divides twoPower)).Index ℂ) b.1 a.1.1 *
        ((1 : Matrix Fine Fine ℂ) b.2.1 a.1.2.1 * (E.rowJoin divides twoPower k).1 b.2.2 (a.1.2.2, a.2)) := by
  change ((1 : Matrix (entranceTableSegment D DL DR C (rowPad D DL DR C divides twoPower)).Index
      (entranceTableSegment D DL DR C (rowPad D DL DR C divides twoPower)).Index ℂ) ⊗ₖ
    ((1 : Matrix Fine Fine ℂ) ⊗ₖ (E.rowJoin divides twoPower k).1)) b (a.1.1, (a.1.2.1, (a.1.2.2, a.2))) = _
  simp only [Matrix.kroneckerMap_apply]

/-- **The join multiplies the string reads** (Lemmas 14.13 and 14.20): the string read of degree `k + 1` applied to the
join is the product of the string reads of degrees `k` and `1`. -/
theorem rowJoin_read (x : Fin q) :
    ∀ k : ℕ, E.rowStringRead divides twoPower x (k + 1) ᵥ* (E.rowJoin divides twoPower k).1 =
      fun a => E.rowStringRead divides twoPower x k a.1 * E.rowStringRead divides twoPower x 1 a.2
  | 0 => by
      funext a
      simp only [Matrix.vecMul, dotProduct, E.rowJoin_zero_apply divides twoPower, Matrix.one_apply]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change _ = star ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) * _
      exact mul_comm _ _
  | k + 1 => by
      funext a
      have ih := congrFun (rowJoin_read x k) (a.1.2.2, a.2)
      simp only [Matrix.vecMul, dotProduct] at ih ⊢
      refine Eq.trans ?_ ((sum_prodRead_oneOne (fun p => star ((padFirstR D DL DR C
        (rowLetter C divides twoPower)).vacuum p ())) (rowReading C x) (E.rowStringRead divides twoPower x (k + 1))
        (E.rowJoin divides twoPower k).1 a.1.1 a.1.2.1 (a.1.2.2, a.2)).trans ?_)
      · refine Finset.sum_congr rfl fun w _ => ?_
        exact congrArg₂ (· * ·) rfl (E.rowJoin_succ_apply divides twoPower k w a)
      · refine (congrArg (fun t => star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1.1 ()) *
          (rowReading C x a.1.2.1 * t)) ih).trans ?_
        change _ = star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1.1 ()) *
          (rowReading C x a.1.2.1 * E.rowStringRead divides twoPower x k a.1.2.2) *
            E.rowStringRead divides twoPower x 1 a.2
        ring

/-- The letters of the join word are old letters. -/
theorem rowJoinWord_old (k : ℕ) :
    ∀ a ∈ rowStringWord D DL DR C divides twoPower k ++ rowStringWord D DL DR C divides twoPower 1,
      a.1 ∈ E.oldLetters := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact E.rowStringWord_old divides twoPower k a ha
  · exact E.rowStringWord_old divides twoPower 1 a ha

/-- **The word packet of a junction of the row strings** (Section 14): the stored string of degree `k + 1`,
followed by the dual of the stored strings of degrees `k` and `1`. -/
def rowJunctionPacket (k : ℕ) :=
  E.appendChain (E.rowStringChain divides twoPower (k + 1))
    (WordChain.dual (E.rowJoinWord_old divides twoPower k)
      (E.appendChain (E.rowStringChain divides twoPower k) (E.rowStringChain divides twoPower 1)))

/-- **The junction of the row strings** (Section 14): the bend of the join of the stored
strings of degrees `k` and `1`, an actual state on the cut of the word of the junction with the vector of the join. -/
def rowJunctionState (k : ℕ) :
    (NativePacketCut.empty D.residuePalette embed).PaidMap (E.rowJunctionPacket divides twoPower k).packet.cut
      (Matrix.of fun (w : (E.rowStringChain divides twoPower (k + 1)).Index ×
        ((E.rowStringChain divides twoPower k).Index × (E.rowStringChain divides twoPower 1).Index)) (_ : Unit) =>
          (E.rowJoin divides twoPower k).1 w.1 w.2) :=
  (E.rowJoin divides twoPower k).2.bend

end EvenTableLetters

end SymPlGH.Record.Direct

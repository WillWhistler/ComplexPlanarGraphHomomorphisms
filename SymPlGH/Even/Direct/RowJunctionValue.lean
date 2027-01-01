module

public import SymPlGH.Even.Direct.RowZeroJunction

/-!
# The junctions of the row strings read against the string costates

See Section 14. A junction is the bend
of a paid map `μ` from the cuts of two stored strings to the cut of a third. When the string read of the third applied
to
`μ` is `κ` times the product of the string reads of the first two, the compressed junction state, contracted over the
assignments of the third string with the costate of its read (the conjugate coordinates of the string applied to the
read), is the payment of the state times `κ` times the costates of the first two strings: the junction identity of the
entrance.

* `EvenTableLetters.bend_costateContract`: the contraction of a bent paid map.
* `EvenTableLetters.rowStringCostate`: the costate of the string read on a stored row string.
* `EvenTableLetters.rowJunction_contract`, `rowZeroJunction_contract`: the junction identities of the row strings.
* `EvenTableLetters.edge_rowContract`: the row half of the edge identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

omit [Nonempty (Fin q)] in
/-- Entries that are coordinate expansions, contracted with a functional that the coordinates carry to `R`, sum to the
pairing of the expansion coefficients with `R`. -/
theorem sum_entry_contract {Tt Cc : Type} [Fintype Tt] [Fintype Cc] (Ev S : Tt → ℂ) (coord : Tt → Cc → ℂ)
    (g R : Cc → ℂ) (m : ℂ) (hE : ∀ t, Ev t = m * ∑ c, coord t c * g c)
    (inner : ∀ c, ∑ t, coord t c * S t = R c) :
    ∑ t, Ev t * S t = m * ∑ c, g c * R c := by
  calc ∑ t, Ev t * S t = ∑ t, ∑ c, m * (g c * (coord t c * S t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hE t, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = ∑ c, ∑ t, m * (g c * (coord t c * S t)) := Finset.sum_comm
    _ = m * ∑ c, g c * R c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← inner c, Finset.mul_sum, Finset.mul_sum]

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **A bent paid map read against the string costates** (Section 14): for the bend of a paid map `μ` from
the cuts of the word packets `Y_a` and `Y_b` to the cut of `Y_c`, with `R_c ᵥ* μ = κ (R_a ⊗ R_b)`, the compressed state
on `V_c (V_a V_b)^v`, contracted over the assignments of `V_c` with the costate of `R_c`, is its payment times `κ` times
the costates of `R_a` and `R_b`. -/
theorem bend_costateContract {Vc Va Vb : Word} (Yc : E.WordPacket Vc) (Ya : E.WordPacket Va) (Yb : E.WordPacket Vb)
    (old : ∀ a ∈ Va ++ Vb, a.1 ∈ E.oldLetters) {f : Matrix Yc.Index (Ya.Index × Yb.Index) ℂ}
    (μ : (Ya.packet.cut.tensor Yb.packet.cut).PaidMap Yc.packet.cut f)
    (Rc : Yc.Index → ℂ) (Ra : Ya.Index → ℂ) (Rb : Yb.Index → ℂ) (κ : ℂ)
    (read : Rc ᵥ* f = κ • prodVec Ra Rb) (ta : WordAssign E.dim Va) (tb : WordAssign E.dim Vb) :
    ∑ t : WordAssign E.dim Vc,
      E.K.complexEmbedding ((E.appendChain Yc (WordChain.dual old (E.appendChain Ya Yb))).stateEntry μ.bend
        (WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
        ∑ c, star (Yc.coord t c) * Rc c =
      (NativePacketCut.empty D.residuePalette embed).multiplier
          (E.appendChain Yc (WordChain.dual old (E.appendChain Ya Yb))).packet.cut μ.bend.scale * κ *
        ((∑ a, star (Ya.coord ta a) * Ra a) * ∑ b, star (Yb.coord tb b) * Rb b) := by
  set mult := (NativePacketCut.empty D.residuePalette embed).multiplier
    (E.appendChain Yc (WordChain.dual old (E.appendChain Ya Yb))).packet.cut μ.bend.scale with hmult
  let g : Yc.Index → ℂ := fun c => ∑ a, ∑ b, star (Ya.coord ta a) * star (Yb.coord tb b) * f c (a, b)
  have entry : ∀ t, E.K.complexEmbedding ((E.appendChain Yc (WordChain.dual old (E.appendChain Ya Yb))).stateEntry
      μ.bend (WordAssign.toList _ ((assignAppend _ _).symm
        (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) =
      mult * ∑ c, Yc.coord t c * g c := by
    intro t
    refine (WordChain.stateEntry_read (E.appendChain Yc (WordChain.dual old (E.appendChain Ya Yb))) μ.bend _).trans ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    change ∑ w : Yc.Index × (Ya.Index × Yb.Index), ((Yc.coord ⊗ₖ
        (WordChain.dual old (E.appendChain Ya Yb)).coord).submatrix
      (assignAppend _ _) id) ((assignAppend _ _).symm
        (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))) w * f w.1 w.2 = _
    simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, id, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
      WordChain.dual_coord]
    change ∑ c, ∑ a, ∑ b, Yc.coord t c * star (((Ya.coord ⊗ₖ Yb.coord).submatrix (assignAppend _ _) id)
      ((assignAppend _ _).symm (ta, tb)) (a, b)) * f c (a, b) = _
    simp only [Matrix.submatrix_apply, id, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, star_mul', g,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have iso : Yc.coordᴴ * Yc.coord = 1 := (Yc.transport true).iso
  have orth : ∀ c' c, ∑ t, star (Yc.coord t c') * Yc.coord t c = if c' = c then 1 else 0 := by
    intro c' c
    have h := congrFun (congrFun iso c') c
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have inner : ∀ c, ∑ t, Yc.coord t c * ∑ c', star (Yc.coord t c') * Rc c' = Rc c := by
    intro c
    calc ∑ t, Yc.coord t c * ∑ c', star (Yc.coord t c') * Rc c'
        = ∑ c', (∑ t, star (Yc.coord t c') * Yc.coord t c) * Rc c' := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = Rc c := by
          simp only [orth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hread : ∀ a b, ∑ c, Rc c * f c (a, b) = κ * (Ra a * Rb b) := by
    intro a b
    have h := congrFun read (a, b)
    simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, prodVec] using h
  refine (sum_entry_contract _ (fun t => ∑ c', star (Yc.coord t c') * Rc c') Yc.coord g Rc mult entry inner).trans ?_
  calc mult * ∑ c, g c * Rc c =
        mult * ∑ a, ∑ b, star (Ya.coord ta a) * star (Yb.coord tb b) * ∑ c, Rc c * f c (a, b) := by
        congr 1
        simp only [g, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = _ := by
        simp only [hread]
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

/-- **The costate of the string read on a stored row string** (Lemmas 14.13 and 14.20): at an assignment of the
string of degree `k`, the conjugate coordinates of the string applied to the string read at the colour `x`. -/
def rowStringCostate (x : Fin q) (k : ℕ) (t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower k)) : ℂ :=
  ∑ a, star ((E.rowStringChain divides twoPower k).coord t a) * E.rowStringRead divides twoPower x k a

/-- **The junction identity of the row strings of degree `k + 1`** (Section 14): the compressed junction,
contracted over the assignments of the string of degree `k + 1` with its costate at the colour `x`, is the payment of
the
junction times the costates of the strings of degrees `k` and one. -/
theorem rowJunction_contract (k : ℕ) (x : Fin q) (ta : WordAssign E.dim (rowStringWord D DL DR C divides twoPower k))
    (tb : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1)) :
    ∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower (k + 1)),
      E.K.complexEmbedding ((E.rowJunctionPacket divides twoPower k).stateEntry (E.rowJunctionState divides twoPower k)
        (WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
        E.rowStringCostate divides twoPower x (k + 1) t =
      (NativePacketCut.empty D.residuePalette embed).multiplier (E.rowJunctionPacket divides twoPower k).packet.cut
          (E.rowJunctionState divides twoPower k).scale *
        (E.rowStringCostate divides twoPower x k ta * E.rowStringCostate divides twoPower x 1 tb) := by
  have h := E.bend_costateContract (E.rowStringChain divides twoPower (k + 1)) (E.rowStringChain divides twoPower k)
    (E.rowStringChain divides twoPower 1) (E.rowJoinWord_old divides twoPower k) (E.rowJoin divides twoPower k).2
    (E.rowStringRead divides twoPower x (k + 1)) (E.rowStringRead divides twoPower x k)
    (E.rowStringRead divides twoPower x 1) 1 (by rw [one_smul]; exact E.rowJoin_read divides twoPower x k) ta tb
  rw [mul_one] at h
  exact h

/-- **The junction identity of the row strings at grade zero** (Theorem 14.1 and Lemmas 14.13 and 14.20): the compressed
junction of degree one, contracted over the assignments of the string of degree one with its costate at the colour `x`,
is the payment of the junction times its constant times the costates of the strings of degrees `n + 1` and one. -/
theorem rowZeroJunction_contract
    (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
    [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
    (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
    [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]
    (n : ℕ) (hn : (leftPower n + 1) % period = 1 % period) (x : Fin q)
    (ta : WordAssign E.dim (rowStringWord D DL DR C divides twoPower (n + 1)))
    (tb : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1)) :
    ∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
      E.K.complexEmbedding ((E.rowZeroJunctionPacket divides twoPower n).stateEntry
        (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn)
        (WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
        E.rowStringCostate divides twoPower x 1 t =
      (NativePacketCut.empty D.residuePalette embed).multiplier (E.rowZeroJunctionPacket divides twoPower n).packet.cut
          (E.rowZeroJunctionState divides twoPower leftFine leftCoarse n hn).scale *
        zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n *
        (E.rowStringCostate divides twoPower x (n + 1) ta * E.rowStringCostate divides twoPower x 1 tb) :=
  E.bend_costateContract (E.rowStringChain divides twoPower 1) (E.rowStringChain divides twoPower (n + 1))
    (E.rowStringChain divides twoPower 1) (E.rowJoinWord_old divides twoPower (n + 1))
    (E.rowZeroJoin divides twoPower leftFine leftCoarse n hn).2
    (E.rowStringRead divides twoPower x 1) (E.rowStringRead divides twoPower x (n + 1))
    (E.rowStringRead divides twoPower x 1) (zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n)
    (E.rowZeroJoin_read divides twoPower leftFine leftCoarse n hn x) ta tb

/-- **The row half of the edge identity** (Theorem 14.1 and Lemma 14.13): the compressed edge state, contracted over
the assignments of the row string of degree one with the costate of the string read at the colour `x`, is its payment
times the reading `Λ(x)` applied to the conjugate class coordinates of the column string of degree one. -/
theorem edge_rowContract
    (t₀ : WordAssign E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)))) (x : Fin q) :
    ∑ t₁ : WordAssign E.dim (paddedWordR D DL DR C (stringLabel C divides twoPower 1)),
      E.K.complexEmbedding ((E.edgePacket divides twoPower).stateEntry (E.edgeState divides twoPower)
        (WordAssign.toList _ ((assignAppend _ _).symm (t₀, t₁)))) *
        E.rowStringCostate divides twoPower x 1 t₁ =
      (NativePacketCut.empty D.residuePalette embed).multiplier (E.edgePacket divides twoPower).packet.cut
          (E.edgeState divides twoPower).scale *
        ∑ c, star (E.classCoord divides twoPower 1 c (WordAssign.dualEquiv _ t₀)) * rowReading C x c := by
  let Y := E.paddedChainR (stringLabel C divides twoPower 1)
  let vF := (padFirstR D DL DR C (stringLabel C divides twoPower 1)).vacuum
  let vL := (padLastR D DL DR C (stringLabel C divides twoPower 1)).vacuum
  have iso : Y.coordᴴ * Y.coord = 1 := (Y.transport true).iso
  have orth : ∀ a b, ∑ t, star (Y.coord t a) * Y.coord t b = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun iso a) b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have normF : ∑ p, star (vF p ()) * vF p () = 1 := by
    have h := congrFun (congrFun (padFirstR D DL DR C (stringLabel C divides twoPower 1)).norm ()) ()
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using h
  have normL : ∑ p, star (vL p ()) * vL p () = 1 := by
    have h := congrFun (congrFun (padLastR D DL DR C (stringLabel C divides twoPower 1)).norm ()) ()
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using h
  have inner : ∀ c, ∑ t₁, E.classCoordR divides twoPower c t₁ * E.rowStringCostate divides twoPower x 1 t₁ =
      rowReading C x c := by
    intro c
    have hR : ∀ t₁, E.rowStringCostate divides twoPower x 1 t₁ =
        ∑ a, star (Y.coord t₁ a) * E.rowStringRead divides twoPower x 1 a := fun _ => rfl
    calc ∑ t₁, E.classCoordR divides twoPower c t₁ * E.rowStringCostate divides twoPower x 1 t₁
        = ∑ a, ∑ b, padInsertR D DL DR C (stringLabel C divides twoPower 1) b c *
            E.rowStringRead divides twoPower x 1 a * ∑ t₁, star (Y.coord t₁ a) * Y.coord t₁ b := by
          simp only [hR, classCoordR, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = ∑ a, padInsertR D DL DR C (stringLabel C divides twoPower 1) a c *
            E.rowStringRead divides twoPower x 1 a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = rowReading C x c := by
          change ∑ a : _ × (Fine × _), vF a.1 () * ((1 : Matrix Fine Fine ℂ) a.2.1 c * vL a.2.2 ()) *
            (star (vF a.1 ()) * (rowReading C x a.2.1 * star (vL a.2.2 ()))) = _
          simp only [Fintype.sum_prod_type, Matrix.one_apply]
          have step : ∀ p, ∑ l, ∑ p₀, vF p () * ((if l = c then 1 else 0) * vL p₀ ()) *
                (star (vF p ()) * (rowReading C x l * star (vL p₀ ()))) =
              star (vF p ()) * vF p () * rowReading C x c * ∑ p₀, star (vL p₀ ()) * vL p₀ () := by
            intro p
            rw [Finset.sum_eq_single c]
            · simp only [ite_true, one_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p₀ _ => ?_
              ring
            · intro l _ hl
              simp [hl]
            · simp
          rw [Finset.sum_congr rfl fun p _ => step p, ← Finset.sum_mul, ← Finset.sum_mul, normF, normL, one_mul,
            mul_one]
  refine (Finset.sum_congr rfl fun t₁ _ => congrArg (· * E.rowStringCostate divides twoPower x 1 t₁)
    (E.edge_stateEntry_read divides twoPower t₀ t₁)).trans ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← inner c, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  ring

end EvenTableLetters

end SymPlGH.Record.Direct

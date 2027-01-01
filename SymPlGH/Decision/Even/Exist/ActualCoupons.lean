module

public import SymPlGH.Even.Direct.CompletedCoupons

/-!
# The completed coupon of an actual state

Section 14 and Lemma 14.20, read for Section 42 (the expansion is bent to a state on `Y = Z_i X Z_k^∨`, which
is required to equal `∑_ν J_ν(ω_{B_ν} ⊗ ω_{A_ν})`, and both naturality equations and allowedness of each `J_ν`
are checked). An actual state
of the table on a word of old letters based at the source one is the compression of a placed map `G` from the empty
word. Recast to the word of the packet of the word and followed by the occupied projector of its cut, `G` is a paid map
on that cut (`paidOfPlaced`), and the compressed state of that paid map is the actual state times the scale of the
projector (`stateEntry_paidOfPlaced`). The completed coupon of the paid state
(`EvenTableLetters.completedCoupon_of_state`) is therefore a completed coupon of the actual state
(`completedCoupon_of_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {V : Word}

/-- A function composed with a cast that equals `g` gives `f` when `g` is composed with the inverse
    cast. -/
theorem comp_finCast_symm {α : Type} {n m : ℕ} (f : Fin m → α) (g : Fin n → α) (h : n = m)
    (e : f ∘ Fin.cast h = g) : g ∘ Fin.cast h.symm = f := by
  subst e
  funext i
  simp

/-- **A placed map from the empty word to the physical word of `V`, recast to the word and the currents of a packet
of `V`.** -/
def recastToPacket (Y : E.WordPacket V)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) :
    MarkedRectangularOperator D.residuePalette (Fin.elim0 : Fin 0 → Bool) Y.word 0 Y.currents :=
  recastOperator G (rfl : 0 = (wordFine E.fine []).length) Y.length.symm (funext fun i => i.elim0)
    (comp_finCast_symm Y.word _ Y.length (EvenTableLetters.get_of_ofFn Y.word _ Y.fine Y.length))
    (funext fun i => i.elim0)
    (comp_finCast_symm Y.currents _ Y.length (EvenTableLetters.currentAt_of_ofFn Y.currents _ Y.current Y.length))

/-- The vector on the cut of a packet of a placed map from the empty word: the adjoint chart applied to its table,
divided by the gauge of the cut. -/
def placedVec (Y : E.WordPacket V)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) : Y.Index → ℂ := fun x =>
  ((Y.packet.cut.gauge : ℂ))⁻¹ *
    (Y.packet.cut.chartᴴ * (recastToPacket Y G).table.map D.presentation.field.complexEmbedding) x Fin.elim0

/-- The multiplier of the empty cut at a unit is its complex embedding times the gauge. -/
theorem empty_multiplier (Y : E.WordPacket V) (s : D.presentation.field.Kˣ) :
    (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier Y.packet.cut s =
      D.presentation.field.complexEmbedding (s : D.presentation.field.K) * (Y.packet.cut.gauge : ℂ) := by
  simp [NativePacketCut.multiplier, NativePacketCut.empty]

/-- **A placed map from the empty word followed by the occupied projector of the cut of a packet is paid on the cut**
(Theorem 14.1): its read is the projection of the chart applied to the table, which is the chart applied to `placedVec`
times the multiplier of the projector. -/
def paidOfPlaced (Y : E.WordPacket V)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) :
    (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
      (Matrix.of fun x (_ : Unit) => placedVec Y G x) where
  placed := (recastToPacket Y G).series Y.packet.cut.projector
  scale := Y.packet.cut.projectorScale
  read := by
    have hv : (Matrix.of fun x (_ : Unit) => placedVec Y G x) *
        (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).chartᴴ =
        ((Y.packet.cut.gauge : ℂ))⁻¹ • (Y.packet.cut.chartᴴ *
          (recastToPacket Y G).table.map D.presentation.field.complexEmbedding) := by
      ext w x
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      simp [Matrix.mul_apply, placedVec, NativePacketCut.empty, MarkedRectangularOperator.emptyPacketChart]
    have hg : ((Y.packet.cut.gauge : ℂ)) ≠ 0 := Units.ne_zero _
    rw [MarkedRectangularOperator.table_map_series, Y.packet.cut.projectorRead, Matrix.mul_assoc, hv,
      empty_multiplier, Matrix.mul_smul, smul_smul, Matrix.smul_mul, mul_assoc, mul_inv_cancel₀ hg, mul_one,
      Matrix.mul_assoc]

/-- **The compressed state of the paid map is the actual state times the scale of the projector** (Theorem 14.1). -/
theorem stateEntry_paidOfPlaced (Y : E.WordPacket V)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) (t : WordAssign E.dim V) :
    Y.stateEntry (paidOfPlaced Y G) (WordAssign.toList V t) =
      E.ι (Y.packet.cut.projectorScale : D.presentation.field.K) *
        compress E.ι E.fine E.embed [] V G.table (WordAssign.toList V t) [] := by
  apply E.K.complexEmbedding_injective
  rw [Y.stateEntry_read, map_mul, E.ι_emb]
  change (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier Y.packet.cut
    Y.packet.cut.projectorScale * _ = _
  rw [empty_multiplier]
  -- the compression of `G` in the coordinates of the packet
  have hc : E.K.complexEmbedding (compress E.ι E.fine E.embed [] V G.table (WordAssign.toList V t) []) =
      ∑ y : Fin Y.arity → Fin q ⊕ Fin q, star ((Y.packet.cut.chart * Y.coordᴴ) y t) *
        D.presentation.field.complexEmbedding ((recastToPacket Y G).table y Fin.elim0) := by
    unfold compress
    rw [map_sum]
    let ey : (Fin Y.arity → Fin q ⊕ Fin q) ≃ (Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) :=
      Equiv.arrowCongr (finCongr Y.length.symm) (Equiv.refl _)
    rw [← ey.sum_comp]
    have : IsEmpty (Fin (wordFine E.fine []).length) := ⟨fun i => by have := i.isLt; simp [wordFine] at this⟩
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_unique]
    have hx : List.ofFn (default : Fin (wordFine E.fine []).length → Fin q ⊕ Fin q) = [] := by
      simp [wordFine]
    have hey : List.ofFn (ey y) = List.ofFn y := by
      change List.ofFn (y ∘ Fin.cast Y.length) = _
      exact ofFn_comp_cast _ _
    rw [hx, hey]
    simp only [wordEmbed, mul_one, map_mul, E.star_emb, E.ι_emb]
    rw [Y.embedRead t y]
    have hrec : (recastToPacket Y G).table y Fin.elim0 = G.table (ey y) default := by
      refine (recastOperator_table G _ _ _ _ _ _ y Fin.elim0).trans ?_
      exact congrArg _ (Subsingleton.elim _ _)
    rw [hrec]
  rw [hc]
  have hg : ((Y.packet.cut.gauge : ℂ)) ≠ 0 := Units.ne_zero _
  simp only [Matrix.mulVec, dotProduct, placedVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  field_simp

/-- **The completed coupon of an actual state** (for Lemma 14.20): for an actual state `e` of the table on
a word `V` of old letters based at the source one, there are currents `M_A` of `Bank_L` and `M_B` of `Bank_R` and an
actual state of the table on `V ++ [(M_A, false), (M_B, false)]`, natural for both strands, whose contraction with the
flagged vacua of `M_A` and `M_B` is a nonzero multiple of `e`. -/
theorem completedCoupon_of_actual (old : ∀ a ∈ V, a.1 ∈ E.oldLetters) (based : PathChain E.letterPath 1 V)
    {e : List ℕ → E.K.K} (he : E.ActualState V e) :
    ∃ (a : DL.Label) (b : DR.Label) (J : List ℕ → E.K.K) (σ : E.K.K), σ ≠ 0 ∧
      E.ActualState (V ++ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a, false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b, false)]) J ∧
      (∀ s, IsNaturalState E.dim q (E.pass s) (V ++
        [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a, false),
          (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b, false)]) J) ∧
      ∀ o, Valid E.dim V o →
        ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a)),
          ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b)),
            J (o ++ [x.val, y.val]) * E.vacStateL a [x.val] * E.vacStateR b [y.val] = σ * e o := by
  obtain ⟨Y⟩ := E.exists_wordPacket V old based
  obtain ⟨G, σ₀, hσ₀, hG⟩ := he
  obtain ⟨a, b, J, σ, hσ, hact, hnat, hlaw⟩ := EvenTableLetters.completedCoupon_of_state Y (paidOfPlaced Y G)
  have hι : E.ι (Y.packet.cut.projectorScale : D.presentation.field.K) ≠ 0 :=
    (map_ne_zero E.ι).mpr (Units.ne_zero _)
  refine ⟨a, b, J, σ * E.ι (Y.packet.cut.projectorScale : D.presentation.field.K) * σ₀⁻¹,
    mul_ne_zero (mul_ne_zero hσ hι) (inv_ne_zero hσ₀), hact, hnat, fun o vo => ?_⟩
  obtain ⟨t, rfl⟩ := exists_wordAssign_of_valid vo
  rw [hlaw _ vo, stateEntry_paidOfPlaced, hG _ vo]
  field_simp

end SymPlGH.Decision.Even.Exist

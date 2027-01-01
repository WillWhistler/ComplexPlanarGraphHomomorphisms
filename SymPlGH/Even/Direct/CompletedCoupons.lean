module

public import SymPlGH.Even.Direct.Table.TableWordStates
public import SymPlGH.Even.Direct.Table.TableProductsR
public import SymPlGH.Problem.NativePacket.NativePacketCompletedState
public import SymPlGH.Problem.Native.NativeRootedBody

@[expose] public section

attribute [local simp] Function.swap

/-!
# The completed coupons of the entrance catalogue

See Section 14. An actual filled state `ψ` on
a word `V` of old letters based at the source one is completed by Lemma 14.20 to `J_ψ(ω_(N_B) ⊗ ω_(N_A))`, with `J_ψ`
natural for both strands. Bent by the genuine cups of the inverse currents, `J_ψ` is an actual state of the table
on `V ++ [(M_A, false), (M_B, false)]`, natural for both strands; contracted with the flagged vacua of `M_A` and
`M_B` (the vacua of `N_A = M_A^v` and `N_B = M_B^v`) it is a nonzero multiple of `ψ`.

* `EvenTableLetters.WordChain.stateEntry_natural`: a natural vector gives a natural state of the table.
* `EvenTableLetters.bankChain`: the word of two bank letters as one packet.
* `EvenTableLetters.completedCoupon_of_state`: the completed coupon of one actual state on a word.
* `EvenTableLetters.exists_completedCoupons`: the completed coupons of a finite family of actual states.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix Kronecker

section Blocks

/-- **A state natural for the inverse passage is natural for the passage** (Theorem 14.1): if the inverse of a
unitary passage `P` carries the unit flip to the state `F`, every block of `P` fixes `F` on the diagonal and kills
it off the diagonal. -/
theorem passageBlock_mulVec_of_unitNatural {Idx H : Type} [Fintype Idx] [DecidableEq Idx] [Fintype H]
    [DecidableEq H] (P : Matrix (Idx × H) (H × Idx) ℂ) (F : Matrix Idx Unit ℂ) (unit : P * Pᴴ = 1)
    (nat : MatrixPassNatural unitCarrierPassage Pᴴ F) (j i : H) :
    passageBlock P j i *ᵥ (fun x => F x ()) = if j = i then (fun x => F x ()) else 0 := by
  have col : Pᴴ *ᵥ (fun r : Idx × H => F r.1 () * (if r.2 = i then 1 else 0)) =
      fun r => (if r.1 = i then 1 else 0) * F r.2 () := by
    funext ⟨h, x⟩
    have e := congrFun (congrFun nat (h, x)) ((), i)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Fintype.sum_unique] at e
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Eq.trans ?_ (e.trans ?_)
    · refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i <;> simp [hj]
    · simp only [unitCarrierPassage, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hh : h = i
      · subst hh; simp
      · simp [hh]
  have back := congrArg (fun z => P *ᵥ z) col
  simp only [Matrix.mulVec_mulVec, unit, Matrix.one_mulVec] at back
  funext x'
  have e := congrFun back (x', j)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at e
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at e
  have e2 : ∑ x, P (x', j) (i, x) * F x () = if j = i then F x' () else 0 := by
    rw [e, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [Matrix.mulVec, dotProduct]
  simp only [passageBlock]
  rw [e2]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Naturality depends only on the blocks in range. -/
theorem IsNaturalState.congr_blocks_range {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h h' : Blocks K}
    {W : Word} {t : List ℕ → K}
    (agree : ∀ x ∈ W, ∀ j i, j < n → i < n → ∀ a b, a < dim x.1 → b < dim x.1 → h x j i a b = h' x j i a b)
    (nat : IsNaturalState dim n h W t) : IsNaturalState dim n h' W t := by
  intro i j hi hj y' vy'
  rw [← nat i j hi hj y' vy']
  exact sumOver_congr dim W fun y vy => by rw [wordBlock_congr_blocks W agree j i hi y' y vy' vy]

end Blocks

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable {E : EvenTableLetters D DL DR C} {V : Word} {src : NativeSourceUnit period phasePeriod}

/-- **A natural vector gives a natural state** (for Lemma 14.20): if the vector of a placed state on a word
packet is fixed by the diagonal blocks of the passage of a strand and killed by the others, its compression is a
natural state of the table for that strand. -/
theorem WordChain.stateEntry_natural (Y : E.WordChain V src) {v : Y.Index → ℂ}
    (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
      (Matrix.of fun x (_ : Unit) => v x)) (s : Bool)
    (hv : ∀ j i, passageBlock (packetPassage Y.packet s).operator j i *ᵥ v = if j = i then v else 0) :
    IsNaturalState E.dim q (E.pass s) V (Y.stateEntry st) := by
  set c := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier Y.packet.cut
    st.scale
  have nat := isNaturalState_of_transport (E.passMatrix s) V (Y.transport s) (c • v)
    (fun j i => by rw [Matrix.mulVec_smul, hv j i]; split_ifs <;> simp)
    (fun y => E.K.complexEmbedding (Y.stateEntry st y))
    (fun y => by rw [Y.stateEntry_read st y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul])
  apply IsNaturalState.of_map E.K.complexEmbedding_injective
  refine IsNaturalState.congr_blocks_range (fun x _ j i hj hi a b ha hb => ?_) nat
  exact natBlock_passMatrix E s x j i a b hj hi ha hb

variable (E)

/-- **The word of two bank letters as one packet** (Theorem 14.1): the selected packets of a current of `Bank_L` and
of a current of `Bank_R` at the source one, in succession. -/
def bankChain (a : DL.Label) (b : DR.Label) :
    E.WordPacket [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a, false),
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b, false)] :=
  E.consChain (bankKey DL DR false a) false (E.consChain (bankKey DL DR true b) false E.emptyChain)

end EvenTableLetters

/-- Regrouping a fivefold sum by moving the sums over `x` and `y` inside. -/
theorem sum_regroup {X Y W A B : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype A] [Fintype B]
    (c : W → ℂ) (g : X → A → ℂ) (h : Y → B → ℂ) (f : W → A → B → ℂ) (p : X → ℂ) (r : Y → ℂ) :
    ∑ x, ∑ y, (∑ w, ∑ α, ∑ β, c w * (g x α * h y β) * f w α β) * p x * r y =
      ∑ w, ∑ α, ∑ β, c w * f w α β * ((∑ x, g x α * p x) * (∑ y, h y β * r y)) := by
  have lhs : ∑ x, ∑ y, (∑ w, ∑ α, ∑ β, c w * (g x α * h y β) * f w α β) * p x * r y =
      ∑ z : X × Y × W × A × B, c z.2.2.1 * (g z.1 z.2.2.2.1 * h z.2.1 z.2.2.2.2) * f z.2.2.1 z.2.2.2.1 z.2.2.2.2 *
        p z.1 * r z.2.1 := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
  have rhs : ∑ w, ∑ α, ∑ β, c w * f w α β * ((∑ x, g x α * p x) * (∑ y, h y β * r y)) =
      ∑ z : W × A × B × X × Y, c z.1 * f z.1 z.2.1 z.2.2.1 *
        (g z.2.2.2.1 z.2.1 * p z.2.2.2.1 * (h z.2.2.2.2 z.2.2.1 * r z.2.2.2.2)) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_comm
  rw [lhs, rhs]
  refine Fintype.sum_equiv
    { toFun := fun z => (z.2.2.1, z.2.2.2.1, z.2.2.2.2, z.1, z.2.1)
      invFun := fun z => (z.2.2.2.1, z.2.2.2.2, z.1, z.2.1, z.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun z => ?_
  simp only [Equiv.coe_fn_mk]
  ring

namespace EvenTableLetters

variable {E : EvenTableLetters D DL DR C} {V : Word}

/-- **The completed coupon of an actual state on a word** (Lemma 14.20): for an actual filled state on a word
`V` of old letters based at the source one, there are currents `M_A` of `Bank_L` and `M_B` of `Bank_R` and an
actual state of the table on `V ++ [(M_A, false), (M_B, false)]`, natural for both strands, whose contraction with
the flagged vacua of `M_A` and `M_B` is a nonzero multiple of the given state. -/
theorem completedCoupon_of_state (Y : E.WordPacket V) {ψ : Y.Index → ℂ}
    (state : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
      (Matrix.of fun x (_ : Unit) => ψ x)) :
    ∃ (a : DL.Label) (b : DR.Label) (e : List ℕ → E.K.K) (σ : E.K.K), σ ≠ 0 ∧
      E.ActualState (V ++ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a, false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b, false)]) e ∧
      (∀ s, IsNaturalState E.dim q (E.pass s) (V ++
        [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a, false),
          (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b, false)]) e) ∧
      ∀ o, Valid E.dim V o →
        ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a)),
          ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b)),
            e (o ++ [x.val, y.val]) * E.vacStateL a [x.val] * E.vacStateR b [y.val] = σ * Y.stateEntry state o := by
  obtain ⟨a, b, F, ⟨paidF⟩, nat_l, natR, val⟩ := DL.exists_packetCompletedState DR Y.packet state
  let Z := E.appendChain Y (E.bankChain a b)
  let PY := NativeBodyPort.ofPacket Y.packet
  let PA := NativeBodyPort.ofPacket (entranceTableSegment D DL DR C (bankKey DL DR false a)).packet
  let PB := NativeBodyPort.ofPacket (entranceTableSegment D DL DR C (bankKey DL DR true b)).packet
  let P0 : (NativeBodyPort.empty : NativeBodyPort D.residuePalette D.presentation.field.complexEmbedding (Fin q)).Paid
      ((PY.tensor PA).tensor PB) := ⟨F, paidF, fun side => by cases side; exact nat_l; exact natR⟩
  let P1 := (P0.outputAlong (NativeBodyPort.Reindex.assocRight PY PA PB)).outputAlong
    ((NativeBodyPort.Reindex.refl PY).tensor
      ((NativeBodyPort.Reindex.refl PA).tensor (NativeBodyPort.Reindex.rightUnit PB).symm))
  let v : Z.Index → ℂ := fun x => P1.matrix x ()
  let st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Z.packet.cut
      (Matrix.of fun x (_ : Unit) => v x) := P1.payment
  have hvF : ∀ w α β, v (w, (α, (β, ()))) = F ((w, α), β) () := fun _ _ _ => rfl
  have adj : ∀ s, (packetPassage Z.packet s).operatorᴴ =
      (PY.tensor (PA.tensor (PB.tensor NativeBodyPort.empty))).inverse s := by
    intro s
    cases s
    · change (successiveCarrierPassage Y.packet.left.operator (successiveCarrierPassage
        (entranceTableSegment D DL DR C (bankKey DL DR false a)).packet.left.operator (successiveCarrierPassage
          (entranceTableSegment D DL DR C (bankKey DL DR true b)).packet.left.operator
            (unitCarrierPassage (H := Fin q))ᴴ)))ᴴ = _
      rw [successiveCarrierPassage_adjoint, successiveCarrierPassage_adjoint, successiveCarrierPassage_adjoint,
        Matrix.conjTranspose_conjTranspose]
      rfl
    · change (successiveCarrierPassage Y.packet.right.operator (successiveCarrierPassage
        (entranceTableSegment D DL DR C (bankKey DL DR false a)).packet.right.operator (successiveCarrierPassage
          (entranceTableSegment D DL DR C (bankKey DL DR true b)).packet.right.operator
            (unitCarrierPassage (H := Fin q))ᴴ)))ᴴ = _
      rw [successiveCarrierPassage_adjoint, successiveCarrierPassage_adjoint, successiveCarrierPassage_adjoint,
        Matrix.conjTranspose_conjTranspose]
      rfl
  have hv : ∀ s j i, passageBlock (packetPassage Z.packet s).operator j i *ᵥ v = if j = i then v else 0 :=
    fun s j i => passageBlock_mulVec_of_unitNatural _ P1.matrix (packetPassage Z.packet s).unitary.2
      (by rw [adj s]; exact P1.natural s) j i
  refine ⟨a, b, Z.stateEntry st, ?_⟩
  -- the contraction with the flagged vacua, read in coordinates
  set cZ := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier Z.packet.cut
    st.scale
  set cY := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier Y.packet.cut
    state.scale
  have cYne : cY ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  obtain ⟨κ, κdef⟩ : ∃ κ : ℂ, κ = cZ * star (vacScaleL (DR := DR) a) * star (vacScaleR (DL := DL) b) / cY :=
    ⟨_, rfl⟩
  have keyA : ∀ α, ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a)),
      E.keyCoord (bankKey DL DR false a) x α * E.K.complexEmbedding (E.vacStateL a [x.val]) =
        star (vacScaleL (DR := DR) a) * (if α = DL.root then 1 else 0) := by
    intro α
    simp only [E.vacStateL_read, star_mul']
    calc _ = ∑ s, E.bankBL a s α * (star (vacScaleL (DR := DR) a) * star (E.bankBL a s DL.root)) :=
          Equiv.sum_comp (E.coordEquiv (bankKey DL DR false a))
            (fun s => E.bankBL a s α * (star (vacScaleL (DR := DR) a) * star (E.bankBL a s DL.root)))
      _ = star (vacScaleL (DR := DR) a) * ((E.bankBL a)ᴴ * E.bankBL a) DL.root α := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [Matrix.conjTranspose_apply]; ring
      _ = _ := by
          rw [E.bank_iso_l a, Matrix.one_apply]
          by_cases h : α = DL.root
          · subst h; simp
          · simp [h, Ne.symm h]
  have keyB : ∀ β, ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b)),
      E.keyCoord (bankKey DL DR true b) y β * E.K.complexEmbedding (E.vacStateR b [y.val]) =
        star (vacScaleR (DL := DL) b) * (if β = DR.root then 1 else 0) := by
    intro β
    simp only [E.vacStateR_read, star_mul']
    calc _ = ∑ s, E.bankBR b s β * (star (vacScaleR (DL := DL) b) * star (E.bankBR b s DR.root)) :=
          Equiv.sum_comp (E.coordEquiv (bankKey DL DR true b))
            (fun s => E.bankBR b s β * (star (vacScaleR (DL := DL) b) * star (E.bankBR b s DR.root)))
      _ = star (vacScaleR (DL := DL) b) * ((E.bankBR b)ᴴ * E.bankBR b) DR.root β := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [Matrix.conjTranspose_apply]; ring
      _ = _ := by
          rw [E.bank_iso_r b, Matrix.one_apply]
          by_cases h : β = DR.root
          · subst h; simp
          · simp [h, Ne.symm h]
  have he : ∀ (t : WordAssign E.dim V)
      (x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a)))
      (y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b))),
      E.K.complexEmbedding (Z.stateEntry st (WordAssign.toList V t ++ [x.val, y.val])) =
        cZ * ∑ w, ∑ α, ∑ β, Y.coord t w * (E.keyCoord (bankKey DL DR false a) x α *
          E.keyCoord (bankKey DL DR true b) y β) * F ((w, α), β) () := by
    intro t x y
    have hu : WordAssign.toList V t ++ [x.val, y.val] =
        WordAssign.toList (V ++ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a, false),
          (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b, false)])
          ((assignAppend V _).symm (t, (x, (y, ())))) := by
      rw [toList_assignAppend_symm]; rfl
    rw [hu, Z.stateEntry_read st]
    congr 1
    rw [Matrix.mulVec, dotProduct]
    change ∑ z : Y.Index × ((entranceTableSegment D DL DR C (bankKey DL DR false a)).Index ×
      ((entranceTableSegment D DL DR C (bankKey DL DR true b)).Index × Unit)), _ = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    change ((Y.coord ⊗ₖ (E.bankChain a b).coord).submatrix (assignAppend V _) id) _ _ * v _ = _
    simp only [Matrix.submatrix_apply, id, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
    rw [hvF]
    change Y.coord t w * (E.keyCoord (bankKey DL DR false a) x α * (E.keyCoord (bankKey DL DR true b) y β * 1)) *
      F ((w, α), β) () = _
    ring
  have κne : κ ≠ 0 := by
    rw [κdef]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) cYne
    · exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
    · exact star_ne_zero.mpr (vacScaleL_ne_zero (DR := DR) a)
    · exact star_ne_zero.mpr (vacScaleR_ne_zero (DL := DL) b)
  have lawC : ∀ t : WordAssign E.dim V,
      E.K.complexEmbedding (∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a)),
        ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b)),
          Z.stateEntry st (WordAssign.toList V t ++ [x.val, y.val]) * E.vacStateL a [x.val] * E.vacStateR b [y.val]) =
        κ * E.K.complexEmbedding (Y.stateEntry state (WordAssign.toList V t)) := by
    intro t
    rw [Y.stateEntry_read state t]
    simp only [map_sum, map_mul, he]
    have pull : ∀ (S p r : ℂ), cZ * S * p * r = cZ * (S * p * r) := fun _ _ _ => by ring
    simp only [pull, ← Finset.mul_sum]
    rw [sum_regroup]
    simp only [keyA, keyB, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp only [val, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [κdef]
    field_simp
    ring
  refine ?_
  by_cases hz : ∃ o, Valid E.dim V o ∧ Y.stateEntry state o ≠ 0
  · obtain ⟨o₀, vo₀, hg⟩ := hz
    obtain ⟨σ, hσ⟩ := exists_unit_of_proportional E.K.complexEmbedding_injective (fun o => Valid E.dim V o)
      (fun o => ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false a)),
        ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true b)),
          Z.stateEntry st (o ++ [x.val, y.val]) * E.vacStateL a [x.val] * E.vacStateR b [y.val])
      (Y.stateEntry state) κ κne (fun o vo => by
        obtain ⟨t, rfl⟩ := exists_wordAssign_of_valid vo
        exact lawC t) o₀ vo₀ hg
    exact ⟨σ, σ.ne_zero, Z.stateEntry_actual st, fun s => Z.stateEntry_natural st s (hv s), fun o vo => hσ o vo⟩
  · push Not at hz
    refine ⟨1, one_ne_zero, Z.stateEntry_actual st, fun s => Z.stateEntry_natural st s (hv s), fun o vo => ?_⟩
    obtain ⟨t, rfl⟩ := exists_wordAssign_of_valid vo
    apply E.K.complexEmbedding_injective
    rw [lawC t, hz _ vo]
    simp


variable (E)

/-- **The completed coupons of a family of actual states** (Lemma 14.20): for actual filled states `ψ_c` on
words `V_c` of old letters based at the source one, the completed coupons of the catalogue on the words
`V_c ++ [(M_A, false), (M_B, false)]`, each contracted with the flagged vacua of its two currents to a nonzero
multiple of its state. -/
theorem exists_completedCoupons {Cat : Type} (Vc : Cat → Word) (old : ∀ c, ∀ x ∈ Vc c, x.1 ∈ E.oldLetters)
    (Y : ∀ c, E.WordPacket (Vc c)) (ψ : ∀ c, (Y c).Index → ℂ)
    (state : ∀ c, (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
      (Y c).packet.cut (Matrix.of fun x (_ : Unit) => ψ c x)) :
    ∃ (Cpl : E.CompletedCoupons Cat) (a : Cat → DL.Label) (b : Cat → DR.Label) (σ : Cat → E.K.K),
      (∀ c, Cpl.word c = Vc c ++ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c), false)]) ∧
      (∀ c, σ c ≠ 0) ∧
      ∀ c o, Valid E.dim (Vc c) o →
        ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a c))),
          ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b c))),
            Cpl.entry c (o ++ [x.val, y.val]) * E.vacStateL (a c) [x.val] * E.vacStateR (b c) [y.val] =
              σ c * (Y c).stateEntry (state c) o := by
  have h := fun c => completedCoupon_of_state (Y c) (state c)
  choose a b e σ hσ actual natural law using h
  refine ⟨⟨fun c => Vc c ++ [(bankLetter DL DR false (a c), false), (bankLetter DL DR true (b c), false)], e,
    fun c x hx => ?_, actual, natural⟩, a, b, σ, fun _ => rfl, hσ, law⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact old c x hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩
    · exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩

end EvenTableLetters

end SymPlGH.Record.Direct

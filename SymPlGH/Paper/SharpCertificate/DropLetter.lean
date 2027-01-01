module

public import SymPlGH.Decision.Even.Exist.SeedData
public import SymPlGH.Even.Support.BankInverseLabel

/-!
# Leaving one letter out of an actual state

An actual state on a word packet can be carried to any other word packet of the same word: the two charts are the same
coordinate isometry of the word composed with the two changes of coordinates, so the range of either chart lies in the
range of the other and the placed projector pays the comparison (`transferPaid`). In the coordinates of the table the
compressed state changes only by a nonzero constant.

When the word is `U ++ x :: W` with both `U` and `W` based at the source one, the state can be carried to the successive
packet of a packet of `U`, a packet of the letter `x` and a packet of `W`; a paid costate of the packet of `x` then
removes the letter (`exists_dropLetter`). In the coordinates of the table the new state is a nonzero constant times
the old one contracted at the letter `x` with the coordinates of the costate.

* `transferPaid`, `transferPaid_coord`: a paid map between two cuts read by the same isometry.
* `EvenTableLetters.exists_dropLetter`: the letter `x` left out of a paid state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix Kronecker

section Transfer

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]

/-- **A paid map between two cuts read by the same isometry**: two cuts on the same physical word and currents (up to
the length of the word) whose charts, composed with the adjoints of two isometries `TA` and `TB`, are the same matrix.
The placed projector of the first cut pays the map `TB^* TA` up to the ratio of the gauges. -/
def transferPaid {n m : ℕ} (h : n = m) {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent}
    {p' : Fin m → R.PortCurrent} (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed v p' Y)
    (hu : HEq u v) (hp : HEq p p') (TA : Matrix Z X ℂ) (TB : Matrix Z Y ℂ) (isoA : TAᴴ * TA = 1)
    (same : ∀ (y : Fin m → Fin l ⊕ Fin r) (z : Z), (A.chart * TAᴴ) (y ∘ Fin.cast h) z = (B.chart * TBᴴ) y z) :
    A.PaidMap B (((A.gauge / B.gauge : ℂˣ) : ℂ) • (TBᴴ * TA)) := by
  subst h
  have hu' : u = v := eq_of_heq hu
  have hp' : p = p' := eq_of_heq hp
  have M : A.chart * TAᴴ = B.chart * TBᴴ := by
    ext y z
    exact same y z
  have hA : A.chart = B.chart * TBᴴ * TA := by
    rw [← M, Matrix.mul_assoc, isoA, Matrix.mul_one]
  have range : B.chart * B.chartᴴ * A.chart = A.chart := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc B.chart B.chartᴴ B.chart, B.isometry,
      Matrix.mul_one]
  have F := NativePacketCut.PaidMap.ofRangeGaugeAlong A B hu' hp' range
  refine F.castMatrix ?_
  congr 1
  rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.isometry, Matrix.one_mul]

/-- **The isometries of two cuts read alike**: `TB TB^* TA = TA`. -/
theorem transferPaid_coord {n m : ℕ} (h : n = m) {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent}
    {p' : Fin m → R.PortCurrent} (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed v p' Y)
    (TA : Matrix Z X ℂ) (TB : Matrix Z Y ℂ) (isoA : TAᴴ * TA = 1)
    (same : ∀ (y : Fin m → Fin l ⊕ Fin r) (z : Z), (A.chart * TAᴴ) (y ∘ Fin.cast h) z = (B.chart * TBᴴ) y z) :
    TB * (TBᴴ * TA) = TA := by
  subst h
  have M : A.chart * TAᴴ = B.chart * TBᴴ := by
    ext y z
    exact same y z
  have gram : TB * TBᴴ = TA * TAᴴ := by
    have e1 : TB * TBᴴ = (B.chart * TBᴴ)ᴴ * (B.chart * TBᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc TB,
        ← Matrix.mul_assoc B.chartᴴ, B.isometry, Matrix.one_mul]
    have e2 : TA * TAᴴ = (A.chart * TAᴴ)ᴴ * (A.chart * TAᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc TA,
        ← Matrix.mul_assoc A.chartᴴ, A.isometry, Matrix.one_mul]
    rw [e1, e2, M]
  rw [← Matrix.mul_assoc, gram, Matrix.mul_assoc, isoA, Matrix.mul_one]

omit [Fintype Z] in
theorem heq_of_ofFn_eq {α : Type} {n m : ℕ} {f : Fin n → α} {g : Fin m → α} (e : List.ofFn f = List.ofFn g) :
    HEq f g := by
  have h : n = m := by simpa using congrArg List.length e
  subst h
  exact heq_of_eq (List.ofFn_inj.mp e)

end Transfer

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "Empty" => NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding

namespace EvenTableLetters

variable {E : EvenTableLetters D DL DR C} {V : Word} {src : NativeSourceUnit period phasePeriod}

/-- Two word packets of one word read their charts by the same coordinate isometry of the word. -/
theorem WordChain.same_read (Y Z : E.WordChain V src) (y : Fin Z.arity → Fin q ⊕ Fin q) (t : WordAssign E.dim V) :
    (Y.packet.cut.chart * Y.coordᴴ) (y ∘ Fin.cast (Y.length.symm.trans Z.length)) t =
      (Z.packet.cut.chart * Z.coordᴴ) y t := by
  rw [← Y.embedRead t, ← Z.embedRead t, ofFn_comp_cast]

/-- **An actual state carried between two word packets of one word** (Lemma 14.13). -/
def WordChain.transfer (Y Z : E.WordChain V src) :
    Y.packet.cut.PaidMap Z.packet.cut
      (((Y.packet.cut.gauge / Z.packet.cut.gauge : ℂˣ) : ℂ) • (Z.coordᴴ * Y.coord)) :=
  transferPaid (Y.length.symm.trans Z.length) Y.packet.cut Z.packet.cut
    (heq_of_ofFn_eq (Y.fine.trans Z.fine.symm)) (heq_of_ofFn_eq (Y.current.trans Z.current.symm))
    Y.coord Z.coord (Y.transport true).iso (Y.same_read Z)

theorem WordChain.transfer_coord (Y Z : E.WordChain V src) : Z.coord * (Z.coordᴴ * Y.coord) = Y.coord :=
  transferPaid_coord (Y.length.symm.trans Z.length) Y.packet.cut Z.packet.cut Y.coord Z.coord (Y.transport true).iso
    (Y.same_read Z)

/-- The multiplier of a payment from the empty cut is not zero. -/
theorem multiplier_ne_zero {n : ℕ} {u : Fin n → Bool} {p : Fin n → D.residuePalette.PortCurrent} {X : Type}
    [Fintype X] [DecidableEq X] (B : NativePacketCut D.residuePalette embed u p X) (s : D.presentation.field.Kˣ) :
    (Empty).multiplier B s ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr s.ne_zero) (Units.ne_zero _)

/-- The algebra of a contraction at a middle letter: contracting the coordinates of the middle letter with the
coordinates `Σ_b κ_b conj(T(p, b))` of a costate is contracting the vector with the costate itself. -/
theorem contract_middle {AU B CW TU TW : Type} [Fintype AU] [Fintype B] [DecidableEq B] [Fintype CW] {d : ℕ}
    (PU : Matrix TU AU ℂ) (Px : Matrix (Fin d × Unit) B ℂ) (PW : Matrix TW CW ℂ) (iso : Pxᴴ * Px = 1)
    (κ : B → ℂ) (w : AU × (B × CW) → ℂ) (tU : TU) (tW : TW) :
    ∑ a, ∑ c, PU tU a * PW tW c * ∑ b, κ b * w (a, (b, c)) =
      ∑ p : Fin d, (∑ b, κ b * star (Px (p, ()) b)) *
        ∑ a, ∑ b, ∑ c, PU tU a * (Px (p, ()) b * PW tW c) * w (a, (b, c)) := by
  have hiso : ∀ b' b, ∑ p : Fin d, star (Px (p, ()) b') * Px (p, ()) b = if b' = b then 1 else 0 := by
    intro b' b
    have e := congrFun (congrFun iso b') b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fintype.univ_unit, Finset.sum_singleton] at e
    exact e
  have inner : ∀ (a : AU) (b : B) (c : CW), ∑ p : Fin d, (∑ b', κ b' * star (Px (p, ()) b')) *
      (PU tU a * (Px (p, ()) b * PW tW c) * w (a, (b, c))) = κ b * (PU tU a * PW tW c * w (a, (b, c))) := by
    intro a b c
    calc ∑ p : Fin d, (∑ b', κ b' * star (Px (p, ()) b')) * (PU tU a * (Px (p, ()) b * PW tW c) * w (a, (b, c)))
        = ∑ p : Fin d, ∑ b', κ b' * (PU tU a * PW tW c * w (a, (b, c))) *
            (star (Px (p, ()) b') * Px (p, ()) b) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b' _ => by ring
      _ = ∑ b', κ b' * (PU tU a * PW tW c * w (a, (b, c))) *
            ∑ p : Fin d, star (Px (p, ()) b') * Px (p, ()) b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b' _ => (Finset.mul_sum _ _ _).symm
      _ = κ b * (PU tU a * PW tW c * w (a, (b, c))) := by
          simp only [hiso, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  symm
  calc ∑ p : Fin d, (∑ b, κ b * star (Px (p, ()) b)) *
        ∑ a, ∑ b, ∑ c, PU tU a * (Px (p, ()) b * PW tW c) * w (a, (b, c))
      = ∑ p : Fin d, ∑ a, ∑ b, ∑ c, (∑ b', κ b' * star (Px (p, ()) b')) *
          (PU tU a * (Px (p, ()) b * PW tW c) * w (a, (b, c))) := by
        simp only [Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ c, ∑ p : Fin d, (∑ b', κ b' * star (Px (p, ()) b')) *
          (PU tU a * (Px (p, ()) b * PW tW c) * w (a, (b, c))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ c, κ b * (PU tU a * PW tW c * w (a, (b, c))) := by
        simp only [inner]
    _ = ∑ a, ∑ c, PU tU a * PW tW c * ∑ b, κ b * w (a, (b, c)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- **A letter left out of a paid state** (Lemma 14.13): a paid state on a word packet of `U ++ x :: W`, with `U`
and `W` based at the source one, carried to the successive packet of word packets of `U`, of the letter `x` and of
`W`, and capped at `x` by a paid costate `K` of the packet of `x`, is a paid state on the successive packet of `U` and
`W`. In the coordinates of the table it is a nonzero constant times the old state contracted at the letter `x` with
`p ↦ Σ_b K_b conj(T_x(p, b))`, `T_x` the change of coordinates of the packet of `x`. -/
theorem exists_dropLetter {U W : Word} {x : Letter} (PU : E.WordPacket U) (Px : E.WordPacket [x])
    (PW : E.WordPacket W) {f : Matrix Unit Px.Index ℂ} (K : Px.packet.cut.PaidMap (Empty) f)
    (Y : E.WordPacket (U ++ x :: W)) {v : Y.Index → ℂ}
    (σ : (Empty).PaidMap Y.packet.cut (Matrix.of fun z (_ : Unit) => v z)) :
    ∃ (v' : (E.appendChain PU PW).Index → ℂ)
      (σ' : (Empty).PaidMap (E.appendChain PU PW).packet.cut (Matrix.of fun z (_ : Unit) => v' z)) (lam : ℂ),
      lam ≠ 0 ∧ ∀ (tU : WordAssign E.dim U) (tW : WordAssign E.dim W),
        E.K.complexEmbedding ((E.appendChain PU PW).stateEntry σ' (WordAssign.toList U tU ++ WordAssign.toList W tW)) =
          lam * ∑ p : Fin (E.dim x.1), (∑ b, f () b * star (Px.coord (p, ()) b)) *
            E.K.complexEmbedding (Y.stateEntry σ (WordAssign.toList U tU ++ p.val :: WordAssign.toList W tW)) := by
  let Q : E.WordPacket (U ++ x :: W) := E.appendChain PU (E.appendChain Px PW)
  let r : ℂ := ((Y.packet.cut.gauge / Q.packet.cut.gauge : ℂˣ) : ℂ)
  let w : Q.Index → ℂ := (Q.coordᴴ * Y.coord) *ᵥ v
  have σQ : (Empty).PaidMap Q.packet.cut (Matrix.of fun z (_ : Unit) => r * w z) := by
    refine (σ.series (Y.transfer Q)).castMatrix ?_
    ext z ⟨⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, w, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let Kmap := (NativePacketCut.PaidMap.identity PU.packet.cut).tensor
    (K.tensor (NativePacketCut.PaidMap.identity PW.packet.cut))
  let tag : (PU.packet.cut.tensor ((Empty).tensor PW.packet.cut)).OrderedReindex
      (PU.packet.cut.tensor PW.packet.cut) :=
    (NativePacketCut.OrderedReindex.refl PU.packet.cut).tensor
      (NativeBodyPort.Reindex.leftUnit (cutPort PW.packet.cut)).chart
  let v' : (E.appendChain PU PW).Index → ℂ := fun z => r * ∑ b, f () b * w (z.1, (b, z.2))
  have σ' : (Empty).PaidMap (E.appendChain PU PW).packet.cut (Matrix.of fun z (_ : Unit) => v' z) := by
    refine (tag.output (σQ.series Kmap)).castMatrix ?_
    ext ⟨a, c⟩ ⟨⟩
    have hl : tag.labels (a, c) = (a, ((), c)) := rfl
    simp only [Matrix.submatrix_apply, hl, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, v']
    simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_eq_single a (fun b hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])]
    simp only [ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hYQ : Y.coord *ᵥ v = Q.coord *ᵥ w := by
    simp only [w, Matrix.mulVec_mulVec, Y.transfer_coord Q]
  refine ⟨v', σ', (Empty).multiplier (E.appendChain PU PW).packet.cut σ'.scale * r /
      (Empty).multiplier Y.packet.cut σ.scale,
    div_ne_zero (mul_ne_zero (multiplier_ne_zero _ _) (Units.ne_zero _)) (multiplier_ne_zero _ _), fun tU tW => ?_⟩
  have hQ : ∀ (p : Fin (E.dim x.1)) (z : Q.Index),
      Q.coord ((assignAppend U (x :: W)).symm (tU, (p, tW))) z =
        PU.coord tU z.1 * (Px.coord (p, ()) z.2.1 * PW.coord tW z.2.2) := by
    intro p z
    simp only [Q, appendChain, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, id]
    rfl
  have hP : ∀ z : (E.appendChain PU PW).Index,
      (E.appendChain PU PW).coord ((assignAppend U W).symm (tU, tW)) z = PU.coord tU z.1 * PW.coord tW z.2 := by
    intro z
    simp [appendChain, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have hlist : ∀ p : Fin (E.dim x.1), WordAssign.toList U tU ++ p.val :: WordAssign.toList W tW =
      WordAssign.toList (U ++ x :: W) ((assignAppend U (x :: W)).symm (tU, (p, tW))) :=
    fun p => (toList_assignAppend_symm U (x :: W) tU (p, tW)).symm
  rw [← toList_assignAppend_symm U W tU tW, WordChain.stateEntry_read]
  simp only [hlist, WordChain.stateEntry_read, hYQ]
  simp only [Matrix.mulVec, dotProduct, hQ, hP, v']
  have key := contract_middle PU.coord Px.coord PW.coord (Px.transport true).iso (f ()) w tU tW
  have mY0 := multiplier_ne_zero Y.packet.cut σ.scale
  have e1 : (∑ z : (E.appendChain PU PW).Index, PU.coord tU z.1 * PW.coord tW z.2 *
      (r * ∑ b, f () b * w (z.1, b, z.2))) =
      r * ∑ a, ∑ c, PU.coord tU a * PW.coord tW c * ∑ b, f () b * w (a, (b, c)) := by
    refine (Fintype.sum_prod_type (fun z : PU.Index × PW.Index => PU.coord tU z.1 * PW.coord tW z.2 *
      (r * ∑ b, f () b * w (z.1, b, z.2)))).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∀ p : Fin (E.dim x.1), (∑ z : Q.Index,
      PU.coord tU z.1 * (Px.coord (p, ()) z.2.1 * PW.coord tW z.2.2) * w z) =
      ∑ a, ∑ b, ∑ c, PU.coord tU a * (Px.coord (p, ()) b * PW.coord tW c) * w (a, (b, c)) := by
    intro p
    exact (Fintype.sum_prod_type (fun z : PU.Index × (Px.Index × PW.Index) =>
      PU.coord tU z.1 * (Px.coord (p, ()) z.2.1 * PW.coord tW z.2.2) * w z)).trans
      (Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _)
  rw [e1]
  simp only [e2]
  rw [key]
  have e3 : ∀ (m : ℂ) (g h : Fin (E.dim x.1) → ℂ), ∑ p, g p * (m * h p) = m * ∑ p, g p * h p := by
    intro m g h
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e3]
  field_simp

/-- **A function of index lists realized by a paid state** on a word packet of the word `V`: the compressed state of a
paid state on some word packet of `V`. -/
def Realized (E : EvenTableLetters D DL DR C) (V : Word) (St : List ℕ → E.K.K) : Prop :=
  ∃ (Y : E.WordPacket V) (v : Y.Index → ℂ)
    (σ : (Empty).PaidMap Y.packet.cut (Matrix.of fun z (_ : Unit) => v z)), Y.stateEntry σ = St

theorem Realized.cast {V V' : Word} (h : V = V') {St : List ℕ → E.K.K} (hr : Realized E V St) : Realized E V' St :=
  h ▸ hr

/-- **A letter left out of a realized state** (`exists_dropLetter` read on index lists). -/
theorem Realized.drop {U W : Word} {x : Letter} (oldU : ∀ a ∈ U, a.1 ∈ E.oldLetters)
    (basedU : PathChain E.letterPath 1 U) (oldW : ∀ a ∈ W, a.1 ∈ E.oldLetters) (basedW : PathChain E.letterPath 1 W)
    (Px : E.WordPacket [x]) {f : Matrix Unit Px.Index ℂ} (K : Px.packet.cut.PaidMap (Empty) f)
    {St : List ℕ → E.K.K} (hr : Realized E (U ++ x :: W) St) :
    ∃ St' : List ℕ → E.K.K, Realized E (U ++ W) St' ∧ ∃ lam : ℂ, lam ≠ 0 ∧ ∀ u w, Valid E.dim U u →
      Valid E.dim W w → E.K.complexEmbedding (St' (u ++ w)) =
        lam * ∑ p : Fin (E.dim x.1), (∑ b, f () b * star (Px.coord (p, ()) b)) *
          E.K.complexEmbedding (St (u ++ p.val :: w)) := by
  obtain ⟨Y, v, σ, rfl⟩ := hr
  have PU := Classical.choice (E.exists_wordPacket U oldU basedU)
  have PW := Classical.choice (E.exists_wordPacket W oldW basedW)
  obtain ⟨v', σ', lam, hlam, h⟩ := exists_dropLetter PU Px PW K Y σ
  refine ⟨_, ⟨E.appendChain PU PW, v', σ', rfl⟩, lam, hlam, fun u w hu hw => ?_⟩
  obtain ⟨tU, rfl⟩ := exists_wordAssign_of_valid hu
  obtain ⟨tW, rfl⟩ := exists_wordAssign_of_valid hw
  exact h tU tW

end EvenTableLetters

end SymPlGH.Record.Direct

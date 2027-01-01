module

public import SymPlGH.Paper.Section14StepsRightTerminalMarks
public import SymPlGH.Paper.Section14StepsOtherPassageRealisable
public import SymPlGH.Paper.Section14StepsChargedFramed
public import SymPlGH.Paper.Section14StepsRealisableLabels
public import SymPlGH.Problem.Native.NativeChargedFourCyclePassage
public import SymPlGH.Problem.CurrentCodeMapBankChargedTrace
public import SymPlGH.Problem.CurrentCodeMapBankShore

/-!
# The channel of a weight (Section 14.6, Lemma 14.18, `The matrices of the weight')

The family `V_y / √n_f` of a weight `f` of the right side is the value of a four-cycle with `f` at one vertex and
the terminal `y` opposite; its two left terminals are neutral, its right terminal carries the current `b - a`.

* `bank_of_pinTable` : a marked rectangular operator, read in the pin charts of complete enumerations of the typed
  pins, is a realisable map at its currents.
* `twoExpPass_bank` : the passage formed with two exponents `a, b` (the four-cycle with the bundles `a, -b, b, -a`)
  is realisable, its right legs at the current `b - a`; `twoExpPass_markIn_bank`, `twoExpPass_markOut_bank`: with
  marks of right fields at a right leg, which becomes neutral.
* `chargedRight` : the right colour wire at the current `b - a`, its identity the passage closed against its
  adjoint on the left legs (`trace_twoExpPass`); `capRight_bank` : its cap.
* `stineW_bank`, `stineWBar_bank` : the Stinespring isometry of the weight and its turned conjugate;
  `sopW_bank`, `sopW_eq` : closed by the cap, `n²` times the matrix of `X ↦ ∑_y V_y X V_y^*`.
* `isMatrixChannel_weightFamily` (**Lemma 14.18**, the channel of the weight): the family `V_y / √n_f` is a
  channel on the left colour wire, read on its matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsWeightChannel

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
open scoped Kronecker ComplexConjugate

section Generic

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

/-- The product of two pin embeddings. -/
def pinProd {a b : ℕ} {I J : Type} (e₁ : I ↪ (Fin a → Colour)) (e₂ : J ↪ (Fin b → Colour)) :
    I × J ↪ (Fin (a + b) → Colour) where
  toFun p := Fin.append (e₁ p.1) (e₂ p.2)
  inj' := by
    intro p p' h
    have h1 : e₁ p.1 = e₁ p'.1 := funext fun k => by
      have := congrFun h (Fin.castAdd b k); simpa [Fin.append_left] using this
    have h2 : e₂ p.2 = e₂ p'.2 := funext fun k => by
      have := congrFun h (Fin.natAdd a k); simpa [Fin.append_right] using this
    exact Prod.ext (e₁.injective h1) (e₂.injective h2)

theorem orderedProductChart_pin {a b : ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
    (e₁ : I ↪ (Fin a → Colour)) (e₂ : J ↪ (Fin b → Colour)) :
    orderedProductChart (physicalPinChart e₁) (physicalPinChart e₂) = physicalPinChart (pinProd e₁ e₂) := by
  ext pins ⟨i, j⟩
  rw [oPC_apply]
  change (if (fun k => pins (Fin.castAdd b k)) = e₁ i then (1 : ℂ) else 0) *
      (if (fun k => pins (Fin.natAdd a k)) = e₂ j then 1 else 0) = if pins = Fin.append (e₁ i) (e₂ j) then 1 else 0
  by_cases h : pins = Fin.append (e₁ i) (e₂ j)
  · subst h
    simp [Fin.append_left, Fin.append_right]
  · rw [if_neg h]
    by_cases h1 : (fun k => pins (Fin.castAdd b k)) = e₁ i
    · by_cases h2 : (fun k => pins (Fin.natAdd a k)) = e₂ j
      · exfalso; apply h; rw [← h1, ← h2, Fin.append_castAdd_natAdd]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- **A marked rectangular operator read in complete pin charts is realisable.** -/
theorem bank_of_pinTable {a b : ℕ} {u : Fin a → Bool} {w : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {q : Fin b → R.PortCurrent} (G : MarkedRectangularOperator R u w p q) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (eI : I ↪ (Fin a → Colour)) (eJ : J ↪ (Fin b → Colour))
    (cI : ∀ x : Fin a → Colour, (∀ k, shoreSide (x k) = u k) → ∃ i, x = eI i)
    (cJ : ∀ y : Fin b → Colour, (∀ k, shoreSide (y k) = w k) → ∃ j, y = eJ j) :
    (Matrix.of fun j i => P.field.complexEmbedding (G.table (eJ j) (eI i))) ∈
      R.currentCodeMapBank u w p q (physicalPinChart eI) (physicalPinChart eJ) := by
  refine ⟨G, 1, one_ne_zero, ?_⟩
  rw [map_one, one_smul]
  ext y x
  simp only [Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, physicalPinChart, Matrix.of_apply,
    apply_ite star, star_one, star_zero, Finset.sum_mul]
  by_cases hx : ∃ i, x = eI i
  · obtain ⟨i, rfl⟩ := hx
    by_cases hy : ∃ j, y = eJ j
    · obtain ⟨j, rfl⟩ := hy
      rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => by
        simp [eI.injective.ne (Ne.symm hi)]) (by simp)]
      rw [Finset.sum_eq_single j (fun j' _ hj => by simp [eJ.injective.ne (Ne.symm hj)]) (by simp)]
      simp
    · have bad : ¬ ∀ k, shoreSide (operatorContour (eI i) y k) = operatorContour u w k := fun t =>
        hy (cJ y fun k => by have := t (Fin.natAdd a k); simpa [operatorContour, Fin.append_right] using this)
      rw [show G.table y (eI i) = 0 from StepsRightMarks.tensor_untyped _ _ bad, map_zero]
      symm
      refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
      rw [if_neg (fun e => hy ⟨j', e⟩)]
      simp
  · have bad : ¬ ∀ k, shoreSide (operatorContour x y k) = operatorContour u w k := fun t =>
      hx (cI x fun k => by
        have := t (Fin.castAdd b k.rev); simpa [operatorContour, Fin.append_left] using this)
    rw [show G.table y x = 0 from StepsRightMarks.tensor_untyped _ _ bad, map_zero]
    symm
    refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
    rw [if_neg (fun e => hx ⟨i', e⟩)]
    simp

/-- **Inserting a vector after a wire, at any currents.** -/
theorem insertRight_current {a b : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {u : Fin a → Bool} {w : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Colour) X ℂ} {B : Matrix (Fin b → Colour) Y ℂ}
    (unit : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank u u p p A A) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ R.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool) w Fin.elim0 q
      emptyPacketChart B) :
    (Matrix.of fun (o : X × Y) (x : X) => if o.1 = x then ψ o.2 else 0) ∈
      R.currentCodeMapBank u (Fin.append u w) p (Fin.append p q) A (orderedProductChart A B) := by
  have U := R.currentCodeMapBank_parallel unit hψ
  have U2 := R.currentCodeMapBank_recastCuts U (show a = a + 0 from rfl) rfl (by funext i; simp) rfl
    (by funext i; simp) rfl (Equiv.prodPUnit X).symm (Equiv.refl _) (u' := u) (p' := p) (A' := A)
    (v' := Fin.append u w) (q' := Fin.append p q) (B' := orderedProductChart A B) ?_ ?_
  · convert U2 using 1
    ext ⟨x', μ⟩ x
    simp [Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  · ext pins x
    show orderedProductChart A emptyPacketChart (pins ∘ Fin.cast (show a + 0 = a from rfl)) (x, ()) = A pins x
    rw [oPC_apply]
    simp [emptyPacketChart]
  · ext pins x
    rfl

/-- **Inserting a vector before a wire, at any currents.** -/
theorem insertLeft_current {a b : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {u : Fin a → Bool} {w : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Colour) X ℂ} {B : Matrix (Fin b → Colour) Y ℂ}
    (unit : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank u u p p A A) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ R.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool) w Fin.elim0 q
      emptyPacketChart B) :
    (Matrix.of fun (o : Y × X) (x : X) => if o.2 = x then ψ o.1 else 0) ∈
      R.currentCodeMapBank u (Fin.append w u) p (Fin.append q p) A (orderedProductChart B A) := by
  have U := R.currentCodeMapBank_parallel hψ unit
  have U2 := R.currentCodeMapBank_recastCuts U (show a = 0 + a by omega) rfl ?_ rfl ?_ rfl
    (Equiv.punitProd X).symm (Equiv.refl _) (u' := u) (p' := p) (A' := A)
    (v' := Fin.append w u) (q' := Fin.append q p) (B' := orderedProductChart B A) ?_ ?_
  · convert U2 using 1
    ext ⟨μ, x'⟩ x
    simp [Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  · funext i
    simp only [Function.comp_apply]
    rw [show Fin.cast (show a = 0 + a by omega) i = Fin.natAdd 0 i from Fin.ext (by simp), Fin.append_right]
  · funext i
    simp only [Function.comp_apply]
    rw [show Fin.cast (show a = 0 + a by omega) i = Fin.natAdd 0 i from Fin.ext (by simp), Fin.append_right]
  · ext pins x
    rw [Matrix.submatrix_apply]
    simp only [Equiv.punitProd_symm_apply]
    rw [oPC_apply]
    simp only [emptyPacketChart, Matrix.of_apply, one_mul]
    congr 1
    funext k
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp)
  · ext pins x
    rfl

end Generic

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "pinL" => singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)
local notation "pinR" => singleHostNumbering (FieldReaderCycle.rightCarryColour q q)
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "C" => blockMatrix D

theorem complete_pinL (x : Fin 1 → Fin q ⊕ Fin q) (hx : ∀ k, shoreSide (x k) = (one[false]) k) :
    ∃ i, x = pinL i := by
  have h := hx 0
  rcases e : x 0 with c | c
  · exact ⟨c, funext fun k => by fin_cases k; exact e⟩
  · rw [e] at h; exact absurd h (by simp [shoreSide])

theorem complete_pinR (x : Fin 1 → Fin q ⊕ Fin q) (hx : ∀ k, shoreSide (x k) = (one[true]) k) :
    ∃ i, x = pinR i := by
  have h := hx 0
  rcases e : x 0 with c | c
  · rw [e] at h; exact absurd h (by simp [shoreSide])
  · exact ⟨c, funext fun k => by fin_cases k; exact e⟩

theorem complete_prod {s t : Bool} (e₁ e₂ : Fin q ↪ (Fin 1 → Fin q ⊕ Fin q))
    (c₁ : ∀ x : Fin 1 → Fin q ⊕ Fin q, (∀ k, shoreSide (x k) = (one[s]) k) → ∃ i, x = e₁ i)
    (c₂ : ∀ x : Fin 1 → Fin q ⊕ Fin q, (∀ k, shoreSide (x k) = (one[t]) k) → ∃ i, x = e₂ i)
    (x : Fin (1 + 1) → Fin q ⊕ Fin q) (hx : ∀ k, shoreSide (x k) = Fin.append (one[s]) (one[t]) k) :
    ∃ i, x = pinProd e₁ e₂ i := by
  obtain ⟨i, hi⟩ := c₁ (fun k => x (Fin.castAdd 1 k)) fun k => by
    have := hx (Fin.castAdd 1 k); rw [Fin.append_left] at this; exact this
  obtain ⟨j, hj⟩ := c₂ (fun k => x (Fin.natAdd 1 k)) fun k => by
    have := hx (Fin.natAdd 1 k); rw [Fin.append_right] at this; exact this
  refine ⟨(i, j), ?_⟩
  change x = Fin.append (e₁ i) (e₂ j)
  rw [← hi, ← hj, Fin.append_castAdd_natAdd]

variable {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
  (had : (blockMatrix D).IsHadamard)

include torsion in
theorem emb_pow_add (a : ℤ) (x y : Fin q) :
    emb (D.presentation.block x y ^ (period + (StepsSquareRange.finMod periodPositive a).val)) =
      StepsRuns.pw C a x y := by
  rw [pow_add, torsion, one_mul]
  exact StepsSquareRange.pow_natMod D periodPositive torsion a x y

include torsion had in
theorem emb_pow_sub (a : ℤ) (x y : Fin q) :
    emb (D.presentation.block x y ^ (period - (StepsSquareRange.finMod periodPositive a).val)) =
      star (StepsRuns.pw C a x y) := by
  have hlt := (StepsSquareRange.finMod periodPositive a).isLt
  have e : emb (D.presentation.block x y ^ (period - (StepsSquareRange.finMod periodPositive a).val)) *
      emb (D.presentation.block x y ^ (StepsSquareRange.finMod periodPositive a).val) = 1 := by
    rw [← map_mul, ← pow_add, Nat.sub_add_cancel hlt.le, torsion, map_one]
  rw [show emb (D.presentation.block x y ^ (StepsSquareRange.finMod periodPositive a).val) = StepsRuns.pw C a x y
    from StepsSquareRange.pow_natMod D periodPositive torsion a x y] at e
  have u : star (StepsRuns.pw C a x y) * StepsRuns.pw C a x y = 1 := by
    have := StepsWeightRealisable.pw_neg D had a x y
    rw [← this, StepsRuns.pw_apply, StepsRuns.pw_apply, ← zpow_add₀]
    · simp
    · intro h0
      have := StepsSquareRange.unit_entries D had x y
      simp only [blockMatrix, Matrix.of_apply] at h0
      rw [h0, mul_zero] at this; exact zero_ne_one this
  calc _ = emb (D.presentation.block x y ^ (period - (StepsSquareRange.finMod periodPositive a).val)) *
        (StepsRuns.pw C a x y * star (StepsRuns.pw C a x y)) := by
          rw [mul_comm (StepsRuns.pw C a x y), u, mul_one]
    _ = _ := by rw [← mul_assoc, e, one_mul]

/-- The current of the right leg of the two-exponent passage. -/
def passCur (a b : ℤ) : D.residuePalette.PortCurrent := (0, ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))

/-- The two-exponent passage in the colour coordinates:
`(e_x ⊗ e_y) ↦ ∑ C^a(x, y) conj C^b(z, y) C^b(z, v) conj C^a(x, v) e_v ⊗ e_z`. -/
def twoExpPass (a b : ℤ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => StepsRuns.pw C a i.1 i.2 * star (StepsRuns.pw C b o.2 i.2) * StepsRuns.pw C b o.2 o.1 *
    star (StepsRuns.pw C a i.1 o.1)

include periodPositive torsion had in
/-- **The two-exponent passage is realisable** at the currents `0` on the left legs and `b - a` on the right
legs. -/
theorem twoExpPass_bank (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ) :
    twoExpPass D a b ∈ D.residuePalette.currentCodeMapBank (Fin.append (one[false]) (one[true])) (Fin.append (one[true]) (one[false]))
      (Fin.append (one[0]) (one[passCur D a b])) (Fin.append (one[passCur D a b]) (one[0]))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL)) := by
  have grade : (passCur D a b).2 = ((StepsSquareRange.finMod periodPositive b).val : ZMod D.residuePalette.rightOrder) -
      ((StepsSquareRange.finMod periodPositive a).val : ZMod D.residuePalette.rightOrder) := by
    simp only [passCur, StepsSquareRange.finMod_cast rightDivides periodPositive]; push_cast; ring
  let G := AllBoundaryFourCycle.chargedPassage D.residuePalette (StepsSquareRange.finMod periodPositive a)
    (StepsSquareRange.finMod periodPositive b) leftDivides rightDivides grade
  have h := bank_of_pinTable G (pinProd pinL pinR) (pinProd pinR pinL)
    (complete_prod pinL pinR complete_pinL complete_pinR) (complete_prod pinR pinL complete_pinR complete_pinL)
  rw [orderedProductChart_pin, orderedProductChart_pin]
  convert h using 1
  ext ⟨v, z⟩ ⟨x, y⟩
  simp only [twoExpPass, Matrix.of_apply]
  change _ = emb (G.table (Fin.append (one[Sum.inr v]) (one[Sum.inl z])) (Fin.append (one[Sum.inl x]) (one[Sum.inr y])))
  rw [AllBoundaryFourCycle.chargedPassage_table]
  rw [map_mul, map_mul, map_mul, emb_pow_add D periodPositive torsion a x y,
    emb_pow_sub D periodPositive torsion had b z y, emb_pow_add D periodPositive torsion b z v,
    emb_pow_sub D periodPositive torsion had a x v]

local notation "nn" => (Fintype.card (Fin q) : ℂ)

/-- **Closing the left legs of `twoExpPass^* twoExpPass`**: `n³` times the identity of the right leg. -/
theorem trace_twoExpPass {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) :
    traceFirstFactor ((twoExpPass D a b)ᴴ * twoExpPass D a b) = nn ^ 3 • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext y' y
  simp only [traceFirstFactor, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, twoExpPass,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have e : ∀ x v z, star (StepsRuns.pw C a x y' * star (StepsRuns.pw C b z y') * StepsRuns.pw C b z v *
      star (StepsRuns.pw C a x v)) * (StepsRuns.pw C a x y * star (StepsRuns.pw C b z y) * StepsRuns.pw C b z v *
      star (StepsRuns.pw C a x v)) =
      (star (StepsRuns.pw C a x y') * StepsRuns.pw C a x y) * (star (StepsRuns.pw C b z y) * StepsRuns.pw C b z y') := by
    intro x v z
    have hb := StepsRuns.had_abs hB z v
    have ha := StepsRuns.had_abs hA x v
    simp only [star_mul', star_star]
    simp only [Complex.star_def] at *
    linear_combination ((starRingEnd ℂ) (StepsRuns.pw C a x y') * StepsRuns.pw C a x y *
      ((starRingEnd ℂ) (StepsRuns.pw C b z y) * StepsRuns.pw C b z y')) *
      ((StepsRuns.pw C a x v * (starRingEnd ℂ) (StepsRuns.pw C a x v)) * hb) +
      ((starRingEnd ℂ) (StepsRuns.pw C a x y') * StepsRuns.pw C a x y *
      ((starRingEnd ℂ) (StepsRuns.pw C b z y) * StepsRuns.pw C b z y')) * (by linear_combination ha :
        StepsRuns.pw C a x v * (starRingEnd ℂ) (StepsRuns.pw C a x v) - 1 = 0)
  simp only [e]
  have hcA := StepsRuns.had_col hA y' y
  have hcB := StepsRuns.had_col hB y y'
  simp only [Complex.star_def]
  rw [show (∑ x, ∑ v, ∑ z, (starRingEnd ℂ) (StepsRuns.pw C a x y') * StepsRuns.pw C a x y *
      ((starRingEnd ℂ) (StepsRuns.pw C b z y) * StepsRuns.pw C b z y')) =
      nn * ((∑ x, (starRingEnd ℂ) (StepsRuns.pw C a x y') * StepsRuns.pw C a x y) *
        (∑ z, (starRingEnd ℂ) (StepsRuns.pw C b z y) * StepsRuns.pw C b z y')) by
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [← Finset.sum_mul]
    ring]
  rw [hcA, hcB]
  by_cases h : y' = y
  · subst h; simp; ring
  · simp [h, Ne.symm h]

include periodPositive torsion had in
/-- **The right leg at the current of the two-exponent passage**: the identity of the right colour wire is
realisable at the current `b - a`, the passage `twoExpPass` closed against its adjoint on the left legs. -/
theorem chargedRight_unit [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.residuePalette.currentCodeMapBank (one[true]) (one[true]) (one[passCur D a b])
      (one[passCur D a b]) (physicalPinChart pinR) (physicalPinChart pinR) := by
  have hq : Fintype.card (Fin q) ≠ 0 := Fintype.card_ne_zero
  have M := twoExpPass_bank D periodPositive torsion had leftDivides rightDivides a b
  have Ma := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible M
  have S := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) M Ma
  have T := D.residuePalette.currentCodeMapBank_traceFirstCharged (physicalPinChart_isometry _) S
  rw [trace_twoExpPass D hA hB] at T
  have T' := D.residuePalette.currentCodeMapBank_invNatSmul T (n := Fintype.card (Fin q) ^ 3) (pow_ne_zero _ hq)
  rw [smul_smul, Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)), one_smul] at T'
  exact T'

include periodPositive torsion had in
/-- **The two-exponent passage with marks at its input right leg** (of the grade `a - b`, so that the leg becomes
neutral). -/
theorem twoExpPass_markIn_bank (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ)
    (marks : List (Fin D.presentation.rightFields.length))
    (hg : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder)) :
    (Matrix.of fun o i => emb (gradedProductTable D.presentation.rightFields marks i.2) * twoExpPass D a b o i) ∈
      D.residuePalette.currentCodeMapBank (Fin.append (one[false]) (one[true])) (Fin.append (one[true]) (one[false]))
      (Fin.append (one[0]) (one[0])) (Fin.append (one[passCur D a b]) (one[0]))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL)) := by
  have grade : (passCur D a b).2 = ((StepsSquareRange.finMod periodPositive b).val : ZMod D.residuePalette.rightOrder) -
      ((StepsSquareRange.finMod periodPositive a).val : ZMod D.residuePalette.rightOrder) := by
    simp only [passCur, StepsSquareRange.finMod_cast rightDivides periodPositive]; push_cast; ring
  let G := AllBoundaryFourCycle.chargedPassage D.residuePalette (StepsSquareRange.finMod periodPositive a)
    (StepsSquareRange.finMod periodPositive b) leftDivides rightDivides grade
  let G' := StepsRightMarks.markInput G 1 rfl marks
  have h := bank_of_pinTable G' (pinProd pinL pinR) (pinProd pinR pinL)
    (complete_prod pinL pinR complete_pinL complete_pinR) (complete_prod pinR pinL complete_pinR complete_pinL)
  have hp : Function.update (Fin.append (one[(0 : D.residuePalette.PortCurrent)]) (one[passCur D a b])) 1
      (((Fin.append (one[(0 : D.residuePalette.PortCurrent)]) (one[passCur D a b])) 1).1,
        ((Fin.append (one[(0 : D.residuePalette.PortCurrent)]) (one[passCur D a b])) 1).2 +
          ((marks.map D.residuePalette.right_grade).sum : ℕ)) = Fin.append (one[0]) (one[0]) := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.update_self]
      change ((passCur D a b).1, (passCur D a b).2 + ((marks.map D.residuePalette.right_grade).sum : ℕ)) = (0 : D.residuePalette.PortCurrent)
      rw [hg]
      simp only [passCur]
      ext <;> simp
  rw [← hp, orderedProductChart_pin, orderedProductChart_pin]
  convert h using 1
  ext ⟨v, z⟩ ⟨x, y⟩
  simp only [twoExpPass, Matrix.of_apply]
  change _ = emb (G'.table (Fin.append (one[Sum.inr v]) (one[Sum.inl z])) (Fin.append (one[Sum.inl x]) (one[Sum.inr y])))
  erw [StepsRightMarks.markInput_table G 1 rfl marks]
  rw [AllBoundaryFourCycle.chargedPassage_table]
  change _ = emb (gradedProductTable D.presentation.rightFields marks y * _)
  rw [map_mul, map_mul, map_mul, map_mul, emb_pow_add D periodPositive torsion a x y,
    emb_pow_sub D periodPositive torsion had b z y, emb_pow_add D periodPositive torsion b z v,
    emb_pow_sub D periodPositive torsion had a x v]

include periodPositive torsion had in
/-- **The two-exponent passage with marks at its output right leg** (of the grade `b - a`, so that the leg
becomes neutral). -/
theorem twoExpPass_markOut_bank (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ)
    (marks : List (Fin D.presentation.rightFields.length))
    (hg : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder)) :
    (Matrix.of fun o i => emb (gradedProductTable D.presentation.rightFields marks o.1) * twoExpPass D a b o i) ∈
      D.residuePalette.currentCodeMapBank (Fin.append (one[false]) (one[true])) (Fin.append (one[true]) (one[false]))
      (Fin.append (one[0]) (one[passCur D a b])) (Fin.append (one[0]) (one[0]))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL)) := by
  have grade : (passCur D a b).2 = ((StepsSquareRange.finMod periodPositive b).val : ZMod D.residuePalette.rightOrder) -
      ((StepsSquareRange.finMod periodPositive a).val : ZMod D.residuePalette.rightOrder) := by
    simp only [passCur, StepsSquareRange.finMod_cast rightDivides periodPositive]; push_cast; ring
  let G := AllBoundaryFourCycle.chargedPassage D.residuePalette (StepsSquareRange.finMod periodPositive a)
    (StepsSquareRange.finMod periodPositive b) leftDivides rightDivides grade
  let G' := StepsRightMarks.markOutput G 0 rfl marks
  have h := bank_of_pinTable G' (pinProd pinL pinR) (pinProd pinR pinL)
    (complete_prod pinL pinR complete_pinL complete_pinR) (complete_prod pinR pinL complete_pinR complete_pinL)
  have hq : Function.update (Fin.append (one[passCur D a b]) (one[(0 : D.residuePalette.PortCurrent)])) 0
      (((Fin.append (one[passCur D a b]) (one[(0 : D.residuePalette.PortCurrent)])) 0).1,
        ((Fin.append (one[passCur D a b]) (one[(0 : D.residuePalette.PortCurrent)])) 0).2 -
          ((marks.map D.residuePalette.right_grade).sum : ℕ)) = Fin.append (one[0]) (one[0]) := by
    funext k
    fin_cases k
    · simp only [Function.update_self]
      change ((passCur D a b).1, (passCur D a b).2 - ((marks.map D.residuePalette.right_grade).sum : ℕ)) = (0 : D.residuePalette.PortCurrent)
      rw [hg]
      simp only [passCur]
      ext <;> simp
    · rfl
  rw [← hq, orderedProductChart_pin, orderedProductChart_pin]
  convert h using 1
  ext ⟨v, z⟩ ⟨x, y⟩
  simp only [twoExpPass, Matrix.of_apply]
  change _ = emb (G'.table (Fin.append (one[Sum.inr v]) (one[Sum.inl z])) (Fin.append (one[Sum.inl x]) (one[Sum.inr y])))
  erw [StepsRightMarks.markOutput_table G 0 rfl marks]
  rw [AllBoundaryFourCycle.chargedPassage_table]
  change _ = emb (gradedProductTable D.presentation.rightFields marks v * _)
  rw [map_mul, map_mul, map_mul, map_mul, emb_pow_add D periodPositive torsion a x y,
    emb_pow_sub D periodPositive torsion had b z y, emb_pow_add D periodPositive torsion b z v,
    emb_pow_sub D periodPositive torsion had a x v]

theorem ones_right_current [Nonempty (Fin q)]
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb) :
    (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) ∈ D.residuePalette.currentCodeMapBank
      (Fin.elim0 : Fin 0 → Bool) (one[true]) Fin.elim0 (one[0]) emptyPacketChart (physicalPinChart pinR) := by
  have h := StepsFiveWire.controlWire_ones_current D rc
  have e : (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent) = 0 := funext fun i => i.elim0
  rw [e]
  exact h

theorem wire_left_current [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.residuePalette.currentCodeMapBank (one[false]) (one[false]) (one[0]) (one[0])
      (physicalPinChart pinL) (physicalPinChart pinL) := by
  have h := StepsFiveWire.controlWire_wire_current D lc
  convert h using 3 <;> first | rfl | (funext i; rfl)

theorem appendZero_pair :
    Fin.append (one[(0 : D.residuePalette.PortCurrent)]) (one[(0 : D.residuePalette.PortCurrent)]) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- The Stinespring isometry of the weight family, in colour coordinates: `n² V_y(x, z)` at `((x, y), z)`. -/
def stineW (a b : ℤ) (f : Fin q → ℂ) : Matrix (Fin q × Fin q) (Fin q) ℂ :=
  Matrix.of fun o z => ∑ v, f v * star (twoExpPass D a b (v, z) o)

/-- Its turned conjugate, in colour coordinates, at `((v, z), x)`. -/
def stineWBar (a b : ℤ) (f : Fin q → ℂ) : Matrix (Fin q × Fin q) (Fin q) ℂ :=
  Matrix.of fun o x => ∑ y, star (f y) * twoExpPass D b a o (x, y)

include periodPositive torsion had in
/-- **The Stinespring isometry of the weight is realisable**, with its auxiliary right leg at the current
`b - a`. -/
theorem stineW_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    (a b : ℤ) {f : Fin q → ℂ} (conjMarks : List (Fin D.presentation.rightFields.length))
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (hg : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder)) :
    stineW D a b f ∈ D.residuePalette.currentCodeMapBank (one[false]) (Fin.append (one[false]) (one[true]))
      (one[0]) (Fin.append (one[0]) (one[passCur D a b])) (physicalPinChart pinL)
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR)) := by
  have M := twoExpPass_markOut_bank D periodPositive torsion had leftDivides rightDivides a b conjMarks hg
  have Ma := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible M
  have I := insertLeft_current (wire_left_current D lc) (ones_right_current D rc)
  have S := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) I Ma
  convert S using 1
  ext ⟨x, y⟩ z
  simp only [stineW, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, hf',
    mul_ite, mul_one, mul_zero, star_mul', star_star]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp [mul_comm]

include periodPositive torsion had in
/-- **The turned conjugate of the Stinespring isometry of the weight is realisable**, with its auxiliary right leg
at the current `a - b`. -/
theorem stineWBar_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    (a b : ℤ) {f : Fin q → ℂ} (conjMarks : List (Fin D.presentation.rightFields.length))
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (hg : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder)) :
    stineWBar D a b f ∈ D.residuePalette.currentCodeMapBank (one[false]) (Fin.append (one[true]) (one[false]))
      (one[0]) (Fin.append (one[passCur D b a]) (one[0])) (physicalPinChart pinL)
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL)) := by
  have M := twoExpPass_markIn_bank D periodPositive torsion had leftDivides rightDivides b a conjMarks hg
  have I := insertRight_current (wire_left_current D lc) (ones_right_current D rc)
  have S := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) I M
  convert S using 1
  ext ⟨v, z⟩ x
  simp only [stineWBar, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, hf',
    mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun y _ => by simp [hb]) (by simp)]
  simp

include periodPositive torsion had in
/-- **The charged right leg** at the current `b - a` of the two-exponent passage, as a charged wire. -/
def chargedRight [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) :
    ChargedWire D (Fin q) where
  len := 1
  word := one[true]
  cur := one[passCur D a b]
  chart := physicalPinChart pinR
  iso := physicalPinChart_isometry _
  unit := chargedRight_unit D periodPositive torsion had leftDivides rightDivides lc hA hB

theorem pinR_real (p : Fin 1 → Fin q ⊕ Fin q) (i : Fin q) :
    star (physicalPinChart pinR p i) = physicalPinChart pinR p i := by
  simp only [physicalPinChart, Matrix.of_apply]
  split_ifs <;> simp

theorem neg_passCur (a b : ℤ) : -(passCur D a b) = passCur D b a := by
  simp only [passCur]
  ext
  · simp
  · simp only [Prod.snd_neg]; push_cast; ring

include periodPositive torsion had in
/-- **The cap of the charged right leg and its dual**: `e_y ⊗ e_ŷ ↦ [y = ŷ]`, at the currents `b - a` and
`a - b`. -/
theorem capRight_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) :
    (coordinateCupColumn : Matrix (Fin q × Fin q) Unit ℂ)ᴴ ∈ D.residuePalette.currentCodeMapBank
      (Fin.append (one[true]) (one[true])) (Fin.elim0 : Fin 0 → Bool) (Fin.append (one[passCur D a b]) (one[passCur D b a]))
      Fin.elim0 (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinR)) emptyPacketChart := by
  let K := chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB
  have h := K.cupS_holds
  have ha := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible h
  have e1 : K.matrices.cur = Fin.append (one[passCur D a b]) (one[passCur D b a]) := by
    change Fin.append (one[passCur D a b]) K.dualCur = _
    congr 1
    funext i
    change -(passCur D a b) = passCur D b a
    exact neg_passCur D a b
  have e2 : K.matrices.chart = orderedProductChart (physicalPinChart pinR) (physicalPinChart pinR) := by
    change orderedProductChart (physicalPinChart pinR) (reverseDualProbeChart (physicalPinChart pinR)) = _
    rw [reverseDualProbeChart_oneSite _ (pinR_real (q := q))]
  rw [e1, e2] at ha
  exact ha

/-- The closed product of the two Stinespring pieces: `∑_y S((p, y), x) S̄((y, p'), x')`. -/
def sopW (a b : ℤ) (f : Fin q → ℂ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => ∑ y, stineW D a b f (o.1, y) i.1 * stineWBar D a b f (y, o.2) i.2

include periodPositive torsion had in
/-- **The closed product of the Stinespring pieces of the weight is realisable on the matrices of the left colour
wire**, the charged legs closed by the cap. -/
theorem sopW_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) {f : Fin q → ℂ}
    (conjMarks : List (Fin D.presentation.rightFields.length))
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (hg : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder)) :
    sopW D a b f ∈ D.residuePalette.currentCodeMapBank (Fin.append (one[false]) (one[false]))
      (Fin.append (one[false]) (one[false])) (Fin.append (one[0]) (one[0])) (Fin.append (one[0]) (one[0]))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinL))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinL)) := by
  have S1 := stineW_bank D periodPositive torsion had leftDivides rightDivides lc rc a b conjMarks hf' hg
  have S2 := stineWBar_bank D periodPositive torsion had leftDivides rightDivides lc rc a b conjMarks hf' hg
  have X1 := D.residuePalette.currentCodeMapBank_parallel S1 S2
  have X2 := D.residuePalette.currentCodeMapBank_assocOutputRight X1
  have cap := capRight_bank D periodPositive torsion had leftDivides rightDivides lc hA hB
  have Q0 := D.residuePalette.currentCodeMapBank_parallel cap (wire_left_current D lc)
  have Q1 := D.residuePalette.currentCodeMapBank_assocInputRight Q0
  have Q2 := D.residuePalette.currentCodeMapBank_recastCuts Q1 rfl (show 1 = 0 + 1 from rfl) rfl ?_ rfl ?_
    (Equiv.refl _) (Equiv.punitProd (Fin q)).symm (v' := one[false]) (q' := one[0])
    (B' := physicalPinChart pinL) rfl ?_
  · have Q := D.residuePalette.currentCodeMapBank_parallel (wire_left_current D lc) Q2
    have Y := D.residuePalette.currentCodeMapBank_series
      (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (orderedProductChart_isometry _ _
            (physicalPinChart_isometry _) (orderedProductChart_isometry _ _ (physicalPinChart_isometry _)
              (physicalPinChart_isometry _)))]
          ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) X2 Q
    convert Y using 1
    ext ⟨p, p'⟩ ⟨x, x'⟩
    simp only [sopW, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Equiv.prodAssoc_symm_apply, id, conjTranspose_apply,
      coordinateCupColumn, Equiv.refl_apply, Equiv.punitProd_symm_apply]
    symm
    rw [Finset.sum_eq_single p (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single p' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · funext i; fin_cases i; rfl
  · funext i; fin_cases i; rfl
  · ext pins x
    rw [Matrix.submatrix_apply]
    simp only [Equiv.punitProd_symm_apply]
    rw [oPC_apply]
    simp only [emptyPacketChart, Matrix.of_apply, one_mul]
    congr 1
    funext k
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp)

theorem stineW_eq [Nonempty (Fin q)] (a b : ℤ) (f : Fin q → ℂ) (p y x : Fin q) :
    stineW D a b f (p, y) x = nn * StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f y p x := by
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [stineW, twoExpPass, Matrix.of_apply, StepsWeight.Vm_apply, StepsWeight.Tm_apply, star_mul', star_star]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Complex.star_def]
  field_simp

theorem stineWBar_eq [Nonempty (Fin q)] (a b : ℤ) (f : Fin q → ℂ) (y p x : Fin q) :
    stineWBar D a b f (y, p) x = nn * star (StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f y p x) := by
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [stineWBar, twoExpPass, Matrix.of_apply, StepsWeight.Vm_apply, StepsWeight.Tm_apply, star_mul',
    star_star, star_sum, star_inv₀, star_natCast]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Complex.star_def, Complex.conj_conj]
  field_simp

/-- `sopW = n² sop(V)`. -/
theorem sopW_eq [Nonempty (Fin q)] (a b : ℤ) (f : Fin q → ℂ) :
    sopW D a b f = (nn * nn) • StepsChannel.sop (StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f) := by
  ext ⟨p, p'⟩ ⟨x, x'⟩
  simp only [sopW, Matrix.of_apply, stineW_eq, stineWBar_eq, StepsChannel.sop, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Complex.star_def]
  ring

theorem sop_smul {L : Type} [Fintype L] (c : ℂ) (K : L → Matrix (Fin q) (Fin q) ℂ) :
    StepsChannel.sop (fun l => c • K l) = (c * star c) • StepsChannel.sop K := by
  ext o i
  simp only [StepsChannel.sop, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.star_def]
  ring

include periodPositive torsion had in
/-- **Lemma 14.18, the channel of a weight** (`The matrices of the weight`): for a weight `f ≠ 0` of the right
side, a product of right fields whose conjugate `conj f` is a product of right fields of the degree `b - a`, the
family `V_y / √n_f` is a channel on the left colour wire read on its matrices: the Stinespring isometry is the
two-exponent passage with `conj f` at its far right leg, closed by `𝟙`, and its auxiliary right leg, at the
current `b - a`, is closed against the turned conjugate by the cap. -/
theorem isMatrixChannel_weightFamily [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) {f : Fin q → ℂ}
    (hf : f ≠ 0) (conjMarks : List (Fin D.presentation.rightFields.length))
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (hg : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder)) :
    IsMatrixChannel D (controlWire D lc) (StepsWeight.weightFamily (StepsRuns.pw C a) (StepsRuns.pw C b) f) := by
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, StepsWeight.weightFamily_unital hA hB hf, StepsWeight.weightFamily_tp hA hB hf,
    StepsWeight.weightFamily_ones hA hB hf⟩
  have h := sopW_bank D periodPositive torsion had leftDivides rightDivides lc rc hA hB conjMarks hf' hg
  rw [appendZero_pair D] at h
  have h0 := neutralBank_of_currentBank h
  have hs := D.neutralCodeMapBank_smul h0 ((StepsWeight.nf f)⁻¹ * (nn * nn)⁻¹)
    (mul_ne_zero (inv_ne_zero (StepsWeight.nf_ne_zero hf)) (inv_ne_zero (mul_ne_zero hn hn)))
  rw [sopW_eq, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hn hn), mul_one] at hs
  unfold RealisableOnMatrices FramedWire.matricesWord FramedWire.matricesChart
  rw [controlWire_dualChart]
  have e : StepsChannel.sop (StepsWeight.weightFamily (StepsRuns.pw C a) (StepsRuns.pw C b) f) =
      (StepsWeight.nf f)⁻¹ • StepsChannel.sop (StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f) := by
    unfold StepsWeight.weightFamily
    rw [sop_smul]
    congr 1
    rw [show star (StepsWeight.snf f)⁻¹ = (StepsWeight.snf f)⁻¹ by
      rw [star_inv₀]; exact congrArg _ (StepsWeight.conj_snf f)]
    exact StepsWeight.inv_snf_sq hf
  rw [e]
  exact hs

end Datum

end SymPlGH.Paper.StepsWeightChannel

module

public import SymPlGH.Even.Direct.RowLeftCarry
public import SymPlGH.Even.Direct.RowJunctionState
public import SymPlGH.Problem.Native.NativeRootedBody

/-!
# The junction of the row strings at grade zero

Lemmas 14.12, 14.13 and 14.21. The junction of degree one, `W_(L,-1) → W_(L,-1) ⊗ W_(L,0)`, takes
the stored row string of
degree one to the stored strings of degrees `N` and one. It is the bend of a paid map from the strings of degrees
`n + 1`
and one to the string of degree one, `n + 1` a multiple of the period: each stored letter `W` is carried to the left
carry
`W_(L,1)` by the square comparison `B_sq`, the left carries are merged by the graded COPY `μ^W` of the left carries (the
merge is diagonal in the fine left classes, where the reading `Λ(x)` of a letter is the row `x`), the product of grade
`n + 2 ≡ 1` is carried back by `B_sq^*`, the pads of the first string are capped by their vacua, and the first pad of
the
string of degree one is opened again by its vacuum state. Read through the string reads, the map multiplies them up to a
nonzero constant.

* `NativeEndpointVacuum.statePaid`, `cutPort`, `prodVec`: a paid vacuum state, a cut as a port, product functionals.
* `EvenTableLetters.rowLeftRead`: the stored string of degree `k + 1` carried to one left carry; `rowLeftRead_read`.
* `EvenTableLetters.rowZeroJoin`, `rowZeroJoin_read`: the map of the junction and its read.
* `EvenTableLetters.rowZeroJunctionPacket`, `rowZeroJunctionState`: the junction as a paid state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {leftColour rightColour : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- **The state of an endpoint vacuum, paid** (Section 14): the placed state reads the vacuum on the cut. -/
def NativeEndpointVacuum.statePaid {a b : U} {A : NativeMarkedSourcePacket source a b u p X}
    (v : NativeEndpointVacuum A) : (NativePacketCut.empty R embed).PaidMap A.cut v.vacuum where
  placed := v.state
  scale := v.stateScale
  read := by
    rw [v.stateRead]
    have g : ((A.cut.gauge / (NativePacketCut.empty R embed).gauge : ℂˣ) : ℂ) = A.cut.gauge := by
      change ((A.cut.gauge / 1 : ℂˣ) : ℂ) = _
      rw [div_one]
    simp only [NativePacketCut.multiplier, g]
    rfl

end SymPlGH.TwoSorted

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Generic

variable {X Y X' Y' : Type} [Fintype X] [Fintype Y]

/-- The product of two functionals on a product. -/
def prodVec (u : X → ℂ) (v : Y → ℂ) : X × Y → ℂ := fun w => u w.1 * v w.2

omit [Fintype X] [Fintype Y] in
/-- The product vector at a pair is the product of the entries. -/
@[simp] theorem prodVec_apply (u : X → ℂ) (v : Y → ℂ) (w : X × Y) : prodVec u v w = u w.1 * v w.2 := rfl

/-- Product functionals read a Kronecker product factor by factor. -/
theorem prodVec_vecMul_kronecker (u : X → ℂ) (v : Y → ℂ) (f : Matrix X X' ℂ) (g : Matrix Y Y' ℂ) :
    prodVec u v ᵥ* (f ⊗ₖ g) = prodVec (u ᵥ* f) (v ᵥ* g) := by
  funext w
  simp only [prodVec, Matrix.vecMul, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype X] [Fintype Y] in
/-- The product vector is linear in its first factor. -/
theorem prodVec_smul_left (c : ℂ) (u : X → ℂ) (v : Y → ℂ) : prodVec (c • u) v = c • prodVec u v := by
  funext w
  simp only [prodVec, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype X] in
/-- A functional read through a matrix whose rows are renumbered. -/
theorem vecMul_submatrix_equiv {Z : Type} [Fintype X] (ρ : Y → ℂ) (f : Matrix X Z ℂ) (e : Y ≃ X) :
    ρ ᵥ* f.submatrix e id = (ρ ∘ e.symm) ᵥ* f := by
  funext z
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
  (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]

local notation "embed" => D.presentation.field.complexEmbedding
local notation "LFine" => FieldReaderClass (leftPowerRows D.presentation 2)
local notation "YL[" k "]" => leftCarryCut DL C leftFine leftCoarse k

/-- A cut as a port of the body words: only its regroupings are used, so its inverse passages are zero. -/
def cutPort {n : ℕ} {u : Fin n → Bool} {p : Fin n → D.residuePalette.PortCurrent} {X : Type} [Fintype X]
    [DecidableEq X] (A : NativePacketCut D.residuePalette embed u p X) :
    NativeBodyPort D.residuePalette embed (Fin q) :=
  ⟨n, u, p, X, A, fun _ => 0⟩

/-- The power of the left carry reached after the letters of a stored string of degree `k + 1`. -/
def leftPower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + leftPower k

/-- The left power of `k` is `k + 1`. -/
theorem leftPower_eq : ∀ k, leftPower k = k + 1
  | 0 => rfl
  | k + 1 => by rw [leftPower, leftPower_eq k]; ring

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The stored string of degree `k + 1` carried to one left carry** (Lemmas 14.12 and 14.13): the pads are capped
by their
vacua except the closing one, each letter `W` is carried to `W_(L,1)` by the square comparison, and the left carries are
merged by the graded COPY into the left carry of power `k + 1`. The paid map comes with its matrix. -/
def rowLeftRead : (k : ℕ) →
    Σ f : Matrix (LFine × (E.rowStringChain divides twoPower 0).Index)
        (E.rowStringChain divides twoPower (k + 1)).Index ℂ,
      (E.rowStringChain divides twoPower (k + 1)).packet.cut.PaidMap
        ((leftCarryCut DL C leftFine leftCoarse (leftPower k)).tensor (E.rowStringChain divides twoPower 0).packet.cut)
            f
  | 0 =>
      let F := (padFirstR D DL DR C (rowLetter C divides twoPower)).capPaid.tensor
        ((squareIn C leftFine leftCoarse divides twoPower (DL := DL)).tensor
          (NativePacketCut.PaidMap.identity (E.rowStringChain divides twoPower 0).packet.cut))
      ⟨_, (NativeBodyPort.Reindex.leftUnit (cutPort ((leftCarryCut DL C leftFine leftCoarse 1).tensor
        (E.rowStringChain divides twoPower 0).packet.cut))).chart.output F⟩
  | k + 1 =>
      let rest := rowLeftRead k
      let F := (padFirstR D DL DR C (rowLetter C divides twoPower)).capPaid.tensor
        ((squareIn C leftFine leftCoarse divides twoPower (DL := DL)).tensor rest.2)
      let PA := cutPort (leftCarryCut DL C leftFine leftCoarse 1)
      let PB := cutPort (leftCarryCut DL C leftFine leftCoarse (leftPower k))
      let PZ := cutPort (E.rowStringChain divides twoPower 0).packet.cut
      let G1 := (NativeBodyPort.Reindex.leftUnit (PA.tensor (PB.tensor PZ))).chart.output F
      let G2 := (NativeBodyPort.Reindex.assocRight PA PB PZ).symm.chart.output G1
      ⟨_, G2.series ((leftMerge C leftFine leftCoarse 1 (leftPower k) (DL := DL)).tensor
        (NativePacketCut.PaidMap.identity (E.rowStringChain divides twoPower 0).packet.cut))⟩

/-- The constant of the read of a stored string carried to one left carry. -/
def leftReadScale (k : ℕ) : ℂ :=
  (squareInScale C leftFine leftCoarse (DL := DL) * (nativeSquareRoot q C.fine.width)⁻¹) *
    (balancedCopyScale leftFine.width * (squareInScale C leftFine leftCoarse (DL := DL) *
      (nativeSquareRoot q C.fine.width)⁻¹)) ^ k

/-- The costate of the closing pad of the stored strings. -/
abbrev closingCostate : (E.rowStringChain divides twoPower 0).Index → ℂ :=
  fun a => star ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum a ())

/-- **The read of the stored string carried to one left carry** (Lemmas 14.12 and 14.13): the row `x` of the left
carry
of power `k + 1` beside the costate of the closing pad, applied to the map, is a constant times the string read. -/
theorem rowLeftRead_read (x : Fin q) : ∀ k : ℕ,
    prodVec (leftRow leftFine (leftPower k) x) (E.closingCostate divides twoPower) ᵥ*
        (E.rowLeftRead divides twoPower leftFine leftCoarse k).1 =
      leftReadScale leftFine leftCoarse (C := C) (DL := DL) k • E.rowStringRead divides twoPower x (k + 1)
  | 0 => by
      let P := cutPort ((leftCarryCut DL C leftFine leftCoarse 1).tensor
          (E.rowStringChain divides twoPower 0).packet.cut)
      change prodVec (leftRow leftFine 1 x) (E.closingCostate divides twoPower) ᵥ*
          ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuumᴴ ⊗ₖ
            ((squareInScale C leftFine leftCoarse (DL := DL) •
              nativeSquareComparison embed DR.control.conjugate leftFine C.fine) ⊗ₖ
              (1 : Matrix (E.rowStringChain divides twoPower 0).Index (E.rowStringChain divides twoPower 0).Index
                  ℂ))).submatrix
            (NativeBodyPort.Reindex.leftUnit P).chart.labels id = _
      erw [vecMul_submatrix_equiv]
      have h1 : prodVec (leftRow leftFine 1 x) (E.closingCostate divides twoPower) ∘
          (NativeBodyPort.Reindex.leftUnit P).chart.labels.symm =
          prodVec (fun _ : Unit => (1 : ℂ)) (prodVec (leftRow leftFine 1 x) (E.closingCostate divides twoPower)) := by
        funext w
        obtain ⟨⟨⟩, a, b⟩ := w
        simp only [prodVec, one_mul, Function.comp_apply]
        rfl
      erw [h1]
      rw [prodVec_vecMul_kronecker, prodVec_vecMul_kronecker, squareIn_read, Matrix.vecMul_one]
      funext a
      obtain ⟨pi, l, b⟩ := a
      simp only [prodVec, Matrix.vecMul, dotProduct, Fintype.sum_unique, one_mul, Matrix.conjTranspose_apply,
        Pi.smul_apply, smul_eq_mul, leftReadScale, pow_zero, mul_one]
      change _ = _ * (star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum pi ()) *
        (rowReading C x l * star ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum b ())))
      ring
  | k + 1 => by
      have ih := rowLeftRead_read x k
      let PA := cutPort (leftCarryCut DL C leftFine leftCoarse 1)
      let PB := cutPort (leftCarryCut DL C leftFine leftCoarse (leftPower k))
      let PZ := cutPort (E.rowStringChain divides twoPower 0).packet.cut
      change prodVec (leftRow leftFine (1 + leftPower k) x) (E.closingCostate divides twoPower) ᵥ*
          (((coordinateCopy (C := LFine))ᴴ ⊗ₖ
            (1 : Matrix (E.rowStringChain divides twoPower 0).Index (E.rowStringChain divides twoPower 0).Index ℂ)) *
          (((((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuumᴴ ⊗ₖ
            ((squareInScale C leftFine leftCoarse (DL := DL) •
              nativeSquareComparison embed DR.control.conjugate leftFine C.fine) ⊗ₖ
              (E.rowLeftRead divides twoPower leftFine leftCoarse k).1)).submatrix
            (NativeBodyPort.Reindex.leftUnit (PA.tensor (PB.tensor PZ))).chart.labels id).submatrix
            (NativeBodyPort.Reindex.assocRight PA PB PZ).symm.chart.labels id :
              Matrix ((LFine × LFine) × (E.rowStringChain divides twoPower 0).Index)
                (E.rowStringChain divides twoPower (k + 1 + 1)).Index ℂ))) = _
      rw [← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, Matrix.vecMul_one, leftRow_merge]
      erw [vecMul_submatrix_equiv, vecMul_submatrix_equiv]
      have h1 : prodVec (balancedCopyScale leftFine.width • fun w : LFine × LFine =>
            leftRow leftFine 1 x w.1 * leftRow leftFine (leftPower k) x w.2) (E.closingCostate divides twoPower) ∘
          (NativeBodyPort.Reindex.assocRight PA PB PZ).symm.chart.labels.symm ∘
            (NativeBodyPort.Reindex.leftUnit (PA.tensor (PB.tensor PZ))).chart.labels.symm =
          prodVec (fun _ : Unit => (1 : ℂ)) (prodVec (balancedCopyScale leftFine.width • leftRow leftFine 1 x)
            (prodVec (leftRow leftFine (leftPower k) x) (E.closingCostate divides twoPower))) := by
        funext w
        obtain ⟨⟨⟩, a, b, c⟩ := w
        simp only [prodVec, one_mul, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        change balancedCopyScale leftFine.width * (leftRow leftFine 1 x a * leftRow leftFine (leftPower k) x b) *
          E.closingCostate divides twoPower c = _
        ring
      rw [Function.comp_assoc]
      erw [h1]
      rw [prodVec_vecMul_kronecker, prodVec_vecMul_kronecker, ih, Matrix.smul_vecMul, squareIn_read]
      funext a
      obtain ⟨pi, l, b⟩ := a
      simp only [prodVec, Matrix.vecMul, dotProduct, Fintype.sum_unique, one_mul, Matrix.conjTranspose_apply,
        Pi.smul_apply, smul_eq_mul, leftReadScale, pow_succ]
      change _ = _ * (star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum pi ()) *
        (rowReading C x l * E.rowStringRead divides twoPower x (k + 1) b))
      ring

/-- **The map of the junction at grade zero** (Lemmas 14.12, 14.13 and 14.21): the stored strings of degrees
`n + 1` and one
carried to the stored string of degree one, when `n + 2 ≡ 1` modulo the period. Both strings are carried to left
carries,
the closing pad of the first is capped, the left carries are merged into the left carry of grade `n + 2 ≡ 1`, carried
back to the letter `W` by the inverse square comparison, and the first pad is opened by its vacuum state. -/
def rowZeroJoin (n : ℕ) (hn : (leftPower n + 1) % period = 1 % period) :
    Σ f : Matrix (E.rowStringChain divides twoPower 1).Index
        ((E.rowStringChain divides twoPower (n + 1)).Index × (E.rowStringChain divides twoPower 1).Index) ℂ,
      ((E.rowStringChain divides twoPower (n + 1)).packet.cut.tensor
        (E.rowStringChain divides twoPower 1).packet.cut).PaidMap (E.rowStringChain divides twoPower 1).packet.cut
            f := by
  let S0 := (E.rowStringChain divides twoPower 0).packet.cut
  let A := E.rowLeftRead divides twoPower leftFine leftCoarse n
  let A1 := E.rowLeftRead divides twoPower leftFine leftCoarse 0
  let step1 := A.2.tensor A1.2
  let step2 := ((NativePacketCut.PaidMap.identity (leftCarryCut DL C leftFine leftCoarse (leftPower n))).tensor
      (padLastR D DL DR C (rowLetter C divides twoPower)).capPaid).tensor
    (NativePacketCut.PaidMap.identity ((leftCarryCut DL C leftFine leftCoarse 1).tensor S0))
  let PN := cutPort (leftCarryCut DL C leftFine leftCoarse (leftPower n))
  let P1 := cutPort (leftCarryCut DL C leftFine leftCoarse 1)
  let PZ := cutPort S0
  let R := ((NativeBodyPort.Reindex.rightUnit PN).tensor (NativeBodyPort.Reindex.refl (P1.tensor PZ))).trans
    (NativeBodyPort.Reindex.assocRight PN P1 PZ).symm
  let G3 := R.chart.output (step1.series step2)
  let G4 := G3.series ((leftMerge C leftFine leftCoarse (leftPower n) 1 (DL := DL)).tensor
    (NativePacketCut.PaidMap.identity S0))
  let G5 := G4.series ((leftIdentify C leftFine leftCoarse (leftPower n + 1) hn (DL := DL)).tensor
    (NativePacketCut.PaidMap.identity S0))
  let G6 := G5.series ((squareOut C leftFine leftCoarse divides twoPower (DL := DL)).tensor
    (NativePacketCut.PaidMap.identity S0))
  let PLZ := cutPort ((C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.tensor S0)
  let G7 := (NativeBodyPort.Reindex.leftUnit PLZ).symm.chart.output G6
  exact ⟨_, G7.series ((padFirstR D DL DR C (rowLetter C divides twoPower)).statePaid.tensor
    (NativePacketCut.PaidMap.identity ((C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.tensor S0)))⟩

/-- The constant of the junction at grade zero. -/
def zeroJoinScale (n : ℕ) : ℂ :=
  (squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) *
    balancedCopyScale leftFine.width * leftReadScale leftFine leftCoarse (C := C) (DL := DL) n *
      leftReadScale leftFine leftCoarse (C := C) (DL := DL) 0

omit [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
/-- The string read of degree `k + 1` as a product functional: the costate of the first pad, the reading of the first
letter, and the string read of degree `k`. -/
theorem rowStringRead_succ (x : Fin q) (k : ℕ) :
    E.rowStringRead divides twoPower x (k + 1) =
      prodVec (fun a => star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a ()))
        (prodVec (rowReading C x) (E.rowStringRead divides twoPower x k)) := rfl

/-- **The junction at grade zero multiplies the string reads** (Lemmas 14.12, 14.13 and 14.21): the string read
of degree one applied to the map of the junction is a constant times the product of the string reads of degrees `n + 1`
and one. -/
theorem rowZeroJoin_read (n : ℕ) (hn : (leftPower n + 1) % period = 1 % period) (x : Fin q) :
    E.rowStringRead divides twoPower x 1 ᵥ* (E.rowZeroJoin divides twoPower leftFine leftCoarse n hn).1 =
      zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n •
        prodVec (E.rowStringRead divides twoPower x (n + 1)) (E.rowStringRead divides twoPower x 1) := by
  have norm : (fun a => star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a ())) ᵥ*
      (padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum = fun _ => 1 := by
    funext u
    have h := congrFun (congrFun (padFirstR D DL DR C (rowLetter C divides twoPower)).norm u) u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    simpa only [Matrix.vecMul, dotProduct] using h
  have closing : (fun _ : Unit => (1 : ℂ)) ᵥ* ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum)ᴴ =
      E.rowStringRead divides twoPower x 0 := by
    funext a
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_unique, one_mul, Matrix.conjTranspose_apply]
    rfl
  have idRow : leftRow leftFine 1 x = leftRow leftFine (leftPower n + 1) x :=
    (leftRow_identify C leftFine (leftPower n + 1) hn x).symm
  have r0 : prodVec (leftRow leftFine 1 x) (E.rowStringRead divides twoPower x 0) ᵥ*
      (E.rowLeftRead divides twoPower leftFine leftCoarse 0).1 =
      leftReadScale leftFine leftCoarse (C := C) (DL := DL) 0 • E.rowStringRead divides twoPower x 1 :=
    E.rowLeftRead_read divides twoPower leftFine leftCoarse x 0
  have rn : prodVec (leftRow leftFine (leftPower n) x) (E.rowStringRead divides twoPower x 0) ᵥ*
      (E.rowLeftRead divides twoPower leftFine leftCoarse n).1 =
      leftReadScale leftFine leftCoarse (C := C) (DL := DL) n • E.rowStringRead divides twoPower x (n + 1) :=
    E.rowLeftRead_read divides twoPower leftFine leftCoarse x n
  let S0 := (E.rowStringChain divides twoPower 0).packet.cut
  let PN := cutPort (leftCarryCut DL C leftFine leftCoarse (leftPower n))
  let P1 := cutPort (leftCarryCut DL C leftFine leftCoarse 1)
  let PZ := cutPort S0
  let R := ((NativeBodyPort.Reindex.rightUnit PN).tensor (NativeBodyPort.Reindex.refl (P1.tensor PZ))).trans
    (NativeBodyPort.Reindex.assocRight PN P1 PZ).symm
  let PLZ := cutPort ((C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.tensor S0)
  simp only [rowZeroJoin]
  conv_lhs => rw [rowStringRead_succ]
  rw [← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, norm, Matrix.vecMul_one]
  erw [vecMul_submatrix_equiv]
  have e7 : prodVec (fun _ : Unit => (1 : ℂ)) (prodVec (rowReading C x) (E.rowStringRead divides twoPower x 0)) ∘
      (NativeBodyPort.Reindex.leftUnit PLZ).symm.chart.labels.symm =
      prodVec (rowReading C x) (E.rowStringRead divides twoPower x 0) := by
    funext w
    simp only [prodVec, Function.comp_apply, one_mul]
    rfl
  erw [e7]
  rw [← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, Matrix.vecMul_one, squareOut_read,
    ← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, Matrix.vecMul_one, Matrix.vecMul_one, idRow,
    ← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, Matrix.vecMul_one, Matrix.smul_vecMul, leftRow_merge]
  erw [vecMul_submatrix_equiv]
  have e3 : prodVec ((squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) •
        (balancedCopyScale leftFine.width • fun w : LFine × LFine =>
          leftRow leftFine (leftPower n) x w.1 * leftRow leftFine 1 x w.2))
        (E.rowStringRead divides twoPower x 0) ∘ R.chart.labels.symm =
      prodVec (prodVec (((squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) *
          balancedCopyScale leftFine.width) • leftRow leftFine (leftPower n) x) (fun _ : Unit => (1 : ℂ)))
        (prodVec (leftRow leftFine 1 x) (E.rowStringRead divides twoPower x 0)) := by
    funext w
    obtain ⟨⟨a, ⟨⟩⟩, b, z⟩ := w
    simp only [prodVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    change (squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) *
        (balancedCopyScale leftFine.width * (leftRow leftFine (leftPower n) x a * leftRow leftFine 1 x b)) *
          E.rowStringRead divides twoPower x 0 z = _
    ring
  erw [e3]
  rw [← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, prodVec_vecMul_kronecker, Matrix.vecMul_one,
    prodVec_vecMul_kronecker, Matrix.vecMul_one, closing, prodVec_smul_left, Matrix.smul_vecMul, rn, r0]
  funext w
  obtain ⟨a, b⟩ := w
  simp only [prodVec, Pi.smul_apply, smul_eq_mul, zeroJoinScale]
  ring

/-- **The word packet of the junction at grade zero** (Section 14): the stored string of degree one, followed
by the dual of the stored strings of degrees `n + 1` and one. -/
def rowZeroJunctionPacket (n : ℕ) :=
  E.appendChain (E.rowStringChain divides twoPower 1)
    (WordChain.dual (E.rowJoinWord_old divides twoPower (n + 1))
      (E.appendChain (E.rowStringChain divides twoPower (n + 1)) (E.rowStringChain divides twoPower 1)))

/-- **The junction at grade zero** (Lemmas 14.12, 14.13 and 14.21): the bend of its map, an actual state on the
cut of its word with the vector of the map. -/
def rowZeroJunctionState (n : ℕ) (hn : (leftPower n + 1) % period = 1 % period) :
    (NativePacketCut.empty D.residuePalette embed).PaidMap (E.rowZeroJunctionPacket divides twoPower n).packet.cut
      (Matrix.of fun (w : (E.rowStringChain divides twoPower 1).Index ×
        ((E.rowStringChain divides twoPower (n + 1)).Index × (E.rowStringChain divides twoPower 1).Index)) (_ : Unit) =>
          (E.rowZeroJoin divides twoPower leftFine leftCoarse n hn).1 w.1 w.2) :=
  (E.rowZeroJoin divides twoPower leftFine leftCoarse n hn).2.bend

end EvenTableLetters

end SymPlGH.Record.Direct

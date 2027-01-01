module

public import SymPlGH.Paper.Section13ConjugateClosedTransfer
public import SymPlGH.Paper.Section13PrintedBoundary

/-!
# Lemma 13.12 (rigidity) for label wires at any currents

Lemma 13.12 for label wires `A` (chart `J`, word `u`, currents `κA`) and `B` (chart `K`, word `v`,
currents `κ`), when the weighted matrix has finitely many lines at the boundary of four legs of `A`,
two in and two out (`FiniteLinesAt`). The cup sandwich `V = (1 ⊗ 1 ⊗ (cp_B 1)^*) (1 ⊗ Υ ⊗ 1)
(cp_A 1 ⊗ 1 ⊗ 1)` is placed with the cap of `B`, and its Gram operator lies on four legs of `A`.

* `UnitaryPlacementAt`: a placed unitary from `A ⊗ B` to `B ⊗ A` that carries both vectors `1`;
* `UnitaryPlacementAt.eq_of_labelWireAnchors`: the lemma, with the adjoints of realisable maps
  realisable by the mirror data;
* `UnitaryPlacementAt.eq_of_labelWireAnchors_full`: the lemma for the weighted matrix of framed
  product tables whose entries are roots of unity of a common period, where the adjoints are read
  over a number field closed under conjugation (the conjugate of a gadget, Lemma 6.6).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.LabelWireRigidityCurrents

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.TwoSorted.LabelWireRigidity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r}

/-- A placed unitary passage of the label wire `A` (word `u`, currents `κA`) through the label wire
`B` (word `v`, currents `κ`), carrying both vectors `1` across. -/
structure UnitaryPlacementAt {a b : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (R : ResiduePalette P) (embed : P.field.K →+* ℂ) (u : Fin a → Bool)
    (v : Fin b → Bool) (κA : Fin a → R.PortCurrent) (κ : Fin b → R.PortCurrent)
    (J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ) (K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ) where
  exchange : Matrix (B × A) (A × B) ℂ
  iso : exchangeᴴ * exchange = 1
  coiso : exchange * exchangeᴴ = 1
  units : ProbeExchangeUnits exchange
  placement : MarkedRectangularOperator R (Fin.append u v) (Fin.append v u) (Fin.append κA κ)
    (Fin.append κ κA)
  scale : P.field.K
  scaleLive : scale ≠ 0
  read : placement.table.map embed = embed scale •
    (orderedProductChart K J * exchange * (orderedProductChart J K)ᴴ)

namespace UnitaryPlacementAt

variable {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {κA : Fin a → R.PortCurrent}
  {κ : Fin b → R.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

theorem placedAt_finite_at {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
    {current : Fin n → R.PortCurrent}
    {H : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ} (iso : Hᴴ * H = 1) {M : Matrix I I ℂ}
    (actual : M ∈ PlacedAt R embed word word current current H H)
    (finite : FiniteLinesAt R word word current current) :
    (Set.range fun k : ℕ => projectiveRay ℂ (M ^ (k + 1))).Finite := by
  obtain ⟨G, s, live, read⟩ := actual
  exact G.finite_serialPowerRays_of_supportedRead_at embed H iso M (embed s)
    ((map_ne_zero embed).mpr live) read finite

/-- **Lemma 13.12 (rigidity)**, with the adjoints of realisable maps realisable by the mirror data.
Let `A` (chart `J`, word `u`, currents `κA`) and `B` (chart `K`, word `v`, currents `κ`) be label
wires: their copying tensors and vectors `1` are realisable at these currents. If the weighted
matrix has finitely many lines at the boundary of four legs of `A`, two in and two out, then two
realisable unitaries from `A ⊗ B` to `B ⊗ A` that carry both vectors `1` across and agree at one
vector `e_{α(b)} ⊗ e_b` for each label `b` of `B` are equal; their tables agree after the exchange
of their field scalars. -/
theorem eq_of_labelWireAnchors [Nonempty A] [Nonempty B]
    (X Y : UnitaryPlacementAt R embed u v κA κ J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator R u (Fin.append u u) κA (Fin.append κA κA))
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) u 0 κA)
    (o : P.field.K) (oLive : o ≠ 0)
    (onesRead : ones.table.map embed = embed o • (J * onesColumn A * emptyPacketChartᴴ))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) κ (Fin.append κ κ))
    (cB : P.field.K) (cBLive : cB ≠ 0)
    (copyBRead : copyB.table.map embed = embed cB •
      (orderedProductChart K K * (coordinateCopy (C := B)) * Kᴴ))
    (onesB : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) v 0 κ)
    (oB : P.field.K) (oBLive : oB ≠ 0)
    (onesBRead : onesB.table.map embed = embed oB • (K * onesColumn B * emptyPacketChartᴴ))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) =
      star (embed (P.rightFields.get m x)))
    (finite : FiniteLinesAt R (Fin.append u u) (Fin.append u u) (Fin.append κA κA) (Fin.append κA κA))
    (anchor : B → A)
    (agree : ∀ b₀, X.exchange *ᵥ Pi.single (anchor b₀,b₀) 1 =
      Y.exchange *ᵥ Pi.single (anchor b₀,b₀) 1) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table := by
  let T := Y.exchangeᴴ * X.exchange
  let JK := orderedProductChart J K
  let KJ := orderedProductChart K J
  have adj := @placedAt_adjoint l r P R embed M conj compatible edge left right
  have jjIso := orderedProductChart_isometry J J jIso jIso
  have kkIso := orderedProductChart_isometry K K kIso kIso
  have jkIso : JKᴴ * JK = 1 := orderedProductChart_isometry J K jIso kIso
  have kjIso : KJᴴ * KJ = 1 := orderedProductChart_isometry K J kIso jIso
  have xMem : X.exchange ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append κA κ)
      (Fin.append κ κA) JK KJ := ⟨X.placement, X.scale, X.scaleLive, X.read⟩
  have yMem : Y.exchange ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append κA κ)
      (Fin.append κ κA) JK KJ := ⟨Y.placement, Y.scale, Y.scaleLive, Y.read⟩
  have tMem : T ∈ PlacedAt R embed (Fin.append u v) (Fin.append u v) (Fin.append κA κ)
      (Fin.append κA κ) JK JK := placedAt_series kjIso xMem (adj yMem)
  have copyA : coordinateCopy (C := A) ∈ PlacedAt R embed u (Fin.append u u) κA (Fin.append κA κA) J
      (orderedProductChart J J) := ⟨copy, c, cLive, copyRead⟩
  have onesA : onesColumn A ∈ PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) u 0 κA emptyPacketChart J :=
    ⟨ones, o, oLive, onesRead⟩
  have copyB' : coordinateCopy (C := B) ∈ PlacedAt R embed v (Fin.append v v) κ (Fin.append κ κ) K
      (orderedProductChart K K) := ⟨copyB, cB, cBLive, copyBRead⟩
  have onesB' : onesColumn B ∈ PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) v 0 κ emptyPacketChart K :=
    ⟨onesB, oB, oBLive, onesBRead⟩
  have cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) 0 (Fin.append κA κA) emptyPacketChart
        (orderedProductChart J J) := by
    have h := placedAt_series jIso onesA copyA
    rwa [copy_mul_ones] at h
  have cupB : (coordinateCupColumn : Matrix (B × B) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append v v) 0 (Fin.append κ κ) emptyPacketChart
        (orderedProductChart K K) := by
    have h := placedAt_series kIso onesB' copyB'
    rwa [copy_mul_ones] at h
  have wireA : (1 : Matrix A A ℂ) ∈ PlacedAt R embed u u κA κA J J := by
    have h := placedAt_series jjIso copyA (adj copyA)
    rwa [copy_adjoint_mul_copy] at h
  have wireB : (1 : Matrix B B ℂ) ∈ PlacedAt R embed v v κ κ K K := by
    have h := placedAt_series kkIso copyB' (adj copyB')
    rwa [copy_adjoint_mul_copy] at h
  have capB := adj cupB
  have s1 := placedAt_recast (placedAt_parallel cupA wireB) (Nat.zero_add b).symm
    (Nat.add_assoc a a b).symm (append_nil_left _ v) (append_assoc_cast u u v)
    (append_nil_left _ κ) (append_assoc_cast κA κA κ)
    (Equiv.uniqueProd B Unit).symm (Equiv.prodAssoc A A B).symm (chart_append_emptyLeft K)
    (orderedProductChart_assocRight J J K)
  have s2 := placedAt_parallel s1 wireB
  have mid := placedAt_parallel (placedAt_parallel wireA tMem) wireB
  have s3 := placedAt_series (orderedProductChart_isometry _ K
    (orderedProductChart_isometry J _ jIso jkIso) kIso) s2 mid
  have s3' := placedAt_recast s3 rfl (Nat.add_assoc a (a + b) b).symm rfl
    (append_assoc_cast u (Fin.append u v) v) rfl (append_assoc_cast _ _ _)
    (Equiv.refl _) (Equiv.prodAssoc A (A × B) B).symm
    (by ext x i; rfl) (orderedProductChart_assocRight J JK K)
  have y1 := placedAt_recast (placedAt_parallel wireA capB) (Nat.add_assoc a b b) rfl
    (append_assoc_cast' u v v) (append_nil_right u _) (append_assoc_cast' _ _ _)
    (append_nil_right _ _) (Equiv.prodAssoc A B B)
    (Equiv.prodUnique A Unit).symm (orderedProductChart_assocLeft J K K) (chart_append_emptyRight J)
  have fin := placedAt_parallel wireA y1
  have vMem : cupSandwich T ∈ PlacedAt R embed (Fin.append v v) (Fin.append u u) (Fin.append κ κ)
      (Fin.append κA κA) (orderedProductChart K K) (orderedProductChart J J) :=
    placedAt_series (orderedProductChart_isometry J _ jIso
      (orderedProductChart_isometry JK K jkIso kIso)) s3' fin
  let V := cupSandwich T
  let δ := coordinateCopy (C := A)
  have gram : V * Vᴴ ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u) (Fin.append κA κA)
      (Fin.append κA κA) (orderedProductChart J J) (orderedProductChart J J) :=
    placedAt_series kkIso (adj vMem) vMem
  have proj : δ * δᴴ ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u) (Fin.append κA κA)
      (Fin.append κA κA) (orderedProductChart J J) (orderedProductChart J J) :=
    placedAt_series jIso (adj copyA) copyA
  have sandwich : V * Vᴴ * (δ * δᴴ) * (V * Vᴴ) ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u)
      (Fin.append κA κA) (Fin.append κA κA) (orderedProductChart J J) (orderedProductChart J J) := by
    have h := placedAt_series jjIso (placedAt_series jjIso gram proj) gram
    rwa [← Matrix.mul_assoc] at h
  have finiteGram := placedAt_finite_at jjIso gram finite
  have finiteCopy := placedAt_finite_at jjIso sandwich finite
  have units := residual_units_of X.exchange Y.exchange X.units Y.units Y.iso
  have idSpan : ∃ w, V *ᵥ w = fun p => if p.1 = p.2 then 1 else 0 := by
    let b₀ := Classical.choice ‹Nonempty B›
    refine ⟨fun p => if p.2 = b₀ then 1 else 0, ?_⟩
    funext ⟨x,y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, V,
      cupSandwich_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single b₀]
    · simpa [eq_comm] using units.2 y b₀ x
    · intro j _ off
      simp [off]
    · simp
  have rows (k : B × B) (i j : A) : (∑ a, V (a,i) k) = ∑ a, V (a,j) k := by
    obtain ⟨k₁, k₂⟩ := k
    simp only [V, cupSandwich_apply]
    exact (units.1 i k₂ k₁).trans (units.1 j k₂ k₁).symm
  have diag := cofacialCoefficient_diagonal_constant V idSpan rows finiteGram finiteCopy
  have tIso : Tᴴ * T = 1 := by
    change (Y.exchangeᴴ * X.exchange)ᴴ * (Y.exchangeᴴ * X.exchange) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc X.exchangeᴴ,
      ← Matrix.mul_assoc Y.exchange, Y.coiso, Matrix.one_mul, X.iso]
  have fixed (b₀ : B) : T (anchor b₀,b₀) (anchor b₀,b₀) = 1 := by
    have h : T *ᵥ Pi.single (anchor b₀,b₀) 1 = Pi.single (anchor b₀,b₀) 1 := by
      change (Y.exchangeᴴ * X.exchange) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, agree b₀, Matrix.mulVec_mulVec, Y.iso, Matrix.one_mulVec]
    rw [Matrix.mulVec_single] at h
    simpa using congrFun h (anchor b₀,b₀)
  have one : T = 1 := eq_one_of_isometry_of_diagonal_one T tIso (fun p => by
    rcases p with ⟨a₀,b₀⟩
    have h := diag (b₀,b₀) a₀ (anchor b₀)
    simp only [V, cupSandwich_apply] at h
    exact h.trans (fixed b₀))
  have equal : X.exchange = Y.exchange := by
    have h := congrArg (Y.exchange * ·) one
    change Y.exchange * (Y.exchangeᴴ * X.exchange) = Y.exchange * 1 at h
    rwa [← Matrix.mul_assoc Y.exchange, Y.coiso, Matrix.one_mul, Matrix.mul_one] at h
  refine ⟨equal, ?_⟩
  ext o' i
  apply embed.injective
  have xRead := congrFun (congrFun X.read o') i
  have yRead := congrFun (congrFun Y.read o') i
  change embed (X.placement.table o' i) =
    embed X.scale * (KJ * X.exchange * JKᴴ) o' i at xRead
  change embed (Y.placement.table o' i) =
    embed Y.scale * (KJ * Y.exchange * JKᴴ) o' i at yRead
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, xRead, yRead, equal]
  ring

variable {F : ExactFieldPresentation} (lift : P.field.K →+* F.K)
  (keep : ∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z)

/-- **The same placed unitary over the larger field**: the same matrix, with the extension of its
placed operator and of its scalar. -/
def coefficientExtend (X : UnitaryPlacementAt R P.field.complexEmbedding u v κA κ J K) :
    UnitaryPlacementAt (R.coefficientExtend lift) F.complexEmbedding u v κA κ J K where
  exchange := X.exchange
  iso := X.iso
  coiso := X.coiso
  units := X.units
  placement := X.placement.coefficientExtend lift
  scale := lift X.scale
  scaleLive := (map_ne_zero lift).mpr X.scaleLive
  read := MarkedRectangularOperator.coefficientExtend_read lift keep X.placement X.scale X.read

end UnitaryPlacementAt

namespace UnitaryPlacementAt

variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {κA : Fin a → D₀.residuePalette.PortCurrent}
  {κ : Fin b → D₀.residuePalette.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- **Lemma 13.12 (rigidity).** Let `𝒲` be given by framed product tables whose entries are roots of
unity of a common period. Let `A` (chart `J`, word `u`, currents `κA`) and `B` (chart `K`, word `v`,
currents `κ`) be label wires: their copying tensors and vectors `1` are realisable at these
currents. If `𝒲` has finitely many lines at the boundary of four legs of `A`, two in and two out,
then:
* two realisable unitaries from `A ⊗ B` to `B ⊗ A` that carry both vectors `1` across and agree at
  one vector `e_{α(b)} ⊗ e_b` for each label `b` of `B` are equal (their tables agree after the
  exchange of their field scalars);
* in particular two realisable passages of `A` through `B` between label wires that agree at these
  vectors are equal. -/
theorem eq_of_labelWireAnchors_full [Nonempty A] [Nonempty B] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator D₀.residuePalette u (Fin.append u u) κA (Fin.append κA κA))
    (c : P₀.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map P₀.field.complexEmbedding = P₀.field.complexEmbedding c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator D₀.residuePalette (Fin.elim0 : Fin 0 → Bool) u 0 κA)
    (o : P₀.field.K) (oLive : o ≠ 0)
    (onesRead : ones.table.map P₀.field.complexEmbedding = P₀.field.complexEmbedding o •
      (J * onesColumn A * emptyPacketChartᴴ))
    (copyB : MarkedRectangularOperator D₀.residuePalette v (Fin.append v v) κ (Fin.append κ κ))
    (cB : P₀.field.K) (cBLive : cB ≠ 0)
    (copyBRead : copyB.table.map P₀.field.complexEmbedding = P₀.field.complexEmbedding cB •
      (orderedProductChart K K * (coordinateCopy (C := B)) * Kᴴ))
    (onesB : MarkedRectangularOperator D₀.residuePalette (Fin.elim0 : Fin 0 → Bool) v 0 κ)
    (oB : P₀.field.K) (oBLive : oB ≠ 0)
    (onesBRead : onesB.table.map P₀.field.complexEmbedding = P₀.field.complexEmbedding oB •
      (K * onesColumn B * emptyPacketChartᴴ))
    (finite : FiniteLinesAt D₀.residuePalette (Fin.append u u) (Fin.append u u) (Fin.append κA κA)
      (Fin.append κA κA)) :
    (∀ (X Y : UnitaryPlacementAt D₀.residuePalette P₀.field.complexEmbedding u v κA κ J K)
        (anchor : B → A),
        (∀ b₀, X.exchange *ᵥ Pi.single (anchor b₀, b₀) 1 = Y.exchange *ᵥ Pi.single (anchor b₀, b₀) 1) →
        X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table) ∧
    (∀ (X Y : Matrix (B × A) (A × B) ℂ),
        CheckerboardBlockProjections X →
        (∀ k i, passageBlock X k i *ᵥ (1 : B → ℂ) = if k = i then 1 else 0) →
        X ∈ PlacedAt D₀.residuePalette P₀.field.complexEmbedding (Fin.append u v) (Fin.append v u)
          (Fin.append κA κ) (Fin.append κ κA) (orderedProductChart J K) (orderedProductChart K J) →
        CheckerboardBlockProjections Y →
        (∀ k i, passageBlock Y k i *ᵥ (1 : B → ℂ) = if k = i then 1 else 0) →
        Y ∈ PlacedAt D₀.residuePalette P₀.field.complexEmbedding (Fin.append u v) (Fin.append v u)
          (Fin.append κA κ) (Fin.append κ κA) (orderedProductChart J K) (orderedProductChart K J) →
        ∀ anchor : B → A,
          (∀ b₀, X *ᵥ Pi.single (anchor b₀, b₀) 1 = Y *ᵥ Pi.single (anchor b₀, b₀) 1) → X = Y) := by
  obtain ⟨L, lift, keep, conj, compatible⟩ := exists_conjugateClosedExtension D₀.presentation.field
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData_coefficientExtend entryPeriod positive periodic lift keep conj
    compatible
  have unitaries : ∀ (X Y : UnitaryPlacementAt D₀.residuePalette P₀.field.complexEmbedding u v κA κ J K)
      (anchor : B → A),
      (∀ b₀, X.exchange *ᵥ Pi.single (anchor b₀, b₀) 1 = Y.exchange *ᵥ Pi.single (anchor b₀, b₀) 1) →
      X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table := by
    intro X Y anchor agree
    let R₁ := D₀.residuePalette.coefficientExtend lift
    let X₁ : UnitaryPlacementAt R₁ L.complexEmbedding u v κA κ J K := X.coefficientExtend lift keep
    let Y₁ : UnitaryPlacementAt R₁ L.complexEmbedding u v κA κ J K := Y.coefficientExtend lift keep
    have copyRead₁ := MarkedRectangularOperator.coefficientExtend_read lift keep copy c copyRead
    have onesRead₁ := MarkedRectangularOperator.coefficientExtend_read lift keep ones o onesRead
    have copyBRead₁ := MarkedRectangularOperator.coefficientExtend_read lift keep copyB cB copyBRead
    have onesBRead₁ := MarkedRectangularOperator.coefficientExtend_read lift keep onesB oB onesBRead
    have finite₁ : FiniteLinesAt R₁ (Fin.append u u) (Fin.append u u) (Fin.append κA κA)
        (Fin.append κA κA) :=
      finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finite
    have agree₁ : ∀ b₀, X₁.exchange *ᵥ Pi.single (anchor b₀, b₀) 1 =
        Y₁.exchange *ᵥ Pi.single (anchor b₀, b₀) 1 := agree
    have equal : X₁.exchange = Y₁.exchange :=
      (X₁.eq_of_labelWireAnchors Y₁ jIso kIso
        (copy.coefficientExtend lift) (lift c) ((map_ne_zero lift).mpr cLive) copyRead₁
        (ones.coefficientExtend lift) (lift o) ((map_ne_zero lift).mpr oLive) onesRead₁
        (copyB.coefficientExtend lift) (lift cB) ((map_ne_zero lift).mpr cBLive) copyBRead₁
        (onesB.coefficientExtend lift) (lift oB) ((map_ne_zero lift).mpr oBLive) onesBRead₁
        Mi.mirror Mi.conj Mi.compatible Mi.edge Mi.left Mi.right finite₁ anchor agree₁).1
    change X.exchange = Y.exchange at equal
    refine ⟨equal, ?_⟩
    ext o' i
    apply P₀.field.complexEmbedding.injective
    have xRead := congrFun (congrFun X.read o') i
    have yRead := congrFun (congrFun Y.read o') i
    change P₀.field.complexEmbedding (X.placement.table o' i) =
      P₀.field.complexEmbedding X.scale *
        (orderedProductChart K J * X.exchange * (orderedProductChart J K)ᴴ) o' i at xRead
    change P₀.field.complexEmbedding (Y.placement.table o' i) =
      P₀.field.complexEmbedding Y.scale *
        (orderedProductChart K J * Y.exchange * (orderedProductChart J K)ᴴ) o' i at yRead
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, xRead, yRead, equal]
    ring
  refine ⟨unitaries, ?_⟩
  intro X Y xBlocks xOnes xMem yBlocks yOnes yMem anchor agree
  obtain ⟨GX, sX, lX, rX⟩ := xMem
  obtain ⟨GY, sY, lY, rY⟩ := yMem
  let UX : UnitaryPlacementAt D₀.residuePalette P₀.field.complexEmbedding u v κA κ J K :=
    ⟨X, xBlocks.unitary.1, xBlocks.unitary.2, probeUnits_of_passage xBlocks xOnes, GX, sX, lX, rX⟩
  let UY : UnitaryPlacementAt D₀.residuePalette P₀.field.complexEmbedding u v κA κ J K :=
    ⟨Y, yBlocks.unitary.1, yBlocks.unitary.2, probeUnits_of_passage yBlocks yOnes, GY, sY, lY, rY⟩
  exact (unitaries UX UY anchor agree).1

/-- **Lemma 13.12 (rigidity).** The printed statement: `SymPlGH.TwoSorted.LabelWireRigidityCurrents.UnitaryPlacementAt.eq_of_labelWireAnchors_full`. -/
alias _root_.SymPlGH.TwoSorted.LabelWireRigidityCurrents.CurrentUnitaryPlacement.eq_of_labelWireAnchors := SymPlGH.TwoSorted.LabelWireRigidityCurrents.UnitaryPlacementAt.eq_of_labelWireAnchors_full

end UnitaryPlacementAt

end SymPlGH.TwoSorted.LabelWireRigidityCurrents

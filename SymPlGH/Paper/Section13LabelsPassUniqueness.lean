module

public import SymPlGH.Paper.Section13LabelsPassBetweenLabelWires
public import SymPlGH.Problem.NativeFine.NativeFineCodeProduct

/-!
# Corollary 13.8(b): the uniqueness of the restricted passage

The label wire of `V` (Theorem 13.6 and the paragraph after it) is a label wire: the projection
onto `𝒜` is realisable, the adjoint of its copying tensor is a multiple of the product of matrices,
and its vector `1` is a multiple of the identity matrix. In the orthonormal basis
`e_a = (n/d)^{-1/2} P_a` the factor is `(n/d)^{1/2}`, which need not lie in the coefficient field.
The rigidity argument (Lemma 13.11) uses of the wire `A` only its cup, its identity and the
projection `cp cp^*`, and these carry the factors `1`, `1` and `n/d`:

* `cp^* = (n/d)^{1/2} Bᴴ m (B ⊗ B)`, so `cp cp^* = (n/d) (Bᴴ m (B ⊗ B))ᴴ (Bᴴ m (B ⊗ B))`;
* the cup is `(Bᴴ m (B ⊗ B))ᴴ Bᴴ 1`, the vector `1` of `V ⊗ V` being the identity matrix;
* the identity is `Bᴴ Π B` for the realisable projection `Π` onto `𝒜`.

Results.
* `LabelWireRigidityCurrents.CurrentUnitaryPlacement.eq_of_labelWireAnchors_cup`,
  `eq_of_root_passes_cup`: Lemma 13.11 with the wire `A` given by its realisable cup, identity and
  projection `cp cp^*`.
* `ResiduePalette.currentCodeMapBank_matrixHostProduct_of_cup`: the product of matrices of a wire
  is realisable from its cup.
* `ResiduePalette.labelWireOfWire_structure`: the identity, the cup and `cp cp^*` of the label wire
  of `V` are realisable.
* `FramedProductData.labelWire_labelsPass_b`: Corollary 13.8(b) with the printed hypotheses only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.LabelWireRigidityCurrents

open Matrix SymPlGH SymPlGH.CopyPartition MarkedRectangularOperator LabelWireRigidity
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r}

namespace CurrentUnitaryPlacement

variable {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {κ : Fin b → R.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- **Lemma 13.12 (rigidity)**, with the label wire `A` given by its realisable cup, its realisable
identity and the realisable projection `cp cp^*` onto the span of the vectors `e_a ⊗ e_a`, and the
label wire `B` at any currents `κ` by its copying tensor and its vector `1`. If the boundary
gadgets on four legs of `A` have finitely many rays, two realisable passages of `A` through `B`
that carry both vectors `1` across and agree at one vector `e_{α(b)} ⊗ e_b` for each label `b` of
`B` are equal. -/
theorem eq_of_labelWireAnchors_cup [Nonempty A] [Nonempty B]
    (X Y : CurrentUnitaryPlacement R embed u v κ J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) 0 0 emptyPacketChart
        (orderedProductChart J J))
    (wireA : (1 : Matrix A A ℂ) ∈ PlacedAt R embed u u 0 0 J J)
    (proj : coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ ∈
      PlacedAt R embed (Fin.append u u) (Fin.append u u) 0 0
        (orderedProductChart J J) (orderedProductChart J J))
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
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite)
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
  have xMem : X.exchange ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append 0 κ)
      (Fin.append κ 0) JK KJ := ⟨X.placement, X.scale, X.scaleLive, X.read⟩
  have yMem : Y.exchange ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append 0 κ)
      (Fin.append κ 0) JK KJ := ⟨Y.placement, Y.scale, Y.scaleLive, Y.read⟩
  have tMem : T ∈ PlacedAt R embed (Fin.append u v) (Fin.append u v) (Fin.append 0 κ)
      (Fin.append 0 κ) JK JK := placedAt_series kjIso xMem (adj yMem)
  have copyB' : coordinateCopy (C := B) ∈ PlacedAt R embed v (Fin.append v v) κ (Fin.append κ κ) K
      (orderedProductChart K K) := ⟨copyB, cB, cBLive, copyBRead⟩
  have onesB' : onesColumn B ∈ PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) v 0 κ emptyPacketChart K :=
    ⟨onesB, oB, oBLive, onesBRead⟩
  have cupB : (coordinateCupColumn : Matrix (B × B) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append v v) 0 (Fin.append κ κ) emptyPacketChart
        (orderedProductChart K K) := by
    have h := placedAt_series kIso onesB' copyB'
    rwa [copy_mul_ones] at h
  have wireB : (1 : Matrix B B ℂ) ∈ PlacedAt R embed v v κ κ K K := by
    have h := placedAt_series kkIso copyB' (adj copyB')
    rwa [copy_adjoint_mul_copy] at h
  have capB := adj cupB
  have s1 := placedAt_recast (placedAt_parallel cupA wireB) (Nat.zero_add b).symm
    (Nat.add_assoc a a b).symm (append_nil_left _ v) (append_assoc_cast u u v)
    (append_nil_left _ κ) (zero_append_assoc κ)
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
      (Fin.append 0 0) (orderedProductChart K K) (orderedProductChart J J) :=
    placedAt_series (orderedProductChart_isometry J _ jIso
      (orderedProductChart_isometry JK K jkIso kIso)) s3' fin
  rw [zeroAppend] at vMem
  let V := cupSandwich T
  let δ := coordinateCopy (C := A)
  have gram : V * Vᴴ ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := placedAt_series kkIso (adj vMem) vMem
  have sandwich : V * Vᴴ * (δ * δᴴ) * (V * Vᴴ) ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u)
      0 0 (orderedProductChart J J) (orderedProductChart J J) := by
    have h := placedAt_series jjIso (placedAt_series jjIso gram proj) gram
    rwa [← Matrix.mul_assoc] at h
  have finiteGram := placedAt_finite jjIso gram finite
  have finiteCopy := placedAt_finite jjIso sandwich finite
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

/-- **The uniqueness clause of Corollary 13.8**, from Lemma 13.11 with the wire `A` given by its
cup, its identity and `cp cp^*`: two realisable passages of `A` through the label wire `B` for which
the basis vector `e_root` of one label of `A` passes unchanged are equal. -/
theorem eq_of_root_passes_cup [Nonempty A] [Nonempty B]
    (X Y : CurrentUnitaryPlacement R embed u v κ J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) 0 0 emptyPacketChart
        (orderedProductChart J J))
    (wireA : (1 : Matrix A A ℂ) ∈ PlacedAt R embed u u 0 0 J J)
    (proj : coordinateCopy (C := A) * (coordinateCopy (C := A))ᴴ ∈
      PlacedAt R embed (Fin.append u u) (Fin.append u u) 0 0
        (orderedProductChart J J) (orderedProductChart J J))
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
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite)
    (root : A)
    (xRoot : ∀ b₀, X.exchange *ᵥ Pi.single (root, b₀) 1 = Pi.single (b₀, root) 1)
    (yRoot : ∀ b₀, Y.exchange *ᵥ Pi.single (root, b₀) 1 = Pi.single (b₀, root) 1) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table :=
  X.eq_of_labelWireAnchors_cup Y jIso kIso cupA wireA proj copyB cB cBLive copyBRead onesB oB oBLive
    onesBRead M conj compatible edge left right finite (fun _ => root)
    fun b₀ => (xRoot b₀).trans (yRoot b₀).symm

end CurrentUnitaryPlacement

end SymPlGH.TwoSorted.LabelWireRigidityCurrents

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH SymPlGH.CopyPartition Matrix MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "Id" => (1 : Matrix I I ℂ)
local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side

private theorem zeroAppend (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- **The product of matrices of a wire is realisable from its cup**: the wire passed twice through
and once closed by the adjoint of the cup. -/
theorem currentCodeMapBank_matrixHostProduct_of_cup (J : Matrix (Fin 1 → Colour) I ℂ)
    (wire : Id ∈ R.currentCodeMapBank site site 0 0 J J)
    (cupV : (coordinateCupColumn : Matrix (I × I) Unit ℂ) ∈
      R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart (orderedProductChart J J))
    (Mi : BankAdjointData R) :
    let K := orderedProductChart J J
    matrixHostProductMatrix ∈ R.currentCodeMapBank (Fin.append word word) word 0 0
      (orderedProductChart K K) K := by
  intro K
  let cup : Matrix (I × I) Unit ℂ := coordinateCupColumn
  have cap := Mi.adjoint_mem cupV
  have placed := R.currentCodeMapBank_parallel wire (R.currentCodeMapBank_parallel cap wire)
  let source : (I × I) × (I × I) ≃ I × ((I × I) × I) :=
    ⟨fun p => (p.1.1,((p.1.2,p.2.1),p.2.2)),
      fun p => ((p.1,p.2.1.1),(p.2.1.2,p.2.2)),fun _ => rfl,fun _ => rfl⟩
  let target : I × I ≃ I × (Unit × I) :=
    ⟨fun p => (p.1,((),p.2)),fun p => (p.1,p.2.2),fun _ => rfl,by
      rintro ⟨a,⟨⟩,b⟩
      rfl⟩
  have inWord : Fin.append site (Fin.append word site) = Fin.append word word := by
    funext i
    fin_cases i <;> rfl
  have outWord : Fin.append site (Fin.append (Fin.elim0 : Fin 0 → Bool) site) = word := by
    funext i
    fin_cases i <;> rfl
  have inChart : (orderedProductChart J (orderedProductChart K J)).submatrix id source =
      orderedProductChart K K := by
    ext pins ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp only [K,orderedProductChart,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,id_eq,source,
      Equiv.coe_fn_mk]
    let tail := (Fin.appendEquiv 1 3).symm pins
    let middle := (Fin.appendEquiv 2 1).symm tail.2
    let inner := (Fin.appendEquiv 1 1).symm middle.1
    let pairs := (Fin.appendEquiv 2 2).symm pins
    let first := (Fin.appendEquiv 1 1).symm pairs.1
    let last := (Fin.appendEquiv 1 1).symm pairs.2
    let one := Equiv.funUnique (Fin 1) Colour
    have aRead : tail.1 = first.1 := one.injective rfl
    have bRead : inner.1 = first.2 := one.injective rfl
    have cRead : inner.2 = last.1 := one.injective rfl
    have dRead : middle.2 = last.2 := one.injective rfl
    change J tail.1 a * ((J inner.1 b * J inner.2 c) * J middle.2 d) =
      (J first.1 a * J first.2 b) * (J last.1 c * J last.2 d)
    rw [aRead,bRead,cRead,dRead]
    ring
  have outChart : (orderedProductChart J (orderedProductChart emptyPacketChart J)).submatrix id target = K := by
    ext pins ⟨a,b⟩
    simp only [K,orderedProductChart,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,id_eq,target,
      Equiv.coe_fn_mk,emptyPacketChart,Matrix.of_apply,one_mul]
    let pair := (Fin.appendEquiv 1 1).symm pins
    change J pair.1 a * J ((Fin.appendEquiv 0 1).symm pair.2).2 b = J pair.1 a * J pair.2 b
    have endRead : ((Fin.appendEquiv 0 1).symm pair.2).2 = pair.2 :=
      (Equiv.funUnique (Fin 1) Colour).injective rfl
    rw [endRead]
  have keepPins (a : ℕ) : (fun pins : Fin a → Colour => pins ∘ Fin.cast (rfl : a = a)) = id := by
    funext pins
    simp only [Fin.cast_refl,Function.comp_id,id_eq]
  have result := R.currentCodeMapBank_recastCuts
    (u' := Fin.append word word) (v' := word) (p' := (0 : Fin 4 → R.PortCurrent))
    (q' := (0 : Fin 2 → R.PortCurrent)) (A' := orderedProductChart K K) (B' := K) placed rfl rfl
    (by simpa only [Fin.cast_refl,Function.comp_id] using inWord)
    (by simpa only [Fin.cast_refl,Function.comp_id] using outWord)
    (by simp only [Fin.cast_refl,Function.comp_id,zeroAppend])
    (by simp only [Fin.cast_refl,Function.comp_id,zeroAppend])
    source target
    (by rwa [keepPins])
    (by rwa [keepPins])
  have product : ((Id ⊗ₖ (cupᴴ ⊗ₖ Id)).submatrix target source) = matrixHostProductMatrix := by
    ext ⟨a,b⟩ ⟨⟨x,y⟩,⟨z,w⟩⟩
    change Id a x * (star (cup (y,z) ()) * Id b w) =
      if a = x ∧ y = z ∧ b = w then 1 else 0
    simp only [cup,coordinateCupColumn,Matrix.of_apply,Matrix.one_apply,apply_ite star,star_one,star_zero]
    by_cases first : a = x <;> by_cases middle : y = z <;> by_cases last : b = w <;>
      simp [first,middle,last]
  rwa [product] at result


/-- A realisable map divided by a nonzero natural number, multiplied back. -/
theorem currentCodeMapBank_of_invNatSmul {a b : ℕ} {I' J' : Type} [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I' ℂ} {B : Matrix (Fin b → Colour) J' ℂ} {M : Matrix J' I' ℂ}
    {n : ℕ} (hn : n ≠ 0) (h : ((n : ℂ)⁻¹ • M) ∈ R.currentCodeMapBank u v p q A B) :
    M ∈ R.currentCodeMapBank u v p q A B := by
  obtain ⟨G, s, hs, read⟩ := h
  have hn' : (n : P.field.K) ≠ 0 := by
    intro h0
    have e := congrArg P.field.complexEmbedding h0
    rw [map_natCast, map_zero] at e
    exact hn (by exact_mod_cast e)
  refine ⟨G, s * (n : P.field.K)⁻¹, mul_ne_zero hs (inv_ne_zero hn'), ?_⟩
  rw [read, map_mul, map_inv₀, map_natCast, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

variable {E : Matrix (I × I) (I × I) ℂ}

/-- **The label wire of `V` is a label wire** (the paragraph after Theorem 13.6), in the form used
by the rigidity lemma: in the chart `H = pair * B` of the label wire, with `B` the normalized
minimal projections of `𝒜`, the identity, the cup `∑_a e_a ⊗ e_a` and the projection `cp cp^*`
onto the span of the `e_a ⊗ e_a` are realisable, with factors in the coefficient field. The inputs
are the equality structure of `V` (its identity, copying tensor and vector `1`), the realisable
projection onto `𝒜`, and the adjoint data. -/
theorem labelWireOfWire_structure (J : Matrix (Fin 1 → Colour) I ℂ) (iso : Jᴴ * J = 1)
    (wire : Id ∈ R.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank site word 0 0 J (orderedProductChart J J))
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (Mi : BankAdjointData R)
    (D : SplitExpectationModel I E) (root : Fin D.blockCount)
    (rankOne : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (projection : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0
      (orderedProductChart J J) (orderedProductChart J J)) :
    let H := orderedProductChart J J * D.uniformAtomChart root
    (1 : Matrix (Fin D.blockCount) (Fin D.blockCount) ℂ) ∈ R.currentCodeMapBank word word 0 0 H H ∧
      (coordinateCupColumn : Matrix (Fin D.blockCount × Fin D.blockCount) Unit ℂ) ∈
        R.currentCodeMapBank Fin.elim0 (Fin.append word word) 0 0 emptyPacketChart
          (orderedProductChart H H) ∧
      coordinateCopy (C := Fin D.blockCount) * (coordinateCopy (C := Fin D.blockCount))ᴴ ∈
        R.currentCodeMapBank (Fin.append word word) (Fin.append word word) 0 0
          (orderedProductChart H H) (orderedProductChart H H) := by
  intro H
  let K := orderedProductChart J J
  let B := D.uniformAtomChart root
  let Δ := coordinateCopy (C := Fin D.blockCount)
  let M : Matrix (I × I) ((I × I) × (I × I)) ℂ := matrixHostProductMatrix
  let α := D.atomColumnLength root
  have αLive : α ≠ 0 := D.atomColumnLength_ne_zero root
  have αReal : star α = α := Complex.conj_ofReal _
  have αSq : α * α = (D.size root : ℂ) := SymPlGH.Paper.LabelWirePasses.atomLength_sq D root
  have cupV := wireCup_mem_bank_of_copy (R := R) (J := J) (side := side) iso copy ones
  have host := currentCodeMapBank_matrixHostProduct_of_cup J wire cupV Mi
  obtain ⟨Q, s, sLive, qRead⟩ := projection
  have included : Q.table.map P.field.complexEmbedding =
      P.field.complexEmbedding s • (K * (B * Bᴴ) * Kᴴ) := by
    rw [D.uniformAtomChart_projection root rankOne uniform]
    exact qRead
  have enter : B ∈ R.currentCodeMapBank word word 0 0 H K := by
    refine ⟨Q, s, sLive, ?_⟩
    change _ = _ • (K * B * (K * B)ᴴ)
    rw [included, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have exit : Bᴴ ∈ R.currentCodeMapBank word word 0 0 K H := by
    refine ⟨Q, s, sLive, ?_⟩
    change _ = _ • ((K * B) * Bᴴ * Kᴴ)
    rw [included]
    simp only [Matrix.mul_assoc]
  have kIso : Kᴴ * K = 1 := orderedProductChart_isometry J J iso iso
  have inIso := orderedProductChart_isometry K K kIso kIso
  have bIso : Bᴴ * B = 1 := D.uniformAtomChart_isometry root rankOne uniform
  have hIso : Hᴴ * H = 1 := by
    change (K * B)ᴴ * (K * B) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, kIso, Matrix.one_mul, bIso]
  have first : B ⊗ₖ B ∈ R.currentCodeMapBank (Fin.append word word) (Fin.append word word) 0 0
      (orderedProductChart H H) (orderedProductChart K K) := by
    simpa only [zeroAppend] using R.currentCodeMapBank_parallel enter enter
  have paid := R.currentCodeMapBank_series (B := K) (by convert kIso)
    (R.currentCodeMapBank_series (B := orderedProductChart K K) (by convert inIso) first host) exit
  have hostRead : M * (B ⊗ₖ B) = α⁻¹ • (B * Δᴴ) := normalizedFineCodeMultiplication_read D root
  have productRead : Bᴴ * (M * (B ⊗ₖ B)) = α⁻¹ • Δᴴ := by
    rw [hostRead, Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul]
  change Bᴴ * (M * (B ⊗ₖ B)) ∈ _ at paid
  rw [productRead] at paid
  have paidAdj := Mi.adjoint_mem paid
  refine ⟨?_, ?_, ?_⟩
  · have h := R.currentCodeMapBank_series (B := K) (by convert kIso) enter exit
    rwa [bIso] at h
  · have toAtoms := R.currentCodeMapBank_series (B := K) (by convert kIso) cupV exit
    have h := R.currentCodeMapBank_series (B := H) (by convert hIso) toAtoms paidAdj
    have cupCol : (coordinateCupColumn : Matrix (I × I) Unit ℂ) =
        SymPlGH.Paper.CableOfPassage.identityColumn I := by
      ext ⟨x, y⟩ w
      rfl
    have read : (α⁻¹ • Δᴴ)ᴴ * (Bᴴ * (coordinateCupColumn : Matrix (I × I) Unit ℂ)) =
        coordinateCupColumn := by
      rw [cupCol, SymPlGH.Paper.LabelWirePasses.identityColumn_atoms D root, Matrix.mul_smul,
        ← Matrix.mul_assoc, bIso, Matrix.one_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀,
        αReal, inv_mul_cancel₀ αLive, one_smul]
      exact LabelWireRigidity.copy_mul_ones (Fin D.blockCount)
    rwa [read] at h
  · have h := R.currentCodeMapBank_series (B := H) (by convert hIso) paid paidAdj
    have read : (α⁻¹ • Δᴴ)ᴴ * (α⁻¹ • Δᴴ) = ((D.size root : ℕ) : ℂ)⁻¹ • (Δ * Δᴴ) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, star_inv₀, αReal, ← mul_inv, αSq]
    rw [read] at h
    exact currentCodeMapBank_of_invNatSmul (D.size_pos root).ne' h

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.LabelWireRigidity
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)

section Framed

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **Corollary 13.8(b) as printed**, for a label wire `V` closed under conjugation. Let `X` be a
label wire on a word at any currents, and let the passage `W.operator` of `V` through `X` be a
passage between label wires (each of its blocks fixes the vector `1` of `X`). Then the restriction
`f` of the passage of both factors is a passage between label wires: each block of `f` fixes the
vector `1` of `X`, and `f` carries both vectors `1` across. If moreover `ℋ` has finitely many lines
at four legs of the label wire of `V`, then `f` is the only realisable unitary that carries both
vectors `1` across and has `f (e_root ⊗ x) = x ⊗ e_root`, and in particular the only realisable
passage between label wires for which `e_root` passes unchanged. The label wire of `V` is a label
wire by the paragraph after Theorem 13.6 (`ResiduePalette.labelWireOfWire_structure`); of `X` the
equality structure is asked. -/
theorem FramedProductData.labelWire_labelsPass_b [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank site word 0 0 J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair)
    (finite : (ResidueBoundaryGadget.rays D₀.residuePalette (operatorContour word word)).Finite)
    (W : LabelPacketPassage A₀ side J)
    (wOnes : ∀ k i, passageBlock W.operator k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) :
    ∃ E, SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A' →
        E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧
        D.commutantChannel ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
              (Fin.append 0 p') (Fin.append p' 0)
              (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) ∧
            -- the restriction is a passage between label wires: each block fixes the vector `1` of
            -- `X`, and it carries both vectors `1` across
            (∀ k i, passageBlock f k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) ∧
            ProbeExchangeUnits f ∧
            -- uniqueness: with the equality structure of `X`, and finitely many lines at four legs
            -- of the label wire
            (coordinateCopy (C := X) ∈ D₀.residuePalette.currentCodeMapBank u' (Fin.append u' u') p'
                (Fin.append p' p') A₀.chart (orderedProductChart A₀.chart A₀.chart) →
              onesColumn X ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 u' 0 p' emptyPacketChart
                A₀.chart →
              (ResidueBoundaryGadget.rays D₀.residuePalette
                (operatorContour (Fin.append word word) (Fin.append word word))).Finite →
              -- the only realisable unitary carrying both vectors `1` across and `e_root` past `X`
              (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
                g ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
                  (Fin.append 0 p') (Fin.append p' 0)
                  (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                  (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f) ∧
              -- in particular the only realisable passage between label wires with `e_root`
              -- passing unchanged
              (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                CheckerboardBlockProjections g →
                (∀ k i, passageBlock g k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) →
                g ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
                  (Fin.append 0 p') (Fin.append p' 0)
                  (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                  (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                (∀ k, passageBlock g k root = if k = root then 1 else 0) → g = f)) := by
  obtain ⟨E, actual, least, D, one, size, placedQ, root, line, rest⟩ :=
    D₀.labelWire_labelsPass J entryPeriod positive periodic conjugation iso inhabited wire copy ones
      conjugate finite W
  refine ⟨E, actual, least, D, one, size, placedQ, root, line, ?_⟩
  intro T f
  obtain ⟨h1, h2, h3, h4⟩ := rest
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData entryPeriod positive periodic conjugation
  have bIso := D.uniformAtomChart_isometry root one (fun a => size a root)
  have fOnes := restrictToAtoms_ones D root bIso W.operator wOnes
  have fUnits := probeUnits_of_blocks h2 fOnes
  refine ⟨h1, h2, h3, h4, fOnes, fUnits, ?_⟩
  intro copyX onesX finiteL
  obtain ⟨wireA, cupA, projA⟩ := ResiduePalette.labelWireOfWire_structure J iso wire copy ones Mi D root
    one (fun a => size a root) placedQ
  have jIso : (pair * D.uniformAtomChart root)ᴴ * (pair * D.uniformAtomChart root) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pairᴴ,
      orderedProductChart_isometry J J iso iso, Matrix.one_mul, bIso]
  obtain ⟨Gf, sf, lf, rf⟩ := h4
  obtain ⟨Gx, sx, lx, rx⟩ := copyX
  obtain ⟨Gy, sy, ly, ry⟩ := onesX
  have : Nonempty (Fin D.blockCount) := ⟨root⟩
  let Uf : LabelWireRigidityCurrents.CurrentUnitaryPlacement D₀.residuePalette
      P₀.field.complexEmbedding word u' p' (pair * D.uniformAtomChart root) A₀.chart :=
    ⟨f, h2.unitary.1, h2.unitary.2, fUnits, Gf, sf, lf, rf⟩
  have unitaryUnique : ∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
      gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
      g ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
        (Fin.append 0 p') (Fin.append p' 0)
        (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
        (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
      (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f := by
    intro g gIso gCoiso gUnits gMem gRoot
    obtain ⟨Gg, sg, lg, rg⟩ := gMem
    let Ug : LabelWireRigidityCurrents.CurrentUnitaryPlacement D₀.residuePalette
        P₀.field.complexEmbedding word u' p' (pair * D.uniformAtomChart root) A₀.chart :=
      ⟨g, gIso, gCoiso, gUnits, Gg, sg, lg, rg⟩
    exact ((Uf.eq_of_root_passes_cup Ug jIso A₀.isometry cupA wireA projA Gx sx lx rx Gy sy ly ry
      Mi.mirror Mi.conj Mi.compatible Mi.edge Mi.left Mi.right finiteL root
      (mulVec_single_of_rootBlock root h3) gRoot).1).symm
  refine ⟨unitaryUnique, fun g gBlocks gOnes gMem gRoot => ?_⟩
  exact unitaryUnique g gBlocks.unitary.1 gBlocks.unitary.2 (probeUnits_of_blocks gBlocks gOnes) gMem
    (mulVec_single_of_rootBlock root gRoot)

end Framed

end SymPlGH.TwoSorted

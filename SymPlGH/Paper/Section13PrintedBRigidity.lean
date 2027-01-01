module

public import SymPlGH.Problem.Native.NativeReferenceResidual
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.NeutralCodeMapBankAssociator
public import SymPlGH.Core.CoordinateDualCup

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 13.12 (rigidity)

Let `A` and `B` be label wires, with finitely many lines at the boundary of four legs of `A`, two in
and two out. Two realisable passages of `A` through `B` that agree at one vector `e_{α(b)} ⊗ e_b`
for each label `b` of `B` are equal.

A label wire is given by an isometric chart (its basis), with its copying tensor and its vector `1`
realisable; the adjoints are realisable by the mirror data. The proof follows the paper: for the
two passages `X`, `Y` the residual `Υ = Y^* X` is a realisable unitary on `A ⊗ B` that carries
both vectors `1` across, and

`V = (1 ⊗ 1 ⊗ (cp_B 1)^*) (1 ⊗ Υ ⊗ 1) (cp_A 1 ⊗ 1 ⊗ 1) : B ⊗ B → A ⊗ A`

is realisable, built from the cups of the two label wires, with `V (e_b ⊗ e_{b'}) =
∑_a e_a ⊗ Υ_{b' b} e_a`. The Gram operator `V V^*` and its sandwich with the projection `cp cp^*`
are realisable operators on four legs of `A`, so their powers lie on finitely many lines; then every
member of the span of the `Υ_{b' b}` has a constant diagonal, every diagonal entry of `Υ` is `1`,
and `Υ = 1`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LabelWireRigidity

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (embed : P.field.K →+* ℂ)

local notation "Colour" => Fin l ⊕ Fin r

/-- The matrices realised in the given charts by a placed operator with neutral currents, up to a
nonzero scalar of the field. -/
def Placed {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] (u : Fin a → Bool) (v : Fin b → Bool)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ) : Set (Matrix J I ℂ) :=
  {M | ∃ G : MarkedRectangularOperator R u v 0 0, ∃ s : P.field.K, s ≠ 0 ∧
    G.table.map embed = embed s • (B * M * Aᴴ)}

variable {R embed}

theorem zeroAppend {a b : ℕ} :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

theorem placed_series {a b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin c → Colour) K ℂ} (iso : Bᴴ * B = 1) {M : Matrix J I ℂ} {N : Matrix K J ℂ}
    (first : M ∈ Placed R embed u v A B) (next : N ∈ Placed R embed v w B C) :
    N * M ∈ Placed R embed u w A C := by
  obtain ⟨G, g, gLive, readG⟩ := first
  obtain ⟨H, h, hLive, readH⟩ := next
  exact ⟨G.series H, h * g, mul_ne_zero hLive gLive,
    table_map_series_supported G H embed A B C M N g h iso readG readH⟩

theorem placed_parallel {a b c d : ℕ} {I J K L : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin c → Colour) K ℂ} {E : Matrix (Fin d → Colour) L ℂ}
    {M : Matrix J I ℂ} {N : Matrix L K ℂ}
    (first : M ∈ Placed R embed u v A B) (second : N ∈ Placed R embed w x C E) :
    M ⊗ₖ N ∈ Placed R embed (Fin.append u w) (Fin.append v x) (orderedProductChart A C)
      (orderedProductChart B E) := by
  obtain ⟨G, g, gLive, readG⟩ := first
  obtain ⟨H, h, hLive, readH⟩ := second
  refine ⟨(G.parallel H).castWordsAndCurrents rfl rfl zeroAppend zeroAppend, g * h,
    mul_ne_zero gLive hLive, ?_⟩
  rw [table_castWordsAndCurrents]
  exact table_map_parallel_supported G H embed A B C E M N g h readG readH

theorem placed_adjoint (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) =
      star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) =
      star (embed (P.rightFields.get m x)))
    {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {M : Matrix J I ℂ}
    (actual : M ∈ Placed R embed u v A B) : Mᴴ ∈ Placed R embed v u B A := by
  obtain ⟨G, g, live, entry⟩ := actual
  refine ⟨G.adjoint mirror, conj g, (map_ne_zero conj).mpr live, ?_⟩
  rw [G.table_map_adjoint mirror embed edge left right, entry, compatible]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem placed_recast {a b c d : ℕ} {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J]
    [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool} {u' : Fin c → Bool} {v' : Fin d → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {A' : Matrix (Fin c → Colour) I' ℂ} {B' : Matrix (Fin d → Colour) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ Placed R embed u v A B)
    (input : c = a) (output : d = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ Placed R embed u' v' A' B' := by
  subst c d
  simp only [Fin.cast_refl, Function.comp_id] at uEq vEq sourceChart targetChart
  subst u' v'
  obtain ⟨G, g, live, table⟩ := actual
  refine ⟨G, g, live, ?_⟩
  rw [table, ← sourceChart, ← targetChart, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ target _, Matrix.submatrix_mul_equiv _ _ _ source _]
  rfl

theorem placed_finite {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
    {J : Matrix (Fin n → Colour) I ℂ} (iso : Jᴴ * J = 1) {M : Matrix I I ℂ}
    (actual : M ∈ Placed R embed word word J J)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (M ^ (k + 1))).Finite := by
  obtain ⟨G, s, live, read⟩ := actual
  exact G.finite_serialPowerRays_of_supportedRead embed J iso M (embed s)
    ((map_ne_zero embed).mpr live) read finite

/-! ### Charts of the empty word -/

theorem emptyChart_isometry :
    (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)ᴴ *
      (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ) = 1 := by
  ext u v
  simp [emptyPacketChart, Matrix.mul_apply]

theorem chart_append_emptyLeft {b : ℕ} {B : Type} (K : Matrix (Fin b → Colour) B ℂ) :
    (orderedProductChart (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ) K).submatrix
      (fun pins => pins ∘ Fin.cast (Nat.zero_add b).symm.symm) (Equiv.uniqueProd B Unit).symm = K := by
  ext x i
  have split : x ∘ Fin.cast (Nat.zero_add b) =
      Fin.append (Fin.elim0 : Fin 0 → Colour) x := by
    rw [Fin.append_left_nil _ _ rfl]
  change orderedProductChart emptyPacketChart K (x ∘ Fin.cast (Nat.zero_add b)) ((), i) = K x i
  rw [split]
  change (emptyPacketChart ⊗ₖ K) ((Fin.appendEquiv 0 b).symm (Fin.appendEquiv 0 b (Fin.elim0, x)))
    ((), i) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
  simp [emptyPacketChart]

theorem chart_append_emptyRight {a : ℕ} {A : Type} (J : Matrix (Fin a → Colour) A ℂ) :
    (orderedProductChart J (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)).submatrix
      (fun pins => pins ∘ Fin.cast (rfl : a = a + 0).symm) (Equiv.prodUnique A Unit).symm = J := by
  ext x i
  have split : x ∘ Fin.cast (rfl : a = a + 0).symm = Fin.append x (Fin.elim0 : Fin 0 → Colour) := by
    rw [Fin.append_right_nil _ _ rfl]
  change orderedProductChart J emptyPacketChart (x ∘ Fin.cast (rfl : a = a + 0).symm) (i, ()) = J x i
  rw [split]
  change (J ⊗ₖ emptyPacketChart) ((Fin.appendEquiv a 0).symm (Fin.appendEquiv a 0 (x, Fin.elim0)))
    (i, ()) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
  simp [emptyPacketChart]

theorem append_assoc_cast {a b c : ℕ} {T : Type} (x : Fin a → T) (y : Fin b → T) (z : Fin c → T) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm =
      Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

theorem append_assoc_cast' {a b c : ℕ} {T : Type} (x : Fin a → T) (y : Fin b → T) (z : Fin c → T) :
    Fin.append x (Fin.append y z) ∘ Fin.cast (Nat.add_assoc a b c) =
      Fin.append (Fin.append x y) z := by
  rw [Fin.append_assoc]

/-! ### The vector `1`, the cup and the copying tensor -/

/-- The vector `1 = ∑_a e_a` of an equality structure, as a column. -/
def onesColumn (I : Type) : Matrix I Unit ℂ := Matrix.of fun _ _ => 1

theorem copy_mul_ones (I : Type) [Fintype I] [DecidableEq I] :
    coordinateCopy (C := I) * onesColumn I = (coordinateCupColumn : Matrix (I × I) Unit ℂ) := by
  ext ⟨x, y⟩ v
  simp only [coordinateCupColumn, coordinateCopy, onesColumn, Matrix.mul_apply, Matrix.of_apply,
    mul_one]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [Prod.ext_iff, Ne.symm hb]
    · simp
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [Prod.ext_iff, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro hx hy
    exact hxy (hx.trans hy.symm)

theorem copy_adjoint_mul_copy (I : Type) [Fintype I] [DecidableEq I] :
    (coordinateCopy (C := I))ᴴ * coordinateCopy (C := I) = 1 := by
  ext a b
  simp only [coordinateCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (b, b)]
  · by_cases h : a = b
    · subst h; simp
    · simp [Prod.ext_iff, h, Ne.symm h]
  · intro p _ hp
    simp [hp]
  · simp

/-! ### The matrix `V` -/

section V

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The cup of `A` beside the wire `B`, regrouped. -/
def cupBeside : Matrix (A × (A × B)) B ℂ :=
  ((coordinateCupColumn : Matrix (A × A) Unit ℂ) ⊗ₖ (1 : Matrix B B ℂ)).submatrix
    (Equiv.prodAssoc A A B).symm (Equiv.uniqueProd B Unit).symm

/-- The wire `A` beside the adjoint of the cup of `B`, regrouped. -/
def capBeside : Matrix A ((A × B) × B) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ (coordinateCupColumn : Matrix (B × B) Unit ℂ)ᴴ).submatrix
    (Equiv.prodUnique A Unit).symm (Equiv.prodAssoc A B B)

/-- `V = (1 ⊗ 1 ⊗ (cp_B 1)^*) (1 ⊗ T ⊗ 1) (cp_A 1 ⊗ 1 ⊗ 1)`, in the grouping of the placement. -/
def cupSandwich (T : Matrix (A × B) (A × B) ℂ) : Matrix (A × A) (B × B) ℂ :=
  let middle : Matrix ((A × (A × B)) × B) (B × B) ℂ :=
    (((1 : Matrix A A ℂ) ⊗ₖ T) ⊗ₖ (1 : Matrix B B ℂ) : Matrix ((A × (A × B)) × B) ((A × (A × B)) × B) ℂ) *
      (cupBeside ⊗ₖ (1 : Matrix B B ℂ) : Matrix ((A × (A × B)) × B) (B × B) ℂ)
  ((1 : Matrix A A ℂ) ⊗ₖ capBeside : Matrix (A × A) (A × ((A × B) × B)) ℂ) *
    (middle.submatrix (Equiv.prodAssoc A (A × B) B).symm (Equiv.refl (B × B)) :
      Matrix (A × ((A × B) × B)) (B × B) ℂ)

theorem cupSandwich_apply (T : Matrix (A × B) (A × B) ℂ) (a a' : A) (b b' : B) :
    cupSandwich T (a, a') (b, b') = T (a', b') (a, b) := by
  simp only [cupSandwich, capBeside, cupBeside, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.prodUnique_symm_apply, Equiv.uniqueProd_symm_apply, Equiv.refl_apply, id,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.conjTranspose_apply, coordinateCupColumn,
    Matrix.of_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

end V

theorem append_elim0_left {b : ℕ} {T : Type} (v : Fin b → T) :
    Fin.append (Fin.elim0 : Fin 0 → T) v ∘ Fin.cast (Nat.zero_add b).symm = v := by
  funext i
  rw [Function.comp_apply, show Fin.cast (Nat.zero_add b).symm i = Fin.natAdd 0 i from
    Fin.ext (by simp), Fin.append_right]

theorem append_elim0_right {a : ℕ} {T : Type} (u : Fin a → T) :
    Fin.append u (Fin.elim0 : Fin 0 → T) ∘ Fin.cast (rfl : a = a + 0) = u := by
  funext i
  rw [Function.comp_apply, show Fin.cast (rfl : a = a + 0) i = Fin.castAdd 0 i from Fin.ext rfl,
    Fin.append_left]

end SymPlGH.TwoSorted.LabelWireRigidity

namespace SymPlGH.TwoSorted.NativeProbeExchange

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.LabelWireRigidity
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {embed : P.field.K →+* ℂ}

namespace UnitaryPlacement

theorem flipLeft' (X : UnitaryPlacement R embed u v J K) (w : B → ℂ) :
    X.exchange *ᵥ (fun p => w p.2) = fun p => w p.1 := by
  have unit (j : A) : (∑ i, passageBlock X.exchange j i) = 1 := by
    ext y x
    simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using X.units.first y j x
  simpa only [one_mul, mul_one] using probePassage_flip_uniformUnit X.exchange unit w

theorem flipRight' (X : UnitaryPlacement R embed u v J K) (w : A → ℂ) :
    X.exchange *ᵥ (fun p => w p.1) = fun p => w p.2 := by
  have unit (j i : A) : passageBlock X.exchange j i *ᵥ (fun _ : B => (1 : ℂ)) =
      if j = i then (fun _ : B => (1 : ℂ)) else 0 := by
    funext y
    have entry := X.units.second y j i
    by_cases same : j = i <;> simpa [Matrix.mulVec, dotProduct, passageBlock, same] using entry
  simpa only [one_mul, mul_one] using
    probePassage_flip_point X.exchange (fun _ : B => (1 : ℂ)) unit w

/-- The residual `Y^* X` of two placed unitaries carries both vectors `1` across. -/
theorem residual_units' (X Y : UnitaryPlacement R embed u v J K) :
    let M := Y.exchangeᴴ * X.exchange
    (∀ x y z, (∑ i : A, M (x,y) (i,z)) = if y = z then 1 else 0) ∧
    (∀ x y z, (∑ j : B, M (x,y) (z,j)) = if x = z then 1 else 0) := by
  intro M
  have first (w : B → ℂ) : M *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    change (Y.exchangeᴴ * X.exchange) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, flipLeft' X, ← flipLeft' Y w, Matrix.mulVec_mulVec, Y.iso,
      Matrix.one_mulVec]
  have last (w : A → ℂ) : M *ᵥ (fun p => w p.1) = fun p => w p.1 := by
    change (Y.exchangeᴴ * X.exchange) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, flipRight' X, ← flipRight' Y w, Matrix.mulVec_mulVec, Y.iso,
      Matrix.one_mulVec]
  constructor
  · intro x y z
    have h := congrFun (first (Pi.single z 1)) (x,y)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite] using h
  · intro x y z
    have h := congrFun (last (Pi.single z 1)) (x,y)
    change (∑ p : A × B, M (x,y) p * (Pi.single z 1 : A → ℂ) p.1) = _ at h
    simp only [Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single z] at h
    · simpa only [ite_true] using h
    · intro i _ off
      simp [off]
    · simp

/-- **Lemma 13.12 (rigidity)**, for placed unitaries that carry both vectors `1` across. Let `A`
(chart `J`, word `u`) and `B` (chart `K`, word `v`) be label wires: their copying tensors and
vectors `1` are realisable, and adjoints are realisable by the mirror data. If the boundary
gadgets on four legs of `A`, two in and two out, have finitely many rays, then two realisable
unitaries `A ⊗ B → B ⊗ A` that carry both vectors `1` across and agree at `e_{α(b)} ⊗ e_b` for every
label `b` of `B` are equal; their tables agree after the exchange of their field scalars. -/
theorem eq_of_labelWireAnchors [Nonempty A] [Nonempty B]
    (X Y : UnitaryPlacement R embed u v J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) u 0 0)
    (o : P.field.K) (oLive : o ≠ 0)
    (onesRead : ones.table.map embed = embed o • (J * onesColumn A * emptyPacketChartᴴ))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) 0 0)
    (cB : P.field.K) (cBLive : cB ≠ 0)
    (copyBRead : copyB.table.map embed = embed cB •
      (orderedProductChart K K * (coordinateCopy (C := B)) * Kᴴ))
    (onesB : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) v 0 0)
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
  have adj := @placed_adjoint l r P R embed M conj compatible edge left right
  have jjIso := orderedProductChart_isometry J J jIso jIso
  have kkIso := orderedProductChart_isometry K K kIso kIso
  have jkIso : JKᴴ * JK = 1 := orderedProductChart_isometry J K jIso kIso
  have kjIso : KJᴴ * KJ = 1 := orderedProductChart_isometry K J kIso jIso
  -- the residual
  have xMem : X.exchange ∈ Placed R embed (Fin.append u v) (Fin.append v u) JK KJ :=
    ⟨X.placement, X.scale, X.scaleLive, X.read⟩
  have yMem : Y.exchange ∈ Placed R embed (Fin.append u v) (Fin.append v u) JK KJ :=
    ⟨Y.placement, Y.scale, Y.scaleLive, Y.read⟩
  have tMem : T ∈ Placed R embed (Fin.append u v) (Fin.append u v) JK JK :=
    placed_series kjIso xMem (adj yMem)
  -- the two label wires
  have copyA : coordinateCopy (C := A) ∈ Placed R embed u (Fin.append u u) J
      (orderedProductChart J J) := ⟨copy, c, cLive, copyRead⟩
  have onesA : onesColumn A ∈ Placed R embed (Fin.elim0 : Fin 0 → Bool) u emptyPacketChart J :=
    ⟨ones, o, oLive, onesRead⟩
  have copyB' : coordinateCopy (C := B) ∈ Placed R embed v (Fin.append v v) K
      (orderedProductChart K K) := ⟨copyB, cB, cBLive, copyBRead⟩
  have onesB' : onesColumn B ∈ Placed R embed (Fin.elim0 : Fin 0 → Bool) v emptyPacketChart K :=
    ⟨onesB, oB, oBLive, onesBRead⟩
  have cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      Placed R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) emptyPacketChart
        (orderedProductChart J J) := by
    have h := placed_series jIso onesA copyA
    rwa [copy_mul_ones] at h
  have cupB : (coordinateCupColumn : Matrix (B × B) Unit ℂ) ∈
      Placed R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append v v) emptyPacketChart
        (orderedProductChart K K) := by
    have h := placed_series kIso onesB' copyB'
    rwa [copy_mul_ones] at h
  have wireA : (1 : Matrix A A ℂ) ∈ Placed R embed u u J J := by
    have h := placed_series jjIso copyA (adj copyA)
    rwa [copy_adjoint_mul_copy] at h
  have wireB : (1 : Matrix B B ℂ) ∈ Placed R embed v v K K := by
    have h := placed_series kkIso copyB' (adj copyB')
    rwa [copy_adjoint_mul_copy] at h
  have capB := adj cupB
  -- the cup of `A` beside the wire `B`
  have s1 := placed_recast (placed_parallel cupA wireB) (Nat.zero_add b).symm
    (Nat.add_assoc a a b).symm (append_elim0_left v) (append_assoc_cast u u v)
    (Equiv.uniqueProd B Unit).symm (Equiv.prodAssoc A A B).symm (chart_append_emptyLeft K)
    (orderedProductChart_assocRight J J K)
  have s2 := placed_parallel s1 wireB
  have mid := placed_parallel (placed_parallel wireA tMem) wireB
  have s3 := placed_series (orderedProductChart_isometry _ K
    (orderedProductChart_isometry J _ jIso jkIso) kIso) s2 mid
  have s3' := placed_recast s3 rfl (Nat.add_assoc a (a + b) b).symm rfl
    (append_assoc_cast u (Fin.append u v) v) (Equiv.refl _) (Equiv.prodAssoc A (A × B) B).symm
    (by ext x i; rfl) (orderedProductChart_assocRight J JK K)
  -- the wire `A` beside the adjoint of the cup of `B`
  have y1 := placed_recast (placed_parallel wireA capB) (Nat.add_assoc a b b) rfl
    (append_assoc_cast' u v v) (append_elim0_right u) (Equiv.prodAssoc A B B)
    (Equiv.prodUnique A Unit).symm (orderedProductChart_assocLeft J K K) (chart_append_emptyRight J)
  have fin := placed_parallel wireA y1
  have vMem : cupSandwich T ∈ Placed R embed (Fin.append v v) (Fin.append u u)
      (orderedProductChart K K) (orderedProductChart J J) :=
    placed_series (orderedProductChart_isometry J _ jIso
      (orderedProductChart_isometry JK K jkIso kIso)) s3' fin
  -- the Gram operator and its sandwich with the copy projection
  let V := cupSandwich T
  let δ := coordinateCopy (C := A)
  have gram : V * Vᴴ ∈ Placed R embed (Fin.append u u) (Fin.append u u)
      (orderedProductChart J J) (orderedProductChart J J) := placed_series kkIso (adj vMem) vMem
  have proj : δ * δᴴ ∈ Placed R embed (Fin.append u u) (Fin.append u u)
      (orderedProductChart J J) (orderedProductChart J J) := placed_series jIso (adj copyA) copyA
  have sandwich : V * Vᴴ * (δ * δᴴ) * (V * Vᴴ) ∈ Placed R embed (Fin.append u u) (Fin.append u u)
      (orderedProductChart J J) (orderedProductChart J J) := by
    have h := placed_series jjIso (placed_series jjIso gram proj) gram
    rwa [← Matrix.mul_assoc] at h
  have finiteGram := placed_finite jjIso gram finite
  have finiteCopy := placed_finite jjIso sandwich finite
  -- the diagonal of the residual is constant
  have units := residual_units' X Y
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

/-- **The uniqueness clause of Corollary 13.8**, in the form it takes from Lemma 13.12: under the
hypotheses of the rigidity lemma, two realisable passages of the label wire `A` through the label
wire `B` for which the basis vector `e_root` of one label of `A` passes unchanged are equal. -/
theorem eq_of_root_passes [Nonempty A] [Nonempty B]
    (X Y : UnitaryPlacement R embed u v J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) u 0 0)
    (o : P.field.K) (oLive : o ≠ 0)
    (onesRead : ones.table.map embed = embed o • (J * onesColumn A * emptyPacketChartᴴ))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) 0 0)
    (cB : P.field.K) (cBLive : cB ≠ 0)
    (copyBRead : copyB.table.map embed = embed cB •
      (orderedProductChart K K * (coordinateCopy (C := B)) * Kᴴ))
    (onesB : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) v 0 0)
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
  X.eq_of_labelWireAnchors Y jIso kIso copy c cLive copyRead ones o oLive onesRead copyB cB cBLive
    copyBRead onesB oB oBLive onesBRead M conj compatible edge left right finite (fun _ => root)
    fun b₀ => (xRoot b₀).trans (yRoot b₀).symm

end UnitaryPlacement

/-- **Lemma 13.12 (rigidity).** Let `A` and `B` be label wires (their copying tensors and vectors
`1` realisable, adjoints realisable by the mirror data), with finitely many rays of the boundary
gadgets on four legs of `A`, two in and two out. Two realisable passages of `A` through `B` that
agree at one vector `e_{α(b)} ⊗ e_b` for each label `b` of `B` are equal. -/
theorem eq_of_labelWireAnchors [Nonempty A] [Nonempty B]
    (X Y : NativeProbeExchange R embed u v J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) u 0 0)
    (o : P.field.K) (oLive : o ≠ 0)
    (onesRead : ones.table.map embed = embed o • (J * onesColumn A * emptyPacketChartᴴ))
    (copyB : MarkedRectangularOperator R v (Fin.append v v) 0 0)
    (cB : P.field.K) (cBLive : cB ≠ 0)
    (copyBRead : copyB.table.map embed = embed cB •
      (orderedProductChart K K * (coordinateCopy (C := B)) * Kᴴ))
    (onesB : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) v 0 0)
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
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table :=
  X.unitaryPlacement.eq_of_labelWireAnchors Y.unitaryPlacement jIso kIso copy c cLive copyRead
    ones o oLive onesRead copyB cB cBLive copyBRead onesB oB oBLive onesBRead M conj compatible
    edge left right finite anchor agree

end SymPlGH.TwoSorted.NativeProbeExchange


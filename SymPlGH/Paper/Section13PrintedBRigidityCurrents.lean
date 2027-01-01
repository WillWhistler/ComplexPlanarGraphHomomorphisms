module

public import SymPlGH.Paper.Section13PrintedBRigidity
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 13.12 (rigidity), with the wire `B` at any currents

Lemma 13.12 for label wires `A` and `B`, where `A` is placed at the neutral currents and `B` on a
word with an arbitrary current vector `κ`. The copying tensor and the vector `1` of `B` are placed at
those currents, and the two passages of `A` through `B` at the currents `(0, κ)` in and `(κ, 0)` out.
The cup sandwich `V = (1 ⊗ 1 ⊗ (cp_B 1)^*) (1 ⊗ Υ ⊗ 1) (cp_A 1 ⊗ 1 ⊗ 1)` is placed with the cap of
`B`, and its Gram operator lies on four legs of `A` at the neutral currents, where the boundary
gadgets have finitely many rays.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LabelWireRigidityCurrents

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.LabelWireRigidity
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (embed : P.field.K →+* ℂ)

local notation "Colour" => Fin l ⊕ Fin r

/-- The matrices realised in the given charts by a placed operator at the given currents, up to a
nonzero scalar of the field. -/
def PlacedAt {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] (u : Fin a → Bool) (v : Fin b → Bool)
    (p : Fin a → R.PortCurrent) (q : Fin b → R.PortCurrent)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ) : Set (Matrix J I ℂ) :=
  {M | ∃ G : MarkedRectangularOperator R u v p q, ∃ s : P.field.K, s ≠ 0 ∧
    G.table.map embed = embed s • (B * M * Aᴴ)}

variable {R embed}

theorem placedAt_series {a b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {t : Fin c → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin c → Colour) K ℂ} (iso : Bᴴ * B = 1) {M : Matrix J I ℂ} {N : Matrix K J ℂ}
    (first : M ∈ PlacedAt R embed u v p q A B) (next : N ∈ PlacedAt R embed v w q t B C) :
    N * M ∈ PlacedAt R embed u w p t A C := by
  obtain ⟨G, g, gLive, readG⟩ := first
  obtain ⟨H, h, hLive, readH⟩ := next
  exact ⟨G.series H, h * g, mul_ne_zero hLive gLive,
    table_map_series_supported G H embed A B C M N g h iso readG readH⟩

theorem placedAt_parallel {a b c d : ℕ} {I J K L : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin c → Colour) K ℂ} {E : Matrix (Fin d → Colour) L ℂ}
    {M : Matrix J I ℂ} {N : Matrix L K ℂ}
    (first : M ∈ PlacedAt R embed u v p q A B) (second : N ∈ PlacedAt R embed w x s t C E) :
    M ⊗ₖ N ∈ PlacedAt R embed (Fin.append u w) (Fin.append v x) (Fin.append p s) (Fin.append q t)
      (orderedProductChart A C) (orderedProductChart B E) := by
  obtain ⟨G, g, gLive, readG⟩ := first
  obtain ⟨H, h, hLive, readH⟩ := second
  exact ⟨G.parallel H, g * h, mul_ne_zero gLive hLive,
    table_map_parallel_supported G H embed A B C E M N g h readG readH⟩

theorem placedAt_adjoint (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) =
      star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) =
      star (embed (P.rightFields.get m x)))
    {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {M : Matrix J I ℂ}
    (actual : M ∈ PlacedAt R embed u v p q A B) : Mᴴ ∈ PlacedAt R embed v u q p B A := by
  obtain ⟨G, g, live, entry⟩ := actual
  refine ⟨G.adjoint mirror, conj g, (map_ne_zero conj).mpr live, ?_⟩
  rw [G.table_map_adjoint mirror embed edge left right, entry, compatible]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem placedAt_recast {a b c d : ℕ} {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J]
    [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool} {u' : Fin c → Bool} {v' : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {p' : Fin c → R.PortCurrent} {q' : Fin d → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {A' : Matrix (Fin c → Colour) I' ℂ} {B' : Matrix (Fin d → Colour) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ PlacedAt R embed u v p q A B)
    (input : c = a) (output : d = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (pEq : p ∘ Fin.cast input = p') (qEq : q ∘ Fin.cast output = q')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ PlacedAt R embed u' v' p' q' A' B' := by
  subst c d
  simp only [Fin.cast_refl, Function.comp_id] at uEq vEq pEq qEq sourceChart targetChart
  subst u' v' p' q'
  obtain ⟨G, g, live, table⟩ := actual
  refine ⟨G, g, live, ?_⟩
  rw [table, ← sourceChart, ← targetChart, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ target _, Matrix.submatrix_mul_equiv _ _ _ source _]
  rfl

theorem placedAt_finite {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
    {current : Fin n → R.PortCurrent}
    {J : Matrix (Fin n → Colour) I ℂ} (iso : Jᴴ * J = 1) {M : Matrix I I ℂ}
    (actual : M ∈ PlacedAt R embed word word current current J J)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (M ^ (k + 1))).Finite := by
  obtain ⟨G, s, live, read⟩ := actual
  exact G.finite_serialPowerRays_of_supportedRead embed J iso M (embed s)
    ((map_ne_zero embed).mpr live) read finite

theorem append_nil_left {b : ℕ} {T : Type} (e : Fin 0 → T) (v : Fin b → T) :
    Fin.append e v ∘ Fin.cast (Nat.zero_add b).symm = v := by
  funext i
  rw [Function.comp_apply, show Fin.cast (Nat.zero_add b).symm i = Fin.natAdd 0 i from
    Fin.ext (by simp), Fin.append_right]

theorem append_nil_right {a : ℕ} {T : Type} (u : Fin a → T) (e : Fin 0 → T) :
    Fin.append u e ∘ Fin.cast (rfl : a = a + 0) = u := by
  funext i
  rw [Function.comp_apply, show Fin.cast (rfl : a = a + 0) i = Fin.castAdd 0 i from Fin.ext rfl,
    Fin.append_left]

/-- Two unitaries that carry both vectors `1` across have a residual `Y^* X` that carries both
vectors `1` across. -/
theorem residual_units_of {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X Y : Matrix (B × A) (A × B) ℂ) (xUnits : ProbeExchangeUnits X) (yUnits : ProbeExchangeUnits Y)
    (yIso : Yᴴ * Y = 1) :
    let M := Yᴴ * X
    (∀ x y z, (∑ i : A, M (x,y) (i,z)) = if y = z then 1 else 0) ∧
    (∀ x y z, (∑ j : B, M (x,y) (z,j)) = if x = z then 1 else 0) := by
  intro M
  have flipL (C : Matrix (B × A) (A × B) ℂ) (cu : ProbeExchangeUnits C) (w : B → ℂ) :
      C *ᵥ (fun p => w p.2) = fun p => w p.1 := by
    have unit (j : A) : (∑ i, passageBlock C j i) = 1 := by
      ext y x
      simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using cu.first y j x
    simpa only [one_mul, mul_one] using probePassage_flip_uniformUnit C unit w
  have flipR (C : Matrix (B × A) (A × B) ℂ) (cu : ProbeExchangeUnits C) (w : A → ℂ) :
      C *ᵥ (fun p => w p.1) = fun p => w p.2 := by
    have unit (j i : A) : passageBlock C j i *ᵥ (fun _ : B => (1 : ℂ)) =
        if j = i then (fun _ : B => (1 : ℂ)) else 0 := by
      funext y
      have entry := cu.second y j i
      by_cases same : j = i <;> simpa [Matrix.mulVec, dotProduct, passageBlock, same] using entry
    simpa only [one_mul, mul_one] using
      probePassage_flip_point C (fun _ : B => (1 : ℂ)) unit w
  have first (w : B → ℂ) : M *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    change (Yᴴ * X) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, flipL X xUnits, ← flipL Y yUnits w, Matrix.mulVec_mulVec, yIso,
      Matrix.one_mulVec]
  have last (w : A → ℂ) : M *ᵥ (fun p => w p.1) = fun p => w p.1 := by
    change (Yᴴ * X) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, flipR X xUnits, ← flipR Y yUnits w, Matrix.mulVec_mulVec, yIso,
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

theorem zero_append_assoc {a b : ℕ} (κ : Fin b → R.PortCurrent) :
    Fin.append (0 : Fin (a + a) → R.PortCurrent) κ ∘ Fin.cast (Nat.add_assoc a a b).symm =
      Fin.append 0 (Fin.append 0 κ) := by
  rw [← (zeroAppend (R := R) (a := a) (b := a))]
  exact append_assoc_cast _ _ _

end SymPlGH.TwoSorted.LabelWireRigidityCurrents

namespace SymPlGH.TwoSorted.LabelWireRigidityCurrents

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.LabelWireRigidity
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r}

/-- A placed unitary passage of `A` (word `u`, neutral currents) through `B` (word `v`, currents
`κ`), carrying both vectors `1` across. -/
structure CurrentUnitaryPlacement {a b : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (R : ResiduePalette P) (embed : P.field.K →+* ℂ) (u : Fin a → Bool)
    (v : Fin b → Bool) (κ : Fin b → R.PortCurrent)
    (J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ) (K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ) where
  exchange : Matrix (B × A) (A × B) ℂ
  iso : exchangeᴴ * exchange = 1
  coiso : exchange * exchangeᴴ = 1
  units : ProbeExchangeUnits exchange
  placement : MarkedRectangularOperator R (Fin.append u v) (Fin.append v u) (Fin.append 0 κ)
    (Fin.append κ 0)
  scale : P.field.K
  scaleLive : scale ≠ 0
  read : placement.table.map embed = embed scale •
    (orderedProductChart K J * exchange * (orderedProductChart J K)ᴴ)

namespace CurrentUnitaryPlacement

variable {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {κ : Fin b → R.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- **Lemma 13.12 (rigidity)**, with the label wire `B` at any currents `κ`. Let `A` (chart `J`,
word `u`, neutral currents) and `B` (chart `K`, word `v`, currents `κ`) be label wires: their
copying tensors and vectors `1` are realisable at these currents, and adjoints are realisable by
the mirror data. If the boundary gadgets on four legs of `A`, two in and two out, have finitely
many rays, then two realisable passages of `A` through `B` at the currents `(0, κ)` in and `(κ, 0)`
out that carry both vectors `1` across and agree at one vector `e_{α(b)} ⊗ e_b` for each label `b`
of `B` are equal; their tables agree after the exchange of their field scalars. -/
theorem eq_of_labelWireAnchors_core [Nonempty A] [Nonempty B]
    (X Y : CurrentUnitaryPlacement R embed u v κ J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) u 0 0)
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
  have copyA : coordinateCopy (C := A) ∈ PlacedAt R embed u (Fin.append u u) 0 0 J
      (orderedProductChart J J) := ⟨copy, c, cLive, copyRead⟩
  have onesA : onesColumn A ∈ PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) u 0 0 emptyPacketChart J :=
    ⟨ones, o, oLive, onesRead⟩
  have copyB' : coordinateCopy (C := B) ∈ PlacedAt R embed v (Fin.append v v) κ (Fin.append κ κ) K
      (orderedProductChart K K) := ⟨copyB, cB, cBLive, copyBRead⟩
  have onesB' : onesColumn B ∈ PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) v 0 κ emptyPacketChart K :=
    ⟨onesB, oB, oBLive, onesBRead⟩
  have cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) 0 0 emptyPacketChart
        (orderedProductChart J J) := by
    have h := placedAt_series jIso onesA copyA
    rwa [copy_mul_ones] at h
  have cupB : (coordinateCupColumn : Matrix (B × B) Unit ℂ) ∈
      PlacedAt R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append v v) 0 (Fin.append κ κ) emptyPacketChart
        (orderedProductChart K K) := by
    have h := placedAt_series kIso onesB' copyB'
    rwa [copy_mul_ones] at h
  have wireA : (1 : Matrix A A ℂ) ∈ PlacedAt R embed u u 0 0 J J := by
    have h := placedAt_series jjIso copyA (adj copyA)
    rwa [copy_adjoint_mul_copy] at h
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
  have proj : δ * δᴴ ∈ PlacedAt R embed (Fin.append u u) (Fin.append u u) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := placedAt_series jIso (adj copyA) copyA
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

/-- **The uniqueness clause of Corollary 13.8**, from Lemma 13.12 with the wire `B` at any currents:
two realisable passages of the label wire `A` through the label wire `B` for which the basis vector
`e_root` of one label of `A` passes unchanged are equal. -/
theorem eq_of_root_passes [Nonempty A] [Nonempty B]
    (X Y : CurrentUnitaryPlacement R embed u v κ J K)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) u 0 0)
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
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite)
    (root : A)
    (xRoot : ∀ b₀, X.exchange *ᵥ Pi.single (root, b₀) 1 = Pi.single (b₀, root) 1)
    (yRoot : ∀ b₀, Y.exchange *ᵥ Pi.single (root, b₀) 1 = Pi.single (b₀, root) 1) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table :=
  X.eq_of_labelWireAnchors_core Y jIso kIso copy c cLive copyRead ones o oLive onesRead copyB cB cBLive
    copyBRead onesB oB oBLive onesBRead M conj compatible edge left right finite (fun _ => root)
    fun b₀ => (xRoot b₀).trans (yRoot b₀).symm

end CurrentUnitaryPlacement


section Passages

variable {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {κ : Fin b → R.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- A map with block projections whose blocks fix the vector `1` of the other wire carries both
vectors `1` across. -/
theorem probeUnits_of_passage {C : Matrix (B × A) (A × B) ℂ} (blocks : CheckerboardBlockProjections C)
    (ones : ∀ k i, passageBlock C k i *ᵥ (1 : B → ℂ) = if k = i then 1 else 0) :
    ProbeExchangeUnits C := by
  constructor
  · intro x y z
    have h := congrFun (congrFun (blocks.rowSum y) x) z
    simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using h
  · intro x y w
    have h := congrFun (ones y w) x
    by_cases e : y = w
    · subst e; simpa [Matrix.mulVec, dotProduct, passageBlock] using h
    · simpa [Matrix.mulVec, dotProduct, passageBlock, e] using h

/-- **Lemma 13.12, for passages between label wires**, with the label wire `B` at any currents `κ`:
two realisable passages of `A` through `B` between label wires (their entries are projections whose
rows and columns sum to the identity, and every entry fixes the vector `1` of `B`, so that the
inverse carries the vector `1` of `B` across), placed at the currents `(0, κ)` in and `(κ, 0)` out,
that agree at one vector `e_{α(b)} ⊗ e_b` for each label `b` of `B` are equal. -/
theorem eq_of_passages [Nonempty A] [Nonempty B] (X Y : Matrix (B × A) (A × B) ℂ)
    (xBlocks : CheckerboardBlockProjections X)
    (xOnes : ∀ k i, passageBlock X k i *ᵥ (1 : B → ℂ) = if k = i then 1 else 0)
    (xMem : X ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append 0 κ) (Fin.append κ 0)
      (orderedProductChart J K) (orderedProductChart K J))
    (yBlocks : CheckerboardBlockProjections Y)
    (yOnes : ∀ k i, passageBlock Y k i *ᵥ (1 : B → ℂ) = if k = i then 1 else 0)
    (yMem : Y ∈ PlacedAt R embed (Fin.append u v) (Fin.append v u) (Fin.append 0 κ) (Fin.append κ 0)
      (orderedProductChart J K) (orderedProductChart K J))
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copy : MarkedRectangularOperator R u (Fin.append u u) 0 0)
    (c : P.field.K) (cLive : c ≠ 0)
    (copyRead : copy.table.map embed = embed c •
      (orderedProductChart J J * (coordinateCopy (C := A)) * Jᴴ))
    (ones : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) u 0 0)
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
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite)
    (anchor : B → A)
    (agree : ∀ b₀, X *ᵥ Pi.single (anchor b₀,b₀) 1 = Y *ᵥ Pi.single (anchor b₀,b₀) 1) :
    X = Y := by
  obtain ⟨GX, sX, lX, rX⟩ := xMem
  obtain ⟨GY, sY, lY, rY⟩ := yMem
  let UX : CurrentUnitaryPlacement R embed u v κ J K :=
    ⟨X, xBlocks.unitary.1, xBlocks.unitary.2, probeUnits_of_passage xBlocks xOnes, GX, sX, lX, rX⟩
  let UY : CurrentUnitaryPlacement R embed u v κ J K :=
    ⟨Y, yBlocks.unitary.1, yBlocks.unitary.2, probeUnits_of_passage yBlocks yOnes, GY, sY, lY, rY⟩
  exact (UX.eq_of_labelWireAnchors_core UY jIso kIso copy c cLive copyRead ones o oLive onesRead copyB cB
    cBLive copyBRead onesB oB oBLive onesBRead M conj compatible edge left right finite anchor agree).1

end Passages

end SymPlGH.TwoSorted.LabelWireRigidityCurrents

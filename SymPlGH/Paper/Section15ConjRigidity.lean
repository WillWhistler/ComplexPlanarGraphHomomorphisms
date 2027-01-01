module

public import SymPlGH.Paper.Section13PrintedBRigidityCurrents

/-!
# Lemma 13.12 (rigidity) for maps realisable up to a complex scalar

The rigidity of Lemma 13.12, with the wire `B` at any currents, for passages, copying tensors and
vectors `1` that are realisable up to a nonzero complex scalar (`PlacedAtC`): a map `M` with `c • M`
realisable for some complex `c ≠ 0`. This is the form in which the copying tensor of the label wire of
a maximal fine code is realisable (up to the length of an atom column, Lemma 15.16). The proof is that
of Lemma 13.12: every step composes, juxtaposes, reassociates or takes adjoints of realisable maps,
which multiplies the complex scalars, and the finiteness of the lines of the powers of an operator on
four legs does not see a nonzero scalar.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LabelWireRigidityCurrents

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.LabelWireRigidity
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (embed : P.field.K →+* ℂ)

local notation "Colour" => Fin l ⊕ Fin r

/-- The matrices realised in the given charts at the given currents up to a nonzero complex scalar. -/
def PlacedAtC {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] (u : Fin a → Bool) (v : Fin b → Bool)
    (p : Fin a → R.PortCurrent) (q : Fin b → R.PortCurrent)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ) : Set (Matrix J I ℂ) :=
  {M | ∃ c : ℂ, c ≠ 0 ∧ c • M ∈ PlacedAt R embed u v p q A B}

variable {R embed}

theorem placedAtC_of {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {M : Matrix J I ℂ}
    (h : M ∈ PlacedAt R embed u v p q A B) : M ∈ PlacedAtC R embed u v p q A B :=
  ⟨1, one_ne_zero, by rwa [one_smul]⟩

theorem placedAtC_series {a b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {t : Fin c → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin c → Colour) K ℂ} (iso : Bᴴ * B = 1) {M : Matrix J I ℂ} {N : Matrix K J ℂ}
    (first : M ∈ PlacedAtC R embed u v p q A B) (next : N ∈ PlacedAtC R embed v w q t B C) :
    N * M ∈ PlacedAtC R embed u w p t A C := by
  obtain ⟨x, hx, hM⟩ := first
  obtain ⟨y, hy, hN⟩ := next
  refine ⟨y * x, mul_ne_zero hy hx, ?_⟩
  have h := placedAt_series iso hM hN
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h

theorem placedAtC_parallel {a b c d : ℕ} {I J K L : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin c → Colour) K ℂ} {E : Matrix (Fin d → Colour) L ℂ}
    {M : Matrix J I ℂ} {N : Matrix L K ℂ}
    (first : M ∈ PlacedAtC R embed u v p q A B) (second : N ∈ PlacedAtC R embed w x s t C E) :
    M ⊗ₖ N ∈ PlacedAtC R embed (Fin.append u w) (Fin.append v x) (Fin.append p s) (Fin.append q t)
      (orderedProductChart A C) (orderedProductChart B E) := by
  obtain ⟨g, hg, hM⟩ := first
  obtain ⟨h, hh, hN⟩ := second
  refine ⟨g * h, mul_ne_zero hg hh, ?_⟩
  have k := placedAt_parallel hM hN
  rwa [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul] at k

theorem placedAtC_adjoint (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) =
      star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) =
      star (embed (P.rightFields.get m x)))
    {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {M : Matrix J I ℂ}
    (actual : M ∈ PlacedAtC R embed u v p q A B) : Mᴴ ∈ PlacedAtC R embed v u q p B A := by
  obtain ⟨c, hc, h⟩ := actual
  refine ⟨star c, star_ne_zero.mpr hc, ?_⟩
  have k := placedAt_adjoint mirror conj compatible edge left right h
  rwa [Matrix.conjTranspose_smul] at k

theorem placedAtC_recast {a b c d : ℕ} {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J]
    [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool} {u' : Fin c → Bool} {v' : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {p' : Fin c → R.PortCurrent} {q' : Fin d → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {A' : Matrix (Fin c → Colour) I' ℂ} {B' : Matrix (Fin d → Colour) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ PlacedAtC R embed u v p q A B)
    (input : c = a) (output : d = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (pEq : p ∘ Fin.cast input = p') (qEq : q ∘ Fin.cast output = q')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ PlacedAtC R embed u' v' p' q' A' B' := by
  obtain ⟨k, hk, h⟩ := actual
  refine ⟨k, hk, ?_⟩
  have e := placedAt_recast h input output uEq vEq pEq qEq source target sourceChart targetChart
  rwa [Matrix.submatrix_smul] at e

theorem placedAtC_finite {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
    {current : Fin n → R.PortCurrent}
    {J : Matrix (Fin n → Colour) I ℂ} (iso : Jᴴ * J = 1) {M : Matrix I I ℂ}
    (actual : M ∈ PlacedAtC R embed word word current current J J)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (M ^ (k + 1))).Finite := by
  obtain ⟨c, hc, G, s, live, read⟩ := actual
  refine G.finite_serialPowerRays_of_supportedRead embed J iso M (embed s * c)
    (mul_ne_zero ((map_ne_zero embed).mpr live) hc) ?_ finite
  rw [read, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

variable {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {κ : Fin b → R.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- **Lemma 13.12 (rigidity), for maps realisable up to complex scalars**, with the label wire `B` at
any currents `κ`. Let `A` (chart `J`, word `u`, neutral currents) and `B` (chart `K`, word `v`, currents
`κ`) be label wires whose copying tensors and vectors `1` are realisable up to nonzero complex scalars,
with the adjoints realisable by the mirror data, and with finitely many rays of the boundary gadgets
on four legs of `A`. Two passages of `A` through `B` between label wires (their entries are projections
whose rows and columns sum to the identity, and every entry fixes the vector `1` of `B`), realisable up
to complex scalars at the currents `(0, κ)` in and `(κ, 0)` out, that agree at one vector
`e_{α(b)} ⊗ e_b` for each label `b` of `B` are equal. -/
theorem eq_of_passagesC [Nonempty A] [Nonempty B] (X Y : Matrix (B × A) (A × B) ℂ)
    (xBlocks : CheckerboardBlockProjections X)
    (xOnes : ∀ k i, passageBlock X k i *ᵥ (1 : B → ℂ) = if k = i then 1 else 0)
    (xMem : X ∈ PlacedAtC R embed (Fin.append u v) (Fin.append v u) (Fin.append 0 κ) (Fin.append κ 0)
      (orderedProductChart J K) (orderedProductChart K J))
    (yBlocks : CheckerboardBlockProjections Y)
    (yOnes : ∀ k i, passageBlock Y k i *ᵥ (1 : B → ℂ) = if k = i then 1 else 0)
    (yMem : Y ∈ PlacedAtC R embed (Fin.append u v) (Fin.append v u) (Fin.append 0 κ) (Fin.append κ 0)
      (orderedProductChart J K) (orderedProductChart K J))
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (copyA : coordinateCopy (C := A) ∈ PlacedAtC R embed u (Fin.append u u) 0 0 J
      (orderedProductChart J J))
    (onesA : onesColumn A ∈ PlacedAtC R embed (Fin.elim0 : Fin 0 → Bool) u 0 0 emptyPacketChart J)
    (copyB' : coordinateCopy (C := B) ∈ PlacedAtC R embed v (Fin.append v v) κ (Fin.append κ κ) K
      (orderedProductChart K K))
    (onesB' : onesColumn B ∈ PlacedAtC R embed (Fin.elim0 : Fin 0 → Bool) v 0 κ emptyPacketChart K)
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
  have xUnits := probeUnits_of_passage xBlocks xOnes
  have yUnits := probeUnits_of_passage yBlocks yOnes
  have yIso := yBlocks.unitary.1
  have yCoiso := yBlocks.unitary.2
  have xIso := xBlocks.unitary.1
  let T := Yᴴ * X
  let JK := orderedProductChart J K
  let KJ := orderedProductChart K J
  have adj := @placedAtC_adjoint l r P R embed M conj compatible edge left right
  have jjIso := orderedProductChart_isometry J J jIso jIso
  have kkIso := orderedProductChart_isometry K K kIso kIso
  have jkIso : JKᴴ * JK = 1 := orderedProductChart_isometry J K jIso kIso
  have kjIso : KJᴴ * KJ = 1 := orderedProductChart_isometry K J kIso jIso
  have tMem : T ∈ PlacedAtC R embed (Fin.append u v) (Fin.append u v) (Fin.append 0 κ)
      (Fin.append 0 κ) JK JK := placedAtC_series kjIso xMem (adj yMem)
  have cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      PlacedAtC R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) 0 0 emptyPacketChart
        (orderedProductChart J J) := by
    have h := placedAtC_series jIso onesA copyA
    rwa [copy_mul_ones] at h
  have cupB : (coordinateCupColumn : Matrix (B × B) Unit ℂ) ∈
      PlacedAtC R embed (Fin.elim0 : Fin 0 → Bool) (Fin.append v v) 0 (Fin.append κ κ) emptyPacketChart
        (orderedProductChart K K) := by
    have h := placedAtC_series kIso onesB' copyB'
    rwa [copy_mul_ones] at h
  have wireA : (1 : Matrix A A ℂ) ∈ PlacedAtC R embed u u 0 0 J J := by
    have h := placedAtC_series jjIso copyA (adj copyA)
    rwa [copy_adjoint_mul_copy] at h
  have wireB : (1 : Matrix B B ℂ) ∈ PlacedAtC R embed v v κ κ K K := by
    have h := placedAtC_series kkIso copyB' (adj copyB')
    rwa [copy_adjoint_mul_copy] at h
  have capB := adj cupB
  have s1 := placedAtC_recast (placedAtC_parallel cupA wireB) (Nat.zero_add b).symm
    (Nat.add_assoc a a b).symm (append_nil_left _ v) (append_assoc_cast u u v)
    (append_nil_left _ κ) (zero_append_assoc κ)
    (Equiv.uniqueProd B Unit).symm (Equiv.prodAssoc A A B).symm (chart_append_emptyLeft K)
    (orderedProductChart_assocRight J J K)
  have s2 := placedAtC_parallel s1 wireB
  have mid := placedAtC_parallel (placedAtC_parallel wireA tMem) wireB
  have s3 := placedAtC_series (orderedProductChart_isometry _ K
    (orderedProductChart_isometry J _ jIso jkIso) kIso) s2 mid
  have s3' := placedAtC_recast s3 rfl (Nat.add_assoc a (a + b) b).symm rfl
    (append_assoc_cast u (Fin.append u v) v) rfl (append_assoc_cast _ _ _)
    (Equiv.refl _) (Equiv.prodAssoc A (A × B) B).symm
    (by ext x i; rfl) (orderedProductChart_assocRight J JK K)
  have y1 := placedAtC_recast (placedAtC_parallel wireA capB) (Nat.add_assoc a b b) rfl
    (append_assoc_cast' u v v) (append_nil_right u _) (append_assoc_cast' _ _ _)
    (append_nil_right _ _) (Equiv.prodAssoc A B B)
    (Equiv.prodUnique A Unit).symm (orderedProductChart_assocLeft J K K) (chart_append_emptyRight J)
  have fin := placedAtC_parallel wireA y1
  have vMem : cupSandwich T ∈ PlacedAtC R embed (Fin.append v v) (Fin.append u u) (Fin.append κ κ)
      (Fin.append 0 0) (orderedProductChart K K) (orderedProductChart J J) :=
    placedAtC_series (orderedProductChart_isometry J _ jIso
      (orderedProductChart_isometry JK K jkIso kIso)) s3' fin
  rw [zeroAppend] at vMem
  let V := cupSandwich T
  let δ := coordinateCopy (C := A)
  have gram : V * Vᴴ ∈ PlacedAtC R embed (Fin.append u u) (Fin.append u u) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := placedAtC_series kkIso (adj vMem) vMem
  have proj : δ * δᴴ ∈ PlacedAtC R embed (Fin.append u u) (Fin.append u u) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := placedAtC_series jIso (adj copyA) copyA
  have sandwich : V * Vᴴ * (δ * δᴴ) * (V * Vᴴ) ∈ PlacedAtC R embed (Fin.append u u) (Fin.append u u)
      0 0 (orderedProductChart J J) (orderedProductChart J J) := by
    have h := placedAtC_series jjIso (placedAtC_series jjIso gram proj) gram
    rwa [← Matrix.mul_assoc] at h
  have finiteGram := placedAtC_finite jjIso gram finite
  have finiteCopy := placedAtC_finite jjIso sandwich finite
  have units := residual_units_of X Y xUnits yUnits yIso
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
    change (Yᴴ * X)ᴴ * (Yᴴ * X) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Xᴴ,
      ← Matrix.mul_assoc Y, yCoiso, Matrix.one_mul, xIso]
  have fixed (b₀ : B) : T (anchor b₀,b₀) (anchor b₀,b₀) = 1 := by
    have h : T *ᵥ Pi.single (anchor b₀,b₀) 1 = Pi.single (anchor b₀,b₀) 1 := by
      change (Yᴴ * X) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, agree b₀, Matrix.mulVec_mulVec, yIso, Matrix.one_mulVec]
    rw [Matrix.mulVec_single] at h
    simpa using congrFun h (anchor b₀,b₀)
  have one : T = 1 := eq_one_of_isometry_of_diagonal_one T tIso (fun p => by
    rcases p with ⟨a₀,b₀⟩
    have h := diag (b₀,b₀) a₀ (anchor b₀)
    simp only [V, cupSandwich_apply] at h
    exact h.trans (fixed b₀))
  have h := congrArg (Y * ·) one
  change Y * (Yᴴ * X) = Y * 1 at h
  rwa [← Matrix.mul_assoc Y, yCoiso, Matrix.one_mul, Matrix.mul_one] at h

end SymPlGH.TwoSorted.LabelWireRigidityCurrents

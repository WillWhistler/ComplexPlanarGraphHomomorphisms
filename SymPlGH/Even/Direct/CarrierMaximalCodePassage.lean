module

public import SymPlGH.Problem.Native.NativeSignedCurrentBank
public import SymPlGH.Problem.Native.NativeBasedCurrentOpposite
public import SymPlGH.Even.Direct.CodeLetterPassage

/-!
# The maximal code of a strand through a signed packet

Corollary 13.8 (Section 13), Corollary 13.8: the cable of the physical passage of a packet `W`
through the strand `A_s` preserves the maximal code `Q_s ⊂ End(A_s)`, and its restriction is a passage
of `Q_s` through `W` natural for the COPY of `Q_s`.

The argument used here: the vacuum current (the code itself, representative `1`) crosses the signed
packet as a bank current (`NativePacketPassage.exists_signedBankCurrentCrossing`, which rests on the
anchored twirl of the packet and the maximality of the common code). The identity of `End(A_s)` is
transparent for the cable, so the output current contains `I`; a current `V Q_s` containing `I` has
`V ∈ Q_s`, so the output current is `Q_s` again. Restricting the cable to the atom chart gives the
passage; it is natural for the COPY of the code because the cable is natural for the matrix product,
and the unit of the code (a multiple of `I`) passes.

* `NativeUniformCodeModel.carriedAtomProbeChart_eq_of_identity`: a carried atom chart whose range
  contains the identity is the atom chart up to a diagonal.
* `NativePacketPassage.exists_maximalCodeRead`: the code passage of the maximal code through any signed
  packet with a physical passage of the same shore, with the restriction equation of the cable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

section Matrices

variable {X Y Z U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]

/-- An isometric chart on the second factor can be cancelled on the left. -/
theorem kronecker_isometry_cancel (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1)
    {M N : Matrix (X × Z) U ℂ} (h : ((1 : Matrix X X ℂ) ⊗ₖ J) * M = ((1 : Matrix X X ℂ) ⊗ₖ J) * N) :
    M = N := by
  have back : ((1 : Matrix X X ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ J) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  calc M = (((1 : Matrix X X ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ J)) * M := by rw [back, Matrix.one_mul]
    _ = (((1 : Matrix X X ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ J)) * N := by
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
    _ = N := by rw [back, Matrix.one_mul]

/-- The Kronecker product of a unitary with an identity on the right is unitary. -/
theorem kronecker_unitary_left (V : Matrix Y Y ℂ) (iso : Vᴴ * V = 1) :
    (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ * (V ⊗ₖ (1 : Matrix X X ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, iso,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- The Kronecker product of a unitary with an identity on the left is unitary. -/
theorem kronecker_unitary_right (V : Matrix Y Y ℂ) (iso : Vᴴ * V = 1) :
    ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, iso,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- A family of matrices is determined by its combinations through an isometric chart. -/
theorem family_eq_of_isometry (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1) (B B' : Z → Matrix X X ℂ)
    (h : ∀ v, ∑ a, J v a • B a = ∑ a, J v a • B' a) : B = B' := by
  funext a
  ext x y
  have key : ∀ v, ∑ c, J v c * (B c x y - B' c x y) = 0 := by
    intro v
    have := congrArg (fun M : Matrix X X ℂ => M x y) (h v)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
  have col : (Jᴴ * J) *ᵥ (fun c => B c x y - B' c x y) = 0 := by
    rw [← Matrix.mulVec_mulVec]
    have zero : J *ᵥ (fun c => B c x y - B' c x y) = 0 := funext fun v => key v
    rw [zero, Matrix.mulVec_zero]
  rw [iso, Matrix.one_mulVec] at col
  exact sub_eq_zero.mp (congrFun col a)

end Matrices

namespace NativeUniformCodeModel

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

/-- The carried atom probe chart at the identity representative is the code atom probe chart. -/
theorem carriedAtomProbeChart_one (a₀ : Fin C.split.blockCount) :
    C.carriedAtomProbeChart 1 a₀ = C.codeAtomProbeChart a₀ := by
  unfold carriedAtomProbeChart leftHostMultiplier
  rw [Matrix.one_kronecker_one, Matrix.one_mul]

/-- The vacuum current channel is the common expectation. -/
theorem carriedCurrentChannel_one : C.carriedCurrentChannel (1 : Matrix I I ℂ) = C.expectation := by
  have factor : leftKrausFactor (1 : Matrix I I ℂ) (C.codeAtomMatrix.submatrix Prod.swap id) =
      checkerboardCodeAtomFactor C.split.codeAtom := by
    ext ⟨a,b⟩ g
    change ((1 : Matrix I I ℂ) * C.split.codeAtom g) b a = C.split.codeAtom g b a
    rw [Matrix.one_mul]
  change normalizedGramChannel (leftKrausFactor (1 : Matrix I I ℂ) (C.codeAtomMatrix.submatrix Prod.swap id)) 1 =
    C.expectation
  rw [factor]
  exact (C.split.normalizedGramChannel_codeAtoms C.oneMultiplicity).symm

/-- The atom chart applied to the constant vector is the identity divided by the atom length. -/
theorem codeAtomProbeChart_mulVec_one (a₀ : Fin C.split.blockCount) :
    C.codeAtomProbeChart a₀ *ᵥ (fun _ => C.codeAtomLength a₀) = entries (1 : Matrix I I ℂ) := by
  have len : C.codeAtomLength a₀ ≠ 0 := by
    unfold codeAtomLength
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (C.split.size_pos a₀)))
  funext ⟨i,j⟩
  have sum := congrArg (fun M : Matrix I I ℂ => M i j) C.split.codeAtom_sum
  simp only [Matrix.sum_apply] at sum
  simp only [Matrix.mulVec, dotProduct, codeAtomProbeChart, codeAtomMatrix, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, entries]
  rw [← sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  field_simp

/-- **A carried current containing the identity is the code** (the step `V ∈ Q_s` of the proof of
Corollary 13.8): if the identity lies in the span of the columns `V P_g` of a carried atom chart, `V`
unitary, then `V` is a combination of the atoms and the chart is the atom chart times a diagonal. -/
theorem carriedAtomProbeChart_eq_of_identity (a₀ : Fin C.split.blockCount)
    (V : Matrix I I ℂ) (iso : Vᴴ * V = 1) (s : Fin C.split.blockCount → ℂ)
    (hs : C.carriedAtomProbeChart V a₀ *ᵥ s = entries (1 : Matrix I I ℂ)) :
    C.carriedAtomProbeChart V a₀ =
      C.codeAtomProbeChart a₀ * Matrix.diagonal (fun g => star ((C.codeAtomLength a₀)⁻¹ * s g)) := by
  set c : Fin C.split.blockCount → ℂ := fun g => (C.codeAtomLength a₀)⁻¹ * s g with hc
  set S : Matrix I I ℂ := ∑ g, c g • C.split.codeAtom g with hS
  have hVS : V * S = 1 := by
    ext i j
    have := congrFun hs (i, j)
    simp only [Matrix.mulVec, dotProduct, C.carriedAtomProbeChart_entry, entries] at this
    rw [← this]
    simp only [S, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hV : V = Sᴴ := by
    have adj : Vᴴ = S := by
      rw [← Matrix.mul_one Vᴴ, ← hVS, ← Matrix.mul_assoc, iso, Matrix.one_mul]
    rw [← adj, Matrix.conjTranspose_conjTranspose]
  have hA (h : Fin C.split.blockCount) : V * C.split.codeAtom h = star (c h) • C.split.codeAtom h := by
    rw [hV, hS, Matrix.conjTranspose_sum, Finset.sum_mul]
    simp only [Matrix.conjTranspose_smul, (C.split.codeAtom_hermitian _).eq, Matrix.smul_mul,
      C.split.codeAtom_mul, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' Finset.univ h, ite_eq_left (Finset.mem_univ h)]
  ext ⟨i, j⟩ h
  rw [C.carriedAtomProbeChart_entry, hA, Matrix.mul_diagonal]
  simp only [Matrix.smul_apply, smul_eq_mul, codeAtomProbeChart, codeAtomMatrix, Matrix.of_apply]
  ring

end NativeUniformCodeModel

section Vectors

variable {X Y Z U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [Fintype U]

/-- Applying `1 ⊗ J` to a vector acts by `J` on the second coordinate. -/
theorem one_kronecker_mulVec_apply (J : Matrix Y Z ℂ) (v : X × Z → ℂ) (x : X) (y : Y) :
    (((1 : Matrix X X ℂ) ⊗ₖ J) *ᵥ v) (x, y) = (J *ᵥ fun a => v (x, a)) y := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    simp [show x ≠ b from fun h => hb h.symm]
  · simp

/-- Applying `J ⊗ 1` to a vector acts by `J` on the first coordinate. -/
theorem kronecker_one_mulVec_apply (J : Matrix Y Z ℂ) (v : Z × X → ℂ) (y : Y) (x : X) :
    ((J ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v) (y, x) = (J *ᵥ fun a => v (a, x)) y := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    simp [show x ≠ b from fun h => hb h.symm]
  · simp

/-- A passage acting on a vector is the sum of its blocks acting on the slices. -/
theorem passage_mulVec_apply [DecidableEq Y] (S : Matrix (Y × U) (U × Y) ℂ) (w : U × Y → ℂ) (y : Y) (j : U) :
    (S *ᵥ w) (y, j) = ∑ i, (passageBlock S j i *ᵥ fun z => w (i, z)) y := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passageBlock]

end Vectors

/-- **The identity of the matrix host is transparent for the cable** of a passage natural for the
COPY of the strand: the blocks of the successive cable, summed against the entries of `I`, give `I`
in each copied diagonal and `0` off it. -/
theorem successiveCable_identity {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    {h : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections h) (v : I × I) :
    ∑ w, entries (1 : Matrix I I ℂ) w • passageBlock (successiveCablePassage h h) v w =
      entries (1 : Matrix I I ℂ) v • (1 : Matrix X X ℂ) := by
  obtain ⟨v₁, v₂⟩ := v
  rw [Fintype.sum_prod_type]
  simp only [passageBlock_successiveCablePassage, entries, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, blocks.columnProduct]
  by_cases same : v₁ = v₂
  · subst same
    simp only [ite_true]
    exact blocks.rowSum v₁
  · simp only [same, ite_false, Finset.sum_const_zero]

namespace NativeUniformCodeModel

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

/-- The length of a code atom is nonzero. -/
theorem codeAtomLength_ne_zero (a₀ : Fin C.split.blockCount) : C.codeAtomLength a₀ ≠ 0 := by
  unfold codeAtomLength
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (C.split.size_pos a₀)))

/-- **The matrix product on the atom chart** is the COPY product of the code, scaled by the inverse
atom length: `(P_a / ℓ)(P_c / ℓ) = [a = c] ℓ⁻¹ (P_a / ℓ)`. -/
theorem matrixHostProduct_atomChart (a₀ : Fin C.split.blockCount) :
    (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) *
      (C.codeAtomProbeChart a₀ ⊗ₖ C.codeAtomProbeChart a₀) =
      (C.codeAtomLength a₀)⁻¹ • (C.codeAtomProbeChart a₀ * (coordinateCopy (C := Fin C.split.blockCount))ᴴ) := by
  ext ⟨i, k⟩ ⟨a, c⟩
  have step : ((matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) *
      (C.codeAtomProbeChart a₀ ⊗ₖ C.codeAtomProbeChart a₀)) (i, k) (a, c) =
      ∑ j, C.codeAtomProbeChart a₀ (i, j) a * C.codeAtomProbeChart a₀ (j, k) c := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, matrixHostProductMatrix,
      Matrix.of_apply, ite_and, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  rw [step]
  have prod := congrArg (fun M : Matrix I I ℂ => M i k) (C.split.codeAtom_mul a c)
  simp only [Matrix.mul_apply] at prod
  simp only [codeAtomProbeChart, codeAtomMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateCopy]
  have reorder : ∑ j, (C.codeAtomLength a₀)⁻¹ * C.split.codeAtom a i j *
      ((C.codeAtomLength a₀)⁻¹ * C.split.codeAtom c j k) =
      (C.codeAtomLength a₀)⁻¹ * (C.codeAtomLength a₀)⁻¹ * ∑ j, C.split.codeAtom a i j * C.split.codeAtom c j k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [reorder, prod]
  have copyStar : ∀ d : Fin C.split.blockCount, star (if (a, c) = (d, d) then (1 : ℂ) else 0) =
      if a = d ∧ c = d then 1 else 0 := by
    intro d
    by_cases e : a = d ∧ c = d
    · simp [e.1, e.2]
    · rw [ite_eq_right e]
      have : ¬ (a, c) = (d, d) := fun h => e (Prod.mk.inj h)
      rw [ite_eq_right this, star_zero]
  simp only [copyStar]
  by_cases same : a = c
  · subst same
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [and_self, ite_true, mul_one]
    ring
  · rw [ite_eq_right same, Matrix.zero_apply, mul_zero]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => ?_)
    have : ¬ (a = d ∧ c = d) := fun h => same (h.1.trans h.2.symm)
    rw [ite_eq_right this, mul_zero]

/-- The atom chart of the vacuum current is the atom chart of the code. -/
theorem physicalCarriedAtomChart_one (a₀ : Fin C.split.blockCount) :
    C.physicalCarriedAtomChart 1 a₀ = C.physicalCodeAtomProbeChart a₀ := by
  unfold physicalCarriedAtomChart physicalCodeAtomProbeChart
  rw [C.carriedAtomProbeChart_one]

variable [Nonempty I]

/-- **The code projector is placed** on the two physical sites of the strand. -/
theorem exists_codeProjector (D : NativeBankShoreData C) :
    ∃ G : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side) 0 0,
      ∃ s : P.field.Kˣ, G.table.map embed = embed (s : P.field.K) •
        (C.physicalCodeAtomProbeChart D.root * (C.physicalCodeAtomProbeChart D.root)ᴴ) := by
  have source : NativeAnchoredChannel R (neutralChannelWord side) (physicalChannelNumbering colour) embed
      (normalizedGramChannel (leftKrausFactor (1 : Matrix I I ℂ) (C.codeAtomMatrix.submatrix Prod.swap id)) 1) := by
    have h := C.carriedCurrentChannel_one
    unfold carriedCurrentChannel at h
    rw [h]
    exact C.member.1
  obtain ⟨G, s, live, read⟩ := C.exists_nativeCarriedAtomProjector D.control.complete ‹Nonempty I›
    D.finiteHost _ Nat.one_pos source 1 (by simp) (by simp) D.root (C.mem_carriedAtomKrausSpan 1)
    D.control.mirror D.control.conjugate D.control.compatible D.control.edge D.control.left D.control.right
  refine ⟨G, Units.mk0 s live, ?_⟩
  rw [read, C.physicalCarriedAtomChart_one]
  rfl

/-- **The vacuum current**: the code itself as a based current, with representative `1`. -/
def vacuumCurrent (D : NativeBankShoreData C)
    (G : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side) 0 0)
    (s : P.field.Kˣ) (read : G.table.map embed = embed (s : P.field.K) •
      (C.physicalCodeAtomProbeChart D.root * (C.physicalCodeAtomProbeChart D.root)ᴴ)) :
    NativeBasedCurrentPlacement C D.root D.classes where
  representative := 1
  iso := by simp
  coiso := by simp
  unit := Matrix.one_mulVec _
  componentPermutation := Equiv.refl _
  components i j h := by
    rw [Matrix.one_apply_ne]
    rintro rfl
    exact h rfl
  channel := by
    rw [C.carriedCurrentChannel_one]
    exact C.member.1
  projector := G
  projectorScale := s
  projectorRead := by rw [read, C.physicalCarriedAtomChart_one]

/-- The occupied cut of the maximal code on two sites of its strand. -/
def maximalCodeCut (root : Fin C.split.blockCount)
    (G : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side) 0 0)
    (s : P.field.Kˣ) (read : G.table.map embed = embed (s : P.field.K) •
      (C.physicalCodeAtomProbeChart root * (C.physicalCodeAtomProbeChart root)ᴴ)) :
    NativePacketCut R embed (neutralChannelWord side) 0 (Fin C.split.blockCount) where
  chart := C.physicalCodeAtomProbeChart root
  isometry := C.physicalCodeAtomProbeChart_isometry root
  gauge := 1
  projector := G
  projectorScale := s
  projectorRead := read

end NativeUniformCodeModel

namespace NativePacketPassage

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin b → Bool} {p : Fin b → R.PortCurrent}
  {A : NativePacketCut R emb word p X} {C : NativeUniformCodeModel R side colour emb}

omit [DecidableEq I] in
private theorem host_pair_chart :
    orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) =
      physicalPinChart (physicalChannelNumbering colour) := by
  ext x ⟨i,j⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective x
  have pinnumber : physicalChannelNumbering colour (i,j) =
      Fin.append (singleHostNumbering colour i) (singleHostNumbering colour j) := by
    funext z
    fin_cases z <;> rfl
  change (physicalPinChart (singleHostNumbering colour) ⊗ₖ physicalPinChart (singleHostNumbering colour))
      ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (u,v))) (i,j) =
    physicalPinChart (physicalChannelNumbering colour) (Fin.append u v) (i,j)
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
  simp only [physicalPinChart,Matrix.of_apply,pinnumber]
  have compare : Fin.append u v = Fin.append (singleHostNumbering colour i) (singleHostNumbering colour j) ↔
      u = singleHostNumbering colour i ∧ v = singleHostNumbering colour j := by
    change Fin.appendEquiv 1 1 (u,v) =
      Fin.appendEquiv 1 1 (singleHostNumbering colour i,singleHostNumbering colour j) ↔ _
    rw [(Fin.appendEquiv 1 1).injective.eq_iff,Prod.mk.injEq]
  simp only [compare]
  by_cases e : u = singleHostNumbering colour i <;>
    by_cases f : v = singleHostNumbering colour j <;> simp [e,f]

private theorem host_pair_currents :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext z
  fin_cases z <;> rfl

variable [Nonempty I] [Nonempty X]

/-- **The maximal code passes a signed packet** (Corollary 13.8): for every physical passage
`W` of the shore of a bank through a signed packet, the cable `successiveCablePassage W W` of the
passage restricts to the atom chart of the maximal code of the shore, and the restriction is a code
passage (`CodeLetterRead`) of the code through the packet: a magic array, with the placed double
crossing of the two sites of the code compressed by the code projector. -/
theorem exists_maximalCodePaid (W : NativePacketPassage A side colour) (D : NativeBankShoreData C) :
    ∃ (G : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side) 0 0)
      (s : P.field.Kˣ) (read : G.table.map emb = emb (s : P.field.K) •
        (C.physicalCodeAtomProbeChart D.root * (C.physicalCodeAtomProbeChart D.root)ᴴ))
      (f : Matrix (X × Fin C.split.blockCount) (Fin C.split.blockCount × X) ℂ),
      Nonempty (((C.maximalCodeCut D.root G s read).tensor A).PaidMap
        (A.tensor (C.maximalCodeCut D.root G s read)) f) ∧
      CheckerboardBlockProjections f ∧
      successiveCablePassage W.operator W.operator * (C.codeAtomProbeChart D.root ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ C.codeAtomProbeChart D.root) * f ∧
      ∀ k, passageBlock f k D.root = if k = D.root then 1 else 0 := by
  classical
  obtain ⟨G, sG, readG⟩ := C.exists_codeProjector D
  set J₀ := C.codeAtomProbeChart D.root with hJ₀
  have iso₀ : J₀ᴴ * J₀ = 1 := C.codeAtomProbeChart_isometry D.root
  set ℓ := C.codeAtomLength D.root with hℓ
  have ℓLive : ℓ ≠ 0 := C.codeAtomLength_ne_zero D.root
  let vac := C.vacuumCurrent D G sG readG
  let a₀ := ActualCurrentBank.label vac
  obtain ⟨b, ⟨cross⟩⟩ := W.exists_signedBankCurrentCrossing D a₀
  set Ma := ActualCurrentBank.selected a₀ with hMa
  set Mb := ActualCurrentBank.selected b with hMb
  set Ja := C.carriedAtomProbeChart Ma.representative D.root with hJa
  set Jb := C.carriedAtomProbeChart Mb.representative D.root with hJb
  set T := cross.transport with hT
  have slide : W.sameShoreEnd * ((1 : Matrix X X ℂ) ⊗ₖ Ja) = (Jb ⊗ₖ (1 : Matrix X X ℂ)) * T := cross.slide
  -- the identity lies in the input current
  have memA : entries (1 : Matrix I I ℂ) ∈ LinearMap.range Ja.mulVecLin := by
    have range : Ma.occupiedRange = vac.occupiedRange := ActualCurrentBank.selected_range a₀
    change _ ∈ Ma.occupiedRange
    rw [range]
    refine ⟨fun _ => ℓ, ?_⟩
    change C.carriedAtomProbeChart 1 D.root *ᵥ _ = _
    rw [C.carriedAtomProbeChart_one]
    exact C.codeAtomProbeChart_mulVec_one D.root
  obtain ⟨sa, hsa⟩ := memA
  change Ja *ᵥ sa = _ at hsa
  -- the identity lies in the output current, since it is transparent
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let v : X × Fin C.split.blockCount → ℂ := fun q => if q.1 = x₀ then sa q.2 else 0
  have inputVec : ∀ i, (fun z => (((1 : Matrix X X ℂ) ⊗ₖ Ja) *ᵥ v) (i, z)) =
      if i = x₀ then entries (1 : Matrix I I ℂ) else 0 := by
    intro i
    funext z
    rw [one_kronecker_mulVec_apply]
    by_cases e : i = x₀
    · subst e
      simp only [v, ite_true, ← hsa]
    · simp only [v, e, ite_false, Pi.zero_apply]
      simp [Matrix.mulVec, dotProduct]
  have hb : Jb *ᵥ (fun a => (T *ᵥ v) (a, x₀)) = entries (1 : Matrix I I ℂ) := by
    funext pq
    have eq := congrFun (congrArg (fun M => M *ᵥ v) slide) (pq, x₀)
    simp only at eq
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_one_mulVec_apply,
      passage_mulVec_apply] at eq
    rw [← eq]
    rw [Finset.sum_eq_single x₀]
    · rw [inputVec x₀]
      simp only [↓reduceIte]
      rw [W.sameShoreEnd_block_identity]
      simp only [↓reduceIte]
    · intro i _ hi
      rw [inputVec i]
      simp only [hi, ↓reduceIte, Matrix.mulVec_zero, Pi.zero_apply]
    · simp
  -- both currents are the code, up to diagonal charts
  set Da := Matrix.diagonal (fun g => star (ℓ⁻¹ * sa g)) with hDa
  set Db := Matrix.diagonal (fun g => star (ℓ⁻¹ * (T *ᵥ v) (g, x₀))) with hDb
  have chartA : Ja = J₀ * Da := C.carriedAtomProbeChart_eq_of_identity D.root Ma.representative Ma.iso sa hsa
  have chartB : Jb = J₀ * Db := C.carriedAtomProbeChart_eq_of_identity D.root Mb.representative Mb.iso _ hb
  have isoA : Daᴴ * Da = 1 := by
    have h : Jaᴴ * Ja = 1 := C.carriedAtomProbeChart_isometry Ma.representative Ma.iso Ma.coiso D.root
    rw [chartA, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J₀ᴴ, iso₀,
      Matrix.one_mul] at h
    exact h
  have isoB : Dbᴴ * Db = 1 := by
    have h : Jbᴴ * Jb = 1 := C.carriedAtomProbeChart_isometry Mb.representative Mb.iso Mb.coiso D.root
    rw [chartB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J₀ᴴ, iso₀,
      Matrix.one_mul] at h
    exact h
  have coisoA : Da * Daᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp isoA
  -- the restriction of the cable in the atom chart
  let t' := (Db ⊗ₖ (1 : Matrix X X ℂ)) * T * ((1 : Matrix X X ℂ) ⊗ₖ Daᴴ)
  have tIso : t'ᴴ * t' = 1 := by
    have k1 := kronecker_unitary_left (X := X) Db isoB
    have k2 := kronecker_unitary_right (X := X) Daᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact coisoA)
    change ((Db ⊗ₖ (1 : Matrix X X ℂ)) * T * ((1 : Matrix X X ℂ) ⊗ₖ Daᴴ))ᴴ *
      ((Db ⊗ₖ (1 : Matrix X X ℂ)) * T * ((1 : Matrix X X ℂ) ⊗ₖ Daᴴ)) = 1
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Db ⊗ₖ (1 : Matrix X X ℂ))ᴴ, k1, Matrix.one_mul,
      ← Matrix.mul_assoc Tᴴ, cross.iso, Matrix.one_mul, k2]
  have tCoiso : t' * t'ᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp tIso
  have slide₀ : W.sameShoreEnd * ((1 : Matrix X X ℂ) ⊗ₖ J₀) = (J₀ ⊗ₖ (1 : Matrix X X ℂ)) * t' := by
    have back : Ja * Daᴴ = J₀ := by rw [chartA, Matrix.mul_assoc, coisoA, Matrix.mul_one]
    calc W.sameShoreEnd * ((1 : Matrix X X ℂ) ⊗ₖ J₀)
        = W.sameShoreEnd * ((1 : Matrix X X ℂ) ⊗ₖ Ja) * ((1 : Matrix X X ℂ) ⊗ₖ Daᴴ) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, back]
      _ = (Jb ⊗ₖ (1 : Matrix X X ℂ)) * T * ((1 : Matrix X X ℂ) ⊗ₖ Daᴴ) := by rw [slide]
      _ = (J₀ ⊗ₖ (1 : Matrix X X ℂ)) * t' := by
          change _ = (J₀ ⊗ₖ (1 : Matrix X X ℂ)) * ((Db ⊗ₖ (1 : Matrix X X ℂ)) * T * ((1 : Matrix X X ℂ) ⊗ₖ Daᴴ))
          rw [chartB, ← Matrix.one_mul (1 : Matrix X X ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  set cable := successiveCablePassage W.operator W.operator with hcable
  have cableAdj : W.sameShoreEnd = cableᴴ := rfl
  have cIso : cableᴴ * cable = 1 := by
    have h := W.sameShoreEnd_unitary.2
    rwa [cableAdj, Matrix.conjTranspose_conjTranspose] at h
  have cCoiso : cable * cableᴴ = 1 := by
    have h := W.sameShoreEnd_unitary.1
    rwa [cableAdj, Matrix.conjTranspose_conjTranspose] at h
  let f := t'ᴴ
  have restr : cable * (J₀ ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ J₀) * f := by
    calc cable * (J₀ ⊗ₖ (1 : Matrix X X ℂ)) = cable * ((J₀ ⊗ₖ (1 : Matrix X X ℂ)) * t') * t'ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, tCoiso, Matrix.mul_one]
      _ = cable * (cableᴴ * ((1 : Matrix X X ℂ) ⊗ₖ J₀)) * t'ᴴ := by rw [← slide₀, cableAdj]
      _ = _ := by rw [← Matrix.mul_assoc, cCoiso, Matrix.one_mul]
  have fIso : fᴴ * f = 1 := by
    change t'ᴴᴴ * t'ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]; exact tCoiso
  have fCoiso : f * fᴴ = 1 := by
    change t'ᴴ * t'ᴴᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]; exact tIso
  have natural₀ : MatrixPassNatural f cable J₀ := restr
  -- the unit of the code passes
  have unit : ∀ a, ∑ x, passageBlock f a x = 1 := by
    have blockEq := (matrixPassNatural_iff_block f cable J₀).mp natural₀
    have rowSum (w : I × I) : ∑ u, J₀ w u = ℓ⁻¹ * entries (1 : Matrix I I ℂ) w := by
      have h := congrFun (C.codeAtomProbeChart_mulVec_one D.root) w
      simp only [Matrix.mulVec, dotProduct] at h
      rw [← h, ← Finset.sum_mul]
      field_simp
      rfl
    have family := family_eq_of_isometry J₀ iso₀ (fun w => ∑ u, passageBlock f w u)
      (fun _ => (1 : Matrix X X ℂ)) (fun v' => ?_)
    · exact fun a => congrFun family a
    · calc ∑ a, J₀ v' a • ∑ u, passageBlock f a u
          = ∑ u, ∑ a, J₀ v' a • passageBlock f a u := by
            simp only [Finset.smul_sum]
            exact Finset.sum_comm
        _ = ∑ u, ∑ w, J₀ w u • passageBlock cable v' w :=
            Finset.sum_congr rfl fun u _ => (blockEq v' u).symm
        _ = ∑ w, (∑ u, J₀ w u) • passageBlock cable v' w := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => by rw [Finset.sum_smul]
        _ = ℓ⁻¹ • ∑ w, entries (1 : Matrix I I ℂ) w • passageBlock cable v' w := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun w _ => by rw [rowSum, mul_smul]
        _ = ℓ⁻¹ • (entries (1 : Matrix I I ℂ) v' • (1 : Matrix X X ℂ)) := by
            rw [successiveCable_identity W.blocks v']
        _ = ∑ a, J₀ v' a • (1 : Matrix X X ℂ) := by
            rw [← Finset.sum_smul, rowSum, mul_smul]
  -- the COPY of the code passes: the cable is natural for the matrix product
  have product : MatrixPassNatural (successiveCablePassage cable cable) cable
      (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) := by
    have h := W.sameShoreEnd_product
    have sIso := successiveCablePassage_unitary cable cable cIso cCoiso cIso cCoiso
    have carrier : successiveCarrierPassage W.sameShoreEnd W.sameShoreEnd =
        (successiveCablePassage cable cable)ᴴ := by
      rw [successiveCarrierPassage, cableAdj, Matrix.conjTranspose_conjTranspose]
    rw [carrier, cableAdj] at h
    unfold MatrixPassNatural
    calc cable * ((matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) ⊗ₖ (1 : Matrix X X ℂ))
        = cable * (((matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) ⊗ₖ (1 : Matrix X X ℂ)) *
            ((successiveCablePassage cable cable)ᴴ * successiveCablePassage cable cable)) := by
          rw [sIso.1, Matrix.mul_one]
      _ = (cable * (cableᴴ * ((1 : Matrix X X ℂ) ⊗ₖ (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ)))) *
            successiveCablePassage cable cable := by
          rw [← Matrix.mul_assoc _ (successiveCablePassage cable cable)ᴴ, ← h]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc cable, cCoiso, Matrix.one_mul]
  have composite := product.mul (natural₀.kronecker natural₀)
  rw [C.matrixHostProduct_atomChart D.root] at composite
  have scaled := composite.smul ℓ
  rw [smul_smul, mul_inv_cancel₀ ℓLive, one_smul] at scaled
  have copy : MatrixPassNatural (successiveCablePassage f f) f (coordinateCopy (C := Fin C.split.blockCount))ᴴ := by
    unfold MatrixPassNatural at scaled ⊢
    apply kronecker_isometry_cancel J₀ iso₀
    calc ((1 : Matrix X X ℂ) ⊗ₖ J₀) * (f * ((coordinateCopy (C := Fin C.split.blockCount))ᴴ ⊗ₖ (1 : Matrix X X ℂ)))
        = cable * ((J₀ * (coordinateCopy (C := Fin C.split.blockCount))ᴴ) ⊗ₖ (1 : Matrix X X ℂ)) := by
          rw [← Matrix.mul_assoc, ← restr, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [scaled, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have blocks : CheckerboardBlockProjections f :=
    checkerboardBlockProjections_of_copyNatural f fIso fCoiso copy unit
  -- the vacuum point passes Corollary 13.8: read the restriction on the unit of the strand
  have lineSum (a : Fin C.split.blockCount) (v₁ : I) :
      ∑ v₂, J₀ (v₁, v₂) a = ℓ⁻¹ * (if a = D.root then 1 else 0) := by
    have h := congrFun (D.line a) v₁
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h
    simp only [hJ₀, NativeUniformCodeModel.codeAtomProbeChart, NativeUniformCodeModel.codeAtomMatrix,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, h, hℓ]
    split_ifs <;> simp
  have rootDiag : passageBlock f D.root D.root = 1 := by
    have blockEq := (matrixPassNatural_iff_block f cable J₀).mp natural₀
    obtain ⟨v₁⟩ := ‹Nonempty I›
    have lhs : ∑ v₂, ∑ w, J₀ w D.root • passageBlock cable (v₁, v₂) w = ℓ⁻¹ • (1 : Matrix X X ℂ) := by
      rw [Finset.sum_comm]
      calc ∑ w, ∑ v₂, J₀ w D.root • passageBlock cable (v₁, v₂) w
          = ∑ w, J₀ w D.root • passageBlock W.operator v₁ w.1 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.smul_sum]
            congr 1
            obtain ⟨w₁, w₂⟩ := w
            simp only [hcable, passageBlock_successiveCablePassage, ← Finset.mul_sum, W.blocks.columnSum,
              Matrix.mul_one]
        _ = ∑ w₁, (∑ w₂, J₀ (w₁, w₂) D.root) • passageBlock W.operator v₁ w₁ := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun w₁ _ => by rw [Finset.sum_smul]
        _ = ℓ⁻¹ • (1 : Matrix X X ℂ) := by
            simp only [lineSum, ite_true, mul_one]
            rw [← Finset.smul_sum, W.blocks.rowSum]
    have rhs : ∑ v₂, ∑ a, J₀ (v₁, v₂) a • passageBlock f a D.root = ℓ⁻¹ • passageBlock f D.root D.root := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, lineSum, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have eq : ℓ⁻¹ • (1 : Matrix X X ℂ) = ℓ⁻¹ • passageBlock f D.root D.root := by
      rw [← lhs, ← rhs]
      exact Finset.sum_congr rfl fun v₂ _ => blockEq (v₁, v₂) D.root
    have := congrArg (fun M => ℓ • M) eq
    simp only [smul_smul, mul_inv_cancel₀ ℓLive, one_smul] at this
    exact this.symm
  have pointFlip : ∀ k, passageBlock f k D.root = if k = D.root then 1 else 0 := by
    intro k
    by_cases e : k = D.root
    · subst e
      rw [rootDiag]
      simp
    · rw [ite_eq_right e]
      have h := blocks.columnProduct D.root k D.root
      rw [rootDiag, Matrix.mul_one, ite_eq_right e] at h
      exact h
  -- the placement: the reversed double crossing compressed by the code projector
  let Q := C.maximalCodeCut D.root G sG readG
  let H₁ := D.control.hostPacketCut
  let H₂ := H₁.tensor H₁
  have h₂chart : H₂.chart = physicalPinChart (physicalChannelNumbering colour) := host_pair_chart
  have h₂gauge : H₂.gauge = 1 := by
    change H₁.gauge * H₁.gauge = 1
    change (1 : ℂˣ) * 1 = 1
    rw [one_mul]
  let incl : Q.PaidMap H₂ J₀ :=
    ⟨G.castWordsAndCurrents rfl rfl rfl host_pair_currents.symm, sG, by
      rw [table_castWordsAndCurrents, readG]
      simp only [NativePacketCut.multiplier, h₂gauge]
      change _ = (emb (sG : P.field.K) * (((1 : ℂˣ) / 1 : ℂˣ) : ℂ)) • _
      rw [div_one, Units.val_one, mul_one, h₂chart]
      change _ = _ • (physicalPinChart (physicalChannelNumbering colour) * J₀ *
        (physicalPinChart (physicalChannelNumbering colour) * J₀)ᴴ)
      rfl⟩
  let back : H₂.PaidMap Q J₀ᴴ :=
    ⟨G.castWordsAndCurrents rfl rfl host_pair_currents.symm rfl, sG, by
      rw [table_castWordsAndCurrents, readG]
      simp only [NativePacketCut.multiplier, h₂gauge]
      change _ = (emb (sG : P.field.K) * (((1 : ℂˣ) / 1 : ℂˣ) : ℂ)) • _
      rw [div_one, Units.val_one, mul_one, h₂chart]
      change _ = _ • (physicalPinChart (physicalChannelNumbering colour) * J₀ * J₀ᴴ *
        (physicalPinChart (physicalChannelNumbering colour))ᴴ)
      simp only [hJ₀, NativeUniformCodeModel.physicalCodeAtomProbeChart, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
  have gauge : emb (1 : P.field.K) = star ((((H₂.tensor A).gauge / (A.tensor H₂).gauge : ℂˣ) : ℂ)) *
      ((((H₂.tensor A).gauge / (A.tensor H₂).gauge : ℂˣ) : ℂ)) := by
    change emb (1 : P.field.K) = star ((((H₂.gauge * A.gauge) / (A.gauge * H₂.gauge) : ℂˣ) : ℂ)) *
      ((((H₂.gauge * A.gauge) / (A.gauge * H₂.gauge) : ℂˣ) : ℂ))
    rw [mul_comm H₂.gauge A.gauge, div_self']
    simp
  let reverse : (H₂.tensor A).PaidMap (A.tensor H₂) cable := by
    have pass := (W.sameShoreEndPaid D.control).adjointOfGauge D.control.mirror D.control.conjugate
      D.control.compatible D.control.edge D.control.left D.control.right 1 gauge
    rw [cableAdj, Matrix.conjTranspose_conjTranspose] at pass
    exact pass
  let paid₀ := ((incl.tensor (NativePacketCut.PaidMap.identity A)).series reverse).series
    ((NativePacketCut.PaidMap.identity A).tensor back)
  have value : ((1 : Matrix X X ℂ) ⊗ₖ J₀ᴴ) * (cable * (J₀ ⊗ₖ (1 : Matrix X X ℂ))) = f := by
    rw [restr, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso₀,
      Matrix.one_kronecker_one, Matrix.one_mul]
  let paid : (Q.tensor A).PaidMap (A.tensor Q) f := value ▸ paid₀
  exact ⟨G, sG, readG, f, ⟨paid⟩, blocks, restr, pointFlip⟩

/-- **The maximal code passes a signed packet** (Corollary 13.8), as a code passage (`CodeLetterRead`)
on the atom chart of the code, with the restriction equation of the cable and the vacuum point. -/
theorem exists_maximalCodeRead (W : NativePacketPassage A side colour) (D : NativeBankShoreData C) :
    ∃ Rd : CodeLetterRead R emb word p A.chart (neutralChannelWord side) 0 (C.physicalCodeAtomProbeChart D.root),
      successiveCablePassage W.operator W.operator * (C.codeAtomProbeChart D.root ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ C.codeAtomProbeChart D.root) * Rd.operator ∧
      ∀ k, passageBlock Rd.operator k D.root = if k = D.root then 1 else 0 := by
  obtain ⟨G, s, read, f, ⟨paid⟩, blocks, restr, point⟩ := W.exists_maximalCodePaid D
  exact ⟨CodeLetterRead.ofPaid A (C.maximalCodeCut D.root G s read) paid blocks, restr, point⟩

end NativePacketPassage

end SymPlGH.TwoSorted

module

public import SymPlGH.Core.ProbeEndBraidFactorization
public import SymPlGH.Core.FiveRailFiniteBraid
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.MixedProbeProjectedPoint
public import SymPlGH.Core.Code.CodeExchangeTransportTests
public import SymPlGH.Core.ProbeExchangeAdjointCopy
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import SymPlGH.Even.Direct.Typed.TypedSlideLaws

/-!
# The carried passage through a general wire

Let `A` and `B` be label wires (finite label sets with their copying tensors) that pass a wire `X`
by passages `f : X ⊗ A → A ⊗ X` and `g : X ⊗ B → B ⊗ X`, and let `C : A ⊗ B → B ⊗ A` be a passage of
`A` through `B`. With `F_AB = successiveCablePassage f g` (the passage of `A`, then `B`, through
`X`) and `F_BA = successiveCablePassage g f`, the *carried passage* is the normalised partial trace
over `X`

  `T = |X|⁻¹ Tr_X (F_BA (C ⊗ 1_X) F_AB^*)`  (`carriedPassage`).

The main statement (`carriedPassage_isLabelPassage`, `carriedPassage_unitary_slide`): if the
positive powers of the five-wire return of `C^*` with the two passages through `X ⊗ X̄` lie on
finitely many lines, then `T` is unitary, it satisfies the slide `F_BA (C ⊗ 1_X) = (1_X ⊗ T) F_AB`,
and it is again a passage of `A` through `B`: it has both unit flips and the product laws of both
copying tensors.

The two passages through `X ⊗ X̄` are the conjugation actions of `f` and `g` on the matrices of `X`
(`mixedProbePassage`); the identity matrix of `X` is a nonzero vector of `X ⊗ X̄` transparent to
both, so the five-wire lemma (`probeHalfBraid_of_finite_fiveRailReturn`) gives the half-braid
relation of the two passages through `X ⊗ X̄`. That relation makes `F_BA (C ⊗ 1) F_AB^*` commute
with every `Z ⊗ 1`, `Z` a matrix of `X`, so it is `1_X ⊗ T` (`wholeHostExchange_factorization`); the
laws of `T` are carried by the slide (`TypedReferenceNatural.transport_exchangeUnits`,
`.transport_copyFirst`, `.transport_copySecond`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CarriedPassage

open SymPlGH.CopyPartition Matrix
open ChannelProjection (entries)
open scoped Matrix Kronecker

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X]

/-- **A passage of the label wire `A` through the label wire `B`**: a unitary
`C : A ⊗ B → B ⊗ A` (as a matrix with rows `B × A` and columns `A × B`) with both unit flips and the
product laws of both copying tensors. -/
structure IsLabelPassage (C : Matrix (B × A) (A × B) ℂ) : Prop where
  iso : Cᴴ * C = 1
  coiso : C * Cᴴ = 1
  copyFirst : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ
  copySecond : MatrixPassNatural (successiveCablePassage (secondProbeExchange C)
    (secondProbeExchange C))
    (secondProbeExchange C) (coordinateCopy (C := B))ᴴ
  units : ProbeExchangeUnits C

/-- **The carried passage**: the normalised partial trace over `X` of `F_BA (C ⊗ 1_X) F_AB^*`. -/
def carriedPassage (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (C : Matrix (B × A) (A × B) ℂ) : Matrix (B × A) (A × B) ℂ :=
  (Fintype.card X : ℂ)⁻¹ •
    traceFirstFactor (successiveCablePassage g f * (C ⊗ₖ (1 : Matrix X X ℂ)) *
      (successiveCablePassage f g)ᴴ)

/-- The finiteness hypothesis of the carried passage: the positive powers of the five-wire return of
`C^*` with the passages of `B` and `A` through `X ⊗ X̄` lie on finitely many lines. -/
def CarriedFinite (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (C : Matrix (B × A) (A × B) ℂ) : Prop :=
  (Set.range fun n : ℕ =>
    projectiveRay ℂ ((fiveRailReturn Cᴴ (mixedProbePassage g g) (mixedProbePassage f f)) ^
      (n + 1))).Finite

omit [Fintype X] in
/-- The identity matrix of a nonempty `X`, as a vector of `X ⊗ X̄`, is not zero. -/
theorem entries_one_ne_zero [Nonempty X] : entries (1 : Matrix X X ℂ) ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro zero
  have coordinate := congrFun zero (x, x)
  simp [entries] at coordinate

/-- **The identity of `X` passes every passage through `X ⊗ X̄`**: for a passage `f` of `A` through
`X`, the diagonal blocks of its conjugation action fix the identity matrix of `X`. -/
theorem mixed_point {f : Matrix (X × A) (A × X) ℂ} (hf : CheckerboardBlockProjections f) (a : A) :
    passageBlock (mixedProbePassage f f) a a *ᵥ entries (1 : Matrix X X ℂ) =
      entries (1 : Matrix X X ℂ) := by
  have h := mixedProbePassage_intertwiningPoint f f 1 hf (fun _ _ => by simp) a a
  simpa only [ite_true] using h

/-- **The half-braid of the two passages through `X ⊗ X̄`** (five wires, with the identity of `X` as
the common transparent vector). -/
theorem mixed_halfBraid [Nonempty A] [Nonempty B] [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C : Matrix (B × A) (A × B) ℂ}
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g)
    (hC : IsLabelPassage C)
    (finite : CarriedFinite f g C) :
    ProbeHalfBraid Cᴴ (mixedProbePassage g g) (mixedProbePassage f f) := by
  have reflect := probeExchange_reflection C hC.iso hC.coiso hC.copyFirst hC.copySecond
  have firstUnit (j : A) : ∑ i, passageBlock C j i = 1 := by
    ext x y
    simpa only [passageBlock, Matrix.sum_apply, Matrix.one_apply] using hC.units.first x j y
  have secondUnit (j : B) : ∑ i, passageBlock (secondProbeExchange C) j i = 1 := by
    ext x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    exact hC.units.second j x y
  have secondIso : (secondProbeExchange C)ᴴ * secondProbeExchange C = 1 ∧
      secondProbeExchange C * (secondProbeExchange C)ᴴ = 1 :=
    reindexPassage_unitary (Equiv.prodComm A B) (Equiv.prodComm B A) C hC.iso hC.coiso
  have back : secondProbeExchange (secondProbeExchange C)ᴴ = Cᴴ := by
    ext ⟨j, i⟩ ⟨v, u⟩
    rfl
  have copyInvFirst : MatrixPassNatural (successiveCablePassage Cᴴ Cᴴ) Cᴴ
    (coordinateCopy (C := B))ᴴ := by
    simpa only [back] using secondProbeExchange_adjoint_copyNatural
      (secondProbeExchange C) secondIso.1 secondIso.2 hC.copySecond secondUnit
  have mf := mixedProbePassage_blocks f f hf hf
  have mg := mixedProbePassage_blocks g g hg hg
  exact probeHalfBraid_of_finite_fiveRailReturn Cᴴ (mixedProbePassage g g) (mixedProbePassage f f)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hC.coiso)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hC.iso)
    mg.unitary.2 mf.unitary.2 copyInvFirst
    (secondProbeExchange_adjoint_copyNatural C hC.iso hC.coiso hC.copyFirst firstUnit)
    ((matrixPassNatural_copyProduct_iff _).mpr mg.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr mf.rowProduct)
    (hC.units.adjoint reflect) (entries (1 : Matrix X X ℂ)) entries_one_ne_zero
    (mixed_point hg) (mixed_point hf) finite

/-- `F_BA (C ⊗ 1_X) F_AB^* = 1_X ⊗ T` for the carried passage `T`. -/
theorem carried_factorization [Nonempty A] [Nonempty B] [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C : Matrix (B × A) (A × B) ℂ}
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g)
    (hC : IsLabelPassage C)
    (finite : CarriedFinite f g C) :
    successiveCablePassage g f * (C ⊗ₖ (1 : Matrix X X ℂ)) * (successiveCablePassage f g)ᴴ =
      (1 : Matrix X X ℂ) ⊗ₖ carriedPassage f g C :=
  wholeHostExchange_factorization f g C hf hg
    (probeExchange_reflection C hC.iso hC.coiso hC.copyFirst hC.copySecond)
    (mixed_halfBraid hf hg hC finite)

/-- **The carried passage is unitary and slides** (13.10, existence): under the finiteness of
`CarriedFinite`, `T^* T = 1`, `T T^* = 1` and `F_BA (C ⊗ 1_X) = (1_X ⊗ T) F_AB`. -/
theorem carriedPassage_unitary_slide [Nonempty A] [Nonempty B] [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C : Matrix (B × A) (A × B) ℂ}
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g)
    (hC : IsLabelPassage C)
    (finite : CarriedFinite f g C) :
    (carriedPassage f g C)ᴴ * carriedPassage f g C = 1 ∧
      carriedPassage f g C * (carriedPassage f g C)ᴴ = 1 ∧
      TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C
        (carriedPassage f g C) := by
  set T := carriedPassage f g C
  set U := successiveCablePassage f g
  set V := successiveCablePassage g f
  set c := C ⊗ₖ (1 : Matrix X X ℂ)
  have factor : V * c * Uᴴ = (1 : Matrix X X ℂ) ⊗ₖ T := carried_factorization hf hg hC finite
  have unitU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := successiveCablePassage_unitary f g
    hf.unitary.1 hf.unitary.2 hg.unitary.1 hg.unitary.2
  have unitV : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := successiveCablePassage_unitary g f
    hg.unitary.1 hg.unitary.2 hf.unitary.1 hf.unitary.2
  have unitC : cᴴ * c = 1 ∧ c * cᴴ = 1 := by
    simp only [c, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hC.iso, hC.coiso, Matrix.one_mul,
        Matrix.one_kronecker_one, and_self]
  have minv : (V * c * Uᴴ)ᴴ * (V * c * Uᴴ) = 1 := calc
    _ = U * (cᴴ * (Vᴴ * V) * c) * Uᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by simp only [unitV.1, Matrix.mul_one, unitC.1, unitU.2]
  have mout : (V * c * Uᴴ) * (V * c * Uᴴ)ᴴ = 1 := calc
    _ = V * (c * (Uᴴ * U) * cᴴ) * Vᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by simp only [unitU.1, Matrix.mul_one, unitC.2, unitV.2]
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨?_, ?_, ?_⟩
  · rw [factor, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul] at minv
    ext j i
    simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, Matrix.one_apply,
      Prod.mk.injEq, true_and] using congrFun (congrFun minv (x, j)) (x, i)
  · rw [factor, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul] at mout
    ext j i
    simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, Matrix.one_apply,
      Prod.mk.injEq, true_and] using congrFun (congrFun mout (x, j)) (x, i)
  · have slide := congrArg (· * U) factor
    change (V * c * Uᴴ) * U = _ at slide
    show V * c = _
    simpa only [Matrix.mul_assoc, unitU.1, Matrix.mul_one] using slide

/-- **A unitary that slides is a passage** (13.10): if `T` is unitary with
`F_BA (C ⊗ 1_X) = (1_X ⊗ T) F_AB` and `C` is a passage of `A` through `B`, then so is `T`. -/
theorem isLabelPassage_of_slide [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C T : Matrix (B × A) (A × B) ℂ}
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g)
    (hC : IsLabelPassage C)
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1)
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T) :
    IsLabelPassage T := by
  have reflect := probeExchange_reflection C hC.iso hC.coiso hC.copyFirst hC.copySecond
  have units := slide.transport_exchangeUnits hf.unitary.2 hg.unitary.2 hf.rowSum hg.rowSum hC.units
  have backUnits := (slide.inverse hC.coiso iso).transport_exchangeUnits hg.unitary.2 hf.unitary.2
    hg.rowSum hf.rowSum (hC.units.adjoint reflect)
  have secondUnit (j : B) : ∑ i, passageBlock (secondProbeExchange C) j i = 1 := by
    ext x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    exact hC.units.second j x y
  have secondIso : (secondProbeExchange C)ᴴ * secondProbeExchange C = 1 ∧
      secondProbeExchange C * (secondProbeExchange C)ᴴ = 1 :=
    reindexPassage_unitary (Equiv.prodComm A B) (Equiv.prodComm B A) C hC.iso hC.coiso
  have back : secondProbeExchange (secondProbeExchange C)ᴴ = Cᴴ := by
    ext ⟨j, i⟩ ⟨v, u⟩
    rfl
  have copyInvFirst : MatrixPassNatural (successiveCablePassage Cᴴ Cᴴ) Cᴴ
    (coordinateCopy (C := B))ᴴ := by
    simpa only [back] using secondProbeExchange_adjoint_copyNatural
      (secondProbeExchange C) secondIso.1 secondIso.2 hC.copySecond secondUnit
  refine ⟨iso, coiso, ?_, ?_, units⟩
  · exact slide.transport_copyFirst hf.unitary hg.unitary
      ((matrixPassNatural_copyProduct_iff f).mpr hf.rowProduct) hC.copyFirst
  · exact slide.transport_copySecond hf.unitary hg.unitary hC.coiso iso coiso
      ((matrixPassNatural_copyProduct_iff g).mpr hg.rowProduct) copyInvFirst (by
        intro w
        ext i j
        simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using backUnits.first i w j)

/-- **The carried passage through a general wire** (13.10): for passages `f`, `g` of the label wires
`A`, `B` through a wire `X` and a passage `C` of `A` through `B`, if the positive powers of the
five-wire return at `X ⊗ X̄` lie on finitely many lines, the normalised partial trace
`T = |X|⁻¹ Tr_X (F_BA (C ⊗ 1_X) F_AB^*)` is a passage of `A` through `B` (unitary, with both unit
flips and the product laws of both copying tensors) with the slide
`F_BA (C ⊗ 1_X) = (1_X ⊗ T) F_AB`. -/
theorem carriedPassage_isLabelPassage [Nonempty A] [Nonempty B] [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C : Matrix (B × A) (A × B) ℂ}
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g)
    (hC : IsLabelPassage C)
    (finite : CarriedFinite f g C) :
    IsLabelPassage (carriedPassage f g C) ∧
      TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C
        (carriedPassage f g C) := by
  obtain ⟨iso, coiso, slide⟩ := carriedPassage_unitary_slide hf hg hC finite
  exact ⟨isLabelPassage_of_slide hf hg hC iso coiso slide, slide⟩

end SymPlGH.Paper.CarriedPassage

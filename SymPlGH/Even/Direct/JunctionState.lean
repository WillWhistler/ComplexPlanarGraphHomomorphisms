module

public import SymPlGH.Even.Direct.PaddedCarryChain
public import SymPlGH.Problem.NativePacket.NativePacketSignedPair
public import SymPlGH.Problem.NativeRight.NativeRightEntranceLiteralCoupons
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment

/-!
# The junction of the column strings as a paid state

Lemma 14.21 (the tail of a vertex split by graded coproducts), Lemma 14.13
( `μ^W*` copies the class), Lemma 14.20 (encoded coupons bent along their
boundary). The column string of degree `k` is the padded carry of power `k` ending at the source one
(`stringLabel`). The graded coproduct `W_(R,-(a+b)) → W_(R,-a) ⊗ W_(R,-b)` is the original paid split of the two
consecutive carries of degrees `a` and `b` (`RightEntranceCarriers.splitAt` at `RightCarryLabel.splitAtDegrees`); its
first output carry has the path of degree `a` ending at the first source of the second, and it has the cut of the
string of degree `a`, every carry of one power having the cut of that power. Read on the padded strings and bent
along its input by the genuine cup of the input string, the split is an actual state on the word
`(E_(a+b))^v E_a E_b` based at the source one, with the vector `Σ_c conj(ι c) ⊗ ι c ⊗ ι c`, `ι = ω ⊗ e_c ⊗ ω` the
encoded class vectors.

* `stringLabel`, `degreeSplit`: the split of the string carries.
* `EvenTableLetters.chainSplit`: the split on the padded strings.
* `EvenTableLetters.junctionPacket`, `junctionVector`, `junctionState`: the junction state on its word packet.
* `EvenTableLetters.junctionVector_apply`: its vector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- **The carry of a column string of degree `k`** (Section 14): the carry of power `k` ending at the source one. -/
def stringLabel (k : ℕ) : RightCarryLabel period phasePeriod :=
  RightCarryLabel.endsAt divides twoPower (nativeSourceOne C.large) k

/-- **The graded coproduct of the string carries** (Lemma 14.13): the original paid split of the two consecutive
carries of degrees `a` and `b`, read from the carry of degree `a + b` to the carries of the strings of degrees `a` and
`b`. -/
def degreeSplit (a b : ℕ) :
    (C.packetAt DL.control (stringLabel C divides twoPower (a + b))).val.cut.PaidMap
      ((C.packetAt DL.control (stringLabel C divides twoPower a)).val.cut.tensor
        (C.packetAt DL.control (stringLabel C divides twoPower b)).val.cut)
      (coordinateCopy (C := Fine)) := by
  have sp := C.splitAt DL.control
    (RightCarryLabel.splitAtDegrees divides twoPower (nativeSourceOne C.large) a b)
  rw [RightCarryLabel.joined_splitAtDegrees, C.pairPacketAt_cut DL.control] at sp
  rw [(C.packetAt DL.control (stringLabel C divides twoPower a)).property,
    (C.packetAt DL.control (stringLabel C divides twoPower b)).property]
  exact sp

variable {C}

/-- A paid map with an equal matrix. -/
def _root_.SymPlGH.TwoSorted.NativePacketCut.PaidMap.castMatrix {l r a b : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} {embed : P.field.K →+* ℂ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}
    {f g : Matrix Y X ℂ} (F : A.PaidMap B f) (h : f = g) : A.PaidMap B g :=
  h ▸ F

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The matrix of the graded coproduct on the padded strings: `ι ⊗ ι` after the class copy after `ι^*`, `ι` the
insertion of the two vacua. -/
def splitMatrix (a b : ℕ) :
    Matrix ((E.paddedChain (stringLabel C divides twoPower a)).Index ×
        (E.paddedChain (stringLabel C divides twoPower b)).Index)
      (E.paddedChain (stringLabel C divides twoPower (a + b))).Index ℂ :=
  (padInsert D DL DR ⊗ₖ padInsert D DL DR) * coordinateCopy (C := Fine) * (padInsert D DL DR)ᴴ

/-- **The graded coproduct on the padded strings** (Lemmas 14.13 and 14.21): the vacua of the input string removed, the
string carries split, the vacua of the two output strings inserted. -/
def chainSplit (a b : ℕ) :
    (E.paddedChain (stringLabel C divides twoPower (a + b))).packet.cut.PaidMap
      ((E.paddedChain (stringLabel C divides twoPower a)).packet.cut.tensor
        (E.paddedChain (stringLabel C divides twoPower b)).packet.cut)
      (E.splitMatrix divides twoPower a b) :=
  (E.paddedRead _).series ((degreeSplit C divides twoPower a b).series ((E.paddedWrite _).tensor (E.paddedWrite _)))

/-- **The word packet of the junction** (Lemma 14.20): the dual of the input string followed by the two output
strings. -/
def junctionPacket (a b : ℕ) :
    E.WordPacket (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (a + b))) ++
      (paddedWord D DL DR C (stringLabel C divides twoPower a) ++
        paddedWord D DL DR C (stringLabel C divides twoPower b))) :=
  E.appendChain (WordChain.dual (E.paddedWord_old _) (E.paddedChain _))
    (E.appendChain (E.paddedChain _) (E.paddedChain _))

/-- The vector of the junction state: the matrix of the split read at the input index. -/
def junctionVector (a b : ℕ) (x : (E.paddedChain (stringLabel C divides twoPower (a + b))).Index ×
    ((E.paddedChain (stringLabel C divides twoPower a)).Index ×
      (E.paddedChain (stringLabel C divides twoPower b)).Index)) : ℂ :=
  E.splitMatrix divides twoPower a b x.2 x.1

/-- **The junction state** (Section 14): the split on the padded strings bent along its input by the genuine
cup of the input string, an actual state on the cut of the word packet of the junction. -/
def junctionState (a b : ℕ) :
    (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
      ((E.paddedChain (stringLabel C divides twoPower (a + b))).packet.cut.dual.tensor
        ((E.paddedChain (stringLabel C divides twoPower a)).packet.cut.tensor
          (E.paddedChain (stringLabel C divides twoPower b)).packet.cut))
      (Matrix.of fun x (_ : Unit) => E.junctionVector divides twoPower a b x) := by
  let F := ((E.paddedChain (stringLabel C divides twoPower (a + b))).packet.cut.oppositeGenuineCup DL.control).series
    ((NativePacketCut.PaidMap.identity _).tensor (E.chainSplit divides twoPower a b))
  refine F.castMatrix ?_
  ext ⟨x, y⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, pairingRow,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply, junctionVector]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · intro z _ hz
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Ne.symm hz]
  · simp

/-- **The vector of the junction state** (Lemma 14.13): at the dual input index `x` and the output indices
`(y, z)`, `Σ_c conj(ι(x, c)) ι(y, c) ι(z, c)`, `ι` the insertion of the two vacua. -/
theorem junctionVector_apply (a b : ℕ) (x : (E.paddedChain (stringLabel C divides twoPower (a + b))).Index)
    (y : (E.paddedChain (stringLabel C divides twoPower a)).Index)
    (z : (E.paddedChain (stringLabel C divides twoPower b)).Index) :
    E.junctionVector divides twoPower a b (x, (y, z)) =
      ∑ c : Fine, padInsert D DL DR y c * padInsert D DL DR z c * star (padInsert D DL DR x c) := by
  simp only [junctionVector, splitMatrix, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    coordinateCopy, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c, Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [hd]
  · simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [hd]
  · simp

end EvenTableLetters

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- Regrouping the junction sum by the inner index. -/
theorem sum_junction_regroup {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (A : X → ℂ) (B : Y → ℂ) (G : Z → ℂ) (I : X → W → ℂ) (J : Y → W → ℂ) (K : Z → W → ℂ) :
    ∑ x, ∑ y, ∑ z, star (A x) * (B y * G z) * ∑ c, J y c * K z c * star (I x c) =
      ∑ c, (star (∑ x, A x * I x c) * ∑ y, B y * J y c) * ∑ z, G z * K z c := by
  have lhs : ∑ x, ∑ y, ∑ z, star (A x) * (B y * G z) * ∑ c, J y c * K z c * star (I x c) =
      ∑ p : X × Y × Z × W, star (A p.1) * (B p.2.1 * G p.2.2.1) *
        (J p.2.1 p.2.2.2 * K p.2.2.1 p.2.2.2 * star (I p.1 p.2.2.2)) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have rhs : ∑ c, (star (∑ x, A x * I x c) * ∑ y, B y * J y c) * ∑ z, G z * K z c =
      ∑ p : W × Z × Y × X, star (A p.2.2.2 * I p.2.2.2 p.1) * (B p.2.2.1 * J p.2.2.1 p.1) *
        (G p.2.1 * K p.2.1 p.1) := by
    simp only [Fintype.sum_prod_type, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [lhs, rhs]
  refine Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1)
      invFun := fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk, star_mul']
  ring

/-- **The coordinates of an encoded class vector** (Lemmas 14.13 and 14.21): `ω ⊗ e_c ⊗ ω` on the padded string of
degree `k`, read in the coordinates of the table. -/
def classCoord (k : ℕ) (c : Fine) :
    WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower k)) → ℂ :=
  (E.paddedChain (stringLabel C divides twoPower k)).coord *ᵥ fun x => padInsert D DL DR x c

/-- **The junction state in the coordinates of the table** (Lemmas 14.13 and 14.21): at the reversed assignment of
the input string and the assignments of the two output strings, the compressed junction state is its payment times
`Σ_c conj(u_(a+b)(c)) u_a(c) u_b(c)`, `u_k(c)` the coordinates of the encoded class vector of `c`. -/
theorem junction_stateEntry_read (a b : ℕ)
    (t₀ : WordAssign E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower (a + b)))))
    (t₁ : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower a)))
    (t₂ : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower b))) :
    E.K.complexEmbedding ((E.junctionPacket divides twoPower a b).stateEntry (E.junctionState divides twoPower a b)
      (WordAssign.toList _ ((assignAppend _ _).symm (t₀, (assignAppend _ _).symm (t₁, t₂))))) =
      (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
          (E.junctionPacket divides twoPower a b).packet.cut (E.junctionState divides twoPower a b).scale *
        ∑ c : Fine, star (E.classCoord divides twoPower (a + b) c (WordAssign.dualEquiv _ t₀)) *
          E.classCoord divides twoPower a c t₁ * E.classCoord divides twoPower b c t₂ := by
  rw [WordChain.stateEntry_read]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  change ∑ x : (E.paddedChain (stringLabel C divides twoPower (a + b))).Index ×
      ((E.paddedChain (stringLabel C divides twoPower a)).Index ×
        (E.paddedChain (stringLabel C divides twoPower b)).Index),
      ((WordChain.dual (E.paddedWord_old _) (E.paddedChain _)).coord ⊗ₖ
      (((E.paddedChain (stringLabel C divides twoPower a)).coord ⊗ₖ
        (E.paddedChain (stringLabel C divides twoPower b)).coord).submatrix (assignAppend _ _) id))
        ((assignAppend _ _) ((assignAppend _ _).symm (t₀, (assignAppend _ _).symm (t₁, t₂)))) x *
      E.junctionVector divides twoPower a b x = _
  simp only [Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    WordChain.dual_coord, Fintype.sum_prod_type, classCoord, Matrix.mulVec, dotProduct, junctionVector_apply]
  exact sum_junction_regroup _ _ _ _ _ _

end EvenTableLetters

end SymPlGH.Record.Direct

module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsD
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsBend

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bit law of the pure bends

Lemma 17.27 (a pure cup has entry `[J(a) = rev c]`), Section 17 (the bends carry the units of their first leg to the
transposed units of their second).

A cup `ω` of a word `y x` that is central for the strand, the left action on its first letter after it equal to the
right action on its last letter (`hω`), has its vector at the outer label `l` multiplied alike by the left generator on
`y` and the right generator on `x` (`cup_outer`). A cup balanced in the middle (its adjoint equalizes the two products
of the inserted word) has it multiplied alike by the right generator on `y` and the left generator on `x`
(`balance_out`). Read on the components of the cup (`cupComp`) such an identity of vectors is the slide of the block of
the first letter to the transposed block of the second (`cup_blocks`), and through the identification of the one-letter
word with its letter (`oneIso`, the inverse right unitor) the slide of the blocks of the cup of a letter in Kronecker
coordinates (`cupKB`). At the cut this is the bit law of the pure bends (`bit_bend`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)

/-- The inverse left unitor as a generated map. -/
def unitLInv (X : Word L) : F.homSpan X (.tensor .empty X) :=
  ⟨(ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit))ᴴ, F.adjoint_mem (F.read_mem (.unitL X))⟩

/-- The inverse left unitor joins the unit point. -/
theorem unitLInv_mulVec (X : Word L) (a c : Lab) (x : R.Idx X a c → ℂ) :
    R.map (unitLInv X) a c *ᵥ x = R.J .empty X a c *ᵥ relTensorVec a (Pi.single (R.unitPt a) 1) x := by
  conv_lhs => rw [← R.J_unitL X a c x]
  rw [mulVec_mulVec]
  erw [R.map_ofEquiv_inv_mul _ (F.read_mem (.unitL X)) a c]
  rw [one_mulVec]

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)

/-- **A cup central for the strand has its vector multiplied alike by the left generator on its first letter and the
right generator on its last.** -/
theorem cup_outer {N : Word L} (actL : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x)))
    (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x))) (u : ∀ a, R.Idx N a a → ℂ)
    (HL HR : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (y x : Fin n) (ω : F.homSpan .empty (ofList σ [y, x]))
    (hω : (headActW σ actL [y, x]).1 * (((1 : Mat F.dim N N) ⊗ₖ ω.1 :
        Mat F.dim (.tensor N .empty) (.tensor N (ofList σ [y, x]))) *
          ((unitRInv N).1 : Mat F.dim N (.tensor N .empty))) =
      (tailActW σ actR [y, x]).1 * ((ω.1 ⊗ₖ (1 : Mat F.dim N N) :
        Mat F.dim (.tensor .empty N) (.tensor (ofList σ [y, x]) N)) *
          ((unitLInv N).1 : Mat F.dim N (.tensor .empty N))))
    (hy : ∀ a b, HL y a b = R.leftMulMat (actL y) (u a) b) (hx : ∀ a b, HR x a b = R.rightMulMat (actR x) (u b) a)
    (l : Lab) :
    shapeAt Pp.fibre σ HL [y, x] 0 l l *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1) =
      shapeAt Pp.fibre σ HR [y, x] 1 l l *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1) := by
  rw [R.shapeAt_head Pp σ HL y [x] (actL y) u hy l l, R.leftMulMat_mulVec]
  erw [R.shapeAt_tail Pp σ HR x (actR x) u hx [y] l l, R.rightMulMat_mulVec]
  set K1 : F.homSpan N (.tensor N (ofList σ [y, x])) :=
    ⟨((1 : Mat F.dim N N) ⊗ₖ ω.1 : Mat F.dim (.tensor N .empty) (.tensor N (ofList σ [y, x]))) *
        ((unitRInv N).1 : Mat F.dim N (.tensor N .empty)),
      F.comp_mem (unitRInv N).2 (F.tensor_mem (F.one_mem N) ω.2)⟩ with hK1
  set K2 : F.homSpan N (.tensor (ofList σ [y, x]) N) :=
    ⟨(ω.1 ⊗ₖ (1 : Mat F.dim N N) : Mat F.dim (.tensor .empty N) (.tensor (ofList σ [y, x]) N)) *
        ((unitLInv N).1 : Mat F.dim N (.tensor .empty N)),
      F.comp_mem (unitLInv N).2 (F.tensor_mem ω.2 (F.one_mem N))⟩ with hK2
  have h1 : R.J N (ofList σ [y, x]) l l *ᵥ relTensorVec l (u l) (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1) =
      R.map K1 l l *ᵥ u l := by
    rw [hK1, R.map_comp (unitRInv N) ⟨_, F.tensor_mem (F.one_mem N) ω.2⟩ l l, ← mulVec_mulVec,
      R.unitRInv_mulVec]
    have hn := R.j_natural ⟨1, F.one_mem N⟩ ω l l l (u l) (Pi.single (R.unitPt l) 1)
    rw [R.map_one, one_mulVec] at hn
    exact hn.symm
  have h2 : R.J (ofList σ [y, x]) N l l *ᵥ relTensorVec l (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1) (u l) =
      R.map K2 l l *ᵥ u l := by
    rw [hK2, R.map_comp (unitLInv N) ⟨_, F.tensor_mem ω.2 (F.one_mem N)⟩ l l, ← mulVec_mulVec,
      R.unitLInv_mulVec]
    have hn := R.j_natural ω ⟨1, F.one_mem N⟩ l l l (Pi.single (R.unitPt l) 1) (u l)
    rw [R.map_one, one_mulVec] at hn
    exact hn.symm
  simp only [leftMul, rightMul]
  erw [h1, h2]
  rw [mulVec_mulVec, mulVec_mulVec, ← R.map_comp, ← R.map_comp]
  congr 2
  exact Subtype.ext hω

/-- **An identity of the vector of a cup between the operator at the head and the operator at the second position**
is the slide of the block of the first letter to the transposed operator on the rest. -/
theorem cup_blocks (H0 H1 : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (y x : Fin n) (ω : F.homSpan .empty (ofList σ [y, x])) (l : Lab)
    (hv : shapeAt Pp.fibre σ H0 [y, x] 0 l l *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1) =
      shapeAt Pp.fibre σ H1 [y, x] 1 l l *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1)) (m : Lab) :
    H0 y l m * cupComp R ω l m = cupComp R ω l m * (shapeAt Pp.fibre σ H1 [x] 0 m l)ᵀ := by
  have hw : R.map ω l l *ᵥ Pi.single (R.unitPt l) 1 = R.J (.letter (σ y)) (ofList σ [x]) l l *ᵥ cupVec R ω l := by
    rw [cupVec, mulVec_mulVec, (R.j_unitary _ _ l l).2, one_mulVec]
  have e0 : shapeAt Pp.fibre σ H0 [y, x] 0 l l *ᵥ (R.J (.letter (σ y)) (ofList σ [x]) l l *ᵥ cupVec R ω l) =
      R.J (.letter (σ y)) (ofList σ [x]) l l *ᵥ
        (regRelKron R (fun a b => H0 y a b) (fun a b => 1) l l *ᵥ cupVec R ω l) := by
    simp only [shapeAt]
    exact J_conj_mulVec Pp.fibre _ _ l l _ _
  have e1 : shapeAt Pp.fibre σ H1 [y, x] 1 l l *ᵥ (R.J (.letter (σ y)) (ofList σ [x]) l l *ᵥ cupVec R ω l) =
      R.J (.letter (σ y)) (ofList σ [x]) l l *ᵥ
        (regRelKron R (fun a b => 1) (fun a b => shapeAt Pp.fibre σ H1 [x] 0 a b) l l *ᵥ cupVec R ω l) := by
    simp only [shapeAt]
    exact J_conj_mulVec Pp.fibre _ _ l l _ _
  rw [hw, e0, e1] at hv
  have hv' := congrArg (fun v => (R.J (.letter (σ y)) (ofList σ [x]) l l)ᴴ *ᵥ v) hv
  have hJ : ∀ v, (R.J (.letter (σ y)) (ofList σ [x]) l l)ᴴ *ᵥ (R.J (.letter (σ y)) (ofList σ [x]) l l *ᵥ v) = v :=
    fun v => by rw [mulVec_mulVec, (R.j_unitary _ _ l l).1, one_mulVec]
  simp only [hJ] at hv'
  ext i j
  have e := congrFun hv' ⟨m, (i, j)⟩
  erw [regRelKron_mulVec_cupVec R ω (fun a b => H0 y a b) (fun a b => 1) l m i j,
    regRelKron_mulVec_cupVec R ω (fun a b => 1) (fun a b => shapeAt Pp.fibre σ H1 [x] 0 a b) l m i j] at e
  simpa only [transpose_one, Matrix.mul_one, Matrix.one_mul] using e

/-- **An intertwining by a unitary transposes to the conjugate unitary.** -/
theorem slide_transpose {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {O : Matrix α β ℂ}
    {S : Matrix α α ℂ} {H : Matrix β β ℂ} (h1 : Oᴴ * O = 1) (h2 : O * Oᴴ = 1) (h : S * O = O * H) :
    Sᵀ * O.map star = O.map star * Hᵀ := by
  have e : Oᴴ * S = H * Oᴴ := by
    calc Oᴴ * S = Oᴴ * S * (O * Oᴴ) := by rw [h2, Matrix.mul_one]
      _ = Oᴴ * (S * O) * Oᴴ := by simp only [Matrix.mul_assoc]
      _ = H * Oᴴ := by rw [h, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have := congrArg Matrix.transpose e
  simpa only [Matrix.transpose_mul, Matrix.conjTranspose, Matrix.transpose_map, Matrix.transpose_transpose] using this

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

/-- **The identification of a one-letter word with its letter is the inverse right unitor.** -/
theorem oneIso_eq_unitRInv {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (x : Fin (physTables T R).letters) (a c : J₀) :
    oneIso Pp.fibre (someL (physLetterT T R)) x a c =
      Rg.map (RegularFibre.unitRInv (.letter (someL (physLetterT T R) x))) a c := by
  rw [← map_unitR_symm_eq_oneIso Pp.fibre (someL (physLetterT T R)) x a c]
  exact congrArg (fun g => Rg.map g a c) (Subtype.ext (OrderedCoordinateMatrix.ofEquiv_adj _).symm)

/-- **The cup of a letter is central for the strand**: the left action on its dual after it is the right action on the
letter after it. -/
def QBendOuter {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period) : Prop :=
  (RegularFibre.headActW (someL (physLetterT T R)) (fun z => actL (someL (physLetterT T R) z))
      [(physRoles T R).letter (CompiledLetter.dualL x), (physRoles T R).letter x]).1 *
      (((1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL)) ⊗ₖ (cutLB T R).cupF x :
          Mat (cutPalB pd).dim (.tensor (.letter qStrandL) .empty) (.tensor (.letter qStrandL)
            (ofList (someL (physLetterT T R)) [(physRoles T R).letter (CompiledLetter.dualL x),
              (physRoles T R).letter x]))) *
        ((RegularFibre.unitRInv (.letter qStrandL)).1 :
          Mat (cutPalB pd).dim (.letter qStrandL) (.tensor (.letter qStrandL) .empty))) =
    (RegularFibre.tailActW (someL (physLetterT T R)) (fun z => actR (someL (physLetterT T R) z))
      [(physRoles T R).letter (CompiledLetter.dualL x), (physRoles T R).letter x]).1 *
      (((cutLB T R).cupF x ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL)) :
          Mat (cutPalB pd).dim (.tensor .empty (.letter qStrandL)) (.tensor
            (ofList (someL (physLetterT T R)) [(physRoles T R).letter (CompiledLetter.dualL x),
              (physRoles T R).letter x]) (.letter qStrandL))) *
        ((RegularFibre.unitLInv (.letter qStrandL)).1 :
          Mat (cutPalB pd).dim (.letter qStrandL) (.tensor .empty (.letter qStrandL))))

/-- **The cup of a letter is balanced in the middle**: its adjoint equalizes the two products of its word with the
strand inserted after the first letter. -/
def QBendMid {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period) : Prop :=
  ((cutLB T R).cupF x)ᴴ * (RegularFibre.balR (someL (physLetterT T R)) (fun z => actR (someL (physLetterT T R) z))
      [(physRoles T R).letter (CompiledLetter.dualL x), (physRoles T R).letter x]).1 =
    ((cutLB T R).cupF x)ᴴ * (RegularFibre.balL (someL (physLetterT T R)) (fun z => actL (someL (physLetterT T R) z))
      [(physRoles T R).letter (CompiledLetter.dualL x), (physRoles T R).letter x]).1

variable {T carrier actL actR u}

/-- **The bit law of the pure bends** (`hmBend` at the odd generator). -/
theorem bit_bend (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
    (hsL : ∀ y, carrier y → ∀ a b, (Rg.leftMulMat (actL y) (u a) b)ᴴ = Rg.leftMulMat (actL y) (u a) b)
    (hsR : ∀ y, carrier y → ∀ a b, (Rg.rightMulMat (actR y) (u b) a)ᴴ = Rg.rightMulMat (actR y) (u b) a)
    (hO : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) x, ActsOn x → QBendOuter T actL actR R x)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) x, ActsOn x → QBendMid T actL actR R x) :
    UnitLawBend T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) := by
  intro extra R x hx i p q l m
  cases i
  obtain rfl : p = 0 := Subsingleton.elim _ _
  obtain rfl : q = 0 := Subsingleton.elim _ _
  have hc : carrier (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL x))) ∧
      carrier (someL (physLetterT T R) ((physRoles T R).letter x)) := by
    rcases hx with rfl | ⟨o, rfl⟩
    · exact ⟨hcA, hcA⟩
    · exact ⟨hcX (!o), hcX o⟩
  set σ := someL (physLetterT T R)
  set ω : (cutPalB pd).homSpan .empty (ofList σ [(physRoles T R).letter (CompiledLetter.dualL x),
      (physRoles T R).letter x]) := ⟨(cutLB T R).cupF x, ((cutLB T R).cupF_real x).mem⟩
  have hO1 := oneIso_conjTranspose_mul Pp.fibre σ ((physRoles T R).letter x) m l
  have hO2 := oneIso_mul_conjTranspose Pp.fibre σ ((physRoles T R).letter x) m l
  rw [cupKB_eq_cupComp (physRoles T R) Pp (cutLB T R) x l m]
  set HL : ∀ z : Fin (physTables T R).letters, ∀ a b : J₀, Matrix (Rg.Idx (.letter (σ z)) a b)
      (Rg.Idx (.letter (σ z)) a b) ℂ := fun z a b => oddGenL (Rg := Rg) carrier actL u (σ z) () 0 0 a b with hHL
  set HR : ∀ z : Fin (physTables T R).letters, ∀ a b : J₀, Matrix (Rg.Idx (.letter (σ z)) a b)
      (Rg.Idx (.letter (σ z)) a b) ℂ := fun z a b => oddGenR (Rg := Rg) carrier actR u (σ z) () 0 0 a b with hHR
  constructor
  · have hv := RegularFibre.cup_outer Rg σ Pp (fun z => actL (σ z)) (fun z => actR (σ z)) u HL HR _ _ ω (hO R x hx)
      (oddGenL_carrier hc.1) (oddGenR_carrier hc.2) l
    have hb := RegularFibre.cup_blocks Rg σ Pp HL HR _ _ ω l hv m
    have hs := RegularFibre.shapeAt_single_unitRInv Rg σ Pp HR ((physRoles T R).letter x) m l
    rw [← oneIso_eq_unitRInv] at hs
    rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc, RegularFibre.slide_transpose hO1 hO2 hs, ← Matrix.mul_assoc]
  · have hm := RegularFibre.balance_out Rg σ Pp HR (fun z => actR (σ z)) (fun z => actL (σ z)) u ω (hM R x hx) HL _ _
      []
      rfl (oddGenR_carrier hc.1) (oddGenL_carrier hc.2) (oddGenR_selfAdjoint hcA hcX hsR hc.1)
      (oddGenL_selfAdjoint hcA hcX hsL hc.2) l l
    have hv := congrArg (fun M => M *ᵥ Pi.single (Rg.unitPt l) 1) hm
    simp only [← mulVec_mulVec] at hv
    have hb := RegularFibre.cup_blocks Rg σ Pp HR HL _ _ ω l hv m
    have hs := RegularFibre.shapeAt_single_unitRInv Rg σ Pp HL ((physRoles T R).letter x) m l
    rw [← oneIso_eq_unitRInv] at hs
    rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc, RegularFibre.slide_transpose hO1 hO2 hs, ← Matrix.mul_assoc]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

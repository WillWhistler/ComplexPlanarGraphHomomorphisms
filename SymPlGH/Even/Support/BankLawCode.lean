module

public import SymPlGH.Even.Support.BankMoves
public import SymPlGH.Even.Support.CodeCube

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transports of a bank shore pass the code

See Theorem 42.2 and Lemma 14.13: the matrix product in the two charts cancels the passage on its
contracted rails by unitarity, so both charts, their comparison and its inverse intertwine the code passage;
cabling this identity on the two rails and restricting to `M,Y` gives the code naturality of `β`.

The passage of the code through a site is the inverse of the own passage of the code, whose blocks are the
symmetric rank-one projections of the rows of the atom chart; it passes the diagonal of the site
(`mixed_adjoint_diag`, `ShoreCode.code_diag`). The own passage of every current then satisfies the cube with the code
(`current_codeCube`), the cable of the own passage passes the code (`oldCarrierOppositeTransport_raw`), and its
restriction, the transport, is natural for the code (`ShoreCode.code_natural`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Record Matrix NativeObject
  MarkedRectangularOperator
open scoped Matrix Kronecker BigOperators

section Diag

variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

/-- **The inverse of a passage with symmetric magic blocks passes the diagonal of the site**: if the blocks of `O`
at the colours of the site are projections in a magic array with `(O_(w u))ᵀ = O_(u w)`, the cable of `Oᴴ` through
the two rails of the site carries the diagonal `δ` to `δ` after `Oᴴ`. -/
theorem mixed_adjoint_diag (O : Matrix (X × C) (C × X) ℂ) (blocks : CheckerboardBlockProjections O)
    (symm : ∀ w u, (passageBlock O w u)ᵀ = passageBlock O u w) :
    mixedProbePassage Oᴴ Oᴴ * ((1 : Matrix X X ℂ) ⊗ₖ coordinateCopy (C := C)) =
      (coordinateCopy (C := C) ⊗ₖ (1 : Matrix X X ℂ)) * Oᴴ := by
  apply (matrixCarrierNaturality_iff_block Oᴴ (mixedProbePassage Oᴴ Oᴴ) coordinateCopy).mpr
  intro a b
  have adj (p q : C) (i j : X) : passageBlock Oᴴ i j p q = passageBlock O q p i j := by
    change star (O (j, q) (p, i)) = passageBlock O q p i j
    exact (blocks.hermitian q p).apply i j
  ext ⟨u, v⟩ w
  have lhs : (passageBlock (mixedProbePassage Oᴴ Oᴴ) a b * (coordinateCopy : Matrix (C × C) C ℂ)) (u, v) w =
      (passageBlock O u w * passageBlock O v w) b a := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (w, w)]
    · simp only [coordinateCopy, ite_true, mul_one]
      change mixedProbePassage Oᴴ Oᴴ ((u, v), a) (b, (w, w)) = _
      rw [mixedProbePassage_apply, ← symm w u, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [adj, adj, Matrix.transpose_apply]
    · intro p _ hp
      simp only [coordinateCopy, mul_ite, mul_one, mul_zero]
      simp [hp]
    · simp
  have rhs : ((coordinateCopy : Matrix (C × C) C ℂ) * passageBlock Oᴴ a b) (u, v) w =
      if u = v then passageBlock O u w b a else 0 := by
    rw [Matrix.mul_apply]
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single u]
      · simp only [coordinateCopy, ite_true, one_mul]
        rw [adj, ← symm w u, Matrix.transpose_apply]
      · intro i _ hi
        simp only [coordinateCopy, Prod.mk.injEq, ite_mul, one_mul, zero_mul, and_self]
        have hne : ¬ u = i := fun h => hi h.symm
        simp [hne]
      · simp
    · simp only [huv, ite_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : ¬ (u = i ∧ v = i) := fun h => huv (h.1.trans h.2.symm)
      simp only [coordinateCopy, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
      simp [hne]
  rw [lhs, rhs, blocks.columnProduct w u v]
  split_ifs <;> rfl

end Diag

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  {B : NativeBankShoreData C₀}
  {oppositeSide : Bool} {oppositeColour : I ↪ Fin l ⊕ Fin r}
  {probe : CheckerboardEncoderControl D.residuePalette oppositeSide oppositeColour
    D.presentation.field.complexEmbedding}
  {src : PlacedCheckerboardSource D.residuePalette side oppositeSide colour oppositeColour
    D.presentation.field.complexEmbedding}

local notation "Atom" => Fin C₀.split.blockCount

/-- The own passage of the code: `F_rᴴ F_l` on the atom chart. -/
abbrev codeOwnPass (B : NativeBankShoreData C₀) : Matrix (Atom × I) (I × Atom) ℂ :=
  checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) (C₀.codeAtomProbeChart B.root)

/-- **The blocks of the own passage of the code are symmetric** (Section 14 with Hermitian atoms). -/
theorem codeOwnPass_symm (w u : I) :
    (passageBlock (codeOwnPass B) w u)ᵀ = passageBlock (codeOwnPass B) u w := by
  rw [checkerboardCurrentOppositePassage_block, checkerboardCurrentOppositePassage_block, Matrix.transpose_smul]
  refine congrArg (HSMul.hSMul _) ?_
  ext g h
  simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_star]
  have herm (k : Atom) : C₀.codeAtomProbeChart B.root (w, u) k = star (C₀.codeAtomProbeChart B.root (u, w) k) := by
    simp only [NativeUniformCodeModel.codeAtomProbeChart, NativeUniformCodeModel.codeAtomMatrix, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, star_mul', star_inv₀]
    have hα : star (C₀.codeAtomLength B.root) = C₀.codeAtomLength B.root := Complex.conj_ofReal _
    rw [hα, ← (C₀.split.codeAtom_hermitian k).apply w u]
  rw [herm g, herm h, star_star]
  ring

/-- The own pass of the code has checkerboard block projections. -/
theorem codeOwnPass_blocks : CheckerboardBlockProjections (codeOwnPass B) := by
  have : Nonempty Atom := ⟨B.root⟩
  obtain ⟨M, hM⟩ := B.exists_identityBankPlacement
  have marked : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  obtain ⟨p, atoms⟩ := C₀.carriedCurrent_atomPermutation_of_channel B.control B.finiteHost B.root marked M
  have laws := C₀.carriedAtomProbeChart_ownPassage_of_components B.root B.finiteSite M.representative M.iso p
    atoms B.classes B.size B.sizeLive B.sizes B.average M.componentPermutation M.components
  dsimp only at laws
  rw [ShoreCode.identity_chart M.representative hM] at laws
  exact laws.2.2.2

namespace ShoreCode

variable (O : ShoreCode D B)

/-- The passage of the transport is the adjoint of the own pass of the code. -/
theorem v_passage_eq : O.V.passage = (codeOwnPass B)ᴴ := O.passage

/-- **The passage of the code through a site passes the diagonal of the site** (Section 14, COPY of the strand). -/
theorem code_diag : mixedProbePassage O.V.passage O.V.passage *
    ((1 : Matrix Atom Atom ℂ) ⊗ₖ coordinateCopy (C := I)) =
      (coordinateCopy (C := I) ⊗ₖ (1 : Matrix Atom Atom ℂ)) * O.V.passage := by
  rw [v_passage_eq]
  exact mixed_adjoint_diag (codeOwnPass B) codeOwnPass_blocks codeOwnPass_symm

/-- The matrix cable of the probe restricts to the passage of the code through every current of the bank. -/
theorem code_slide_current (z : B.Label) (u v : Atom) :
    passageBlock O.V.matrixPassage u v * C₀.carriedAtomProbeChart z.selected.representative B.root =
      C₀.carriedAtomProbeChart z.selected.representative B.root * passageBlock (O.pass z) u v := by
  have : Nonempty Atom := ⟨B.root⟩
  exact (C₀.bankCurrent_codeRestriction B.control B.finiteHost z.selected O.V).1 u v

/-- **The own passage of a current of the bank passes the code** (Theorem 42.2 and Section 14): the
source cube of the own
passage, read as an old carrier, with the passage of the code through a site. -/
theorem own_codeCube (x : B.Label) :
    OldCarrierSourceCube (ownOld D B x).passage (O.pass x) O.V.passage O.V.passage := by
  obtain ⟨chartRight, -, range, -⟩ := ownPass_laws D B x
  unfold OldCarrierSourceCube
  rw [ownOld_passage, Matrix.conjTranspose_conjTranspose]
  exact current_codeCube O.V.passage (passageBlock_rowResolution O.V.passage O.V.coiso O.V.hermitian_block)
    O.code_diag _ (C₀.carriedAtomProbeChart x.selected.representative B.root) (ownPass D B x) (O.pass x)
    (O.code_slide_current x) chartRight (checkerboardCurrentOppositePassage_chart _ _ chartRight range)

/-- **The transports of a bank shore are natural for the code** (Theorem 42.2: the identity is cabled on the two
rails and restricted to `M, Y` by Section 14. This proves code naturality of `β`). -/
theorem code_natural (x y : B.Label) :
    successiveCarrierPassage (O.pass (shoreTr D B probe src x y)) (O.pass x) *
        ((1 : Matrix Atom Atom ℂ) ⊗ₖ shoreBeta D B probe src x y) =
      (shoreBeta D B probe src x y ⊗ₖ (1 : Matrix Atom Atom ℂ)) *
        successiveCarrierPassage (O.pass x) (O.pass y) := by
  have : Nonempty Atom := ⟨B.root⟩
  set A := (ownOld D B x).passage with hA
  obtain ⟨-, sCoiso⟩ := reindexPassage_unitary (Equiv.prodComm Atom I) (Equiv.prodComm I Atom) A
    (ownOld D B x).iso (ownOld D B x).coiso
  have aHerm (z i : I) : (oldCarrierPassageBlock A z i).IsHermitian :=
    (passageBlock_projection_of_copyNatural (secondProbeExchange A) sCoiso (ownOld D B x).copyNatural z i).1
  have ambient := oldCarrierOppositeTransport_raw A (O.pass x) O.V.passage O.V.passage O.V.passage O.V.passage
    (O.own_codeCube x) (O.own_codeCube x) (ownOld D B x).iso (ownOld D B x).coiso O.V.iso O.V.coiso O.V.iso
    O.V.coiso aHerm O.V.hermitian_block O.V.hermitian_block
  obtain ⟨transport, -, -, -⟩ := shoreBeta_laws D B probe src x y
  set N := shoreTr D B probe src x y
  have kIso := C₀.carriedAtomProbeChart_isometry _ N.selected.iso N.selected.coiso B.root
  have input := (matrixCarrierNaturality_iff_block (O.pass y) O.V.matrixPassage
    (C₀.carriedAtomProbeChart y.selected.representative B.root)).mpr (O.code_slide_current y)
  have output := (matrixCarrierNaturality_iff_block (O.pass N) O.V.matrixPassage
    (C₀.carriedAtomProbeChart N.selected.representative B.root)).mpr (O.code_slide_current N)
  exact twoCurrentTransport_oppositeNaturality _ (O.pass x) O.V.matrixPassage O.V.matrixPassage
    (C₀.carriedAtomProbeChart y.selected.representative B.root)
    (C₀.carriedAtomProbeChart N.selected.representative B.root) kIso (O.pass y) (O.pass N)
    (shoreBeta D B probe src x y) ambient transport input output

end ShoreCode

end SymPlGH.Even.Support

module

public import SymPlGH.Evaluation.Frames.Diagonal
public import SymPlGH.Problem.Ordinary.OrdinaryCodeDiagramPlacement
public import SymPlGH.Core.Code.CodeDiagramPassageNaturality
public import SymPlGH.Problem.Native.NativeCodeDiagramPlacement

/-!
# The diagonal lemma for a placed coordinate code

See Section 13, applied as in Lemma 17.15: for a
coordinate code seed (`SymPlGH.ordinaryCodeSeed p E`: coordinate product, unit `η`, vacuum point
`p` and an exchange `E`) whose four labels are natural for `E`
(`CodeDiagramSeed.NaturalSeed`), the unit and vacuum naturalities are the `η` exchange and the
point flip of the lemma (`diagonalHypotheses_of_naturalSeed`). The four positive-power conditions
(`DiagonalFiniteType`) are met because `C*C`, `W*W` and their point compressions are the reads of
literal code diagrams (`gramDiagram omegaDiagram`, `pointDiagram`, `gramDiagram passageDiagram`):
`C` is read by bending the second leg of `E Ω` with the cap, and `W = Δ* (C* ⊗ I) E Δ`. A placement
of the seed with finite raw type places every literal diagram, and a placed endomorphism has
finitely many power rays (`NativeCodeDiagramPlacement.finitePowerRays_read`). Hence
`E Δ = Δ` (`NativeCodeDiagramPlacement.exchange_copy_invariant`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The ordered passage of one wire is the passage itself. -/
theorem orderedCablePassage_one_apply (P : Matrix (I × I) (I × I) ℂ) (y : I) (a v : CodeWordIndex I 1)
    (z : I) : orderedCablePassage P 1 (y, a) (v, z) = P (y, a 0) (v 0, z) := by
  simp [orderedCablePassage, passageBlock]

/-- The ordered passage of no wire is the identity. -/
theorem orderedCablePassage_zero_apply (P : Matrix (I × I) (I × I) ℂ) (y : I) (a v : CodeWordIndex I 0)
    (z : I) : orderedCablePassage P 0 (y, a) (v, z) = (1 : Matrix I I ℂ) y z := by
  simp [orderedCablePassage]

/-- A state natural for a passage is exchanged with every vector by it. -/
theorem mulVec_tensorVec_of_passNatural {P : Matrix (I × I) (I × I) ℂ} {w : CodeWordMatrix I 0 1}
    (h : MatrixPassNatural (orderedCablePassage P 0) (orderedCablePassage P 1) w) (x : I → ℂ) :
    P *ᵥ tensorVec (fun i => w (fun _ => i) Fin.elim0) x = tensorVec x (fun i => w (fun _ => i) Fin.elim0) := by
  funext ⟨y, a⟩
  have e (z : I) := congrFun (congrFun h (y, fun _ => a)) (Fin.elim0, z)
  simp only [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    orderedCablePassage_one_apply, orderedCablePassage_zero_apply, Matrix.one_apply] at e
  simp only [mulVec, dotProduct, tensorVec, Fintype.sum_prod_type]
  have e' (z : I) : ∑ b, P (y, a) (b, z) * w (fun _ => b) Fin.elim0 =
      if y = z then w (fun _ => a) Fin.elim0 else 0 := by
    have := e z
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Fintype.sum_unique, ite_mul, zero_mul, one_mul] at this
    rw [← (Equiv.funUnique (Fin 1) I).symm.sum_comp] at this
    convert this using 3 <;> rfl
  calc _ = ∑ z, x z * ∑ b, P (y, a) (b, z) * w (fun _ => b) Fin.elim0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = _ := by
        simp only [e', mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]


/-- **The hypotheses of the diagonal lemma** for the exchange of a coordinate code seed whose four
labels are natural for the exchange, with `E` unitary and self-adjoint. -/
theorem diagonalHypotheses_of_naturalSeed {p : I} {E : Matrix (I × I) (I × I) ℂ}
    (selfAdjoint : Eᴴ = E) (involutive : E * E = 1)
    (nat : (SymPlGH.ordinaryCodeSeed p E).NaturalSeed (SymPlGH.ordinaryCodeSeed p E).exchangePassage) :
    DiagonalHypotheses E p := by
  have etaLeft (x : I → ℂ) : E *ᵥ tensorVec (eta I) x = tensorVec x (eta I) :=
    mulVec_tensorVec_of_passNatural nat.unit x
  have vac : (fun i => (SymPlGH.ordinaryCodeSeed p E).vacuum (fun _ => i) Fin.elim0) =
      (Pi.single p 1 : I → ℂ) := by
    funext i
    change (if i = p then (1 : ℂ) else 0) = _
    rw [Pi.single_apply]
  refine ⟨by rw [selfAdjoint, involutive], by rw [selfAdjoint, involutive], etaLeft, ?_, ?_⟩
  · intro x
    have := congrArg (E *ᵥ ·) (etaLeft x)
    simp only [mulVec_mulVec, involutive, one_mulVec] at this
    exact this.symm
  · intro x
    have := mulVec_tensorVec_of_passNatural nat.vacuum x
    rwa [vac] at this

section Reads

variable (p : I) (E : Matrix (I × I) (I × I) ℂ)

local notation "e₁" => Equiv.funUnique (Fin 1) I
local notation "e₂" => finTwoArrowEquiv I

/-- The product of the coordinate code is the adjoint coproduct. -/
theorem ordinaryCodeSeed_mul_eq :
    (SymPlGH.ordinaryCodeSeed p E).mul = ((copyMatrix I)ᴴ).submatrix e₁ e₂ := by
  ext y x
  change (if x 0 = x 1 ∧ y 0 = x 0 then (1 : ℂ) else 0) = star (if x 0 = y 0 ∧ x 1 = y 0 then 1 else 0)
  rw [apply_ite star, star_one, star_zero]
  exact if_congr ⟨fun h => ⟨h.2.symm, h.1.symm.trans h.2.symm⟩, fun h => ⟨h.1.trans h.2.symm, h.1.symm⟩⟩ rfl rfl

omit [Fintype I] [DecidableEq I] in
/-- Juxtaposition of one-wire maps is the Kronecker product. -/
theorem codeWordKronecker_submatrix (A B : Matrix I I ℂ) :
    codeWordKronecker (A.submatrix e₁ e₁) (B.submatrix e₁ e₁) = (A ⊗ₖ B).submatrix e₂ e₂ := by
  ext y x
  rfl

/-- The literal diagram reading `C` of the diagonal lemma: the cup, the exchange on its two rails,
and the cap closing its second rail with the input. -/
def omegaDiagram : CodeDiagram 1 1 :=
  .comp (.tensor (.comp (.comp .unit (.adjoint .mul)) .exchange) (.identity 1))
    (.tensor (.identity 1) (.adjoint (.comp .unit (.adjoint .mul))))

/-- The diagram `omegaDiagram` reads the matrix `C` of `E Ω = (C ⊗ I) Ω`. -/
theorem read_omegaDiagram :
    (SymPlGH.ordinaryCodeSeed p E).read omegaDiagram = (omegaMatrix E).submatrix e₁ e₁ := by
  ext x u
  have unitEq (w : CodeWordIndex I 1) (o : CodeWordIndex I 0) :
      (SymPlGH.ordinaryCodeSeed p E).unit w o = 1 := rfl
  have cup (w : CodeWordIndex I 2) (o : CodeWordIndex I 0) :
      ((SymPlGH.ordinaryCodeSeed p E).mulᴴ * (SymPlGH.ordinaryCodeSeed p E).unit) w o =
        if w 0 = w 1 then 1 else 0 := by
    simp only [Matrix.mul_apply, unitEq, mul_one, ordinaryCodeSeed_mul_eq, conjTranspose_apply,
      submatrix_apply, star_star, copyMatrix]
    rw [← (Equiv.funUnique (Fin 1) I).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, ite_and]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    exact if_congr eq_comm rfl rfl
  have ex (w : CodeWordIndex I 2) (o : CodeWordIndex I 0) :
      ((SymPlGH.ordinaryCodeSeed p E).exchange *
        ((SymPlGH.ordinaryCodeSeed p E).mulᴴ * (SymPlGH.ordinaryCodeSeed p E).unit)) w o =
        (E *ᵥ omega I) (w 0, w 1) := by
    rw [Matrix.mul_apply, ← (finTwoArrowEquiv I).symm.sum_comp]
    simp only [cup, mulVec, dotProduct, omega_apply, Fintype.sum_prod_type]
    rfl
  simp only [omegaDiagram, CodeDiagramSeed.read, Matrix.mul_apply]
  simp only [codeWordKronecker, submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply,
    conjTranspose_apply, cup, ex, Matrix.one_apply, funext_iff, Fin.forall_fin_one, apply_ite star,
    star_one, star_zero]
  rw [Finset.sum_eq_single (![x 0, u 0, u 0] : Fin (1 + 2) → I)]
  · simp [omegaMatrix]
  · intro j _ hj
    by_cases h1 : x (Fin.castAdd 0 (0 : Fin 1)) = j (Fin.castAdd 2 (0 : Fin 1))
    · by_cases h2 : j (Fin.natAdd 1 (0 : Fin 2)) = j (Fin.natAdd 1 (1 : Fin 2))
      · by_cases h3 : j (Fin.natAdd 2 (0 : Fin 1)) = u (Fin.natAdd 0 (0 : Fin 1))
        · exfalso
          apply hj
          funext i
          fin_cases i
          · exact h1.symm
          · exact h2.trans h3
          · exact h3
        · simp at h3
          simp [h3]
      · simp at h2
        simp [h2]
    · simp at h1
      simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The literal diagram reading `C* C`, for a diagram reading `C`. -/
def gramDiagram (D : CodeDiagram 1 1) : CodeDiagram 1 1 := .comp D (.adjoint D)

/-- The literal diagram reading `(G ⊗ G) Δ μ (G ⊗ G)`, for a diagram reading `G`. -/
def pointDiagram (D : CodeDiagram 1 1) : CodeDiagram 2 2 :=
  .comp (.tensor D D) (.comp (.comp .mul (.adjoint .mul)) (.tensor D D))

/-- The literal diagram reading `W = Δ* (C* ⊗ I) R Δ`. -/
def passageDiagram : CodeDiagram 1 1 :=
  .comp (.adjoint .mul) (.comp .exchange (.comp (.tensor (.adjoint omegaDiagram) (.identity 1)) .mul))

variable {p E}

/-- `gramDiagram D` reads `A* A` when `D` reads `A`. -/
theorem read_gramDiagram {D : CodeDiagram 1 1} {A : Matrix I I ℂ}
    (h : (SymPlGH.ordinaryCodeSeed p E).read D = A.submatrix e₁ e₁) :
    (SymPlGH.ordinaryCodeSeed p E).read (gramDiagram D) = (Aᴴ * A).submatrix e₁ e₁ := by
  simp only [gramDiagram, CodeDiagramSeed.read, h, conjTranspose_submatrix, submatrix_mul_equiv]

/-- `pointDiagram D` reads `(A ⊗ A) Δ μ (A ⊗ A)` when `D` reads `A`. -/
theorem read_pointDiagram {D : CodeDiagram 1 1} {A : Matrix I I ℂ}
    (h : (SymPlGH.ordinaryCodeSeed p E).read D = A.submatrix e₁ e₁) :
    (SymPlGH.ordinaryCodeSeed p E).read (pointDiagram D) =
      ((A ⊗ₖ A) * diagonalProjection I * (A ⊗ₖ A)).submatrix e₂ e₂ := by
  simp only [pointDiagram, CodeDiagramSeed.read, h, codeWordKronecker_submatrix,
    ordinaryCodeSeed_mul_eq, conjTranspose_submatrix, conjTranspose_conjTranspose,
    submatrix_mul_equiv, diagonalProjection, Matrix.mul_assoc]

variable (p E)

/-- `passageDiagram` reads `W = Δ* (C* ⊗ I) E Δ`. -/
theorem read_passageDiagram :
    (SymPlGH.ordinaryCodeSeed p E).read passageDiagram = (compressedPassage E).submatrix e₁ e₁ := by
  have one : (1 : CodeWordMatrix I 1 1) = (1 : Matrix I I ℂ).submatrix e₁ e₁ :=
    (submatrix_one_equiv e₁).symm
  have ex : (SymPlGH.ordinaryCodeSeed p E).exchange = E.submatrix e₂ e₂ := rfl
  simp only [passageDiagram, CodeDiagramSeed.read, read_omegaDiagram, one, ex,
    conjTranspose_submatrix, codeWordKronecker_submatrix, ordinaryCodeSeed_mul_eq,
    conjTranspose_conjTranspose, submatrix_mul_equiv, compressedPassage, correctedPassage,
    Matrix.mul_assoc]

end Reads

section Transfer

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Finite power rays are invariant under relabelling the basis. -/
theorem finitePowerRays_of_submatrix {M : Matrix ι ι ℂ} (e : κ ≃ ι)
    (h : FinitePowerRays (M.submatrix e e)) : FinitePowerRays M := by
  unfold FinitePowerRays at *
  let Φ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun A => A.submatrix e.symm e.symm
      map_add' := fun A B => by rw [Matrix.submatrix_add]; rfl
      map_smul' := fun c A => by rw [Matrix.submatrix_smul]; rfl }
  have pw : ∀ j : ℕ, M ^ (j + 1) = Φ ((M.submatrix e e) ^ (j + 1)) := by
    intro j
    change M ^ (j + 1) = ((M.submatrix e e) ^ (j + 1)).submatrix e.symm e.symm
    have power : ∀ n : ℕ, (M.submatrix e e) ^ n = (M ^ n).submatrix e e := by
      intro n
      induction n with
      | zero => simp [submatrix_one_equiv]
      | succ n ih => rw [pow_succ, ih, submatrix_mul_equiv, ← pow_succ]
    rw [power, submatrix_submatrix]
    simp
  refine (h.image (fun r => r.map Φ)).subset ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨projectiveRay ℂ ((M.submatrix e e) ^ (j + 1)), ⟨j, rfl⟩, ?_⟩
  simp only [pw, projectiveRay, Submodule.map_span, Set.image_singleton]

end Transfer

end SymPlGH.Evaluation.Frames

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {l r width : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] {embed : P.field.K →+* ℂ}
  {S : CodeDiagramSeed I} (B : NativeCodeDiagramPlacement R side width embed S)
  (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (edge : ∀ x y, P.block x y ^ (M.period - 1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
  (complexConj : ∀ x, embed (conj x) = star (embed x))

include B M conj edge left right complexConj in
/-- The positive powers of a placed literal endomorphism diagram lie on finitely many rays. -/
theorem finitePowerRays_read {a : ℕ}
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (fun _ : Fin (width * a) => side) (fun _ : Fin (width * a) => side))).Finite)
    (D : CodeDiagram a a) : FinitePowerRays (S.read D) := by
  let G := B.realize M conj edge left right complexConj D
  exact MarkedRectangularOperator.finite_serialPowerRays_of_supportedRead G.placed embed
    (B.inclusion a) (B.isometric a) (S.read D) G.scale G.nonzero G.read finite

variable {p : I} {E : Matrix (I × I) (I × I) ℂ}
  (L : NativeCodeDiagramPlacement R side width embed (SymPlGH.ordinaryCodeSeed p E))

include L M conj edge left right complexConj in
/-- **The four positive-power conditions of the diagonal lemma** (Section 13) hold for the exchange
of a placed coordinate code: `C*C`, `W*W` and their point compressions are the reads of the literal
diagrams `gramDiagram omegaDiagram`, `pointDiagram`, `gramDiagram passageDiagram`, all placed. -/
theorem diagonalFiniteType
    (finite : ∀ n, (ResidueBoundaryGadget.rays R
      (operatorContour (fun _ : Fin n => side) (fun _ : Fin n => side))).Finite) :
    DiagonalFiniteType E := by
  have rays {a : ℕ} (D : CodeDiagram a a) :=
    L.finitePowerRays_read M conj edge left right complexConj (finite _) D
  have gC := read_gramDiagram (read_omegaDiagram p E)
  have gW := read_gramDiagram (read_passageDiagram p E)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine finitePowerRays_of_submatrix (Equiv.funUnique (Fin 1) I) ?_
    rw [← gC]
    exact rays _
  · refine finitePowerRays_of_submatrix (finTwoArrowEquiv I) ?_
    rw [← read_pointDiagram gC]
    exact rays _
  · refine finitePowerRays_of_submatrix (Equiv.funUnique (Fin 1) I) ?_
    rw [← gW]
    exact rays _
  · refine finitePowerRays_of_submatrix (finTwoArrowEquiv I) ?_
    rw [← read_pointDiagram gW]
    exact rays _

include L M conj edge left right complexConj in
/-- **The diagonal lemma for a placed coordinate code** (Section 13, used in Lemma 17.15): a unitary
self-adjoint exchange `E` whose code labels are natural for it, placed with finite raw type,
fixes the coproduct, `E Δ = Δ`. -/
theorem exchange_copy_invariant
    (finite : ∀ n, (ResidueBoundaryGadget.rays R
      (operatorContour (fun _ : Fin n => side) (fun _ : Fin n => side))).Finite)
    (selfAdjoint : Eᴴ = E) (involutive : E * E = 1)
    (nat : (SymPlGH.ordinaryCodeSeed p E).NaturalSeed (SymPlGH.ordinaryCodeSeed p E).exchangePassage) :
    E * copyMatrix I = copyMatrix I :=
  (diagonalHypotheses_of_naturalSeed selfAdjoint involutive nat).copy_invariant_core
    (L.diagonalFiniteType M conj edge left right complexConj finite)

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement

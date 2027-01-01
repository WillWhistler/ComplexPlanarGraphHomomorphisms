module

public import SymPlGH.Evaluation.Odd.Chains.CornerBimodule
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Chains.BimRealization

/-!
# Changing the reference to a corner

See Section 44 (the corner `L(X)` over `e_o K`). For a star algebra `A` of matrices with a
normalization `F`, coordinates `V` of a central projection `p = V Vᴴ ∈ A`, and a normalization `Fo` of
the corner, bimodules over `A` supported on `p` are bimodules over the corner on the same space
(`recastObj`), maps of bimodules stay maps (`recastHom`), and the balanced products agree up to the
change of their chosen coordinates (`recastTensor`): both are isometries onto the range of the same
balancing projection (`Supported.recast_balancing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A}
  {F : RefFrobenius A} (Fo : RefFrobenius (cornerAlg hV))

namespace RefFrobenius

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (G : RefFrobenius K)

/-- Conjugation symmetry of the trace against a basis element. -/
theorem star_tau_b (i : Fin G.k) (x : K) : star (G.τ (G.b i * x)) = G.τ (star x * G.b i) := by
  rw [← G.trace_star, star_mul, G.sa]

/-- **Parseval's identity** for the orthonormal basis. -/
theorem sum_tau_tau (y z : K) : ∑ l, G.τ (y * G.b l) * G.τ (G.b l * z) = G.τ (y * z) := by
  conv_rhs => rw [← G.expand z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **Parseval's identity** for the orthonormal basis. -/
theorem parseval (x y : K) : ∑ i, star (G.τ (G.b i * x)) * G.τ (G.b i * y) = G.τ (star x * y) := by
  simp only [G.star_tau_b]
  have h := congrArg (fun z => G.τ (star x * z)) (G.expand y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end RefFrobenius

namespace BimCat

/-- The recast bimodule with its fields exposed. -/
abbrev recastRef {M : RefBimodule A} (hM : Supported hp M) : RefBimodule (cornerAlg hV) where
  ι := M.ι
  left := Supported.cornerLeft hM
  right := Supported.cornerRight hM
  left_star := (Supported.recast hM).left_star
  right_star := (Supported.recast hM).right_star
  commute := (Supported.recast hM).commute

/-- **A supported bimodule as a bimodule over the corner.** -/
abbrev recastObj (M : BimCat F) (hM : Supported hp M.bim) : BimCat Fo := ⟨recastRef hM⟩

variable {Fo}

/-- **A map of supported bimodules as a map over the corner**: the same matrix. -/
def recastHom {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim) (f : M ⟶ N) :
    recastObj Fo M hM ⟶ recastObj Fo N hN :=
  ⟨f.mat, fun x => f.left_comm (Supported.pre x), fun b => f.right_comm (op (Supported.pre (unop b)))⟩

/-- For supported bimodules, the matrix of the recast map is the matrix of the original map. -/
@[simp] theorem mat_recastHom {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim)
    (f : M ⟶ N) : mat (recastHom (Fo := Fo) hM hN f) = mat f := rfl

/-- Recasting to the corner preserves identities. -/
theorem recastHom_id {M : BimCat F} (hM : Supported hp M.bim) :
    recastHom (Fo := Fo) hM hM (𝟙 M) = 𝟙 _ := rfl

/-- Recasting to the corner preserves composites. -/
theorem recastHom_comp {M N P : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim)
    (hP : Supported hp P.bim) (f : M ⟶ N) (g : N ⟶ P) :
    recastHom (Fo := Fo) hM hP (f ≫ g) = recastHom hM hN f ≫ recastHom hN hP g := rfl

/-- Recasting to the corner commutes with adjoints. -/
theorem recastHom_adj {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim)
    (f : M ⟶ N) : recastHom (Fo := Fo) hN hM (adj f) = adj (recastHom hM hN f) := rfl

/-- The balanced product of supported bimodules is supported. -/
theorem tensor_supported {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim) :
    Supported hp (tensorObj M N).bim where
  left_p := by
    change (bc M N).Eᴴ * (M.bim.left _ ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) * (bc M N).E = 1
    rw [hM.left_p, one_kronecker_one, Matrix.mul_one, (bc M N).iso]
  right_p := by
    change (bc M N).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right _) * (bc M N).E = 1
    rw [hN.right_p, one_kronecker_one, Matrix.mul_one, (bc M N).iso]

/-- The balancing projection of supported bimodules is the same over the reference and over its
    corner. -/
theorem bal_eq {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim) :
    M.bim.balancing N.bim F.toSeparability =
      (recastObj Fo M hM).bim.balancing (recastObj Fo N hN).bim Fo.toSeparability :=
  Supported.recast_balancing hM hN F Fo

section Steps

variable {I : Type*} [Fintype I] [DecidableEq I] {d e : ℕ}

/-- Matrix step: two isometries `E`, `Eo` with the same range projection give a unitary `Eoᴴ * E`. -/
theorem rc_iso_step (E : Matrix I (Fin d) ℂ) (Eo : Matrix I (Fin e) ℂ) (P : Matrix I I ℂ)
    (hE : E * Eᴴ = P) (hEo : Eo * Eoᴴ = P) (iEo : Eoᴴ * Eo = 1) :
    Eoᴴ * E * (Eᴴ * Eo) = 1 := by
  calc Eoᴴ * E * (Eᴴ * Eo) = Eoᴴ * (E * Eᴴ) * Eo := by simp only [Matrix.mul_assoc]
    _ = Eoᴴ * (Eo * Eoᴴ) * Eo := by rw [hE, hEo]
    _ = 1 := by rw [← Matrix.mul_assoc, iEo, Matrix.one_mul, iEo]

/-- Matrix step for the naturality of the recast tensorator. -/
theorem rc_nat_step {J' : Type*} [Fintype J'] {d' e' : ℕ}
    (E' : Matrix J' (Fin d') ℂ) (Eo' : Matrix J' (Fin e') ℂ) (T : Matrix J' I ℂ)
    (Eo : Matrix I (Fin e) ℂ) (E : Matrix I (Fin d) ℂ) (P : Matrix I I ℂ) (P' : Matrix J' J' ℂ)
    (hEo' : Eo' * Eo'ᴴ = P') (hEo : Eo * Eoᴴ = P) (hE' : E'ᴴ * P' = E'ᴴ) (hE : P * E = E) :
    E'ᴴ * Eo' * (Eo'ᴴ * T * Eo) * (Eoᴴ * E) = E'ᴴ * T * E := by
  calc E'ᴴ * Eo' * (Eo'ᴴ * T * Eo) * (Eoᴴ * E) = E'ᴴ * (Eo' * Eo'ᴴ) * T * ((Eo * Eoᴴ) * E) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hEo', hEo, hE', hE]

/-- Matrix step for the compatibility of the recast tensorator with associators. -/
theorem rc_assoc_step {a b c n3 n1 m4 m6 m3 m1 m5 m2 : Type*} [Fintype a] [Fintype b]
    [Fintype c] [Fintype n3] [Fintype n1] [Fintype m4] [Fintype m6]
    [Fintype m3] [Fintype m1] [Fintype m5] [Fintype m2] [DecidableEq a] [DecidableEq c]
    {r4 r2 : Type*} [Fintype r4] [Fintype r2]
    (E4 : Matrix (a × n3) r4 ℂ) (o4 : Matrix (a × n3) m4 ℂ) (o6 : Matrix (a × m3) m6 ℂ)
    (E3 : Matrix (b × c) n3 ℂ) (o3 : Matrix (b × c) m3 ℂ) (S : Matrix (a × (b × c)) ((a × b) × c) ℂ)
    (o1 : Matrix (a × b) m1 ℂ) (o5 : Matrix (m1 × c) m5 ℂ) (E1 : Matrix (a × b) n1 ℂ)
    (o2 : Matrix (n1 × c) m2 ℂ) (E2 : Matrix (n1 × c) r2 ℂ)
    (P4 : Matrix (a × n3) (a × n3) ℂ) (P6 : Matrix (a × m3) (a × m3) ℂ)
    (P5 : Matrix (m1 × c) (m1 × c) ℂ) (P2 : Matrix (n1 × c) (n1 × c) ℂ) (Aα : Matrix r4 r2 ℂ)
    (Ao : Matrix m6 m5 ℂ)
    (hα : Aα = E4ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ E3ᴴ) * S * (E1ᴴᴴ ⊗ₖ (1 : Matrix c c ℂ)) * E2ᴴᴴ)
    (hαo : Ao = o6ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ) * S * (o1ᴴᴴ ⊗ₖ (1 : Matrix c c ℂ)) * o5ᴴᴴ)
    (h4 : o4 * o4ᴴ = P4) (hE4 : E4ᴴ * P4 = E4ᴴ) (h6 : o6 * o6ᴴ = P6)
    (hc : P4 * ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) = ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * P6)
    (hE3 : E3ᴴ * (o3 * o3ᴴ) = E3ᴴ) (h5 : o5 * o5ᴴ = P5)
    (hd : P5 * ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ)) = ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ)) * P2)
    (h2 : o2 * o2ᴴ = P2) (hE2 : P2 * E2 = E2) (hE1 : (o1 * o1ᴴ) * E1 = E1) :
    E4ᴴ * o4 * (o4ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * o6) * Ao *
        (o5ᴴ * ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ)) * o2) * (o2ᴴ * E2) = Aα := by
  subst hα hαo
  simp only [conjTranspose_conjTranspose]
  have left : E4ᴴ * o4 * (o4ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * o6) * o6ᴴ *
      ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ) = E4ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ E3ᴴ) := by
    calc _ = E4ᴴ * (o4 * o4ᴴ) * ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * (o6 * o6ᴴ) *
          ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ) := by simp only [Matrix.mul_assoc]
      _ = E4ᴴ * P4 * ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * P6 * ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ) := by
          rw [h4, h6]
      _ = E4ᴴ * (((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * P6) * ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ) := by
          rw [hE4]; simp only [Matrix.mul_assoc]
      _ = E4ᴴ * P4 * ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ) := by
          rw [← hc]; simp only [Matrix.mul_assoc]
      _ = E4ᴴ * (((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ)) := by
          rw [hE4, Matrix.mul_assoc]
      _ = _ := by rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hE3]
  have right : (o1 ⊗ₖ (1 : Matrix c c ℂ)) * o5 *
      (o5ᴴ * ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ)) * o2) * (o2ᴴ * E2) =
      (E1 ⊗ₖ (1 : Matrix c c ℂ)) * E2 := by
    calc _ = (o1 ⊗ₖ (1 : Matrix c c ℂ)) * (o5 * o5ᴴ) * ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ)) *
          ((o2 * o2ᴴ) * E2) := by simp only [Matrix.mul_assoc]
      _ = (o1 ⊗ₖ (1 : Matrix c c ℂ)) * (P5 * ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ))) * E2 := by
          rw [h5, h2, hE2]; simp only [Matrix.mul_assoc]
      _ = (o1 ⊗ₖ (1 : Matrix c c ℂ)) * ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ)) * (P2 * E2) := by
          rw [hd]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hE2, ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc o1, hE1]
  calc _ = (E4ᴴ * o4 * (o4ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ (E3ᴴ * o3)) * o6) * o6ᴴ *
        ((1 : Matrix a a ℂ) ⊗ₖ o3ᴴ)) * S * ((o1 ⊗ₖ (1 : Matrix c c ℂ)) * o5 *
        (o5ᴴ * ((o1ᴴ * E1) ⊗ₖ (1 : Matrix c c ℂ)) * o2) * (o2ᴴ * E2)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [left, right]; simp only [Matrix.mul_assoc]

/-- Matrix step for the left action of the recast tensor product, under the range hypotheses on the
    embeddings. -/
theorem rc_left_step {m k ko uu dK dU d1 dU' : Type*} [Fintype m] [Fintype k] [Fintype ko]
    [Fintype uu] [Fintype dK] [Fintype dU] [Fintype d1] [Fintype dU'] [DecidableEq m]
    (AL : Matrix m (k × m) ℂ) (EK : Matrix (k × m) dK ℂ) (Um : Matrix k uu ℂ)
    (EU : Matrix (uu × m) dU ℂ) (ALo : Matrix m (ko × m) ℂ) (Eo1 : Matrix (ko × m) d1 ℂ)
    (T : Matrix ko k ℂ) (EoU : Matrix (uu × m) dU' ℂ) (PK : Matrix (k × m) (k × m) ℂ)
    (PU : Matrix (uu × m) (uu × m) ℂ) (Po1 : Matrix (ko × m) (ko × m) ℂ)
    (hK : EK * EKᴴ = PK) (hKU : PK * (Um ⊗ₖ (1 : Matrix m m ℂ)) = (Um ⊗ₖ (1 : Matrix m m ℂ)) * PU)
    (hU : PU * EU = EU) (h1 : Eo1 * Eo1ᴴ = Po1) (hU' : EoU * EoUᴴ = PU)
    (h1U : Po1 * ((T * Um) ⊗ₖ (1 : Matrix m m ℂ)) = ((T * Um) ⊗ₖ (1 : Matrix m m ℂ)) * PU)
    (hA : ALo * (T ⊗ₖ (1 : Matrix m m ℂ)) = AL) :
    ALo * Eo1 * (Eo1ᴴ * ((T * Um) ⊗ₖ (1 : Matrix m m ℂ)) * EoU) * (EoUᴴ * EU) =
      AL * EK * (EKᴴ * (Um ⊗ₖ (1 : Matrix m m ℂ)) * EU) := by
  calc ALo * Eo1 * (Eo1ᴴ * ((T * Um) ⊗ₖ (1 : Matrix m m ℂ)) * EoU) * (EoUᴴ * EU)
      = ALo * ((Eo1 * Eo1ᴴ) * ((T * Um) ⊗ₖ (1 : Matrix m m ℂ))) * ((EoU * EoUᴴ) * EU) := by
        simp only [Matrix.mul_assoc]
    _ = ALo * (T ⊗ₖ (1 : Matrix m m ℂ)) * (Um ⊗ₖ (1 : Matrix m m ℂ)) * (PU * (PU * EU)) := by
        rw [h1, h1U, hU', show (T * Um) ⊗ₖ (1 : Matrix m m ℂ) =
          (T ⊗ₖ (1 : Matrix m m ℂ)) * (Um ⊗ₖ (1 : Matrix m m ℂ)) by
            rw [← mul_kronecker_mul, Matrix.mul_one]]
        simp only [Matrix.mul_assoc]
    _ = AL * ((Um ⊗ₖ (1 : Matrix m m ℂ)) * (PU * EU)) := by
        rw [hU, hA, Matrix.mul_assoc]; rw [hU]
    _ = AL * (PK * (Um ⊗ₖ (1 : Matrix m m ℂ))) * EU := by
        rw [hKU]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hK]; simp only [Matrix.mul_assoc]

/-- Matrix step for the right action of the recast tensor product, under the range hypotheses on
    the embeddings. -/
theorem rc_right_step {m k ko uu dK dU d1 dU' : Type*} [Fintype m] [Fintype k] [Fintype ko]
    [Fintype uu] [Fintype dK] [Fintype dU] [Fintype d1] [Fintype dU'] [DecidableEq m]
    (AR : Matrix m (m × k) ℂ) (EK : Matrix (m × k) dK ℂ) (Um : Matrix k uu ℂ)
    (EU : Matrix (m × uu) dU ℂ) (ARo : Matrix m (m × ko) ℂ) (Eo1 : Matrix (m × ko) d1 ℂ)
    (T : Matrix ko k ℂ) (EoU : Matrix (m × uu) dU' ℂ) (PK : Matrix (m × k) (m × k) ℂ)
    (PU : Matrix (m × uu) (m × uu) ℂ) (Po1 : Matrix (m × ko) (m × ko) ℂ)
    (hK : EK * EKᴴ = PK) (hKU : PK * ((1 : Matrix m m ℂ) ⊗ₖ Um) = ((1 : Matrix m m ℂ) ⊗ₖ Um) * PU)
    (hU : PU * EU = EU) (h1 : Eo1 * Eo1ᴴ = Po1) (hU' : EoU * EoUᴴ = PU)
    (h1U : Po1 * ((1 : Matrix m m ℂ) ⊗ₖ (T * Um)) = ((1 : Matrix m m ℂ) ⊗ₖ (T * Um)) * PU)
    (hA : ARo * ((1 : Matrix m m ℂ) ⊗ₖ T) = AR) :
    ARo * Eo1 * (Eo1ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ (T * Um)) * EoU) * (EoUᴴ * EU) =
      AR * EK * (EKᴴ * ((1 : Matrix m m ℂ) ⊗ₖ Um) * EU) := by
  calc ARo * Eo1 * (Eo1ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ (T * Um)) * EoU) * (EoUᴴ * EU)
      = ARo * ((Eo1 * Eo1ᴴ) * ((1 : Matrix m m ℂ) ⊗ₖ (T * Um))) * ((EoU * EoUᴴ) * EU) := by
        simp only [Matrix.mul_assoc]
    _ = ARo * ((1 : Matrix m m ℂ) ⊗ₖ T) * ((1 : Matrix m m ℂ) ⊗ₖ Um) * (PU * (PU * EU)) := by
        rw [h1, h1U, hU', show (1 : Matrix m m ℂ) ⊗ₖ (T * Um) =
          ((1 : Matrix m m ℂ) ⊗ₖ T) * ((1 : Matrix m m ℂ) ⊗ₖ Um) by
            rw [← mul_kronecker_mul, Matrix.mul_one]]
        simp only [Matrix.mul_assoc]
    _ = AR * (((1 : Matrix m m ℂ) ⊗ₖ Um) * (PU * EU)) := by
        rw [hU, hA, Matrix.mul_assoc]; rw [hU]
    _ = AR * (PK * ((1 : Matrix m m ℂ) ⊗ₖ Um)) * EU := by
        rw [hKU]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hK]; simp only [Matrix.mul_assoc]

end Steps

/-- **The balanced products over the algebra and over the corner agree**, up to the change of
their chosen coordinates. -/
def recastTensor {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim) :
    recastObj Fo M hM ⊗ recastObj Fo N hN ≅ recastObj Fo (tensorObj M N) (tensor_supported hM hN) where
  hom := ⟨(bc M N).Eᴴ * ((bc (recastObj Fo M hM) (recastObj Fo N hN)).E :
      Matrix (M.bim.ι × N.bim.ι) _ ℂ), fun x => by
      have h := bim_compress_intertwine (E := (bc (recastObj Fo M hM) (recastObj Fo N hN)).E)
        (E' := (bc M N).E) (T := 1) (X := M.bim.left (Supported.pre x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (X' := M.bim.left (Supported.pre x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (bc _ _).range (bc M N).range (bc _ _).iso (bc M N).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, bal_eq hM hN])
        ((recastObj Fo M hM).bim.balancing_left_comm (recastObj Fo N hN).bim Fo.toSeparability x)
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h,
    fun b => by
      have h := bim_compress_intertwine (E := (bc (recastObj Fo M hM) (recastObj Fo N hN)).E)
        (E' := (bc M N).E) (T := 1)
        (X := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (Supported.pre (unop b))))
        (X' := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (Supported.pre (unop b))))
        (bc _ _).range (bc M N).range (bc _ _).iso (bc M N).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, bal_eq hM hN])
        ((recastObj Fo M hM).bim.balancing_right_comm (recastObj Fo N hN).bim Fo.toSeparability (unop b))
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h⟩
  inv := ⟨((bc (recastObj Fo M hM) (recastObj Fo N hN)).E : Matrix (M.bim.ι × N.bim.ι) _ ℂ)ᴴ *
      (bc M N).E, fun x => by
      have h := bim_compress_intertwine (E := (bc M N).E)
        (E' := (bc (recastObj Fo M hM) (recastObj Fo N hN)).E) (T := 1)
        (X := M.bim.left (Supported.pre x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (X' := M.bim.left (Supported.pre x) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
        (bc M N).range (bc _ _).range (bc M N).iso (bc _ _).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, bal_eq hM hN])
        (M.bim.balancing_left_comm N.bim F.toSeparability (Supported.pre x))
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h,
    fun b => by
      have h := bim_compress_intertwine (E := (bc M N).E)
        (E' := (bc (recastObj Fo M hM) (recastObj Fo N hN)).E) (T := 1)
        (X := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (Supported.pre (unop b))))
        (X' := (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op (Supported.pre (unop b))))
        (bc M N).range (bc _ _).range (bc M N).iso (bc _ _).iso
        (by rw [Matrix.mul_one, Matrix.one_mul, bal_eq hM hN])
        (M.bim.balancing_right_comm N.bim F.toSeparability (Supported.pre (unop b)))
        (by rw [Matrix.mul_one, Matrix.one_mul])
      simp only [Matrix.mul_one] at h
      exact h⟩
  hom_inv_id := BimHom.ext (rc_iso_step _ _ _ (bc M N).range
    ((bc _ _).range.trans (bal_eq hM hN).symm) (bc _ _).iso)
  inv_hom_id := BimHom.ext (rc_iso_step _ _ _ ((bc _ _).range.trans (bal_eq hM hN).symm)
    (bc M N).range (bc M N).iso)

/-- The recast tensorator is natural. -/
theorem recastTensor_natural {M N M' N' : BimCat F} (hM : Supported hp M.bim)
    (hN : Supported hp N.bim) (hM' : Supported hp M'.bim) (hN' : Supported hp N'.bim)
    (f : M ⟶ M') (g : N ⟶ N') :
    recastHom (Fo := Fo) (tensor_supported hM hN) (tensor_supported hM' hN') (tensorHom f g) =
      (recastTensor hM hN).inv ≫ (recastHom hM hM' f ⊗ₘ recastHom hN hN' g) ≫
        (recastTensor hM' hN').hom :=
  BimHom.ext (rc_nat_step (bc M' N').E
    ((bc (recastObj Fo M' hM') (recastObj Fo N' hN')).E : Matrix (M'.bim.ι × N'.bim.ι) _ ℂ)
    (mat f ⊗ₖ mat g)
    ((bc (recastObj Fo M hM) (recastObj Fo N hN)).E : Matrix (M.bim.ι × N.bim.ι) _ ℂ)
    (bc M N).E (M.bim.balancing N.bim F.toSeparability) (M'.bim.balancing N'.bim F.toSeparability)
    ((bc (recastObj Fo M' hM') (recastObj Fo N' hN')).range.trans (bal_eq hM' hN').symm)
    ((bc (recastObj Fo M hM) (recastObj Fo N hN)).range.trans (bal_eq hM hN).symm)
    (bc M' N').adj_balancing (bc M N).balancing_E).symm

/-- **The change of coordinates is compatible with the associators.** -/
theorem recastTensor_assoc {M N P : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim)
    (hP : Supported hp P.bim) :
    recastHom (Fo := Fo) (tensor_supported (tensor_supported hM hN) hP)
        (tensor_supported hM (tensor_supported hN hP)) (α_ M N P).hom =
      (recastTensor (tensor_supported hM hN) hP).inv ≫
        ((recastTensor hM hN).inv ▷ recastObj Fo P hP) ≫
        (α_ (recastObj Fo M hM) (recastObj Fo N hN) (recastObj Fo P hP)).hom ≫
        (recastObj Fo M hM ◁ (recastTensor hN hP).hom) ≫
        (recastTensor hM (tensor_supported hN hP)).hom := by
  apply BimHom.ext
  refine (rc_assoc_step (bc M (tensorObj N P)).E
    ((bc (recastObj Fo M hM) (recastObj Fo (tensorObj N P) (tensor_supported hN hP))).E :
      Matrix (M.bim.ι × (tensorObj N P).bim.ι) _ ℂ)
    ((bc (recastObj Fo M hM) (recastObj Fo N hN ⊗ recastObj Fo P hP)).E :
      Matrix (M.bim.ι × (recastObj Fo N hN ⊗ recastObj Fo P hP).bim.ι) _ ℂ)
    (bc N P).E
    ((bc (recastObj Fo N hN) (recastObj Fo P hP)).E : Matrix (N.bim.ι × P.bim.ι) _ ℂ)
    ((1 : Matrix (M.bim.ι × (N.bim.ι × P.bim.ι)) (M.bim.ι × (N.bim.ι × P.bim.ι)) ℂ).submatrix id
      (Equiv.prodAssoc M.bim.ι N.bim.ι P.bim.ι))
    ((bc (recastObj Fo M hM) (recastObj Fo N hN)).E : Matrix (M.bim.ι × N.bim.ι) _ ℂ)
    ((bc (recastObj Fo M hM ⊗ recastObj Fo N hN) (recastObj Fo P hP)).E :
      Matrix ((recastObj Fo M hM ⊗ recastObj Fo N hN).bim.ι × P.bim.ι) _ ℂ)
    (bc M N).E
    ((bc (recastObj Fo (tensorObj M N) (tensor_supported hM hN)) (recastObj Fo P hP)).E :
      Matrix ((tensorObj M N).bim.ι × P.bim.ι) _ ℂ)
    (bc (tensorObj M N) P).E
    (M.bim.balancing (tensorObj N P).bim F.toSeparability)
    ((recastObj Fo M hM).bim.balancing (recastObj Fo N hN ⊗ recastObj Fo P hP).bim
      Fo.toSeparability)
    ((recastObj Fo M hM ⊗ recastObj Fo N hN).bim.balancing (recastObj Fo P hP).bim
      Fo.toSeparability)
    ((tensorObj M N).bim.balancing P.bim F.toSeparability) _ _
    (bim_assoc_real_step (bc M N).E (bc (tensorObj M N) P).E (bc N P).E (bc M (tensorObj N P)).E)
    (bim_assoc_real_step (bc (recastObj Fo M hM) (recastObj Fo N hN)).E
      (bc (recastObj Fo M hM ⊗ recastObj Fo N hN) (recastObj Fo P hP)).E
      (bc (recastObj Fo N hN) (recastObj Fo P hP)).E
      (bc (recastObj Fo M hM) (recastObj Fo N hN ⊗ recastObj Fo P hP)).E)
    ((bc _ _).range.trans (bal_eq hM (tensor_supported hN hP)).symm)
    (bc M (tensorObj N P)).adj_balancing (bc _ _).range ?_ ?_ (bc _ _).range ?_
    ((bc _ _).range.trans (bal_eq (tensor_supported hM hN) hP).symm)
    (bc (tensorObj M N) P).balancing_E ?_).symm
  · rw [bal_eq (Fo := Fo) hM (tensor_supported hN hP)]
    exact RefBimodule.balancing_tensor_comm Fo.toSeparability (𝟙 (recastObj Fo M hM))
      (recastTensor (Fo := Fo) hN hP).hom
  · have h := (bc (recastObj Fo N hN) (recastObj Fo P hP)).range.trans (bal_eq hN hP).symm
    exact (congrArg (fun Q : Matrix (N.bim.ι × P.bim.ι) (N.bim.ι × P.bim.ι) ℂ => (bc N P).Eᴴ * Q)
      h).trans (bc N P).adj_balancing
  · rw [bal_eq (Fo := Fo) (tensor_supported hM hN) hP]
    exact RefBimodule.balancing_tensor_comm Fo.toSeparability (recastTensor (Fo := Fo) hM hN).inv
      (𝟙 (recastObj Fo P hP))
  · have h := (bc (recastObj Fo M hM) (recastObj Fo N hN)).range.trans (bal_eq hM hN).symm
    exact (congrArg (fun Q : Matrix (M.bim.ι × N.bim.ι) (M.bim.ι × N.bim.ι) ℂ => Q * (bc M N).E)
      h).trans (bc M N).balancing_E

section Coordinates

variable (Fo) (hp)

/-- **The change of coordinates of the regular bimodules**: the coordinates of `a` in the basis
of the algebra go to those of its compression in the basis of the corner. -/
def coordT : Matrix (Fin Fo.k) (Fin F.k) ℂ := Matrix.of fun j i => Fo.τ (Fo.b j * cornerLin hV (F.b i))

variable {Fo} {hp}

/-- The corner map is multiplicative. -/
theorem cornerLin_mul (a b : A) : cornerLin hV (a * b) = cornerLin hV a * cornerLin hV b :=
  Subtype.ext (map_mul (cornerHom hV) a b)

/-- The corner map commutes with the star. -/
theorem cornerLin_star (a : A) : cornerLin hV (star a) = star (cornerLin hV a) :=
  Subtype.ext (map_star (cornerHom hV) a)

/-- The corner map is additive. -/
theorem cornerLin_add (a b : A) : cornerLin hV (a + b) = cornerLin hV a + cornerLin hV b :=
  map_add (cornerLin hV) a b

/-- The corner map sends the support projection to one. -/
theorem cornerLin_pA : cornerLin hV (Supported.pA hp) = 1 := by
  apply Subtype.ext
  change Vᴴ * (V * Vᴴ) * V = 1
  rw [← Matrix.mul_assoc, hV.iso, Matrix.one_mul, hV.iso]

/-- The entry of the coordinate matrix of the corner map at `(j, i)` is the corner trace `τ' (b' j
    * corner (b i))`. -/
theorem coordT_apply (j : Fin Fo.k) (i : Fin F.k) :
    coordT Fo j i = Fo.τ (Fo.b j * cornerLin hV (F.b i)) := rfl

/-- The corner of a basis element expands in the corner basis through the coordinate matrix. -/
theorem sum_coordT_smul (i : Fin F.k) : ∑ j, coordT Fo j i • Fo.b j = cornerLin hV (F.b i) := Fo.expand _

include hV in
/-- The support projection is central. -/
theorem central_pA (a : A) : Supported.pA hp * a = a * Supported.pA hp :=
  Subtype.ext (hV.central a a.2)

/-- The trace of `a * pA` is the corner trace of the corner of `a`. -/
theorem tau_pA (a : A) : F.τ (a * Supported.pA hp) = Fo.τ (cornerLin hV a) := by
  have h := tau_corner hV F Fo hp (a * Supported.pA hp) (by
    change (a : Matrix X X ℂ) * (V * Vᴴ) * (V * Vᴴ) = (a : Matrix X X ℂ) * (V * Vᴴ)
    rw [Matrix.mul_assoc, show V * Vᴴ * (V * Vᴴ) = V * Vᴴ by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]])
  rw [h]
  change Fo.τ (cornerLin hV (a * Supported.pA hp)) = _
  rw [cornerLin_mul, cornerLin_pA, mul_one]

/-- `Tᴴ T` is left multiplication by the projection. -/
theorem coordT_adj_mul : (coordT Fo)ᴴ * coordT Fo = F.leftMat (Supported.pA hp) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coordT_apply]
  rw [Fo.parseval, ← cornerLin_star, F.sa, ← cornerLin_mul, ← tau_pA]
  change _ = F.τ (F.b i * (Supported.pA hp * F.b k))
  rw [central_pA (hV := hV), mul_assoc]

/-- The inclusion of the corner is multiplicative. -/
theorem cornerIncl_mul (x y : cornerAlg hV) :
    cornerIncl hV hp (x * y) = cornerIncl hV hp x * cornerIncl hV hp y := by
  apply Subtype.ext
  change V * ((x : Matrix (Fin r) (Fin r) ℂ) * (y : Matrix (Fin r) (Fin r) ℂ)) * Vᴴ =
    V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ * (V * (y : Matrix (Fin r) (Fin r) ℂ) * Vᴴ)
  calc V * ((x : Matrix (Fin r) (Fin r) ℂ) * (y : Matrix (Fin r) (Fin r) ℂ)) * Vᴴ =
        V * (x : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * V) * (y : Matrix (Fin r) (Fin r) ℂ) * Vᴴ := by
        rw [hV.iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The inclusion of the corner commutes with the star. -/
theorem cornerIncl_star (x : cornerAlg hV) : cornerIncl hV hp (star x) = star (cornerIncl hV hp x) := by
  apply Subtype.ext
  change V * star (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ = star (V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ)
  rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Included corner elements are fixed by the support projection. -/
theorem cornerIncl_pA (x : cornerAlg hV) : cornerIncl hV hp x * Supported.pA hp = cornerIncl hV hp x := by
  apply Subtype.ext
  change V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ * (V * Vᴴ) = V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ
  calc V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ * (V * Vᴴ) =
        V * (x : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV.iso, Matrix.mul_one]

/-- The trace of an included corner element is its corner trace. -/
theorem tau_cornerIncl (x : cornerAlg hV) : F.τ (cornerIncl hV hp x) = Fo.τ x := by
  rw [← cornerIncl_pA x, tau_pA, cornerLin_incl]

/-- The entry of the coordinate matrix of the corner map at `(j, i)` is `τ (b i * incl (b' j))`,
    through the inclusion of the corner. -/
theorem coordT_eq (j : Fin Fo.k) (i : Fin F.k) :
    coordT Fo j i = F.τ (F.b i * cornerIncl hV hp (Fo.b j)) := by
  rw [coordT_apply, ← cornerLin_incl hV hp (Fo.b j), ← cornerLin_mul, ← tau_pA (hp := hp), mul_assoc,
    ← central_pA (hV := hV) (hp := hp), ← mul_assoc, cornerIncl_pA, F.trace_comm,
    cornerLin_incl hV hp]

include hp in
/-- `T Tᴴ = 1`. -/
theorem coordT_mul_adj : coordT (F := F) Fo * (coordT Fo)ᴴ = (1 : Matrix (Fin Fo.k) (Fin Fo.k) ℂ) := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coordT_eq (hp := hp)]
  have h := F.parseval (cornerIncl hV hp (Fo.b j)) (cornerIncl hV hp (Fo.b j'))
  have e : ∑ i, F.τ (F.b i * cornerIncl hV hp (Fo.b j)) *
      star (F.τ (F.b i * cornerIncl hV hp (Fo.b j'))) =
      star (∑ i, star (F.τ (F.b i * cornerIncl hV hp (Fo.b j))) *
        F.τ (F.b i * cornerIncl hV hp (Fo.b j'))) := by
    simp only [star_sum, star_mul', star_star]
  rw [e, h, ← F.trace_star, star_mul, star_star, ← cornerIncl_star, Fo.sa, ← cornerIncl_mul,
    tau_cornerIncl, Fo.orthonormal, Matrix.one_apply]
  simp only [eq_comm]

/-- The corner trace pairing of `y` with the corner of `x`, expanded in the basis. -/
theorem sum_coordT_tau (y : cornerAlg hV) (x : A) :
    ∑ i, Fo.τ (y * cornerLin hV (F.b i)) * F.τ (F.b i * x) = Fo.τ (y * cornerLin hV x) := by
  conv_rhs => rw [← F.expand x]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The change of coordinates intertwines left multiplications.** -/
theorem coordT_leftMat (a : A) :
    coordT Fo * F.leftMat a = Fo.leftMat (cornerLin hV a) * coordT Fo := by
  ext j k
  simp only [Matrix.mul_apply, coordT_apply]
  change ∑ i, Fo.τ (Fo.b j * cornerLin hV (F.b i)) * F.τ (F.b i * (a * F.b k)) =
    ∑ l, Fo.τ (Fo.b j * (cornerLin hV a * Fo.b l)) * Fo.τ (Fo.b l * cornerLin hV (F.b k))
  rw [sum_coordT_tau]
  simp only [← mul_assoc]
  rw [Fo.sum_tau_tau, cornerLin_mul, mul_assoc]

/-- **The change of coordinates intertwines right multiplications.** -/
theorem coordT_rightMat (a : A) :
    coordT Fo * F.rightMat (op a) = Fo.rightMat (op (cornerLin hV a)) * coordT Fo := by
  ext j k
  simp only [Matrix.mul_apply, coordT_apply]
  change ∑ i, Fo.τ (Fo.b j * cornerLin hV (F.b i)) * F.τ (F.b i * (F.b k * a)) =
    ∑ l, Fo.τ (Fo.b j * (Fo.b l * cornerLin hV a)) * Fo.τ (Fo.b l * cornerLin hV (F.b k))
  rw [sum_coordT_tau]
  have e : ∀ l, Fo.τ (Fo.b j * (Fo.b l * cornerLin hV a)) = Fo.τ ((cornerLin hV a * Fo.b j) * Fo.b l) := by
    intro l
    rw [← mul_assoc, Fo.trace_comm, mul_assoc]
  simp only [e]
  rw [Fo.sum_tau_tau, cornerLin_mul, ← mul_assoc, Fo.trace_comm, mul_assoc]

/-- **The left actions agree through the change of coordinates.** -/
theorem actL_coordT {M : BimCat F} (hM : Supported hp M.bim) :
    actL (recastObj Fo M hM) * (coordT Fo ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) = actL M := by
  have key : ∀ i, M.bim.left (F.b i) =
      ∑ j, coordT Fo j i • (recastObj Fo M hM).bim.left (Fo.b j) := by
    intro i
    rw [← Supported.cornerLeft_mk hM (F.b i)]
    change Supported.cornerLeft hM (cornerLin hV (F.b i)) = _
    rw [← sum_coordT_smul (Fo := Fo) i, map_sum]
    simp only [map_smul]
  ext m ⟨i, q⟩
  simp only [actL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [key, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The right actions agree through the change of coordinates.** -/
theorem actR_coordT {M : BimCat F} (hM : Supported hp M.bim) :
    actR (recastObj Fo M hM) * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ coordT Fo) = actR M := by
  have key : ∀ i, M.bim.right (op (F.b i)) =
      ∑ j, coordT Fo j i • (recastObj Fo M hM).bim.right (op (Fo.b j)) := by
    intro i
    rw [← Supported.cornerRight_mk hM (F.b i)]
    change Supported.cornerRight hM (op (cornerLin hV (F.b i))) = _
    rw [← sum_coordT_smul (Fo := Fo) i, Finset.op_sum, map_sum]
    simp only [op_smul, map_smul]
  ext m ⟨q, i⟩
  simp only [actR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type_right,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [key, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The corner map is a left inverse of the inclusion of the corner. -/
theorem cornerLin_pre (x : cornerAlg hV) : cornerLin hV (Supported.pre x) = x :=
  Subtype.ext (Supported.pre_spec x)

variable {U : BimCat F} (hU : Supported hp U.bim) (u : U ⟶ unitObj F)

/-- The comparison of a supported unit range with the regular bimodule of the corner. -/
def recastUnitInv : recastObj Fo U hU ⟶ unitObj Fo :=
  ⟨coordT Fo * mat u, fun x => by
      change coordT Fo * mat u * U.bim.left (Supported.pre x) = Fo.leftMat x * (coordT Fo * mat u)
      rw [Matrix.mul_assoc, u.left_comm, ← Matrix.mul_assoc]
      change coordT Fo * F.leftMat (Supported.pre x) * mat u = _
      rw [coordT_leftMat, cornerLin_pre, Matrix.mul_assoc],
    fun b => by
      change coordT Fo * mat u * U.bim.right (op (Supported.pre (unop b))) =
        Fo.rightMat b * (coordT Fo * mat u)
      rw [Matrix.mul_assoc, u.right_comm, ← Matrix.mul_assoc]
      change coordT Fo * F.rightMat (op (Supported.pre (unop b))) * mat u = _
      rw [coordT_rightMat, cornerLin_pre, op_unop, Matrix.mul_assoc]⟩

/-- **The regular bimodule of the corner is the recast unit range**, for an isometry `u` of the
range onto the multiples of the projection. -/
def recastUnit (hu1 : (mat u)ᴴ * mat u = 1) (hu2 : mat u * (mat u)ᴴ = F.leftMat (Supported.pA hp)) :
    𝟙_ (BimCat Fo) ≅ recastObj Fo U hU where
  hom := adj (recastUnitInv hU u)
  inv := recastUnitInv hU u
  hom_inv_id := BimHom.ext (by
    change coordT Fo * mat u * (coordT Fo * mat u)ᴴ = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat u), hu2,
      ← coordT_adj_mul (Fo := Fo), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      coordT_mul_adj (hp := hp), Matrix.one_mul, coordT_mul_adj (hp := hp)])
  inv_hom_id := BimHom.ext (by
    change (coordT Fo * mat u)ᴴ * (coordT Fo * mat u) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (coordT Fo)ᴴ, coordT_adj_mul (hp := hp),
      ← hu2]
    calc (mat u)ᴴ * (mat u * (mat u)ᴴ * mat u) = ((mat u)ᴴ * mat u) * ((mat u)ᴴ * mat u) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu1, Matrix.one_mul])

/-- **The left unitor through the change of reference.** -/
theorem recast_leftUnitor (hu1 : (mat u)ᴴ * mat u = 1)
    (hu2 : mat u * (mat u)ᴴ = F.leftMat (Supported.pA hp)) {M : BimCat F} (hM : Supported hp M.bim) :
    recastHom (Fo := Fo) (tensor_supported hU hM) hM ((u ▷ M) ≫ (λ_ M).hom) =
      (recastTensor hU hM).inv ≫ ((recastUnit hU u hu1 hu2).inv ▷ recastObj Fo M hM) ≫
        (λ_ (recastObj Fo M hM)).hom := by
  apply BimHom.ext
  refine (rc_left_step (actL M) (bc (unitObj F) M).E (mat u) (bc U M).E (actL (recastObj Fo M hM))
    (bc (unitObj Fo) (recastObj Fo M hM)).E (coordT Fo)
    ((bc (recastObj Fo U hU) (recastObj Fo M hM)).E : Matrix (U.bim.ι × M.bim.ι) _ ℂ)
    ((unitObj F).bim.balancing M.bim F.toSeparability) (U.bim.balancing M.bim F.toSeparability)
    ((unitObj Fo).bim.balancing (recastObj Fo M hM).bim Fo.toSeparability)
    (bc (unitObj F) M).range ?_ (bc U M).balancing_E (bc _ _).range
    ((bc (recastObj Fo U hU) (recastObj Fo M hM)).range.trans (bal_eq hU hM).symm) ?_
    (actL_coordT hM)).symm
  · exact RefBimodule.balancing_tensor_comm F.toSeparability u (𝟙 M)
  · rw [bal_eq (Fo := Fo) hU hM]
    exact RefBimodule.balancing_tensor_comm Fo.toSeparability (recastUnitInv (Fo := Fo) hU u)
      (𝟙 (recastObj Fo M hM))

/-- **The right unitor through the change of reference.** -/
theorem recast_rightUnitor (hu1 : (mat u)ᴴ * mat u = 1)
    (hu2 : mat u * (mat u)ᴴ = F.leftMat (Supported.pA hp)) {M : BimCat F} (hM : Supported hp M.bim) :
    recastHom (Fo := Fo) (tensor_supported hM hU) hM ((M ◁ u) ≫ (ρ_ M).hom) =
      (recastTensor hM hU).inv ≫ (recastObj Fo M hM ◁ (recastUnit hU u hu1 hu2).inv) ≫
        (ρ_ (recastObj Fo M hM)).hom := by
  apply BimHom.ext
  refine (rc_right_step (actR M) (bc M (unitObj F)).E (mat u) (bc M U).E (actR (recastObj Fo M hM))
    (bc (recastObj Fo M hM) (unitObj Fo)).E (coordT Fo)
    ((bc (recastObj Fo M hM) (recastObj Fo U hU)).E : Matrix (M.bim.ι × U.bim.ι) _ ℂ)
    (M.bim.balancing (unitObj F).bim F.toSeparability) (M.bim.balancing U.bim F.toSeparability)
    ((recastObj Fo M hM).bim.balancing (unitObj Fo).bim Fo.toSeparability)
    (bc M (unitObj F)).range ?_ (bc M U).balancing_E (bc _ _).range
    ((bc (recastObj Fo M hM) (recastObj Fo U hU)).range.trans (bal_eq hM hU).symm) ?_
    (actR_coordT hM)).symm
  · exact RefBimodule.balancing_tensor_comm F.toSeparability (𝟙 M) u
  · rw [bal_eq (Fo := Fo) hM hU]
    exact RefBimodule.balancing_tensor_comm Fo.toSeparability (𝟙 (recastObj Fo M hM))
      (recastUnitInv (Fo := Fo) hU u)

end Coordinates

end BimCat

end SymPlGH.Evaluation.Odd.Chains

module

public import SymPlGH.Evaluation.Ordinary.ClassCodeRays

@[expose] public section

attribute [local simp] Function.swap

/-!
# The finite type of the diagonal lemma for the code on an ordinary sheet

Lemma 13.1: the four positive-power conditions of
`DiagonalFiniteType` for the self-passage `R = (U* ⊗ U*) c_(C,C) (U ⊗ U)` of the code in its
basis of points. Each of the four point matrices `M` is carried by the code basis `U` to a physical
matrix `N = V M V*` (`V = U` or `U ⊗ U`) which is a scalar times the read of one diagram of the
code alphabet (`Phys`); `M^k = V* N^k V`, and `N^k` is a scalar times the read of the iterated
diagram, so finite raw type of the code alphabet gives finitely many rays of the powers of `M`.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Phys

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- A scalar times the read of one diagram of the code alphabet. -/
def Phys (X Y : Word Unit) (M : Mat (codeAlphabet D PK).dim X Y) : Prop :=
  ∃ (c : ℂ) (d : Diagram (codeAlphabet D PK).Gen X Y), M = c • (codeAlphabet D PK).read' d

variable {D PK}

/-- The reading of every diagram of the code alphabet is physical. -/
theorem Phys.read {X Y : Word Unit} (d : Diagram (codeAlphabet D PK).Gen X Y) :
    Phys D PK X Y ((codeAlphabet D PK).read' d) :=
  ⟨1, d, (one_smul _ _).symm⟩

/-- Physical maps are closed under composition. -/
theorem Phys.mul {X Y Z : Word Unit} {A B} (hA : Phys D PK X Y A) (hB : Phys D PK Y Z B) :
    Phys D PK X Z (B * A) := by
  obtain ⟨a, dA, rfl⟩ := hA
  obtain ⟨b, dB, rfl⟩ := hB
  exact ⟨b * a, .comp dA dB, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl⟩

/-- Physical maps are closed under Kronecker products. -/
theorem Phys.kron {X Y Z W : Word Unit} {A B} (hA : Phys D PK X Y A) (hB : Phys D PK Z W B) :
    Phys D PK (.tensor X Z) (.tensor Y W) (A ⊗ₖ B) := by
  obtain ⟨a, dA, rfl⟩ := hA
  obtain ⟨b, dB, rfl⟩ := hB
  exact ⟨a * b, .tensor dA dB, by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]; rfl⟩

/-- Physical maps are closed under adjoints. -/
theorem Phys.adjoint {X Y : Word Unit} {A} (hA : Phys D PK X Y A) : Phys D PK Y X Aᴴ := by
  obtain ⟨a, dA, rfl⟩ := hA
  exact ⟨star a, .adjoint dA, by rw [Matrix.conjTranspose_smul]; rfl⟩

/-- Physical maps are closed under scalar multiples. -/
theorem Phys.smul {X Y : Word Unit} {A} (r : ℂ) (hA : Phys D PK X Y A) : Phys D PK X Y (r • A) := by
  obtain ⟨a, dA, rfl⟩ := hA
  exact ⟨r * a, dA, by rw [smul_smul]⟩

/-- Identities are physical. -/
theorem Phys.one (X : Word Unit) : Phys D PK X X 1 := Phys.read (.id X)

/-- Being physical is invariant under equality of maps. -/
theorem Phys.of_eq {X Y : Word Unit} {M M' : Mat (codeAlphabet D PK).dim X Y} (h : M = M')
    (hM' : Phys D PK X Y M') : Phys D PK X Y M := h ▸ hM'

end Phys

section Rays

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- **Finite raw type of the code alphabet** from a placement of `P_K`. -/
theorem code_finiteRawType_of_library (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hPK : Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (X := pair) (Y := pair) PK)))
    (finite : ∀ m, (projectiveRay ℂ '' Lib.values m).Finite) (X Y : Word Unit) :
    (projectiveRay ℂ '' Set.range
      (fun d : Diagram (codeAlphabet D PK).Gen X Y => (codeAlphabet D PK).read' d)).Finite := by
  refine SymPlGH.finite_projectiveRay_of_injective_linear_image ℂ (flatTensor n X Y)
    (flatTensor_injective n X Y) _ ((finite (wlen X + wlen Y)).subset ?_)
  rintro r ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨P⟩ := exists_placed_read_code D PK hn hstar hunit hwire hcopy hfour hPK d
  refine ⟨ordinaryRectangularTensor P.table, P.actual, ?_⟩
  have hread : P.table = P.scale • rectOf n ((codeAlphabet D PK).read' d) := by
    rw [← P.read]
    ext y x
    rfl
  rw [hread]
  change projectiveRay ℂ (P.scale • flatTensor n X Y ((codeAlphabet D PK).read' d)) = _
  rw [SymPlGH.projectiveRay_smul_nonzero ℂ P.scale P.nonzero]

/-- The iterate of an endo-diagram. -/
def iterDiagram {W : Word Unit} (d : Diagram (codeAlphabet D PK).Gen W W) :
    ℕ → Diagram (codeAlphabet D PK).Gen W W
  | 0 => d
  | k + 1 => .comp (iterDiagram d k) d

/-- The reading of the iterate `iterDiagram D PK d k` is the `(k + 1)`th power of the reading of
    `d`. -/
theorem read_iterDiagram {W : Word Unit} (d : Diagram (codeAlphabet D PK).Gen W W) (k : ℕ) :
    (codeAlphabet D PK).read' (iterDiagram D PK d k) = ((codeAlphabet D PK).read' d) ^ (k + 1) := by
  induction k with
  | zero => simp [iterDiagram]
  | succ k ih =>
    show (codeAlphabet D PK).read' d * (codeAlphabet D PK).read' (iterDiagram D PK d k) = _
    rw [ih, pow_succ' _ (k + 1)]

/-- **Finite power rays through the code basis**: a matrix carried by an isometry to a physical
endomorphism has finitely many rays of positive powers. -/
theorem finitePowerRays_of_phys {W : Word Unit} {ι : Type} [Fintype ι] [DecidableEq ι]
    (raw : (projectiveRay ℂ '' Set.range
      (fun d : Diagram (codeAlphabet D PK).Gen W W => (codeAlphabet D PK).read' d)).Finite)
    (Vm : Matrix (Index (codeAlphabet D PK).dim W) ι ℂ) (iso : Vmᴴ * Vm = 1) (M : Matrix ι ι ℂ)
    (N : Mat (codeAlphabet D PK).dim W W) (hN : Phys D PK W W N) (carry : N = Vm * M * Vmᴴ) :
    FinitePowerRays M := by
  obtain ⟨c, d, hd⟩ := hN
  have powN : ∀ k : ℕ, N ^ (k + 1) = Vm * M ^ (k + 1) * Vmᴴ := by
    intro k
    induction k with
    | zero => simpa using carry
    | succ k ih =>
      rw [pow_succ, ih, carry]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vmᴴ Vm, iso, Matrix.one_mul, ← Matrix.mul_assoc (M ^ (k + 1)) M,
        ← pow_succ]
  have powM : ∀ k : ℕ, M ^ (k + 1) = Vmᴴ * N ^ (k + 1) * Vm := by
    intro k
    rw [powN]
    simp only [Matrix.mul_assoc]
    rw [iso, Matrix.mul_one, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  let Ψ : Mat (codeAlphabet D PK).dim W W →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun Y => Vmᴴ * Y * Vm
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  unfold FinitePowerRays
  refine (((raw.image (fun r => r.map Ψ)).union (Set.finite_singleton ⊥))).subset ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  have e : M ^ (k + 1) = c ^ (k + 1) • Ψ ((codeAlphabet D PK).read' (iterDiagram D PK d k)) := by
    rw [powM, hd, smul_pow, read_iterDiagram]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul, Matrix.mul_smul]
  by_cases hc : c = 0
  · right
    rw [e, hc, zero_pow (Nat.succ_ne_zero k), zero_smul]
    simp [projectiveRay]
  · left
    refine ⟨projectiveRay ℂ ((codeAlphabet D PK).read' (iterDiagram D PK d k)),
      ⟨_, ⟨iterDiagram D PK d k, rfl⟩, rfl⟩, ?_⟩
    rw [e, SymPlGH.projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hc)]
    simp only [projectiveRay]
    rw [Submodule.map_span, Set.image_singleton]

end Rays

section Blocks

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- The code projection on the pair word is physical. -/
theorem phys_code : Phys D PK pair pair PK := Phys.read (.gen (Sum.inr CodeGen.code))

/-- The four-cycle is physical. -/
theorem phys_four : Phys D PK pair pair (fourCycle D) := Phys.read (.gen (Sum.inl StructuralGen.four))

/-- The associator is physical. -/
theorem phys_ofEquiv_assoc (X Y Z : Word Unit) :
    Phys D PK (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
      (ofEquiv (Equiv.prodAssoc (Index (codeAlphabet D PK).dim X) (Index (codeAlphabet D PK).dim Y)
        (Index (codeAlphabet D PK).dim Z))) :=
  Phys.read (.assoc X Y Z)

/-- The inverse associator is physical. -/
theorem phys_ofEquiv_assoc_symm (X Y Z : Word Unit) :
    Phys D PK (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)
      (ofEquiv (Equiv.prodAssoc (Index (codeAlphabet D PK).dim X) (Index (codeAlphabet D PK).dim Y)
        (Index (codeAlphabet D PK).dim Z)).symm) := by
  have := (phys_ofEquiv_assoc (D := D) (PK := PK) X Y Z).adjoint
  rwa [ofEquiv_adj] at this

/-- The left unitor is physical. -/
theorem phys_unitL (X : Word Unit) :
    Phys D PK (.tensor .empty X) X (ofEquiv (Equiv.uniqueProd (Index (codeAlphabet D PK).dim X) Unit)) :=
  Phys.read (.unitL X)

/-- The inverse left unitor is physical. -/
theorem phys_unitL_symm (X : Word Unit) :
    Phys D PK X (.tensor .empty X)
      (ofEquiv (Equiv.uniqueProd (Index (codeAlphabet D PK).dim X) Unit).symm) := by
  have := (phys_unitL (D := D) (PK := PK) X).adjoint
  rwa [ofEquiv_adj] at this

/-- The right unitor is physical. -/
theorem phys_unitR (X : Word Unit) :
    Phys D PK (.tensor X .empty) X (ofEquiv (Equiv.prodUnique (Index (codeAlphabet D PK).dim X) Unit)) :=
  Phys.read (.unitR X)

/-- The coevaluation of the pair is physical. -/
theorem phys_coev : Phys D PK .empty pair (coevM (Equiv.refl (Fin n))) :=
  Phys.of_eq (coev_eq (n := n)) ((Phys.read (.gen (Sum.inl StructuralGen.unit))).mul
    (Phys.read (X := strand) (Y := pair) (.gen (Sum.inl StructuralGen.copy))))

/-- The evaluation of the pair is physical. -/
theorem phys_ev : Phys D PK pair .empty (evM (Equiv.refl (Fin n))) :=
  Phys.of_eq ((ev_eq (n := n)).trans (by rw [← Matrix.conjTranspose_mul, ← coev_eq]; rfl))
    (phys_coev (D := D) (PK := PK)).adjoint

/-- The matrix product on the pair is physical. -/
theorem phys_matProd : Phys D PK (.tensor pair pair) pair
    (matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) := by
  have a1 := phys_ofEquiv_assoc (D := D) (PK := PK) strand strand pair
  have a2 := (Phys.one (D := D) (PK := PK) strand).kron
    (phys_ofEquiv_assoc_symm (D := D) (PK := PK) strand strand strand)
  have a3 := (Phys.one (D := D) (PK := PK) strand).kron
    ((phys_ev (D := D) (PK := PK)).kron (Phys.one (D := D) (PK := PK) strand))
  have a4 := (Phys.one (D := D) (PK := PK) strand).kron (phys_unitL (D := D) (PK := PK) strand)
  refine Phys.of_eq (matProd_eq.trans ?_) (((a1.mul a2).mul a3).mul a4)
  simp only [Matrix.mul_assoc]
  rfl

/-- The crossing of the strand past the pair is physical. -/
theorem phys_strandCross : Phys D PK (.tensor strand pair) (.tensor pair strand) (strandCross D PK) := by
  have r12 : Phys D PK (.tensor strand pair) (.tensor strand pair) (rail12 (fourCycle D)) :=
    Phys.of_eq (read_cRail12 D PK (cFour D PK)).symm (Phys.read (cRail12 D PK (cFour D PK)))
  have r23 := (Phys.one (D := D) (PK := PK) strand).kron (phys_four (D := D) (PK := PK))
  refine Phys.of_eq ((strandCross_eq D PK).trans ?_)
    ((r12.mul r23).mul (phys_ofEquiv_assoc_symm (D := D) (PK := PK) strand strand strand))
  rw [rail23_eq, Matrix.mul_assoc]
  rfl

/-- The crossing of the pair past itself is physical. -/
theorem phys_selfCross : Phys D PK (.tensor pair pair) (.tensor pair pair) (selfCross D PK) := by
  have s1 := phys_ofEquiv_assoc (D := D) (PK := PK) strand strand pair
  have s2 := (Phys.one (D := D) (PK := PK) strand).kron (phys_strandCross (D := D) (PK := PK))
  have s3 := phys_ofEquiv_assoc_symm (D := D) (PK := PK) strand pair strand
  have s4 := (phys_strandCross (D := D) (PK := PK)).kron (Phys.one (D := D) (PK := PK) strand)
  have s5 := phys_ofEquiv_assoc (D := D) (PK := PK) pair strand strand
  refine Phys.of_eq ((selfCross_left D PK).trans ?_) ((((s1.mul s2).mul s3).mul s4).mul s5)
  simp only [Matrix.mul_assoc]
  rfl

end Blocks

section Bend

variable {P : Type} [Fintype P] [DecidableEq P]

/-- Bending the second leg of a state on `P ⊗ P` by a costate: `B(p, r) = Σ_q v(p, q) T(q, r)`. -/
def bendMat (v : Matrix (P × P) Unit ℂ) (T : Matrix Unit (P × P) ℂ) : Matrix P P ℂ :=
  fun p r => ∑ q, v (p, q) () * T () (q, r)

/-- The bending of a vector by a covector as a product with the unit reindexings. -/
theorem bendMat_eq (v : Matrix (P × P) Unit ℂ) (T : Matrix Unit (P × P) ℂ) :
    bendMat v T = ofEquiv (Equiv.prodUnique P Unit) * ((1 : Matrix P P ℂ) ⊗ₖ T) *
      ofEquiv (Equiv.prodAssoc P P P) * (v ⊗ₖ (1 : Matrix P P ℂ)) *
      ofEquiv (Equiv.uniqueProd P Unit).symm := by
  ext p r
  simp only [Matrix.mul_assoc, ofEquiv_mul_apply, one_kron_mul_apply, kron_one_mul_apply',
    mul_ofEquiv_apply', Equiv.prodUnique_symm_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
    Equiv.uniqueProd_apply, bendMat, Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Equiv.uniqueProd_symm_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm]

end Bend

section Code

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- The trace pairing `vec X ⊗ vec Y ↦ Tr(X Y)` of the pair: the cap after the matrix product. -/
def trPair : Matrix Unit ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  evM (Equiv.refl (Fin n)) * (matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ)

/-- The pair trace pairs `(x, y)` with `(y, x)`. -/
theorem trPair_apply (q r : Fin n × Fin n) :
    trPair () (q, r) = if q.2 = r.1 ∧ r.2 = q.1 then 1 else 0 := by
  simp only [trPair, Matrix.mul_apply]
  rw [Fintype.sum_eq_single (q.1, q.1)]
  · simp only [evM, matProd, Matrix.of_apply, Equiv.refl_apply]
    by_cases h : q.2 = r.1 ∧ r.2 = q.1
    · simp [h]
    · simp only [true_and, ite_true, one_mul]
  · rintro ⟨x, y⟩ hz
    simp only [evM, matProd, Matrix.of_apply, Equiv.refl_apply]
    by_cases h1 : x = y
    · by_cases h2 : x = q.1
      · exact absurd (by rw [h1.symm, h2]) hz
      · simp [h2]
    · simp [h1]

/-- Summing against the pair trace contracts `(x, y)` with `(y, x)`. -/
theorem trPair_sum (f g : Fin n × Fin n → ℂ) :
    ∑ q, ∑ r, f q * trPair () (q, r) * g r = ∑ x, ∑ y, f (x, y) * g (y, x) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single (y, x)]
  · rw [trPair_apply]
    simp
  · intro r hr
    rw [trPair_apply]
    have : ¬ ((x, y).2 = r.1 ∧ r.2 = (x, y).1) := by
      rintro ⟨h1, h2⟩
      exact hr (Prod.ext h1.symm h2)
    simp [this]

/-- The trace pairing is the identity on the code basis. -/
theorem trPair_codeIso (i j : C.A) :
    ∑ q, ∑ r, codeIso C q i * trPair () (q, r) * codeIso C r j = if i = j then 1 else 0 := by
  have hd := sqrt_d_ne_zero C
  have hsq := sqrt_d_sq C
  rw [trPair_sum (fun q => codeIso C q i) (fun r => codeIso C r j)]
  have e : ∑ x, ∑ y, codeIso C (x, y) i * codeIso C (y, x) j =
      (C.P i * C.P j).trace / ((Real.sqrt C.d : ℂ) * (Real.sqrt C.d : ℂ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_div, codeIso]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    field_simp
  rw [e, hsq, C.atom_mul]
  by_cases h : i = j
  · subst h
    simp only [ite_true, C.rank]
    exact div_self (by exact_mod_cast C.d_pos.ne')
  · simp only [h, ite_false, Matrix.trace_zero, zero_div]

/-- The comultiplied unit of the code, `(U ⊗ U) Ω`. -/
def omegaK : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) Unit ℂ :=
  (basisMul (codeIso C))ᴴ * basisUnit (codeIso C)

/-- `(U ⊗ U) R Ω` in physical terms. -/
def vC : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) Unit ℂ :=
  (codePK C ⊗ₖ codePK C) * selfCross D (codePK C) * omegaK C

/-- The all-ones column on the points. -/
def onesCol : Matrix C.A Unit ℂ := Matrix.of fun _ _ => 1

/-- The code vector `vC` through the code isometries and the self-passage. -/
theorem vC_eq : vC D C =
    (codeIso C ⊗ₖ codeIso C) * (codeSelfR D C * (copyMatrix C.A * onesCol C)) := by
  have iso := codeIso_isometry C
  have hk : codePK C ⊗ₖ codePK C = (codeIso C ⊗ₖ codeIso C) * ((codeIso C)ᴴ ⊗ₖ (codeIso C)ᴴ) := by
    rw [codePK, Matrix.mul_kronecker_mul]
  have hb : (basisMul (codeIso C))ᴴ = (codeIso C ⊗ₖ codeIso C) * copyMatrix C.A * (codeIso C)ᴴ := by
    simp only [basisMul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  unfold vC omegaK codeSelfR onesCol
  rw [hk, hb, basisUnit]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (codeIso C)ᴴ (codeIso C), iso, Matrix.one_mul]

/-- The reshaping of a state on `P ⊗ P` as a matrix. -/
def reshape {P : Type} (v : Matrix (P × P) Unit ℂ) : Matrix P P ℂ := fun p q => v (p, q) ()

/-- The costate of the trace pairing as a matrix. -/
def trPairMat : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := fun q r => trPair () (q, r)

/-- The bending matrix as a product. -/
theorem bendMat_eq_mul {P : Type} [Fintype P] [DecidableEq P] (v : Matrix (P × P) Unit ℂ)
    (T : Matrix Unit (P × P) ℂ) : bendMat v T = reshape v * Matrix.of (fun q r => T () (q, r)) := by
  ext p r
  rfl

/-- The transposed code isometry against the pair trace. -/
theorem trMat_codeIso : Matrix.transpose (codeIso C) * trPairMat (n := n) * codeIso C = 1 := by
  ext i j
  rw [Matrix.one_apply, ← trPair_codeIso C i j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, trPairMat, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Reshaping `vC` gives the code isometry conjugate of the omega matrix of the self-passage. -/
theorem reshape_vC :
    reshape (vC D C) = codeIso C * omegaMatrix (codeSelfR D C) * Matrix.transpose (codeIso C) := by
  rw [vC_eq]
  ext p q
  simp only [reshape, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, omegaMatrix, omega, Matrix.mulVec, dotProduct, eta, onesCol,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Code

section Carry

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

local notation "U" => codeIso C
local notation "PKc" => codePK C

/-- The physical matrix of the point matrix `C` of the diagonal lemma: the trace pairing bends
`(U ⊗ U) R Ω`, restricted to the code. -/
def physC : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := bendMat (vC D C) trPair * PKc

/-- The physical map `physC` is the code isometry conjugate of the omega matrix. -/
theorem physC_eq : physC D C = U * omegaMatrix (codeSelfR D C) * Uᴴ := by
  have iso := codeIso_isometry C
  rw [physC, bendMat_eq_mul, reshape_vC, codePK]
  have t := trMat_codeIso C
  calc U * omegaMatrix (codeSelfR D C) * Matrix.transpose U *
        Matrix.of (fun q r => trPair () (q, r)) * (U * Uᴴ)
      = U * omegaMatrix (codeSelfR D C) *
          (Matrix.transpose U * trPairMat (n := n) * U) * Uᴴ := by
        simp only [Matrix.mul_assoc]; rfl
    _ = _ := by rw [t, Matrix.mul_one]

/-- The pair trace is physical. -/
theorem phys_trPair : Phys D PKc (.tensor pair pair) .empty (trPair (n := n)) :=
  (phys_matProd (D := D) (PK := PKc)).mul (phys_ev (D := D) (PK := PKc))

/-- The basis multiplication is physical. -/
theorem phys_basisMul : Phys D PKc (.tensor pair pair) pair (basisMul U) :=
  Phys.of_eq (basisMul_eq C) (Phys.smul _ (((phys_code (D := D) (PK := PKc)).kron
    (phys_code (D := D) (PK := PKc))).mul (phys_matProd (D := D) (PK := PKc))))

/-- The basis unit is physical. -/
theorem phys_basisUnit : Phys D PKc .empty pair (basisUnit U) :=
  Phys.of_eq (basisUnit_eq C) (Phys.smul _ (phys_coev (D := D) (PK := PKc)))

/-- The code vector `vC` is physical. -/
theorem phys_vC : Phys D PKc .empty (.tensor pair pair) (vC D C) := by
  have hO : Phys D PKc .empty (.tensor pair pair) (omegaK C) :=
    (phys_basisUnit D C).mul (phys_basisMul D C).adjoint
  exact Phys.of_eq (by simp only [vC, Matrix.mul_assoc]; rfl) ((hO.mul (phys_selfCross (D := D) (PK := PKc))).mul
    ((phys_code (D := D) (PK := PKc)).kron (phys_code (D := D) (PK := PKc))))

/-- The map `physC` is physical. -/
theorem phys_physC : Phys D PKc pair pair (physC D C) := by
  have hb : Phys D PKc pair pair (bendMat (vC D C) trPair) := by
    refine Phys.of_eq (bendMat_eq _ _) ?_
    have b1 := phys_unitL_symm (D := D) (PK := PKc) pair
    have b2 := (phys_vC D C).kron (Phys.one (D := D) (PK := PKc) pair)
    have b3 := phys_ofEquiv_assoc (D := D) (PK := PKc) pair pair pair
    have b4 := (Phys.one (D := D) (PK := PKc) pair).kron (phys_trPair D C)
    have b5 := phys_unitR (D := D) (PK := PKc) pair
    exact Phys.of_eq (by simp only [Matrix.mul_assoc]; rfl) ((((b1.mul b2).mul b3).mul b4).mul b5)
  exact (phys_code (D := D) (PK := PKc)).mul hb

end Carry

section CarryAlg

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Conjugation by an isometry `V` is multiplicative. -/
theorem carry_mul {V : Matrix α β ℂ} (iso : Vᴴ * V = 1) {A B : Matrix β β ℂ} {A' B' : Matrix α α ℂ}
    (hA : A' = V * A * Vᴴ) (hB : B' = V * B * Vᴴ) : A' * B' = V * (A * B) * Vᴴ := by
  rw [hA, hB]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, iso, Matrix.one_mul]

/-- Conjugation by `V` commutes with adjoints. -/
theorem carry_adj {V : Matrix α β ℂ} {A : Matrix β β ℂ} {A' : Matrix α α ℂ}
    (hA : A' = V * A * Vᴴ) : A'ᴴ = V * Aᴴ * Vᴴ := by
  rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Conjugation by `V ⊗ₖ W` is the Kronecker product of the conjugations. -/
theorem carry_kron {V : Matrix α β ℂ} {W : Matrix γ δ ℂ} {A : Matrix β β ℂ} {B : Matrix δ δ ℂ}
    {A' : Matrix α α ℂ} {B' : Matrix γ γ ℂ} (hA : A' = V * A * Vᴴ) (hB : B' = W * B * Wᴴ) :
    A' ⊗ₖ B' = (V ⊗ₖ W) * (A ⊗ₖ B) * (V ⊗ₖ W)ᴴ := by
  rw [hA, hB, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

/-- The Kronecker product of isometries is an isometry. -/
theorem iso_kron {V : Matrix α β ℂ} {W : Matrix γ δ ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV, hW, Matrix.one_kronecker_one]

end CarryAlg

section Four

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

local notation "U" => codeIso C
local notation "PKc" => codePK C

/-- The code projection is the conjugate of the identity by the code isometry. -/
theorem codePK_carry : PKc = U * (1 : Matrix C.A C.A ℂ) * Uᴴ := by rw [Matrix.mul_one]; rfl

/-- The self-passage on the code, `(P_K ⊗ P_K) c_(C,C) (P_K ⊗ P_K)`. -/
def physR : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  (PKc ⊗ₖ PKc) * selfCross D PKc * (PKc ⊗ₖ PKc)

/-- The tensor square of the code projection is the range projection of the tensor square of the
    code isometry. -/
theorem codePK_kron : PKc ⊗ₖ PKc = (U ⊗ₖ U) * (U ⊗ₖ U)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rfl

/-- The physical self-passage is the conjugate of the code self-passage by the tensor square of the
    code isometry. -/
theorem physR_eq : physR D C = (U ⊗ₖ U) * codeSelfR D C * (U ⊗ₖ U)ᴴ := by
  rw [physR, codeSelfR, codePK_kron, ← Matrix.conjTranspose_kronecker]
  simp only [Matrix.mul_assoc]

/-- The basis multiplication is the conjugate of the adjoint copy by the code isometries. -/
theorem basisMul_eq_kron : basisMul U = U * (copyMatrix C.A)ᴴ * (U ⊗ₖ U)ᴴ := by
  rw [basisMul, Matrix.conjTranspose_kronecker]

/-- The adjoint basis multiplication is the conjugate of the copy by the code isometries. -/
theorem basisMul_adj_eq : (basisMul U)ᴴ = (U ⊗ₖ U) * copyMatrix C.A * Uᴴ := by
  rw [basisMul_eq_kron, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugating through the basis multiplication. -/
theorem basisMul_carry {Y : Matrix (C.A × C.A) (C.A × C.A) ℂ}
    {Y' : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ}
    (hY : Y' = (U ⊗ₖ U) * Y * (U ⊗ₖ U)ᴴ) :
    basisMul U * Y' * (basisMul U)ᴴ = U * ((copyMatrix C.A)ᴴ * Y * copyMatrix C.A) * Uᴴ := by
  have k := iso_kron (codeIso_isometry C) (codeIso_isometry C)
  rw [hY, basisMul_adj_eq, basisMul_eq_kron]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U ⊗ₖ U)ᴴ (U ⊗ₖ U), k, Matrix.one_mul,
    ← Matrix.mul_assoc (U ⊗ₖ U)ᴴ (U ⊗ₖ U), k, Matrix.one_mul]

/-- The Gram matrix of the basis multiplication is the conjugate of the diagonal projection. -/
theorem basisMul_gram : (basisMul U)ᴴ * basisMul U =
    (U ⊗ₖ U) * diagonalProjection C.A * (U ⊗ₖ U)ᴴ := by
  rw [basisMul_adj_eq, basisMul_eq_kron, diagonalProjection]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, codeIso_isometry, Matrix.one_mul]

end Four

section Diagonal

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

local notation "U" => codeIso C
local notation "PKc" => codePK C

/-- The physical self-passage is physical. -/
theorem phys_physR : Phys D PKc (.tensor pair pair) (.tensor pair pair) (physR D C) := by
  have k := (phys_code (D := D) (PK := PKc)).kron (phys_code (D := D) (PK := PKc))
  exact Phys.of_eq (by simp only [physR, Matrix.mul_assoc]; rfl)
    ((k.mul (phys_selfCross (D := D) (PK := PKc))).mul k)

/-- **The finite type of the diagonal lemma for the code** from finite raw type of the code
alphabet. -/
theorem diagonalFiniteType_of_raw
    (raw : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range
      (fun d : Diagram (codeAlphabet D PKc).Gen X Y => (codeAlphabet D PKc).read' d)).Finite) :
    DiagonalFiniteType (codeSelfR D C) := by
  have iso := codeIso_isometry C
  have isoK := iso_kron iso iso
  have hC := physC_eq D C
  have hCa := carry_adj hC
  have hG := carry_mul iso hCa hC
  have pC := phys_physC D C
  have pG : Phys D PKc pair pair ((physC D C)ᴴ * physC D C) := pC.mul pC.adjoint
  have hcorr := carry_kron hCa (codePK_carry C)
  have hY := carry_mul isoK hcorr (physR_eq D C)
  have hW := basisMul_carry C hY
  have pb := phys_basisMul D C
  have pW : Phys D PKc pair pair (basisMul U * (((physC D C)ᴴ ⊗ₖ PKc) * physR D C) * (basisMul U)ᴴ) :=
    Phys.of_eq (by simp only [Matrix.mul_assoc]; rfl)
      (((pb.adjoint.mul (phys_physR D C)).mul (pC.adjoint.kron (phys_code (D := D) (PK := PKc)))).mul pb)
  have hWG := carry_mul iso (carry_adj hW) hW
  have pWG := pW.mul pW.adjoint
  have pΔ : Phys D PKc (.tensor pair pair) (.tensor pair pair) ((basisMul U)ᴴ * basisMul U) :=
    pb.mul pb.adjoint
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finitePowerRays_of_phys D PKc (raw pair pair) U iso _ _ pG hG
  · have N_eq := carry_mul isoK (carry_mul isoK (carry_kron hG hG) (basisMul_gram C)) (carry_kron hG hG)
    have pN : Phys D PKc (.tensor pair pair) (.tensor pair pair)
        ((((physC D C)ᴴ * physC D C) ⊗ₖ ((physC D C)ᴴ * physC D C)) * ((basisMul U)ᴴ * basisMul U) *
          (((physC D C)ᴴ * physC D C) ⊗ₖ ((physC D C)ᴴ * physC D C))) :=
      Phys.of_eq (by simp only [Matrix.mul_assoc]; exact congrArg _ (Matrix.mul_assoc _ _ _).symm)
        (((pG.kron pG).mul pΔ).mul (pG.kron pG))
    exact finitePowerRays_of_phys D PKc (raw (.tensor pair pair) (.tensor pair pair)) (U ⊗ₖ U) isoK _ _
      pN N_eq
  · exact finitePowerRays_of_phys D PKc (raw pair pair) U iso _ _ pWG hWG
  · have N_eq := carry_mul isoK (carry_mul isoK (carry_kron hWG hWG) (basisMul_gram C))
      (carry_kron hWG hWG)
    set NW := basisMul U * (((physC D C)ᴴ ⊗ₖ PKc) * physR D C) * (basisMul U)ᴴ
    have pN : Phys D PKc (.tensor pair pair) (.tensor pair pair)
        (((NWᴴ * NW) ⊗ₖ (NWᴴ * NW)) * ((basisMul U)ᴴ * basisMul U) * ((NWᴴ * NW) ⊗ₖ (NWᴴ * NW))) :=
      Phys.of_eq (by simp only [Matrix.mul_assoc]; exact congrArg _ (Matrix.mul_assoc _ _ _).symm)
        (((pWG.kron pWG).mul pΔ).mul (pWG.kron pWG))
    exact finitePowerRays_of_phys D PKc (raw (.tensor pair pair) (.tensor pair pair)) (U ⊗ₖ U) isoK _ _
      pN N_eq

end Diagonal

end SymPlGH.Evaluation.Ordinary

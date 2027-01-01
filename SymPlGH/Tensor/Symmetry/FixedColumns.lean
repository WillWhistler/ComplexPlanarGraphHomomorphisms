module

public import SymPlGH.Tensor.Symmetry.FixedSetup

/-!
# The unitary of a character

Theorem 13.32: the column `v_W(ξ)` is a vector in `GW` with entries in `B`, since testing with the old basis
covectors gives these entries and reinserting the basis reconstructs the column. At any character it gives a
unitary `FW → GW` by the two column identities, natural for all `𝒯`-arrows by balancing and monoidal by the
tensor formula.

In the opening of the generated maps of an ordinary reading inside all matrices, every matrix is
an old arrow between the images of words (`oldHom`, `oldMap`). At a multiplicative functional `ψ` on the
opened scalars, the old basis covectors read the columns of a word as a matrix (`charMat`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open OrderedCoordinateMatrix SymPlGH.ComplexDagger
open scoped Matrix Kronecker

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y} (ρ : CoordReading t)

local notation "R₀" => readingReal ρ
local notation "dM" => Obj.monoidalDagger (allMatrices n)
local notation "IC" => centralImage (realCentral (readingReal ρ))
local notation "FB" => General.fibre (ordinaryRange t)

/-- An old arrow between self-adjoint ranges with identity projection, from any matrix. -/
def oldHom {P Q : OldRanges dM} (hP : P.obj.p = 𝟙 _) (hQ : Q.obj.p = 𝟙 _)
    (M : Word.Mat (fun _ => n) P.obj.X.word Q.obj.X.word) : P ⟶ Q :=
  ObjectProperty.homMk ⟨⟨M, allMatrices_mem n M⟩, by
    rw [hP, hQ]
    erw [Category.id_comp, Category.comp_id]⟩

/-- Word objects have identity projection. -/
theorem word_p (X : Word Bool) : ((IC).obj (wordRange (ordinaryRange t) X)).obj.p = 𝟙 _ :=
  (readingFunctor ρ).map_id (⟨X⟩ : Obj (ordinaryRange t).F)

/-- The projection of the unit object of the range category is the identity. -/
theorem unit_p : (𝟙_ (OldRanges dM)).obj.p = 𝟙 _ := rfl

/-- A matrix between two words as an old arrow between their images. -/
abbrev oldMap {X Y : Word Bool} (M : Word.Mat (fun _ => n) X Y) :
    (IC).obj (wordRange (ordinaryRange t) X) ⟶ (IC).obj (wordRange (ordinaryRange t) Y) :=
  oldHom (word_p ρ X) (word_p ρ Y) M

/-- Old homs are additive. -/
theorem oldHom_add {P Q : OldRanges dM} (hP : P.obj.p = 𝟙 _) (hQ : Q.obj.p = 𝟙 _)
    (M N : Word.Mat (fun _ => n) P.obj.X.word Q.obj.X.word) :
    oldHom hP hQ (M + N) = oldHom hP hQ M + oldHom hP hQ N :=
  DaggerKaroubi.underlying_injective _ rfl

/-- Old homs are linear in scalars. -/
theorem oldHom_smul {P Q : OldRanges dM} (hP : P.obj.p = 𝟙 _) (hQ : Q.obj.p = 𝟙 _) (c : ℂ)
    (M : Word.Mat (fun _ => n) P.obj.X.word Q.obj.X.word) :
    oldHom hP hQ (c • M) = c • oldHom hP hQ M :=
  DaggerKaroubi.underlying_injective _ rfl

/-- The identity matrix gives the identity old hom. -/
theorem oldHom_one {P : OldRanges dM} (hP : P.obj.p = 𝟙 _) :
    oldHom hP hP (1 : Word.Mat (fun _ => n) P.obj.X.word P.obj.X.word) = 𝟙 P :=
  DaggerKaroubi.underlying_injective _ (by
    change (⟨1, allMatrices_mem n 1⟩ : P.obj.X ⟶ P.obj.X) = P.obj.p
    rw [hP]
    rfl)

/-- Old homs commute with sums. -/
theorem oldHom_sum {P Q : OldRanges dM} (hP : P.obj.p = 𝟙 _) (hQ : Q.obj.p = 𝟙 _) {ι : Type*}
    (s : Finset ι) (M : ι → Word.Mat (fun _ => n) P.obj.X.word Q.obj.X.word) :
    oldHom hP hQ (∑ k ∈ s, M k) = ∑ k ∈ s, oldHom hP hQ (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact DaggerKaroubi.underlying_injective _ rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, oldHom_add, ih]

/-- The old basis covector of a word. -/
def rowVec {X : Word Bool} (j : Word.Index (fun _ => n) X) : Word.Mat (fun _ => n) X .empty :=
  Matrix.of fun _ k => if k = j then 1 else 0

/-- The old basis vector of a word. -/
def colVec {X : Word Bool} (w : Word.Index (fun _ => n) X → ℂ) : Word.Mat (fun _ => n) .empty X :=
  Matrix.of fun k _ => w k

/-- The covector `ε_j` as an old arrow to the unit. -/
abbrev oldCov {X : Word Bool} (j : Word.Index (fun _ => n) X) :
    (IC).obj (wordRange (ordinaryRange t) X) ⟶ 𝟙_ (OldRanges dM) :=
  oldHom (word_p ρ X) unit_p (rowVec j)

/-- A vector as an old arrow from the unit. -/
abbrev oldVec {X : Word Bool} (w : Word.Index (fun _ => n) X → ℂ) :
    𝟙_ (OldRanges dM) ⟶ (IC).obj (wordRange (ordinaryRange t) X) :=
  oldHom unit_p (word_p ρ X) (colVec w)

/-- The column-row outer products of the unit vectors sum to the identity. -/
theorem sum_colVec_rowVec (X : Word Bool) :
    ∑ j, colVec (Pi.single j 1) * rowVec j = (1 : Word.Mat (fun _ => n) X X) := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [colVec, rowVec, Matrix.mul_apply, Matrix.of_apply, Fintype.univ_unit,
    Finset.sum_singleton, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

/-- A row vector at index `j` times a column vector is the `j`-th entry of the vector. -/
theorem rowVec_mul_colVec {X : Word Bool} (j : Word.Index (fun _ => n) X)
    (w : Word.Index (fun _ => n) X → ℂ) :
    rowVec j * colVec w = (w j) • (1 : Word.Mat (fun _ => n) .empty .empty) := by
  ext ⟨⟩ ⟨⟩
  simp [rowVec, colVec, Matrix.mul_apply]

/-- A row vector times a matrix is the combination of row vectors by that row. -/
theorem rowVec_mul {X Y : Word Bool} (j : Word.Index (fun _ => n) Y)
    (M : Word.Mat (fun _ => n) X Y) :
    rowVec j * M = ∑ l, M j l • rowVec l := by
  ext ⟨⟩ b
  rw [Matrix.sum_apply]
  simp [rowVec, Matrix.mul_apply]

variable (ψ : Hom (centralImage (realCentral (readingReal ρ))) (General.fibre (ordinaryRange t))
  (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n))))
  (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n)))) →ₗ[ℂ] ℂ)

/-- **The matrix of a character on a word**: the columns of the word read by the old basis
covectors. -/
def charMat (X : Word Bool) : Matrix (Word.Index (fun _ => n) X) (Word.Index (fun _ => n) X) ℂ :=
  Matrix.of fun j i => ψ (comp (wordInto (readingReal ρ) X i) (source (oldCov ρ j)))

/-- The character matrix entry is the character of the composite of the word inclusion and the
    covector. -/
theorem charMat_apply (X : Word Bool) (j i) :
    charMat ρ ψ X j i = ψ (comp (wordInto (readingReal ρ) X i) (source (oldCov ρ j))) := rfl

/-- The column of a word is linear in the vector. -/
def sectorStateLin (Z : Ranges (ordinaryRange t)) :
    ((General.fibre (ordinaryRange t)).obj Z : Type) →ₗ[ℂ]
      Hom (centralImage (realCentral (readingReal ρ))) (General.fibre (ordinaryRange t))
        (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n))))
        ((centralImage (realCentral (readingReal ρ))).obj Z) where
  toFun x := sectorState Z x
  map_add' x y := of_add_right Z _ x y
  map_smul' c x := of_smul_right Z c _ x

/-- Every vector is the combination of the standard basis. -/
theorem eq_sum_stdBasis {Y : Word Bool}
    (x : (General.fibre (ordinaryRange t)).obj (wordRange (ordinaryRange t) Y)) :
    x = ∑ k, General.vec x k • stdBasis (ordinaryRange t) Y k := by
  conv_lhs => rw [← (stdBasis (ordinaryRange t) Y).sum_repr x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stdBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- A matrix applied to a unit vector gives the column. -/
theorem mulVec_vec_single {α β : Type*} [Fintype α] [DecidableEq α] (M : Matrix β α ℂ)
    {i : α} (v : α → ℂ) (hv : v = Pi.single i 1) (k : β) : (M *ᵥ v) k = M k i := by
  subst hv
  exact congrFun (Matrix.mulVec_single_one _ _) k

/-- A map applied to a standard basis vector reads the matrix column. -/
theorem vec_map_stdBasis {X Y : Word Bool}
    (a : wordRange (ordinaryRange t) X ⟶ wordRange (ordinaryRange t) Y)
    (i : Word.Index (fun _ => n) X) (k : Word.Index (fun _ => n) Y) :
    General.vec ((General.fibre (ordinaryRange t)).map a (stdBasis (ordinaryRange t) X i)) k =
      Obj.read a.hom.f k i := by
  rw [General.vec_map]
  exact mulVec_vec_single _ _ (vec_stdBasis (A := ordinaryRange t) X i) k

/-- The source map commutes with finite sums. -/
theorem source_sum {X Y : OldRanges (Obj.monoidalDagger (allMatrices n))} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) :
    source (I := centralImage (realCentral (readingReal ρ)))
        (F := General.fibre (ordinaryRange t)) (∑ k ∈ s, f k) =
      ∑ k ∈ s, source (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using source_smul (I := centralImage (realCentral (readingReal ρ)))
      (F := General.fibre (ordinaryRange t)) (0 : ℂ) (𝟙 X ≫ (0 : X ⟶ Y))
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, source_add, ih]

/-- The character of a sector state composed with an old covector is the sum of the state's vector
    entries against the character matrix. -/
theorem psi_sectorState_cov {Y : Word Bool}
    (x : (General.fibre (ordinaryRange t)).obj (wordRange (ordinaryRange t) Y))
    (j : Word.Index (fun _ => n) Y) :
    ψ (comp (sectorState (wordRange (ordinaryRange t) Y) x) (source (oldCov ρ j))) =
      ∑ k, General.vec x k * charMat ρ ψ Y j k := by
  have hx : sectorState (I := centralImage (realCentral (readingReal ρ)))
      (wordRange (ordinaryRange t) Y) x =
      ∑ k, General.vec x k • wordInto (readingReal ρ) Y k := by
    conv_lhs => rw [eq_sum_stdBasis x]
    exact (map_sum (sectorStateLin ρ (wordRange (ordinaryRange t) Y)) _ _).trans
      (Finset.sum_congr rfl fun k _ => map_smul (sectorStateLin ρ _) _ _)
  rw [hx, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rfl

/-- The matrix of a coefficient arrow between words. -/
abbrev genMat {X Y : Word Bool}
    (a : wordRange (ordinaryRange t) X ⟶ wordRange (ordinaryRange t) Y) :
    Matrix (Word.Index (fun _ => n) Y) (Word.Index (fun _ => n) X) ℂ :=
  Obj.read a.hom.f

/-- The matrix of the reading of a coefficient arrow between words. -/
abbrev phiMat {X Y : Word Bool}
    (a : wordRange (ordinaryRange t) X ⟶ wordRange (ordinaryRange t) Y) :
    Matrix (Word.Index (fun _ => n) Y) (Word.Index (fun _ => n) X) ℂ :=
  ρ.φ a.hom.f

/-- A map followed by a covector is the old hom of the row of its matrix. -/
theorem map_comp_oldCov {X Y : Word Bool}
    (a : wordRange (ordinaryRange t) X ⟶ wordRange (ordinaryRange t) Y) (j : Word.Index (fun _ => n) Y) :
    (centralImage (realCentral (readingReal ρ))).map a ≫ oldCov ρ j =
      oldHom (word_p ρ X) unit_p (rowVec j * phiMat ρ a) :=
  DaggerKaroubi.underlying_injective _ rfl

/-- Composing with the source of an old row hom expands in the covectors. -/
theorem comp_source_oldMap_rowVec {X Y : Word Bool}
    (v : Hom (centralImage (realCentral (readingReal ρ))) (General.fibre (ordinaryRange t))
      (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n))))
      ((centralImage (realCentral (readingReal ρ))).obj (wordRange (ordinaryRange t) X)))
    (M : Word.Mat (fun _ => n) X Y) (j : Word.Index (fun _ => n) Y) :
    comp v (source (oldHom (word_p ρ X) unit_p (rowVec j * M))) =
      ∑ l, M j l • comp v (source (oldCov ρ l)) := by
  have e1 : oldHom (word_p ρ X) unit_p (rowVec j * M) =
      ∑ l, M j l • oldHom (word_p ρ X) unit_p (rowVec l) :=
    (congrArg (oldHom (word_p ρ X) unit_p) (rowVec_mul j M)).trans
      ((oldHom_sum _ _ _ _).trans (Finset.sum_congr rfl fun l _ => oldHom_smul _ _ _ _))
  rw [e1, source_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [source_smul, map_smul]

/-- **The matrix of a character is natural for the generated maps.** -/
theorem charMat_natural {X Y : Word Bool}
    (a : wordRange (ordinaryRange t) X ⟶ wordRange (ordinaryRange t) Y) :
    charMat ρ ψ Y * genMat a = phiMat ρ a * charMat ρ ψ X := by
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 := psi_sectorState_cov ρ ψ ((General.fibre (ordinaryRange t)).map a
    (stdBasis (ordinaryRange t) X i)) j
  rw [← sectorState_comp_source_map (readingReal ρ) a] at h1
  have h2 : comp (comp (wordInto (readingReal ρ) X i)
      (source ((centralImage (realCentral (readingReal ρ))).map a))) (source (oldCov ρ j)) =
      ∑ l, phiMat ρ a j l • comp (wordInto (readingReal ρ) X i) (source (oldCov ρ l)) :=
    (comp_assoc _ _ _).trans ((congrArg (comp (wordInto (readingReal ρ) X i))
      ((source_comp _ _).trans (congrArg source (map_comp_oldCov ρ a j)))).trans
      (comp_source_oldMap_rowVec ρ _ _ _))
  have h3 : ∑ l, phiMat ρ a j l * charMat ρ ψ X l i = ∑ k, genMat a k i * charMat ρ ψ Y j k := by
    calc ∑ l, phiMat ρ a j l * charMat ρ ψ X l i
        = ψ (∑ l, phiMat ρ a j l • comp (wordInto (readingReal ρ) X i) (source (oldCov ρ l))) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, charMat_apply]
      _ = _ := (congrArg ψ h2).symm
      _ = _ := h1
      _ = _ := Finset.sum_congr rfl fun k _ => congrArg (· * _) (vec_map_stdBasis a i k)
  calc ∑ k, charMat ρ ψ Y j k * genMat a k i
      = ∑ k, genMat a k i * charMat ρ ψ Y j k := Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = _ := h3.symm

/-- The adjoint of a row vector is the column vector. -/
theorem rowVec_conjTranspose {X : Word Bool} (j : Word.Index (fun _ => n) X) :
    (rowVec j)ᴴ = colVec (Pi.single j (1 : ℂ)) := by
  ext k ⟨⟩
  simp [rowVec, colVec, Pi.single_apply]

/-- The adjoint of a covector is the corresponding vector. -/
theorem oldCov_adjoint {X : Word Bool} (j : Word.Index (fun _ => n) X) :
    (oldDagger (Obj.monoidalDagger (allMatrices n))).adjoint (oldCov ρ j) =
      oldVec ρ (Pi.single j 1) :=
  DaggerKaroubi.underlying_injective _ (Subtype.ext (rowVec_conjTranspose j))

/-- A covector followed by a vector is the old hom of their outer product. -/
theorem oldCov_comp_oldVec {X : Word Bool} (j : Word.Index (fun _ => n) X)
    (w : Word.Index (fun _ => n) X → ℂ) :
    oldCov ρ j ≫ oldVec ρ w = oldHom (word_p ρ X) (word_p ρ X) (colVec w * rowVec j) :=
  DaggerKaroubi.underlying_injective _ rfl

/-- The old covectors composed with the old basis vectors sum to the identity. -/
theorem sum_oldCov_oldVec (X : Word Bool) :
    ∑ j : Word.Index (fun _ => n) X,
        comp (source (I := centralImage (realCentral (readingReal ρ)))
          (F := General.fibre (ordinaryRange t)) (oldCov ρ j))
          (source (oldVec ρ (Pi.single j 1))) =
      source (𝟙 ((centralImage (realCentral (readingReal ρ))).obj (wordRange (ordinaryRange t) X))) := by
  simp only [source_comp]
  rw [← source_sum]
  congr 1
  rw [Finset.sum_congr rfl fun j _ => oldCov_comp_oldVec ρ j (Pi.single j 1)]
  exact (oldHom_sum _ _ _ _).symm.trans ((congrArg (oldHom (word_p ρ X) (word_p ρ X))
    (sum_colVec_rowVec X)).trans (oldHom_one (word_p ρ X)))

/-- A unital character reads the word inclusion followed by the word projection as the Kronecker
    delta. -/
theorem psi_into_out (hone : ψ (source (𝟙 (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n)))))) = 1)
    (X : Word Bool) (k i : Word.Index (fun _ => n) X) :
    ψ (comp (wordInto (readingReal ρ) X k) (wordOut (readingReal ρ) X i)) =
      if k = i then 1 else 0 := by
  refine (congrArg ψ (wordInto_comp_out (readingReal ρ) X k i)).trans ?_
  rw [source_smul, map_smul, hone, smul_eq_mul, mul_one]
  by_cases h : k = i <;> simp [h] <;> first | rfl | exact h

set_option maxHeartbeats 610000 in
/-- **The matrix of a character is unitary** (the two column identities). -/
theorem charMat_unitary (hone : ψ (source (𝟙 (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n)))))) = 1)
    (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b)
    (hstar : ∀ a, ψ ((realDaggerFibre (readingReal ρ)).daggerOpened.adjoint a) = star (ψ a))
    (X : Word Bool) : (charMat ρ ψ X)ᴴ * charMat ρ ψ X = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ j, (charMat ρ ψ X)ᴴ i j * charMat ρ ψ X j k =
      ψ (comp (comp (wordInto (readingReal ρ) X k) (source (oldCov ρ j)))
        (comp (source (oldVec ρ (Pi.single j 1))) (wordOut (readingReal ρ) X i))) := by
    intro j
    have hx : (realDaggerFibre (readingReal ρ)).daggerOpened.adjoint
        (comp (wordInto (readingReal ρ) X i) (source (oldCov ρ j))) =
        comp (source (oldVec ρ (Pi.single j 1))) (wordOut (readingReal ρ) X i) := by
      rw [daggerOpened_comp, real_daggerOpened_source, oldCov_adjoint]
      exact congrArg _ (daggerOpened_wordInto (readingReal ρ) X i)
    calc (charMat ρ ψ X)ᴴ i j * charMat ρ ψ X j k
        = star (ψ (comp (wordInto (readingReal ρ) X i) (source (oldCov ρ j)))) *
            ψ (comp (wordInto (readingReal ρ) X k) (source (oldCov ρ j))) := rfl
      _ = ψ (comp (source (oldVec ρ (Pi.single j 1))) (wordOut (readingReal ρ) X i)) *
            ψ (comp (wordInto (readingReal ρ) X k) (source (oldCov ρ j))) := by
          rw [← hstar, hx]
      _ = _ := by rw [mul_comm, ← hmul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← map_sum, ← comp_sum_between,
    sum_oldCov_oldVec, comp_id]
  refine (psi_into_out ρ ψ hone X k i).trans ?_
  by_cases h : i = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- The unitor times a tensor of row vectors is the row vector of the pair. -/
theorem unitor_mul_kron_rowVec {X Y : Word Bool} (j : Word.Index (fun _ => n) X)
    (l : Word.Index (fun _ => n) Y) :
    ((ofEquiv (Equiv.uniqueProd Unit Unit) : Matrix Unit (Unit × Unit) ℂ) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) * (rowVec j ⊗ₖ rowVec l) =
      rowVec (X := X.tensor Y) (j, l) := by
  rw [Matrix.one_kronecker_one, Matrix.mul_one]
  ext ⟨⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, ofEquiv_apply, Fintype.sum_prod_type, Fintype.univ_unit,
    Finset.sum_singleton, Matrix.kroneckerMap_apply, rowVec, Matrix.of_apply]
  simp
  by_cases ha : a = j <;> by_cases hb : b = l <;> simp [ha, hb]

/-- The word split has identity underlying morphism. -/
theorem underlying_wordSplit_ord (X Y : Word Bool) :
    DaggerKaroubi.underlying _ (wordSplit (readingReal ρ) X Y) =
      𝟙 ((readingFunctor ρ).obj ⟨X.tensor Y⟩) := by
  have e : DaggerKaroubi.underlying (Obj.monoidalDagger (allMatrices n)).toComplexDagger
      (wordSplit (readingReal ρ) X Y) =
      (readingFunctor ρ).map (𝟙 (⟨X.tensor Y⟩ : Obj (ordinaryRange t).F)) ≫
        (readingFunctor ρ).map (𝟙 (⟨X⟩ : Obj (ordinaryRange t).F) ⊗ₘ
          𝟙 (⟨Y⟩ : Obj (ordinaryRange t).F)) :=
    congrArg (fun t' => (readingFunctor ρ).map (𝟙 (⟨X.tensor Y⟩ : Obj (ordinaryRange t).F)) ≫ t')
      ((underlying_δ (readingReal ρ) (wordRange (ordinaryRange t) X)
        (wordRange (ordinaryRange t) Y)).trans (Category.comp_id _))
  exact e.trans (map_id_tensor_id (readingFunctor ρ) (⟨X⟩ : Obj (ordinaryRange t).F) ⟨Y⟩)

/-- The word split followed by a tensor of covectors is the covector of the pair. -/
theorem oldCov_tensor (X Y : Word Bool) (j : Word.Index (fun _ => n) X)
    (l : Word.Index (fun _ => n) Y) :
    wordSplit (readingReal ρ) X Y ≫ (oldCov ρ j ⊗ₘ oldCov ρ l) ≫
        (λ_ (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n))))).hom =
      oldCov ρ (X := X.tensor Y) (j, l) := by
  apply DaggerKaroubi.underlying_injective
  change DaggerKaroubi.underlying _ (wordSplit (readingReal ρ) X Y) ≫ _ = _
  rw [underlying_wordSplit_ord]
  erw [Category.id_comp]
  apply Obj.read_injective
  exact unitor_mul_kron_rowVec j l

/-- **The matrix of a character is monoidal** (the tensor formula of the columns). -/
theorem charMat_tensor (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b) (X Y : Word Bool) :
    charMat ρ ψ (X.tensor Y) = charMat ρ ψ X ⊗ₖ charMat ρ ψ Y := by
  ext ⟨j, l⟩ ⟨i, k⟩
  rw [Matrix.kroneckerMap_apply, charMat_apply, charMat_apply, charMat_apply, ← hmul]
  refine congrArg ψ ?_
  have e1 : source (I := centralImage (realCentral (readingReal ρ)))
      (F := General.fibre (ordinaryRange t)) (oldCov ρ (X := X.tensor Y) (j, l)) =
      comp (source (wordSplit (readingReal ρ) X Y))
        (comp (tensorArrow (realCentral (readingReal ρ)) (source (oldCov ρ j)) (source (oldCov ρ l)))
          (source (λ_ (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n))))).hom)) := by
    rw [← oldCov_tensor ρ X Y j l]
    exact (source_comp _ _).symm.trans (congrArg (comp _) ((source_comp _ _).symm.trans
      (congrArg (fun z => comp z _) (real_tensorArrow_source (readingReal ρ) _ _).symm)))
  rw [e1]
  exact wordInto_tensor_comp (readingReal ρ) X Y i k _ _

end SymPlGH.Tensor.Symmetry

module

public import SymPlGH.Paper.OddMomentSquaresLetter
public import SymPlGH.Paper.Section44SignedColumns
public import SymPlGH.Decision.Spaces.Pair.Remainders

/-!
# The signed alphabet of Lemma 43.6: the letters `Z`, their parts, `Ex` and the odd wire `Y⁻`

For a family of central letters `lt : Ι → Λ` (in Lemma 43.6 the wires `Z_P` and their duals), each realized letter
is the orthogonal sum of its even and its odd part. The wire `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` contains every even part and
every product of two odd parts by orthonormal inclusions (`exι`), and the odd wire `Y⁻` is the orthogonal sum of the
odd parts, passed by every object through its half-braiding. These are the data of a signed alphabet
(`signedEx`), so that every word of letters `Z` has an isometric column of `2^m` terms into the objects
`Ex^a ⊗ (Y⁻)^δ`, `a + δ ≤ m` (`Tensor.Symmetry.SignedAlphabet.centralColumnS`).

* `exWord a`: the word of `a` letters `Ex`; its reading is `Ex^a` (`real_exWord`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Fibres

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

namespace PairSetup

variable (U : PairSetup d Zl) {Ι : Type} [Fintype Ι] (lt : Ι → Λ) (sums : HasOrthSums d)

local notation "dK" => DaggerKaroubi.monoidalDagger d

/-- **The inclusion of a piece into `Ex`.** -/
def exι (k : Option (Ι ⊕ (Ι × Ι))) : realizeObj U.Z (U.pieceEx lt k) ⟶ U.letterEx lt sums true :=
  eqToHom (by simp only [summandEx, Equiv.symm_apply_apply]) ≫
    (U.letterExDecomp lt sums).ι (pieceExEquiv (Γ := Ι) k)

theorem exι_iso (k : Option (Ι ⊕ (Ι × Ι))) :
    U.exι lt sums k ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U.exι lt sums k) = 𝟙 _ := by
  simp only [exι, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_eqToHom, Category.assoc]
  rw [← Category.assoc ((U.letterExDecomp lt sums).ι _), (U.letterExDecomp lt sums).iso,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem exι_orth (k k' : Option (Ι ⊕ (Ι × Ι))) (h : k ≠ k') :
    U.exι lt sums k ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U.exι lt sums k') = 0 := by
  simp only [exι, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_eqToHom, Category.assoc]
  rw [← Category.assoc ((U.letterExDecomp lt sums).ι _),
    (U.letterExDecomp lt sums).orth _ _ (fun e => h ((pieceExEquiv (Γ := Ι)).injective e))]
  simp

/-- **The signed alphabet of the letters `lt`**: the realized letters `Z`, their even and odd parts, the wire
`Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` with the inclusions of the even parts and of the products of two odd parts, and the odd
wire `Y⁻` with its half-braiding. -/
def signedEx : SignedAlphabet dK Ι where
  z i := U.zObj lt i
  pos i := U.pieceOf lt i true
  neg i := U.pieceOf lt i false
  posInc i := U.posInc lt i
  negInc i := U.negInc lt i
  split i := by
    have h := U.isoColumn_letterColumn lt i
    unfold IsoColumn letterColumn at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      (DaggerKaroubi.monoidalDagger d).adjoint_adjoint] at h
    exact h
  D := U.letterEx lt sums true
  posD i := U.exι lt sums (some (.inl i))
  posD_iso i := U.exι_iso lt sums _
  nL := Fintype.card Ι
  oddEnum := letterEquiv (Γ := Ι)
  L := U.Lobj lt sums
  Ldecomp := U.Ldecomp lt sums
  nnD i j := U.exι lt sums (some (.inr (i, j)))
  nnD_iso i j := U.exι_iso lt sums _
  nnD_orth i j i' j' h := U.exι_orth lt sums _ _ (fun e => h (by
    simp only [Option.some.injEq, Sum.inr.injEq] at e
    exact e))
  pass X := (U.Lhb lt sums true).hb X
  pass_iso X := (U.Lhb lt sums true).unitary' X
  pass_iso' X := (U.Lhb lt sums true).unitary X

theorem signedEx_L : (U.signedEx lt sums).L = U.Lobj lt sums := rfl

theorem signedEx_D : (U.signedEx lt sums).D = U.letterEx lt sums true := rfl

end PairSetup

/-- **The word of `a` letters `Ex`**, nested to the right. -/
def exWord : ℕ → Word Bool
  | 0 => .empty
  | a + 1 => .tensor (.letter true) (exWord a)

theorem wlen_exWord : ∀ a : ℕ, wlen (exWord a) = a
  | 0 => rfl
  | a + 1 => by
    simp only [exWord, wlen, wlen_exWord a]
    omega

namespace PairSetup

variable (U : PairSetup d Zl) {Ι : Type} [Fintype Ι] (lt : Ι → Λ) (sums : HasOrthSums d)

/-- **The reading of the word of `a` letters `Ex` is `Ex^a`.** -/
theorem real_exWord : ∀ a : ℕ, real (U.letterEx lt sums) (exWord a) = (U.signedEx lt sums).Dpow a
  | 0 => rfl
  | a + 1 => by
    change U.letterEx lt sums true ⊗ real (U.letterEx lt sums) (exWord a) =
      U.letterEx lt sums true ⊗ (U.signedEx lt sums).Dpow a
    rw [real_exWord a]

end PairSetup

end SymPlGH.Decision.Spaces.Pair

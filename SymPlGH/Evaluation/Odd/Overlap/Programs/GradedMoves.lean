module

public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# Graded moves of letters in an actual collection

Theorem 15.22 (the collection is closed under the symmetric operations (graded
permutations, composition, tensor products)).

Tensors that send each coordinate to one coordinate with a sign are `signedPerm f s`; they
compose and tensor by composing the index maps and multiplying the signs (`signedPerm_mul`,
`siteKron_signedPerm`).

* `moveLeft U t W : U t W → t U W`: the letter `t` carried left past the word `U`, the coordinate
  `(u, c, w) ↦ (c, u, w)` with the sign `(-1)^{|c| |u|}` (`moveIdx_eq`, `moveExp_eq`); it is a
  member of every actual collection (`ActualCollection.moveLeft_mem`), as a composite of graded
  exchanges of adjacent sites.
* `dbl X = t₁ t₁ t₂ t₂ …` and `interleave X : X X → dbl X`, the graded shuffle bringing the two
  copies of each letter together, with its index map and sign; a member of every actual
  collection (`ActualCollection.interleave_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Moves

open Matrix
open scoped BigOperators

variable {𝕜 : Type} [Field 𝕜]

/-- A tensor sending each coordinate `x` to the coordinate `f x` with the factor `s x`. -/
def signedPerm {α β : Type} [DecidableEq β] (f : α → β) (s : α → 𝕜) : Matrix β α 𝕜 :=
  Matrix.of fun y x => if y = f x then s x else 0

/-- Signed permutation matrices compose. -/
theorem signedPerm_mul {α β γ : Type} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : β → γ) (s : α → 𝕜) (t : β → 𝕜) :
    signedPerm g t * signedPerm f s = signedPerm (g ∘ f) (fun x => t (f x) * s x) := by
  ext y x
  simp only [signedPerm, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f x)]
  · by_cases h : y = g (f x) <;> simp [h]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The identity is the signed permutation of the identity with signs one. -/
theorem one_eq_signedPerm {α : Type} [DecidableEq α] :
    (1 : Matrix α α 𝕜) = signedPerm id (fun _ => 1) := by
  ext y x
  simp [signedPerm, Matrix.one_apply]

/-- A signed permutation applied to a column at the image of `x`. -/
theorem signedPerm_mulVec_apply {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (s : α → 𝕜) (v : Matrix α Unit 𝕜) (x : α) :
    (signedPerm f s * v) (f x) () = s x * v x () := by
  simp only [signedPerm, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    have : f x ≠ f z := fun h => hz (hf h).symm
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sign is additive to multiplicative. -/
theorem sgn_add (a b : ZMod 2) : sgn 𝕜 (a + b) = sgn 𝕜 a * sgn 𝕜 b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  unfold sgn
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;>
    simp only [add_zero, zero_add, h11, h10, ite_true, ite_false, mul_one, mul_neg, neg_neg]

variable {S : SiteAlphabet}

/-- The site Kronecker product of signed permutations is a signed permutation. -/
theorem siteKron_signedPerm {X Y X' Y' : List (Fin S.types)}
    (f : WordSiteIdx S X → WordSiteIdx S Y) (s : WordSiteIdx S X → 𝕜)
    (f' : WordSiteIdx S X' → WordSiteIdx S Y') (s' : WordSiteIdx S X' → 𝕜) :
    siteKron (signedPerm f s) (signedPerm f' s') =
      signedPerm (fun x => (siteAppendEquiv S Y Y').symm
          (f (siteAppendEquiv S X X' x).1, f' (siteAppendEquiv S X X' x).2))
        (fun x => s (siteAppendEquiv S X X' x).1 * s' (siteAppendEquiv S X X' x).2) := by
  ext y x
  simp only [siteKron, signedPerm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply]
  have : y = (siteAppendEquiv S Y Y').symm
      (f (siteAppendEquiv S X X' x).1, f' (siteAppendEquiv S X X' x).2) ↔
      (siteAppendEquiv S Y Y' y).1 = f (siteAppendEquiv S X X' x).1 ∧
        (siteAppendEquiv S Y Y' y).2 = f' (siteAppendEquiv S X X' x).2 := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  by_cases h1 : (siteAppendEquiv S Y Y' y).1 = f (siteAppendEquiv S X X' x).1 <;>
    by_cases h2 : (siteAppendEquiv S Y Y' y).2 = f' (siteAppendEquiv S X X' x).2 <;>
    simp [h1, h2, this]

/-- The site swap is the signed permutation swapping the two letters with the Koszul sign. -/
theorem siteSwap_eq_signedPerm (t t' : Fin S.types) :
    (siteSwap t t' : SiteMatrix 𝕜 S [t, t'] [t', t]) =
      signedPerm (fun x => (x.2.1, (x.1, ())))
        (fun x => sgn 𝕜 (siteParity S x.1 * siteParity S x.2.1)) := by
  ext y x
  simp only [siteSwap, signedPerm, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨y1, y2, y3⟩ := y
    simp only at h1 h2
    subst h1 h2
    rfl
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-! ### Moving a letter left -/

/-- The coordinate moved by `moveLeft`. -/
def moveIdx : ∀ (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types)),
    WordSiteIdx S (U ++ t :: W) → WordSiteIdx S (t :: (U ++ W))
  | [], _, _, x => x
  | _ :: U, t, W, x => ((moveIdx U t W x.2).1, (x.1, (moveIdx U t W x.2).2))

/-- The exponent of the sign of `moveLeft`. -/
def moveExp : ∀ (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types)),
    WordSiteIdx S (U ++ t :: W) → ZMod 2
  | [], _, _, _ => 0
  | _ :: U, t, W, x =>
      siteParity S x.1 * siteParity S (moveIdx U t W x.2).1 + moveExp U t W x.2

/-- **The letter `t` carried left past the word `U`**: `U t W → t U W`. -/
def moveLeft (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types)) :
    SiteMatrix 𝕜 S (U ++ t :: W) (t :: (U ++ W)) :=
  signedPerm (moveIdx U t W) (fun x => sgn 𝕜 (moveExp U t W x))

/-- The index map moving a letter of `U ++ t :: W` to the front. -/
theorem moveIdx_eq : ∀ (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types))
    (x : WordSiteIdx S (U ++ t :: W)),
    moveIdx U t W x = ((siteAppendEquiv S U (t :: W) x).2.1,
      (siteAppendEquiv S U W).symm ((siteAppendEquiv S U (t :: W) x).1,
        (siteAppendEquiv S U (t :: W) x).2.2))
  | [], _, _, x => rfl
  | _ :: U, t, W, x => by
    have ih := moveIdx_eq U t W x.2
    simp only [moveIdx, ih]
    rfl

/-- The Koszul exponent of moving a letter to the front. -/
theorem moveExp_eq : ∀ (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types))
    (x : WordSiteIdx S (U ++ t :: W)),
    moveExp U t W x = siteParity S (siteAppendEquiv S U (t :: W) x).2.1 *
      wordParity S (siteAppendEquiv S U (t :: W) x).1
  | [], _, _, x => by simp [moveExp, wordParity]
  | a :: U, t, W, x => by
    have ih := moveExp_eq U t W x.2
    have ih' := moveIdx_eq U t W x.2
    simp only [moveExp, ih, ih']
    change siteParity S x.1 * siteParity S (siteAppendEquiv S U (t :: W) x.2).2.1 +
        siteParity S (siteAppendEquiv S U (t :: W) x.2).2.1 *
          wordParity S (siteAppendEquiv S U (t :: W) x.2).1 =
      siteParity S (siteAppendEquiv S U (t :: W) x.2).2.1 *
        (siteParity S x.1 + wordParity S (siteAppendEquiv S U (t :: W) x.2).1)
    ring

/-- The index map moving a letter to the front is injective. -/
theorem moveIdx_injective (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types)) :
    Function.Injective (moveIdx U t W) := by
  intro x x' h
  rw [moveIdx_eq, moveIdx_eq] at h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  apply (siteAppendEquiv S U (t :: W)).injective
  exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)

/-- The site Kronecker product of the identity with a signed permutation is a signed permutation. -/
theorem siteKron_one_signedPerm (t : Fin S.types) {X Y : List (Fin S.types)}
    (f : WordSiteIdx S X → WordSiteIdx S Y) (s : WordSiteIdx S X → 𝕜) :
    siteKron (1 : SiteMatrix 𝕜 S [t] [t]) (signedPerm f s) =
      signedPerm (α := WordSiteIdx S (t :: X)) (β := WordSiteIdx S (t :: Y))
        (fun x => (x.1, f x.2)) (fun x => s x.2) := by
  rw [one_eq_signedPerm, siteKron_signedPerm]
  congr 1
  funext x
  exact one_mul _

/-- The site swap tensored with the identity is a signed permutation. -/
theorem siteKron_swap_one (a t : Fin S.types) (V : List (Fin S.types)) :
    siteKron (siteSwap a t : SiteMatrix 𝕜 S [a, t] [t, a]) (1 : SiteMatrix 𝕜 S V V) =
      signedPerm (α := WordSiteIdx S (a :: t :: V)) (β := WordSiteIdx S (t :: a :: V))
        (fun x => (x.2.1, (x.1, x.2.2)))
        (fun x => sgn 𝕜 (siteParity S x.1 * siteParity S x.2.1)) := by
  rw [siteSwap_eq_signedPerm, one_eq_signedPerm, siteKron_signedPerm]
  congr 1
  funext x
  exact mul_one _

/-- The product of two matrices with the middle index type given. -/
def mulM {A B C : Type} [Fintype B] (M : Matrix A B 𝕜) (N : Matrix B C 𝕜) : Matrix A C 𝕜 := M * N

/-- Recursion for moving a letter to the front past `a :: U`. -/
theorem moveLeft_cons (a : Fin S.types) (U : List (Fin S.types)) (t : Fin S.types)
    (W : List (Fin S.types)) :
    (moveLeft (a :: U) t W : SiteMatrix 𝕜 S _ _) =
      mulM (B := WordSiteIdx S (a :: t :: (U ++ W)))
        (siteKron (siteSwap a t) (1 : SiteMatrix 𝕜 S (U ++ W) (U ++ W)))
        (siteKron (1 : SiteMatrix 𝕜 S [a] [a]) (moveLeft U t W)) := by
  unfold mulM
  rw [siteKron_swap_one, moveLeft, moveLeft, siteKron_one_signedPerm, signedPerm_mul]
  unfold signedPerm
  ext y x
  simp only [Matrix.of_apply]
  congr 1
  · change sgn 𝕜 (siteParity S x.1 * siteParity S (moveIdx U t W x.2).1 + moveExp U t W x.2) =
      sgn 𝕜 (siteParity S x.1 * siteParity S (moveIdx U t W x.2).1) * sgn 𝕜 (moveExp U t W x.2)
    rw [sgn_add]

/-! ### Interleaving two copies of a word -/

/-- The doubled word `t₁ t₁ t₂ t₂ …`. -/
@[reducible] def dbl : List (Fin S.types) → List (Fin S.types)
  | [] => []
  | t :: X => t :: t :: dbl X

/-- The coordinate moved by `interleave`. -/
def ilvIdx : ∀ X : List (Fin S.types), WordSiteIdx S (X ++ X) → WordSiteIdx S (dbl X)
  | [], x => x
  | t :: X, x => (x.1, ((moveIdx X t X x.2).1, ilvIdx X (moveIdx X t X x.2).2))

/-- The exponent of the sign of `interleave`. -/
def ilvExp : ∀ X : List (Fin S.types), WordSiteIdx S (X ++ X) → ZMod 2
  | [], _ => 0
  | t :: X, x => moveExp X t X x.2 + ilvExp X (moveIdx X t X x.2).2

/-- **The graded shuffle** `X X → dbl X`. -/
def interleave (X : List (Fin S.types)) : SiteMatrix 𝕜 S (X ++ X) (dbl X) :=
  signedPerm (ilvIdx X) (fun x => sgn 𝕜 (ilvExp X x))

/-- The interleaving index map is injective. -/
theorem ilvIdx_injective : ∀ X : List (Fin S.types), Function.Injective (ilvIdx (S := S) X)
  | [] => fun _ _ h => h
  | t :: X => by
    intro x x' h
    have h1 : x.1 = x'.1 := by
      have := congrArg Prod.fst h
      exact this
    have h2 : (moveIdx X t X x.2).1 = (moveIdx X t X x'.2).1 := congrArg (fun z => z.2.1) h
    have h3 : ilvIdx X (moveIdx X t X x.2).2 = ilvIdx X (moveIdx X t X x'.2).2 :=
      congrArg (fun z => z.2.2) h
    have h4 := ilvIdx_injective X h3
    have h5 : moveIdx X t X x.2 = moveIdx X t X x'.2 := Prod.ext h2 h4
    exact Prod.ext h1 (moveIdx_injective X t X h5)

/-- The interleaving of `t :: X`, through the interleaving of `X`. -/
theorem interleave_cons (t : Fin S.types) (X : List (Fin S.types)) :
    (interleave (t :: X) : SiteMatrix 𝕜 S _ _) =
      siteKron (1 : SiteMatrix 𝕜 S [t] [t])
        (mulM (B := WordSiteIdx S (t :: (X ++ X)))
          (siteKron (1 : SiteMatrix 𝕜 S [t] [t]) (interleave X)) (moveLeft X t X)) := by
  unfold mulM
  rw [interleave, interleave, moveLeft, siteKron_one_signedPerm, signedPerm_mul,
    siteKron_one_signedPerm]
  unfold signedPerm
  ext y x
  simp only [Matrix.of_apply]
  congr 1
  · change sgn 𝕜 (moveExp X t X x.2 + ilvExp X (moveIdx X t X x.2).2) =
      sgn 𝕜 (ilvExp X (moveIdx X t X x.2).2) * sgn 𝕜 (moveExp X t X x.2)
    rw [sgn_add, mul_comm]

end Moves

namespace ActualCollection

open Moves

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {S : SiteAlphabet}
  {conj : L.K →+* L.K} (C : ActualCollection L S conj)

/-- **Moving a letter left is actual.** -/
theorem moveLeft_mem : ∀ (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types)),
    (moveLeft U t W : SiteTensor L S _ _) ∈ C.actual (U ++ t :: W) (t :: (U ++ W))
  | [], t, W => by
    have e : @Eq (Matrix (WordSiteIdx S (t :: W)) (WordSiteIdx S (t :: W)) L.K)
        (moveLeft [] t W) 1 := by
      rw [one_eq_signedPerm]
      rfl
    exact e ▸ C.id_mem (t :: W)
  | a :: U, t, W => by
    rw [moveLeft_cons]
    exact C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem [a]) (moveLeft_mem U t W))
      (C.tensor_mem _ _ (C.swap_mem a t) (C.id_mem _))

/-- **The graded shuffle of two copies is actual.** -/
theorem interleave_mem : ∀ X : List (Fin S.types),
    (interleave X : SiteTensor L S _ _) ∈ C.actual (X ++ X) (dbl X)
  | [] => by
    have e : @Eq (Matrix (WordSiteIdx S []) (WordSiteIdx S []) L.K) (interleave []) 1 := by
      rw [one_eq_signedPerm]
      rfl
    exact e ▸ C.id_mem []
  | t :: X => by
    rw [interleave_cons]
    exact C.tensor_mem _ _ (C.id_mem [t])
      (C.comp_mem _ _ (C.moveLeft_mem X t X) (C.tensor_mem _ _ (C.id_mem [t]) (interleave_mem X)))

end ActualCollection

end SymPlGH.Evaluation.Odd.Overlap

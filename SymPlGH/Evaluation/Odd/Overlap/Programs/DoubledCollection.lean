module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestDoubling
public import SymPlGH.Evaluation.Odd.Overlap.Programs.GradedMoves

/-!
# The doubled actual collection

See Lemma 15.23.

A doubled site is `End(H)` for a site `H = End(S)`; it is identified with `H ⊗ H` by
`|E_{ab}⟩⟨E_{cd}| ↦ E_{ab} ⊗ E_{dc}` (the trace pairing `Tr(E_{dc} E_{c'd'}) = [c = c'][d = d']`
bends the second factor). A word `X` of doubled sites corresponds to the word `dbl X` of sites,
each letter twice (`dblEquiv`, no signs). The doubled collection consists of the tensors whose
transport is actual (`doubledCollection`):

* the product of `End(H)` is the contraction of the two middle legs by `Tr ∘ mul`;
* its unit is the bend `∑ E_{ab} ⊗ E_{ba} = mul^† (1)`, its trace is `Tr ∘ mul`;
* the graded exchange of two doubled sites is the exchange of the two pairs, a composite of
  graded moves (`Moves.moveLeft`).

This is the opposite-algebra construction of the text written in the coordinates `H ⊗ H`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Doubling

open Matrix Moves
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S : SiteAlphabet}

/-! ### Coordinates -/

/-- The quotient of the product encoding is the first coordinate. -/
theorem enc_div {n : ℕ} (a b : Fin n) : (finProdFinEquiv (a, b)).val / n = a.val := by
  have pos : 0 < n := Fin.pos a
  rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt b.isLt, zero_add]

/-- The remainder of the product encoding is the second coordinate. -/
theorem enc_mod {n : ℕ} (a b : Fin n) : (finProdFinEquiv (a, b)).val % n = b.val := by
  rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]

instance (w : List (Fin S.types)) : Fintype (WordSiteIdx (doubledAlphabet S) w) :=
  wordSiteIdxFintype (doubledAlphabet S) w

instance (w : List (Fin S.types)) : DecidableEq (WordSiteIdx (doubledAlphabet S) w) :=
  wordSiteIdxDecEq (doubledAlphabet S) w

/-- The doubled coordinate of a coordinate of `dbl X`: `((a,b),((d,c),…)) ↦ ((ab, cd), …)`. -/
def toDoubled : ∀ X : List (Fin S.types),
    WordSiteIdx S (dbl X) → WordSiteIdx (doubledAlphabet S) X
  | [], _ => ()
  | t :: X, z => ((finProdFinEquiv (m := S.spin t) (n := S.spin t) (z.1.1, z.1.2),
      finProdFinEquiv (m := S.spin t) (n := S.spin t) (z.2.1.2, z.2.1.1)), toDoubled X z.2.2)

/-- The inverse of `toDoubled`. -/
def fromDoubled : ∀ X : List (Fin S.types),
    WordSiteIdx (doubledAlphabet S) X → WordSiteIdx S (dbl X)
  | [], _ => ()
  | t :: X, z =>
    (((finProdFinEquiv (m := S.spin t) (n := S.spin t)).symm z.1.1,
      (((finProdFinEquiv (m := S.spin t) (n := S.spin t)).symm z.1.2).2,
        ((finProdFinEquiv (m := S.spin t) (n := S.spin t)).symm z.1.2).1), fromDoubled X z.2))

/-- Converting to the doubled alphabet and back is the identity. -/
theorem fromDoubled_toDoubled : ∀ (X : List (Fin S.types)) (z : WordSiteIdx S (dbl X)),
    fromDoubled X (toDoubled X z) = z
  | [], _ => rfl
  | t :: X, z => by
    simp only [toDoubled, fromDoubled, Equiv.symm_apply_apply, fromDoubled_toDoubled X z.2.2]

/-- Converting from the doubled alphabet and back is the identity. -/
theorem toDoubled_fromDoubled : ∀ (X : List (Fin S.types))
    (z : WordSiteIdx (doubledAlphabet S) X), toDoubled X (fromDoubled X z) = z
  | [], _ => rfl
  | t :: X, z => by
    simp only [toDoubled, fromDoubled, toDoubled_fromDoubled X z.2]
    exact Prod.ext (Prod.ext (finProdFinEquiv.apply_symm_apply _)
      (finProdFinEquiv.apply_symm_apply _)) rfl

/-- **The coordinates of a doubled word are those of its doubled word of sites.** -/
def dblEquiv (X : List (Fin S.types)) : WordSiteIdx S (dbl X) ≃ WordSiteIdx (doubledAlphabet S) X where
  toFun := toDoubled X
  invFun := fromDoubled X
  left_inv := fromDoubled_toDoubled X
  right_inv := toDoubled_fromDoubled X

/-- The doubled word of a concatenation, letter by letter. -/
def dblAppend : ∀ X X' : List (Fin S.types),
    WordSiteIdx S (dbl (X ++ X')) → WordSiteIdx S (dbl X ++ dbl X')
  | [], _, z => z
  | _ :: X, X', z => (z.1, (z.2.1, dblAppend X X' z.2.2))

/-- The doubled append map is a cast along the equality of doubled words. -/
theorem dblAppend_eq_cast : ∀ (X X' : List (Fin S.types)) (h : dbl (X ++ X') = dbl X ++ dbl X')
    (z : WordSiteIdx S (dbl (X ++ X'))), dblAppend X X' z = cast (congrArg (WordSiteIdx S) h) z
  | [], _, _, _ => rfl
  | t :: X, X', h, z => by
    have h' : dbl (X ++ X') = dbl X ++ dbl X' := by
      simpa [dbl] using h
    have ih := dblAppend_eq_cast X X' h' z.2.2
    change (z.1, (z.2.1, dblAppend X X' z.2.2)) = _
    rw [ih]
    have key : ∀ (A B : List (Fin S.types)) (e : A = B) (e' : t :: t :: A = t :: t :: B)
        (w : WordSiteIdx S (t :: t :: A)),
        cast (congrArg (WordSiteIdx S) e') w = (w.1, (w.2.1, cast (congrArg (WordSiteIdx S) e) w.2.2)) := by
      intro A B e e' w
      subst e
      rfl
    exact (key _ _ h' h z).symm

/-- Doubling commutes with concatenation. -/
theorem dbl_append : ∀ X X' : List (Fin S.types), dbl (X ++ X') = dbl X ++ dbl X'
  | [], _ => rfl
  | t :: X, X' => by simp [dbl, dbl_append X X']

/-- Splitting a doubled index commutes with conversion to the doubled alphabet. -/
theorem siteAppendEquiv_toDoubled : ∀ (X X' : List (Fin S.types)) (z : WordSiteIdx S (dbl (X ++ X'))),
    siteAppendEquiv (doubledAlphabet S) X X' (toDoubled (X ++ X') z) =
      (toDoubled X (siteAppendEquiv S (dbl X) (dbl X') (dblAppend X X' z)).1,
        toDoubled X' (siteAppendEquiv S (dbl X) (dbl X') (dblAppend X X' z)).2)
  | [], _, _ => rfl
  | t :: X, X', z => by
    have ih := siteAppendEquiv_toDoubled X X' z.2.2
    change (((_, _), (siteAppendEquiv (doubledAlphabet S) X X' (toDoubled (X ++ X') z.2.2)).1),
        (siteAppendEquiv (doubledAlphabet S) X X' (toDoubled (X ++ X') z.2.2)).2) = _
    rw [ih]
    rfl

/-! ### Membership along equal words -/

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K}

/-- Actual maps stay actual under transport along equalities of words. -/
theorem actual_cast (C : ActualCollection L S conj) {A A' B B' : List (Fin S.types)}
    (hA : A = A') (hB : B = B') (M : SiteTensor L S A B) (hM : M ∈ C.actual A B) :
    M.submatrix (cast (congrArg (WordSiteIdx S) hB.symm)) (cast (congrArg (WordSiteIdx S) hA.symm)) ∈
      C.actual A' B' := by
  subst hA hB
  exact hM

/-! ### The collection -/

/-- The transport of a doubled tensor to the doubled words of sites. -/
def transport {X Y : List (Fin S.types)} (M : SiteTensor L (doubledAlphabet S) X Y) :
    SiteTensor L S (dbl X) (dbl Y) :=
  M.submatrix (dblEquiv Y) (dblEquiv X)

/-- Transport from the doubled alphabet is multiplicative. -/
theorem transport_mul {X Y Z : List (Fin S.types)} (g : SiteTensor L (doubledAlphabet S) Y Z)
    (f : SiteTensor L (doubledAlphabet S) X Y) :
    transport (g * f) = transport g * transport f := by
  unfold transport
  exact (submatrix_mul_equiv g f _ (dblEquiv Y) _).symm

/-- Transport to the doubled alphabet commutes with site Kronecker products up to reindexing. -/
theorem transport_siteKron {X Y X' Y' : List (Fin S.types)}
    (M : SiteTensor L (doubledAlphabet S) X Y) (N : SiteTensor L (doubledAlphabet S) X' Y') :
    transport (siteKron M N) =
      (siteKron (transport M) (transport N)).submatrix (dblAppend Y Y') (dblAppend X X') := by
  ext y x
  simp only [transport, siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  change M (siteAppendEquiv (doubledAlphabet S) Y Y' (toDoubled (Y ++ Y') y)).1
      (siteAppendEquiv (doubledAlphabet S) X X' (toDoubled (X ++ X') x)).1 *
    N (siteAppendEquiv (doubledAlphabet S) Y Y' (toDoubled (Y ++ Y') y)).2
      (siteAppendEquiv (doubledAlphabet S) X X' (toDoubled (X ++ X') x)).2 = _
  erw [siteAppendEquiv_toDoubled, siteAppendEquiv_toDoubled]
  rfl

/-- Transport sends the identity to the identity. -/
theorem transport_one (X : List (Fin S.types)) :
    transport (1 : SiteTensor L (doubledAlphabet S) X X) = 1 := by
  unfold transport
  exact submatrix_one_equiv (dblEquiv X)

/-- Transport from the doubled alphabet is homogeneous. -/
theorem transport_smul {X Y : List (Fin S.types)} (c : L.K) (M : SiteTensor L (doubledAlphabet S) X Y) :
    transport (c • M) = c • transport M := rfl

/-- Transport commutes with the site adjoint. -/
theorem transport_adj {X Y : List (Fin S.types)} (M : SiteTensor L (doubledAlphabet S) X Y) :
    transport (siteAdj conj M) = siteAdj conj (transport M) := rfl

/-- Transport is injective. -/
theorem transport_injective {X Y : List (Fin S.types)} :
    Function.Injective (transport (L := L) (X := X) (Y := Y)) := by
  intro M N h
  ext y x
  have := congrFun (congrFun h ((dblEquiv Y).symm y)) ((dblEquiv X).symm x)
  simpa [transport] using this

/-- The contraction `Tr ∘ mul : H H → 1`, the positive cap of a site. -/
def cap (t : Fin S.types) : SiteTensor L S [t, t] [] :=
  mulM (B := WordSiteIdx S [t]) (siteTrace t) (siteMul t)

/-- The bend `mul^† (1) = ∑ E_{ab} ⊗ E_{ba} : 1 → H H`, the positive cup of a site. -/
def cup (t : Fin S.types) : SiteTensor L S [] [t, t] :=
  mulM (B := WordSiteIdx S [t]) (siteAdj conj (siteMul t)) (siteUnit t)

/-- The entry of the cap of a site at `x` is `1` when the two halves of `x` are transposed pairs,
    and `0` otherwise. -/
theorem cap_apply (t : Fin S.types) (x : WordSiteIdx S [t, t]) :
    cap (L := L) t () x = if x.1.2 = x.2.1.1 ∧ x.1.1 = x.2.1.2 then 1 else 0 := by
  simp only [cap, mulM, Matrix.mul_apply, siteTrace, siteMul, Matrix.of_apply]
  rw [Finset.sum_eq_single ((x.1.1, x.2.1.2), ())]
  · by_cases h1 : x.1.2 = x.2.1.1 <;> by_cases h2 : x.1.1 = x.2.1.2 <;> simp [h1, h2]
  · rintro ⟨⟨a, b⟩, u⟩ _ hne
    by_cases h : x.1.2 = x.2.1.1 ∧ (a, b).1 = x.1.1 ∧ (a, b).2 = x.2.1.2
    · exact absurd (by obtain ⟨_, h2, h3⟩ := h; simp only at h2 h3; subst h2 h3; rfl) hne
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The entry of the cup of a site at `y` is `1` when the two halves of `y` are transposed pairs,
    and `0` otherwise. -/
theorem cup_apply (t : Fin S.types) (y : WordSiteIdx S [t, t]) :
    cup (L := L) (conj := conj) t y () = if y.1.2 = y.2.1.1 ∧ y.1.1 = y.2.1.2 then 1 else 0 := by
  simp only [cup, mulM, Matrix.mul_apply, siteAdj, siteMul, siteUnit, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.map_apply]
  rw [Finset.sum_eq_single ((y.1.1, y.2.1.2), ())]
  · by_cases h1 : y.1.2 = y.2.1.1 <;> by_cases h2 : y.1.1 = y.2.1.2 <;> simp [h1, h2]
  · rintro ⟨⟨a, b⟩, u⟩ _ hne
    by_cases h : y.1.2 = y.2.1.1 ∧ (a, b).1 = y.1.1 ∧ (a, b).2 = y.2.1.2
    · exact absurd (by obtain ⟨_, h2, h3⟩ := h; simp only at h2 h3; subst h2 h3; rfl) hne
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The entry of a transported doubled tensor at `(y, x)` is the entry of the tensor at the doubled
    indices of `y` and `x`. -/
theorem transport_apply {X Y : List (Fin S.types)} (M : SiteTensor L (doubledAlphabet S) X Y)
    (y : WordSiteIdx S (dbl Y)) (x : WordSiteIdx S (dbl X)) :
    transport M y x = M (toDoubled Y y) (toDoubled X x) := rfl

/-- The entry of a site Kronecker product is the product of the entries of the two factors at the
    split indices. -/
theorem siteKron_apply' {𝕜 : Type} [Field 𝕜] {X Y X' Y' : List (Fin S.types)}
    (f : SiteMatrix 𝕜 S X Y) (g : SiteMatrix 𝕜 S X' Y') (y : WordSiteIdx S (Y ++ Y'))
    (x : WordSiteIdx S (X ++ X')) :
    siteKron f g y x = f (siteAppendEquiv S Y Y' y).1 (siteAppendEquiv S X X' x).1 *
      g (siteAppendEquiv S Y Y' y).2 (siteAppendEquiv S X X' x).2 := rfl

/-- Splitting an index of `t :: U ++ U'` after `t :: U`. -/
theorem siteAppendEquiv_cons_apply (t : Fin S.types) (U U' : List (Fin S.types))
    (z : WordSiteIdx S (t :: U ++ U')) :
    siteAppendEquiv S (t :: U) U' z =
      ((z.1, (siteAppendEquiv S U U' z.2).1), (siteAppendEquiv S U U' z.2).2) := rfl

/-- The entry of the identity on a front site tensored with `N` is the entry of `N` on the tails
    when the front indices agree, and `0` otherwise. -/
theorem kron_one_left {𝕜 : Type} [Field 𝕜] (t : Fin S.types) {X Y : List (Fin S.types)}
    (N : SiteMatrix 𝕜 S X Y) (y : WordSiteIdx S (t :: Y)) (x : WordSiteIdx S (t :: X)) :
    siteKron (1 : SiteMatrix 𝕜 S [t] [t]) N y x = (if y.1 = x.1 then 1 else 0) * N y.2 x.2 := by
  show (1 : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) 𝕜) (y.1, ()) (x.1, ()) * N y.2 x.2 = _
  rw [Matrix.one_apply]
  congr 1
  simp

/-- Entry formula for the cap tensored with the identity. -/
theorem kron_cap_one (t : Fin S.types) (y : WordSiteIdx S [t]) (x : WordSiteIdx S [t, t, t]) :
    siteKron (cap (L := L) t) (1 : SiteTensor L S [t] [t]) y x =
      cap t () (x.1, (x.2.1, ())) * (if y.1 = x.2.2.1 then 1 else 0) := by
  show cap t () (x.1, (x.2.1, ())) *
    (1 : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) L.K) (y.1, ()) (x.2.2.1, ()) = _
  rw [Matrix.one_apply]
  congr 1
  simp

/-- Transport sends the site multiplication of the doubled alphabet to the corresponding doubled
    map. -/
theorem transport_siteMul (t : Fin S.types) :
    transport (siteMul (S := doubledAlphabet S) t : SiteTensor L (doubledAlphabet S) [t, t] [t]) =
      siteKron (1 : SiteTensor L S [t] [t]) (siteKron (cap t) (1 : SiteTensor L S [t] [t])) := by
  ext ⟨⟨a, b⟩, ⟨⟨d, c⟩, ⟨⟩⟩⟩ ⟨⟨a1, b1⟩, ⟨⟨d1, c1⟩, ⟨⟨a2, b2⟩, ⟨⟨d2, c2⟩, ⟨⟩⟩⟩⟩⟩
  rw [transport_apply, kron_one_left, kron_cap_one, cap_apply]
  simp only [toDoubled, siteMul, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : c1 = a2 <;> by_cases h2 : d1 = b2 <;> by_cases h3 : a = a1 <;>
    by_cases h4 : b = b1 <;> by_cases h5 : c = c2 <;> by_cases h6 : d = d2 <;>
    simp [h1, h2, h3, h4, h5, h6]

/-- Transport sends the site unit of the doubled alphabet to the corresponding doubled map. -/
theorem transport_siteUnit (t : Fin S.types) :
    transport (siteUnit (S := doubledAlphabet S) t : SiteTensor L (doubledAlphabet S) [] [t]) =
      cup (conj := conj) t := by
  ext ⟨⟨a, b⟩, ⟨⟨d, c⟩, ⟨⟩⟩⟩ ⟨⟩
  rw [transport_apply, cup_apply]
  simp only [toDoubled, siteUnit, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

/-- Transport sends the site trace of the doubled alphabet to the corresponding doubled map. -/
theorem transport_siteTrace (t : Fin S.types) :
    transport (siteTrace (S := doubledAlphabet S) t : SiteTensor L (doubledAlphabet S) [t] []) =
      cap t := by
  ext ⟨⟩ ⟨⟨a, b⟩, ⟨⟨d, c⟩, ⟨⟩⟩⟩
  rw [transport_apply, cap_apply]
  simp only [toDoubled, siteTrace, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

/-- The parity of a doubled site index is the sum of the parities of its two halves. -/
theorem doubled_siteParity (t : Fin S.types) (a b c d : Fin (S.spin t)) :
    siteParity (doubledAlphabet S) ((finProdFinEquiv (a, b), finProdFinEquiv (c, d)) :
        SiteIdx (doubledAlphabet S) t) =
      siteParity S ((a, b) : SiteIdx S t) + siteParity S ((d, c) : SiteIdx S t) := by
  simp only [siteParity, doubledAlphabet, enc_div, enc_mod]
  ring

/-- Conversion to the doubled alphabet preserves word parity. -/
theorem wordParity_toDoubled : ∀ (X : List (Fin S.types)) (z : WordSiteIdx S (dbl X)),
    wordParity (doubledAlphabet S) (toDoubled X z) = wordParity S z
  | [], _ => rfl
  | t :: X, z => by
    change siteParity (doubledAlphabet S) ((finProdFinEquiv (z.1.1, z.1.2),
        finProdFinEquiv (z.2.1.2, z.2.1.1)) : SiteIdx (doubledAlphabet S) t) +
        wordParity (doubledAlphabet S) (toDoubled X z.2.2) =
      siteParity S z.1 + (siteParity S z.2.1 + wordParity S z.2.2)
    rw [doubled_siteParity, wordParity_toDoubled X z.2.2]
    ring

/-- Transport sends the parity operator of the doubled alphabet to the parity operator of the
    doubled word. -/
theorem transport_parityOp (X : List (Fin S.types)) :
    transport (parityOp (S := doubledAlphabet S) X : SiteTensor L (doubledAlphabet S) X X) =
      parityOp (dbl X) := by
  ext y x
  rw [transport_apply]
  simp only [parityOp, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp [wordParity_toDoubled]
  · have : toDoubled X y ≠ toDoubled X x := fun e => h ((dblEquiv X).injective e)
    simp [h, this]

/-- Transport sends the site swap of the doubled alphabet to the corresponding doubled swap. -/
theorem transport_siteSwap (t t' : Fin S.types) :
    transport (siteSwap (S := doubledAlphabet S) t t' :
        SiteTensor L (doubledAlphabet S) [t, t'] [t', t]) =
      mulM (B := WordSiteIdx S (t' :: ([t, t] ++ [t'])))
        (siteKron (1 : SiteTensor L S [t'] [t']) (moveLeft [t, t] t' []))
        (moveLeft [t, t] t' [t']) := by
  unfold mulM
  rw [moveLeft, moveLeft, siteKron_one_signedPerm, signedPerm_mul]
  ext ⟨⟨a, b⟩, ⟨⟨d, c⟩, ⟨⟨a', b'⟩, ⟨⟨d', c'⟩, ⟨⟩⟩⟩⟩⟩
    ⟨⟨a1, b1⟩, ⟨⟨d1, c1⟩, ⟨⟨a2, b2⟩, ⟨⟨d2, c2⟩, ⟨⟩⟩⟩⟩⟩
  rw [transport_apply]
  simp only [toDoubled, siteSwap, signedPerm, Matrix.of_apply, Function.comp_apply, moveIdx,
    moveExp, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  rw [doubled_siteParity, doubled_siteParity]
  split_ifs with h1 h2 h2
  · rw [← sgn_add]
    congr 1
    ring
  · exact absurd (by tauto) h2
  · exact absurd (by tauto) h1
  · rfl

/-- The reverse transport, a linear map. -/
def untransport (X Y : List (Fin S.types)) :
    SiteTensor L S (dbl X) (dbl Y) →ₗ[L.K] SiteTensor L (doubledAlphabet S) X Y where
  toFun N := N.submatrix (dblEquiv Y).symm (dblEquiv X).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Untransport inverts transport. -/
theorem untransport_transport {X Y : List (Fin S.types)} (M : SiteTensor L (doubledAlphabet S) X Y) :
    untransport X Y (transport M) = M := by
  ext y x
  change M ((dblEquiv Y) ((dblEquiv Y).symm y)) ((dblEquiv X) ((dblEquiv X).symm x)) = M y x
  simp

/-- The cap of a site is actual. -/
theorem cap_mem (C : ActualCollection L S conj) (t : Fin S.types) : cap t ∈ C.actual [t, t] [] :=
  C.comp_mem _ _ (C.mul_mem t) (C.trace_mem t)

/-- The cup of a site is actual. -/
theorem cup_mem (C : ActualCollection L S conj) (t : Fin S.types) :
    cup (conj := conj) t ∈ C.actual [] [t, t] :=
  C.comp_mem _ _ (C.unit_mem t) (C.adj_mem _ (C.mul_mem t))

/-- **The doubled collection**: the doubled tensors whose transport to the doubled words of
sites is actual. -/
def doubledCollection (C : ActualCollection L S conj) :
    ActualCollection L (doubledAlphabet S) conj where
  actual X Y := {M | transport M ∈ C.actual (dbl X) (dbl Y)}
  conj_embedding := C.conj_embedding
  id_mem X := by
    change transport (1 : SiteTensor L (doubledAlphabet S) X X) ∈ C.actual _ _
    rw [transport_one]
    exact C.id_mem _
  comp_mem f g hf hg := by
    change transport (g * f) ∈ C.actual _ _
    rw [transport_mul]
    exact C.comp_mem _ _ hf hg
  tensor_mem {X Y X' Y'} f g hf hg := by
    change transport (siteKron f g) ∈ C.actual _ _
    rw [transport_siteKron]
    have h := actual_cast C (dbl_append (S := S) X X').symm (dbl_append (S := S) Y Y').symm _ (C.tensor_mem (transport f) (transport g) hf hg)
    have eX : (dblAppend (S := S) X X' : WordSiteIdx S (dbl (X ++ X')) → _) =
        cast (congrArg (WordSiteIdx S) (dbl_append (S := S) X X').symm.symm) :=
      funext (dblAppend_eq_cast (S := S) X X' (dbl_append (S := S) X X'))
    have eY : (dblAppend (S := S) Y Y' : WordSiteIdx S (dbl (Y ++ Y')) → _) =
        cast (congrArg (WordSiteIdx S) (dbl_append (S := S) Y Y').symm.symm) :=
      funext (dblAppend_eq_cast (S := S) Y Y' (dbl_append (S := S) Y Y'))
    rw [eX, eY]
    exact h
  adj_mem f hf := by
    change transport (siteAdj conj f) ∈ C.actual _ _
    rw [transport_adj]
    exact C.adj_mem _ hf
  smul_mem c f hc hf := by
    change transport (c • f) ∈ C.actual _ _
    rw [transport_smul]
    exact C.smul_mem _ _ hc hf
  swap_mem t t' := by
    change transport (siteSwap t t') ∈ C.actual _ _
    rw [transport_siteSwap]
    exact C.comp_mem _ _ (C.moveLeft_mem [t, t] t' [t'])
      (C.tensor_mem _ _ (C.id_mem [t']) (C.moveLeft_mem [t, t] t' []))
  mul_mem t := by
    change transport (siteMul t) ∈ C.actual _ _
    rw [transport_siteMul]
    exact C.tensor_mem _ _ (C.id_mem [t]) (C.tensor_mem _ _ (cap_mem C t) (C.id_mem [t]))
  unit_mem t := by
    change transport (siteUnit t) ∈ C.actual _ _
    rw [transport_siteUnit]
    exact cup_mem C t
  trace_mem t := by
    change transport (siteTrace t) ∈ C.actual _ _
    rw [transport_siteTrace]
    exact cap_mem C t
  even {X Y} f hf := by
    have h' : transport (f * parityOp (S := doubledAlphabet S) X) =
        transport (parityOp (S := doubledAlphabet S) Y * f) := by
      erw [transport_mul, transport_mul, transport_parityOp, transport_parityOp]
      exact C.even _ hf
    exact transport_injective h'
  finite X Y := by
    have hfin := C.finite (dbl (S := S) X) (dbl (S := S) Y)
    have himg : (Submodule.map (untransport (S := S) X Y) ''
        (SymPlGH.projectiveRay L.K '' C.actual (dbl (S := S) X) (dbl (S := S) Y))).Finite :=
      Set.Finite.image _ (by convert hfin)
    refine himg.subset ?_
    rintro _ ⟨M, hM, rfl⟩
    refine ⟨SymPlGH.projectiveRay L.K (transport M), ⟨transport M, hM, rfl⟩, ?_⟩
    simp only [SymPlGH.projectiveRay, Submodule.map_span, Set.image_singleton,
      untransport_transport]

end Doubling

end SymPlGH.Evaluation.Odd.Overlap

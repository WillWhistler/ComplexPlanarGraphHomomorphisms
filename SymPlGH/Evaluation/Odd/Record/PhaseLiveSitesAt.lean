module

public import SymPlGH.Evaluation.Odd.Record.WordAlgebra

/-!
# The sites of the phase data at a member

Lemma 15.24 (the phase program is asked on the blocks that are read), Lemma 15.17 (on every verifying component
`H_Y = End(S_Y)`, under its supports).

At a member of the phase calculation (`PhaseComp`) some pieces are dead: every actual map through such a piece
vanishes. The site alphabet of the phase data at the member (`PhaseComp.liveAlphabet`) keeps the pieces and their
parities and gives a dead piece the spin dimension zero, so a word with a dead piece has no coordinates there
(`PhaseComp.isEmpty_liveIdx`). On a word of live pieces the coordinates of the two alphabets agree
(`PhaseComp.liveIdx`), and the transport of site matrices along this agreement (`PhaseComp.liveMat`) commutes with
products and units, tensor products, adjoints, the structure tensors of the sites and the parity operators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteMatrix SiteIdx WordSiteIdx WordSiteIdxOf siteAppendEquiv
  siteParity wordParity siteKron siteAdj siteSwap siteMul siteUnit siteTrace parityOp sgn)

namespace PhaseComp

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerShared R laws} {A : PhaseAction S}
  (C : PhaseComp A)

open Classical in
/-- The spin dimension of a piece at the member: zero on a dead piece. -/
def liveSpin (p : Fin S.pieces) : ℕ := if C.Live p then S.spin p else 0

/-- **The sites of the phase data at the member** (Section 15): the pieces with their parities, a dead piece of
spin dimension zero. -/
abbrev liveAlphabet : SiteAlphabet := ⟨S.pieces, C.liveSpin, S.parity⟩

variable {C}

/-- At a live piece the live spin is the spin. -/
theorem liveSpin_of_live {p : Fin S.pieces} (h : C.Live p) : C.liveSpin p = S.spin p := by
  classical
  unfold liveSpin
  exact ite_eq_left h

/-- At a dead piece the live spin is zero. -/
theorem liveSpin_of_dead {p : Fin S.pieces} (h : ¬ C.Live p) : C.liveSpin p = 0 := by
  classical
  unfold liveSpin
  exact ite_eq_right h

/-- **A word with a dead piece has no coordinates in the live alphabet.** -/
theorem isEmpty_liveIdx : ∀ {X : List (Fin S.pieces)}, ¬ C.LiveWord X → IsEmpty (WordSiteIdx C.liveAlphabet X)
  | [], h => absurd (C.liveWord_nil) h
  | t :: X, h => by
      by_cases ht : C.Live t
      · have hX : ¬ C.LiveWord X := fun hX => h ((C.liveWord_cons_iff t X).2 ⟨ht, hX⟩)
        have := isEmpty_liveIdx hX
        exact ⟨fun x => isEmptyElim x.2⟩
      · exact ⟨fun x => (Fin.cast (liveSpin_of_dead ht) x.1.1).elim0⟩

/-- The head of a live word is live. -/
theorem live_of_cons {t : Fin S.pieces} {X : List (Fin S.pieces)} (h : C.LiveWord (t :: X)) : C.Live t :=
  ((C.liveWord_cons_iff t X).1 h).1

/-- The tail of a live word is live. -/
theorem liveWord_of_cons {t : Fin S.pieces} {X : List (Fin S.pieces)} (h : C.LiveWord (t :: X)) : C.LiveWord X :=
  ((C.liveWord_cons_iff t X).1 h).2

/-- The coordinates of a site of a live piece in the two alphabets. -/
def liveSiteIdx {t : Fin S.pieces} (h : C.Live t) :
    SiteIdx (pieceSites S.spin S.parity) t ≃ SiteIdx C.liveAlphabet t :=
  Equiv.prodCongr (finCongr (liveSpin_of_live h).symm) (finCongr (liveSpin_of_live h).symm)

/-- **The coordinates of a word of live pieces in the two alphabets agree.** -/
def liveIdx : ∀ (X : List (Fin S.pieces)), C.LiveWord X →
    WordSiteIdx (pieceSites S.spin S.parity) X ≃ WordSiteIdx C.liveAlphabet X
  | [], _ => Equiv.refl _
  | _ :: X, h => Equiv.prodCongr (liveSiteIdx (live_of_cons h)) (liveIdx X (liveWord_of_cons h))

/-- The live site index keeps the first coordinate. -/
@[simp] theorem liveSiteIdx_val₁ {t : Fin S.pieces} (h : C.Live t) (x : SiteIdx (pieceSites S.spin S.parity) t) :
    ((liveSiteIdx h x).1 : ℕ) = x.1 := rfl

/-- The live site index keeps the second coordinate. -/
@[simp] theorem liveSiteIdx_val₂ {t : Fin S.pieces} (h : C.Live t) (x : SiteIdx (pieceSites S.spin S.parity) t) :
    ((liveSiteIdx h x).2 : ℕ) = x.2 := rfl

/-- The inverse live site index keeps the first coordinate. -/
@[simp] theorem liveSiteIdx_symm_val₁ {t : Fin S.pieces} (h : C.Live t) (x : SiteIdx C.liveAlphabet t) :
    (((liveSiteIdx h).symm x).1 : ℕ) = x.1 := rfl

/-- The inverse live site index keeps the second coordinate. -/
@[simp] theorem liveSiteIdx_symm_val₂ {t : Fin S.pieces} (h : C.Live t) (x : SiteIdx C.liveAlphabet t) :
    (((liveSiteIdx h).symm x).2 : ℕ) = x.2 := rfl

/-- The live site index preserves site parities. -/
theorem siteParity_liveSiteIdx {t : Fin S.pieces} (h : C.Live t) (x : SiteIdx (pieceSites S.spin S.parity) t) :
    siteParity C.liveAlphabet (liveSiteIdx h x) = siteParity (pieceSites S.spin S.parity) x := rfl

/-- The live word index preserves word parities. -/
theorem wordParity_liveIdx : ∀ (X : List (Fin S.pieces)) (h : C.LiveWord X)
    (z : WordSiteIdx (pieceSites S.spin S.parity) X),
    wordParity C.liveAlphabet (liveIdx X h z) = wordParity (pieceSites S.spin S.parity) z
  | [], _, _ => rfl
  | _ :: X, h, z => by
      show siteParity C.liveAlphabet (liveSiteIdx (live_of_cons h) z.1) +
          wordParity C.liveAlphabet (liveIdx X (liveWord_of_cons h) z.2) =
        siteParity (pieceSites S.spin S.parity) z.1 + wordParity (pieceSites S.spin S.parity) z.2
      rw [siteParity_liveSiteIdx, wordParity_liveIdx X]

/-- The coordinates of a concatenation of words of live pieces, split in either alphabet. -/
theorem liveIdx_append : ∀ (X X' : List (Fin S.pieces)) (h : C.LiveWord (X ++ X')) (hX : C.LiveWord X)
    (hX' : C.LiveWord X') (z : WordSiteIdx (pieceSites S.spin S.parity) (X ++ X')),
    siteAppendEquiv C.liveAlphabet X X' (liveIdx (X ++ X') h z) =
      (liveIdx X hX (siteAppendEquiv (pieceSites S.spin S.parity) X X' z).1,
        liveIdx X' hX' (siteAppendEquiv (pieceSites S.spin S.parity) X X' z).2)
  | [], X', _, _, _, z => rfl
  | _ :: X, X', h, hX, hX', z => by
      have ih := liveIdx_append X X' (liveWord_of_cons h) (liveWord_of_cons hX) hX' z.2
      show ((liveSiteIdx (live_of_cons h) z.1,
            (siteAppendEquiv C.liveAlphabet X X' (liveIdx (X ++ X') (liveWord_of_cons h) z.2)).1),
          (siteAppendEquiv C.liveAlphabet X X' (liveIdx (X ++ X') (liveWord_of_cons h) z.2)).2) =
        ((liveSiteIdx (live_of_cons hX) z.1,
            liveIdx X (liveWord_of_cons hX) (siteAppendEquiv (pieceSites S.spin S.parity) X X' z.2).1),
          liveIdx X' hX' (siteAppendEquiv (pieceSites S.spin S.parity) X X' z.2).2)
      rw [ih]

/-- The inverse live index of a concatenation splits into the inverse live indices of the parts. -/
theorem liveIdx_append_symm (X X' : List (Fin S.pieces)) (h : C.LiveWord (X ++ X')) (hX : C.LiveWord X)
    (hX' : C.LiveWord X') (y : WordSiteIdx C.liveAlphabet (X ++ X')) :
    (liveIdx (X ++ X') h).symm y = (siteAppendEquiv (pieceSites S.spin S.parity) X X').symm
      ((liveIdx X hX).symm (siteAppendEquiv C.liveAlphabet X X' y).1,
        (liveIdx X' hX').symm (siteAppendEquiv C.liveAlphabet X X' y).2) := by
  apply (liveIdx (X ++ X') h).injective
  rw [Equiv.apply_symm_apply]
  apply (siteAppendEquiv C.liveAlphabet X X').injective
  rw [liveIdx_append X X' h hX hX', Equiv.apply_symm_apply]
  simp

/-! ## The transport of site matrices -/

/-- **A site matrix between words of live pieces, read in the live alphabet.** -/
def liveMat {𝕜 : Type} {X Y : List (Fin S.pieces)} (hX : C.LiveWord X) (hY : C.LiveWord Y)
    (M : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X Y) : SiteMatrix 𝕜 C.liveAlphabet X Y :=
  M.submatrix (liveIdx Y hY).symm (liveIdx X hX).symm

/-- The transport of site tensors to the live alphabet, as a linear map. -/
def liveMatₗ {L' : ExactFieldPresentation} {X Y : List (Fin S.pieces)} (hX : C.LiveWord X) (hY : C.LiveWord Y) :
    SiteMatrix L'.K (pieceSites S.spin S.parity) X Y →ₗ[L'.K] SiteMatrix L'.K C.liveAlphabet X Y where
  toFun := liveMat hX hY
  map_add' _ _ := by
    ext y x
    rfl
  map_smul' _ _ := by
    ext y x
    rfl

variable {𝕜 : Type}

/-- The entries of the live matrix are the entries of the matrix at the inverse live indices. -/
theorem liveMat_apply {X Y : List (Fin S.pieces)} (hX : C.LiveWord X) (hY : C.LiveWord Y)
    (M : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X Y) (y : WordSiteIdx C.liveAlphabet Y)
    (x : WordSiteIdx C.liveAlphabet X) :
    liveMat hX hY M y x = M ((liveIdx Y hY).symm y) ((liveIdx X hX).symm x) := rfl

/-- Passing to live matrices commutes with scalar multiplication. -/
theorem liveMat_smul [Mul 𝕜] {X Y : List (Fin S.pieces)} (hX : C.LiveWord X) (hY : C.LiveWord Y) (c : 𝕜)
    (M : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X Y) : liveMat hX hY (c • M) = c • liveMat hX hY M := by
  ext y x
  rfl

/-- Passing to live matrices is multiplicative. -/
theorem liveMat_mul [NonUnitalNonAssocSemiring 𝕜] {X Y Z : List (Fin S.pieces)} (hX : C.LiveWord X)
    (hY : C.LiveWord Y) (hZ : C.LiveWord Z) (f : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X Y)
    (g : SiteMatrix 𝕜 (pieceSites S.spin S.parity) Y Z) :
    liveMat hX hZ (g * f) = liveMat hY hZ g * liveMat hX hY f := by
  unfold liveMat
  rw [Matrix.submatrix_mul_equiv]

/-- The live matrix of the identity is the identity. -/
theorem liveMat_one [Zero 𝕜] [One 𝕜] {X : List (Fin S.pieces)} (hX : C.LiveWord X) :
    liveMat hX hX (1 : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X X) = 1 := by
  unfold liveMat
  exact Matrix.submatrix_one_equiv _

/-- Passing to live matrices commutes with the site adjoint. -/
theorem liveMat_siteAdj [Field 𝕜] (conj : 𝕜 →+* 𝕜) {X Y : List (Fin S.pieces)} (hX : C.LiveWord X)
    (hY : C.LiveWord Y) (f : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X Y) :
    liveMat hY hX (siteAdj conj f) = siteAdj conj (liveMat hX hY f) := by
  ext y x
  rfl

/-- Passing to live matrices commutes with the site Kronecker product. -/
theorem liveMat_siteKron [Field 𝕜] {X Y X' Y' : List (Fin S.pieces)} (hX : C.LiveWord X) (hY : C.LiveWord Y)
    (hX' : C.LiveWord X') (hY' : C.LiveWord Y') (hXX : C.LiveWord (X ++ X')) (hYY : C.LiveWord (Y ++ Y'))
    (f : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X Y) (g : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X' Y') :
    liveMat hXX hYY (siteKron f g) = siteKron (liveMat hX hY f) (liveMat hX' hY' g) := by
  ext y x
  simp only [liveMat_apply, siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [liveIdx_append_symm Y Y' hYY hY hY', liveIdx_append_symm X X' hXX hX hX', Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The live matrix of the site product is the site product of the live alphabet. -/
theorem liveMat_siteMul [Field 𝕜] {t : Fin S.pieces} (h2 : C.LiveWord [t, t]) (h1 : C.LiveWord [t]) :
    liveMat h2 h1 (siteMul (𝕜 := 𝕜) (S := pieceSites S.spin S.parity) t) = siteMul (S := C.liveAlphabet) t := by
  ext y x
  simp only [liveMat_apply, siteMul, Matrix.of_apply, Fin.ext_iff]
  rfl

/-- The live matrix of the site unit is the site unit of the live alphabet. -/
theorem liveMat_siteUnit [Field 𝕜] {t : Fin S.pieces} (h0 : C.LiveWord []) (h1 : C.LiveWord [t]) :
    liveMat h0 h1 (siteUnit (𝕜 := 𝕜) (S := pieceSites S.spin S.parity) t) = siteUnit (S := C.liveAlphabet) t := by
  ext y x
  simp only [liveMat_apply, siteUnit, Matrix.of_apply, Fin.ext_iff]
  rfl

/-- The live matrix of the site trace is the site trace of the live alphabet. -/
theorem liveMat_siteTrace [Field 𝕜] {t : Fin S.pieces} (h1 : C.LiveWord [t]) (h0 : C.LiveWord []) :
    liveMat h1 h0 (siteTrace (𝕜 := 𝕜) (S := pieceSites S.spin S.parity) t) = siteTrace (S := C.liveAlphabet) t := by
  ext y x
  simp only [liveMat_apply, siteTrace, Matrix.of_apply, Fin.ext_iff]
  rfl

/-- The live matrix of the site swap is the site swap of the live alphabet. -/
theorem liveMat_siteSwap [Field 𝕜] {t t' : Fin S.pieces} (h : C.LiveWord [t, t']) (h' : C.LiveWord [t', t]) :
    liveMat h h' (siteSwap (𝕜 := 𝕜) (S := pieceSites S.spin S.parity) t t') = siteSwap (S := C.liveAlphabet) t t' := by
  ext y x
  simp only [liveMat_apply, siteSwap, Matrix.of_apply, Prod.ext_iff, Fin.ext_iff]
  rfl

/-- The live matrix of the parity operator is the parity operator of the live alphabet. -/
theorem liveMat_parityOp [Field 𝕜] {X : List (Fin S.pieces)} (hX : C.LiveWord X) :
    liveMat hX hX (parityOp (𝕜 := 𝕜) (S := pieceSites S.spin S.parity) X) = parityOp (S := C.liveAlphabet) X := by
  ext y x
  simp only [liveMat_apply, parityOp, Matrix.diagonal_apply, (liveIdx X hX).symm.injective.eq_iff]
  split_ifs with h
  · subst h
    rw [← wordParity_liveIdx X hX, Equiv.apply_symm_apply]
  · rfl

/-- **An even site matrix between words of live pieces stays even in the live alphabet.** -/
theorem liveMat_even [Field 𝕜] {X Y : List (Fin S.pieces)} (hX : C.LiveWord X) (hY : C.LiveWord Y)
    (f : SiteMatrix 𝕜 (pieceSites S.spin S.parity) X Y)
    (hf : f * parityOp (S := pieceSites S.spin S.parity) X = parityOp (S := pieceSites S.spin S.parity) Y * f) :
    liveMat hX hY f * parityOp (S := C.liveAlphabet) X = parityOp (S := C.liveAlphabet) Y * liveMat hX hY f :=
  calc liveMat hX hY f * parityOp (S := C.liveAlphabet) X
      = liveMat hX hY f * liveMat hX hX (parityOp (S := pieceSites S.spin S.parity) X) := by
        rw [liveMat_parityOp hX]
        rfl
    _ = liveMat hX hY (f * parityOp (S := pieceSites S.spin S.parity) X) := (liveMat_mul hX hX hY _ f).symm
    _ = liveMat hX hY (parityOp (S := pieceSites S.spin S.parity) Y * f) := congrArg (liveMat hX hY) hf
    _ = liveMat hY hY (parityOp (S := pieceSites S.spin S.parity) Y) * liveMat hX hY f := liveMat_mul hX hY hY f _
    _ = parityOp (S := C.liveAlphabet) Y * liveMat hX hY f := by
        rw [liveMat_parityOp hY]
        rfl

end PhaseComp

end SymPlGH.Evaluation.Odd.Record

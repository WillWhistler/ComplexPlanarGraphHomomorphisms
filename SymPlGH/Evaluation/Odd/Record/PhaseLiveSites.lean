module

public import SymPlGH.Evaluation.Odd.Record.LiveWords
public import SymPlGH.Evaluation.Odd.Record.PhaseLiveSitesAt

/-!
# The sites of the phase data at a member

Lemma 15.24 (the phase program is asked on the blocks that are read), Lemma 15.17 (on every verifying component
`H_Y = End(S_Y)`, under its supports).

At a member some pieces are dead: every actual map through such a piece vanishes. The site alphabet of the phase data
at the member (`VerificationData.liveAlphabet`) keeps the pieces and their parities and gives a dead piece the spin
dimension zero, so a word with a dead piece has no coordinates there (`isEmpty_liveIdx`). On a word of live pieces the
coordinates of the two alphabets agree (`VerificationData.liveIdx`), and the transport of site matrices along this
agreement (`VerificationData.liveMat`) commutes with products and units, tensor products, adjoints, the structure
tensors of the sites and the parity operators. These are the forms at the member of the phase calculation of the
verification data (`VerificationData.phaseComp`, `PhaseComp.liveAlphabet`, `PhaseComp.liveIdx`, `PhaseComp.liveMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteMatrix SiteIdx WordSiteIdx WordSiteIdxOf siteAppendEquiv
  siteParity wordParity siteKron siteAdj siteSwap siteMul siteUnit siteTrace parityOp sgn)

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The spin dimension of a piece at the member: zero on a dead piece. -/
abbrev liveSpin (p : Fin V.pieces) : ℕ := V.phaseComp.liveSpin p

/-- **The sites of the phase data at the member** (Section 15): the pieces with their parities, a dead piece of
spin dimension zero. -/
abbrev liveAlphabet : SiteAlphabet := ⟨V.pieces, V.liveSpin, V.parity⟩

variable {V}

/-- At a live piece the live spin is the spin. -/
theorem liveSpin_of_live {p : Fin V.pieces} (h : V.Live p) : V.liveSpin p = V.spin p :=
  PhaseComp.liveSpin_of_live (C := V.phaseComp) h

/-- At a dead piece the live spin is zero. -/
theorem liveSpin_of_dead {p : Fin V.pieces} (h : ¬ V.Live p) : V.liveSpin p = 0 :=
  PhaseComp.liveSpin_of_dead (C := V.phaseComp) h

/-- **A word with a dead piece has no coordinates in the live alphabet.** -/
theorem isEmpty_liveIdx {X : List (Fin V.pieces)} (h : ¬ V.LiveWord X) : IsEmpty (WordSiteIdx V.liveAlphabet X) :=
  PhaseComp.isEmpty_liveIdx (C := V.phaseComp) h

/-- The head of a live word is live. -/
theorem live_of_cons {t : Fin V.pieces} {X : List (Fin V.pieces)} (h : V.LiveWord (t :: X)) : V.Live t :=
  PhaseComp.live_of_cons (C := V.phaseComp) h

/-- The tail of a live word is live. -/
theorem liveWord_of_cons {t : Fin V.pieces} {X : List (Fin V.pieces)} (h : V.LiveWord (t :: X)) : V.LiveWord X :=
  PhaseComp.liveWord_of_cons (C := V.phaseComp) h

/-- The coordinates of a site of a live piece in the two alphabets. -/
abbrev liveSiteIdx {t : Fin V.pieces} (h : V.Live t) :
    SiteIdx (pieceSites V.spin V.parity) t ≃ SiteIdx V.liveAlphabet t :=
  PhaseComp.liveSiteIdx (C := V.phaseComp) h

/-- **The coordinates of a word of live pieces in the two alphabets agree.** -/
abbrev liveIdx (X : List (Fin V.pieces)) (h : V.LiveWord X) :
    WordSiteIdx (pieceSites V.spin V.parity) X ≃ WordSiteIdx V.liveAlphabet X :=
  PhaseComp.liveIdx (C := V.phaseComp) X h

/-- The live site index keeps the first coordinate. -/
@[simp] theorem liveSiteIdx_val₁ {t : Fin V.pieces} (h : V.Live t) (x : SiteIdx (pieceSites V.spin V.parity) t) :
    ((liveSiteIdx h x).1 : ℕ) = x.1 := rfl

/-- The live site index keeps the second coordinate. -/
@[simp] theorem liveSiteIdx_val₂ {t : Fin V.pieces} (h : V.Live t) (x : SiteIdx (pieceSites V.spin V.parity) t) :
    ((liveSiteIdx h x).2 : ℕ) = x.2 := rfl

/-- The inverse live site index keeps the first coordinate. -/
@[simp] theorem liveSiteIdx_symm_val₁ {t : Fin V.pieces} (h : V.Live t) (x : SiteIdx V.liveAlphabet t) :
    (((liveSiteIdx h).symm x).1 : ℕ) = x.1 := rfl

/-- The inverse live site index keeps the second coordinate. -/
@[simp] theorem liveSiteIdx_symm_val₂ {t : Fin V.pieces} (h : V.Live t) (x : SiteIdx V.liveAlphabet t) :
    (((liveSiteIdx h).symm x).2 : ℕ) = x.2 := rfl

/-- The live site index preserves site parities. -/
theorem siteParity_liveSiteIdx {t : Fin V.pieces} (h : V.Live t) (x : SiteIdx (pieceSites V.spin V.parity) t) :
    siteParity V.liveAlphabet (liveSiteIdx h x) = siteParity (pieceSites V.spin V.parity) x := rfl

/-- The live word index preserves word parities. -/
theorem wordParity_liveIdx (X : List (Fin V.pieces)) (h : V.LiveWord X)
    (z : WordSiteIdx (pieceSites V.spin V.parity) X) :
    wordParity V.liveAlphabet (liveIdx X h z) = wordParity (pieceSites V.spin V.parity) z :=
  PhaseComp.wordParity_liveIdx (C := V.phaseComp) X h z

/-- The coordinates of a concatenation of words of live pieces, split in either alphabet. -/
theorem liveIdx_append (X X' : List (Fin V.pieces)) (h : V.LiveWord (X ++ X')) (hX : V.LiveWord X)
    (hX' : V.LiveWord X') (z : WordSiteIdx (pieceSites V.spin V.parity) (X ++ X')) :
    siteAppendEquiv V.liveAlphabet X X' (liveIdx (X ++ X') h z) =
      (liveIdx X hX (siteAppendEquiv (pieceSites V.spin V.parity) X X' z).1,
        liveIdx X' hX' (siteAppendEquiv (pieceSites V.spin V.parity) X X' z).2) :=
  PhaseComp.liveIdx_append (C := V.phaseComp) X X' h hX hX' z

/-- The inverse live index of a concatenation splits into the inverse live indices of the parts. -/
theorem liveIdx_append_symm (X X' : List (Fin V.pieces)) (h : V.LiveWord (X ++ X')) (hX : V.LiveWord X)
    (hX' : V.LiveWord X') (y : WordSiteIdx V.liveAlphabet (X ++ X')) :
    (liveIdx (X ++ X') h).symm y = (siteAppendEquiv (pieceSites V.spin V.parity) X X').symm
      ((liveIdx X hX).symm (siteAppendEquiv V.liveAlphabet X X' y).1,
        (liveIdx X' hX').symm (siteAppendEquiv V.liveAlphabet X X' y).2) :=
  PhaseComp.liveIdx_append_symm (C := V.phaseComp) X X' h hX hX' y

/-! ## The transport of site matrices -/

/-- **A site matrix between words of live pieces, read in the live alphabet.** -/
abbrev liveMat {𝕜 : Type} {X Y : List (Fin V.pieces)} (hX : V.LiveWord X) (hY : V.LiveWord Y)
    (M : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X Y) : SiteMatrix 𝕜 V.liveAlphabet X Y :=
  PhaseComp.liveMat (C := V.phaseComp) hX hY M

/-- The transport of site tensors to the live alphabet, as a linear map. -/
abbrev liveMatₗ {L' : ExactFieldPresentation} {X Y : List (Fin V.pieces)} (hX : V.LiveWord X) (hY : V.LiveWord Y) :
    SiteMatrix L'.K (pieceSites V.spin V.parity) X Y →ₗ[L'.K] SiteMatrix L'.K V.liveAlphabet X Y :=
  PhaseComp.liveMatₗ (C := V.phaseComp) hX hY

variable {𝕜 : Type}

/-- The entries of the live matrix are the entries of the matrix at the inverse live indices. -/
theorem liveMat_apply {X Y : List (Fin V.pieces)} (hX : V.LiveWord X) (hY : V.LiveWord Y)
    (M : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X Y) (y : WordSiteIdx V.liveAlphabet Y)
    (x : WordSiteIdx V.liveAlphabet X) :
    liveMat hX hY M y x = M ((liveIdx Y hY).symm y) ((liveIdx X hX).symm x) := rfl

/-- Passing to live matrices commutes with scalar multiplication. -/
theorem liveMat_smul [Mul 𝕜] {X Y : List (Fin V.pieces)} (hX : V.LiveWord X) (hY : V.LiveWord Y) (c : 𝕜)
    (M : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X Y) : liveMat hX hY (c • M) = c • liveMat hX hY M :=
  PhaseComp.liveMat_smul (C := V.phaseComp) hX hY c M

/-- Passing to live matrices is multiplicative. -/
theorem liveMat_mul [NonUnitalNonAssocSemiring 𝕜] {X Y Z : List (Fin V.pieces)} (hX : V.LiveWord X)
    (hY : V.LiveWord Y) (hZ : V.LiveWord Z) (f : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X Y)
    (g : SiteMatrix 𝕜 (pieceSites V.spin V.parity) Y Z) :
    liveMat hX hZ (g * f) = liveMat hY hZ g * liveMat hX hY f :=
  PhaseComp.liveMat_mul (C := V.phaseComp) hX hY hZ f g

/-- The live matrix of the identity is the identity. -/
theorem liveMat_one [Zero 𝕜] [One 𝕜] {X : List (Fin V.pieces)} (hX : V.LiveWord X) :
    liveMat hX hX (1 : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X X) = 1 :=
  PhaseComp.liveMat_one (C := V.phaseComp) hX

/-- Passing to live matrices commutes with the site adjoint. -/
theorem liveMat_siteAdj [Field 𝕜] (conj : 𝕜 →+* 𝕜) {X Y : List (Fin V.pieces)} (hX : V.LiveWord X)
    (hY : V.LiveWord Y) (f : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X Y) :
    liveMat hY hX (siteAdj conj f) = siteAdj conj (liveMat hX hY f) :=
  PhaseComp.liveMat_siteAdj (C := V.phaseComp) conj hX hY f

/-- Passing to live matrices commutes with the site Kronecker product. -/
theorem liveMat_siteKron [Field 𝕜] {X Y X' Y' : List (Fin V.pieces)} (hX : V.LiveWord X) (hY : V.LiveWord Y)
    (hX' : V.LiveWord X') (hY' : V.LiveWord Y') (hXX : V.LiveWord (X ++ X')) (hYY : V.LiveWord (Y ++ Y'))
    (f : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X Y) (g : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X' Y') :
    liveMat hXX hYY (siteKron f g) = siteKron (liveMat hX hY f) (liveMat hX' hY' g) :=
  PhaseComp.liveMat_siteKron (C := V.phaseComp) hX hY hX' hY' hXX hYY f g

/-- The live matrix of the site product is the site product of the live alphabet. -/
theorem liveMat_siteMul [Field 𝕜] {t : Fin V.pieces} (h2 : V.LiveWord [t, t]) (h1 : V.LiveWord [t]) :
    liveMat h2 h1 (siteMul (𝕜 := 𝕜) (S := pieceSites V.spin V.parity) t) = siteMul (S := V.liveAlphabet) t :=
  PhaseComp.liveMat_siteMul (C := V.phaseComp) h2 h1

/-- The live matrix of the site unit is the site unit of the live alphabet. -/
theorem liveMat_siteUnit [Field 𝕜] {t : Fin V.pieces} (h0 : V.LiveWord []) (h1 : V.LiveWord [t]) :
    liveMat h0 h1 (siteUnit (𝕜 := 𝕜) (S := pieceSites V.spin V.parity) t) = siteUnit (S := V.liveAlphabet) t :=
  PhaseComp.liveMat_siteUnit (C := V.phaseComp) h0 h1

/-- The live matrix of the site trace is the site trace of the live alphabet. -/
theorem liveMat_siteTrace [Field 𝕜] {t : Fin V.pieces} (h1 : V.LiveWord [t]) (h0 : V.LiveWord []) :
    liveMat h1 h0 (siteTrace (𝕜 := 𝕜) (S := pieceSites V.spin V.parity) t) = siteTrace (S := V.liveAlphabet) t :=
  PhaseComp.liveMat_siteTrace (C := V.phaseComp) h1 h0

/-- The live matrix of the site swap is the site swap of the live alphabet. -/
theorem liveMat_siteSwap [Field 𝕜] {t t' : Fin V.pieces} (h : V.LiveWord [t, t']) (h' : V.LiveWord [t', t]) :
    liveMat h h' (siteSwap (𝕜 := 𝕜) (S := pieceSites V.spin V.parity) t t') = siteSwap (S := V.liveAlphabet) t t' :=
  PhaseComp.liveMat_siteSwap (C := V.phaseComp) h h'

/-- The live matrix of the parity operator is the parity operator of the live alphabet. -/
theorem liveMat_parityOp [Field 𝕜] {X : List (Fin V.pieces)} (hX : V.LiveWord X) :
    liveMat hX hX (parityOp (𝕜 := 𝕜) (S := pieceSites V.spin V.parity) X) = parityOp (S := V.liveAlphabet) X :=
  PhaseComp.liveMat_parityOp (C := V.phaseComp) hX

/-- **An even site matrix between words of live pieces stays even in the live alphabet.** -/
theorem liveMat_even [Field 𝕜] {X Y : List (Fin V.pieces)} (hX : V.LiveWord X) (hY : V.LiveWord Y)
    (f : SiteMatrix 𝕜 (pieceSites V.spin V.parity) X Y)
    (hf : f * parityOp (S := pieceSites V.spin V.parity) X = parityOp (S := pieceSites V.spin V.parity) Y * f) :
    liveMat hX hY f * parityOp (S := V.liveAlphabet) X = parityOp (S := V.liveAlphabet) Y * liveMat hX hY f :=
  PhaseComp.liveMat_even (C := V.phaseComp) hX hY f hf

end VerificationData

end SymPlGH.Evaluation.Odd.Record

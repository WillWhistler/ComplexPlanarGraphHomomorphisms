module

public import SymPlGH.Evaluation.Odd.Record.FrobRangesSum
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Evaluation.Odd.Codes.FrobReader
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The placement of the new codes of Theorem 13.16 and Lemma 13.19 on the local palette

Lemma 15.16 (the bundles have realisable half-passages through `V` and `Vᵛ`, with the source identification, and
realisable mutual symmetries, also with the old codes), Lemma 15.17 (the comparison code `J` of each fused letter: the
action of the point `λ` of the opened `J` at `(i, j)` is the orthogonal projection of `Y_(ij)`, and the projections of
the distinct points sum to `I`; the reader and its adjoint are realisable), Lemma 15.8,
Theorem 13.16 and Lemmas 13.19 and 13.28.

The new codes of the verification component as codes of Theorem 13.16 and Lemma 13.19
(`FrobNewCodes`) are placed on the local palette by
`FrobNewCodes.Placement`: the new codes placed by ranges of member projections (`CodeRanges`, with their half-passages
through the letters of charge `±1`) with the identity of the range of every code a member, the passages of the outer
codes through the new codes as members between the class charts and the range charts, and the source identification
of the new codes at grade one. The carrier of the pair of a fused letter over a family (`frobPairCarrier`) is the
tensor of the carriers of its two letters; the comparison codes act on it at the places of the frame.

* `FrobNewCodes.Placement.familyRanges`: the extended family placed by ranges, the outer codes by their own placement
  (`CodeRanges.ofPlacement`) and the new codes by theirs, the mixed passages lifted to the ambient words; the
  identities of the ranges of all its codes are members (`familyRanges_full`), the input of the member frame placed by
  ranges (`CodeRanges.framePlacement`) and of its members (`CodeRanges.frobStateMembers`,
  `CodeRanges.frobRootPieces`);
* `FrobNewCodes.Placement.ofRanges`: a placement from the mixed passages as compressions of members between the ambient
  words;
* `NewCodes.Placement.toFrob`: a placement of the new codes of the literal route is a placement of its new codes as
  codes of Theorem 13.16 and Lemma 13.19; `NewCodes.Placement.toFrobReader`: a reader of a pair over
  the literal route is one over the
  codes of Theorem 13.16 and Lemma 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

/-- **A member at two range charts is, conjugated by the isometries, a member at the ambient charts.** -/
theorem CodeRanges.bank_of_rangeCharts {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I']
    [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → (Lp).PortCurrent}
    {p' : Fin b → (Lp).PortCurrent} {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}
    {E : Matrix I I' ℂ} {E' : Matrix J J' ℂ} {X : Matrix J' I' ℂ}
    (h : X ∈ (Lp).currentCodeMapBank u v p p' (A * E) (B * E')) :
    E' * X * Eᴴ ∈ (Lp).currentCodeMapBank u v p p' A B := by
  obtain ⟨G, g, live, hG⟩ := h
  exact ⟨G, g, live, by rw [hG, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

/-- **A matrix beside a code conjugated by the isometry of the code** into its ambient coordinates. -/
def CodeRanges.besideEmb {I J J' : Type} [Fintype I] [DecidableEq I] [Fintype J'] (E : Matrix J J' ℂ)
    (X : Matrix (J' × I) (I × J') ℂ) : Matrix (J × I) (I × J) ℂ :=
  (E ⊗ₖ (1 : Matrix I I ℂ)) * X * ((1 : Matrix I I ℂ) ⊗ₖ E)ᴴ

/-- A matrix beside a code conjugated by an isometry compresses back to the matrix. -/
theorem CodeRanges.besideEmb_compress {I J J' : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype J']
    [DecidableEq J'] {E : Matrix J J' ℂ} (hE : Eᴴ * E = 1) (X : Matrix (J' × I) (I × J') ℂ) :
    (E ⊗ₖ (1 : Matrix I I ℂ))ᴴ * CodeRanges.besideEmb E X * ((1 : Matrix I I ℂ) ⊗ₖ E) = X := by
  unfold CodeRanges.besideEmb
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, hE, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]

/-- **A member beside a range chart is, conjugated by the isometry, a member beside the ambient chart.** -/
theorem CodeRanges.bank_besideEmb {a b : ℕ} {I J J' : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype J']
    {u : Fin (a + b) → Bool} {v : Fin (b + a) → Bool} {p : Fin (a + b) → (Lp).PortCurrent}
    {p' : Fin (b + a) → (Lp).PortCurrent} {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {E : Matrix J J' ℂ} {X : Matrix (J' × I) (I × J') ℂ}
    (h : X ∈ (Lp).currentCodeMapBank u v p p' (orderedProductChart A (B * E)) (orderedProductChart (B * E) A)) :
    CodeRanges.besideEmb E X ∈
      (Lp).currentCodeMapBank u v p p' (orderedProductChart A B) (orderedProductChart B A) := by
  apply CodeRanges.bank_of_rangeCharts
  rwa [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker, Matrix.mul_one]

variable (period) in
/-- **The carrier of the pair word of a fused letter** over a family of codes of Theorem 13.16 and
Lemma 13.19 (for Lemma 15.17): the tensor of
the carriers of its letters `l(s, e) l(s, −e)` (`e = 1` on the shore `true`, `e = −1` on the shore `false`). -/
abbrev frobPairCarrier {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (V W : ℕ → F.Carrier (Fin q))
    (j : Fin 2) : F.Carrier (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) :=
  (chargedSel period V W (Charged.chargeOf period (Charged.dletter period (decide (j = 1))
    (ExpansionTable.pairDeg period (decide (j = 1)))))).tensor
    ((chargedSel period V W (Charged.chargeOf period (Charged.dletter period (decide (j = 1))
      (ExpansionTable.pairDegV period (decide (j = 1)))))).tensor
      (FrobCodeFamily.Carrier.unitC F))

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

/-- At a letter of charge `±1` the carrier of the family passes an outer code as the outer carrier. -/
theorem chargedSel_pass_inl (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) (s : Bool) :
    (chargedSel period N.V' N.W' (Charged.chargeOf period a)).pass (Sum.inl s) =
      (chargedSel period (fun m => (S.V m).toFrob) (fun m => (S.W m).toFrob) (Charged.chargeOf period a)).pass s := by
  unfold chargedSel
  split
  · exact N.V'_pass_inl ⟨_, Charged.isKeptGrade_grade period ha⟩ s
  · exact N.W'_pass_inl ⟨_, Charged.isKeptGrade_val period ha⟩ s

/-- At a letter of charge `±1` the carrier of the family passes a new code by the half-passages of the new codes. -/
theorem chargedSel_pass_inr (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) (t : N.τ) :
    (chargedSel period N.V' N.W' (Charged.chargeOf period a)).pass (Sum.inr t) =
      (chargedSel period N.passV' N.passW' (Charged.chargeOf period a)).pass t := by
  unfold chargedSel
  split
  · exact Charged.keptSum_pass_inr N.mixed period _ _ _ _ ⟨_, Charged.isKeptGrade_grade period ha⟩ t
  · exact Charged.keptSum_pass_inr N.mixed period _ _ _ _ ⟨_, Charged.isKeptGrade_val period ha⟩ t

/-- **The placement of the new codes of Theorem 13.16 and Lemma 13.19 on the local palette**
(Lemmas 17.24 and 15.17): the new codes placed by ranges of member projections, with the identity of
the range of every code a
member; the passages of the outer codes through the new codes as members between the class charts and the range
charts; the source identification; and for every fused letter the comparison code `J`, a COPY code, with its reader of
the carrier of the pair of the letter, with algebraic entries and actual. -/
structure Placement extends CodeRanges D period N.G N.passV' N.passW' where
  /-- The identity of the range of every new code is a member (for a code with `P = 1`, the member `proj`). -/
  full : ∀ t, emb t * (emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (amb t)) (shores (amb t)) (currents (amb t))
    (currents (amb t)) (ambChart t) (ambChart t)
  /-- The passages of the outer codes through the new codes (Lemma 15.17). -/
  mix : ∀ s t, N.mixed.mix s t ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (outerCodeWord D period s)) (shores (amb t)))
    (Fin.append (shores (amb t)) (shores (outerCodeWord D period s)))
    (Fin.append (currents (outerCodeWord D period s)) (currents (amb t)))
    (Fin.append (currents (amb t)) (currents (outerCodeWord D period s)))
    (orderedProductChart (outerCodeChart S.charts s) (ambChart t * emb t))
    (orderedProductChart (ambChart t * emb t) (outerCodeChart S.charts s))
  /-- **The source identification for the new codes** (Lemma 15.17): the core `H` of the presentation intertwines the
  half-passages of the new codes through the charged carriers of grade one (those of `passV` and `passW` at the kept
  grade `1` when `1 < N`). -/
  source : FrobCodeFamily.Carrier.Hom (N.passV' 1) (N.passW' 1) (core D.presentation)

namespace Placement

variable {N} (Np : N.Placement)

/-- **The passages of the outer codes through the new codes at the ambient words** (for Lemma 15.17): the mixed passages
conjugated by the isometries of the new codes. -/
def mixW (s : Bool) (t : N.τ) : Matrix (Np.I t × S.outer.X s) (S.outer.X s × Np.I t) ℂ :=
  CodeRanges.besideEmb (I := S.outer.X s) (Np.emb t) (N.mixed.mix s t)

/-- The mixed passage at the ambient words compresses to the mixed passage. -/
theorem mixW_eq (s : Bool) (t : N.τ) :
    (Np.emb t ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ))ᴴ * Np.mixW s t *
      ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ Np.emb t) = N.mixed.mix s t :=
  CodeRanges.besideEmb_compress (Np.embIso t) _

/-- The mixed passage at the ambient words is a member between the class charts and the ambient charts. -/
theorem mixW_mem (s : Bool) (t : N.τ) : Np.mixW s t ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (outerCodeWord D period s)) (shores (Np.amb t)))
    (Fin.append (shores (Np.amb t)) (shores (outerCodeWord D period s)))
    (Fin.append (currents (outerCodeWord D period s)) (currents (Np.amb t)))
    (Fin.append (currents (Np.amb t)) (currents (outerCodeWord D period s)))
    (orderedProductChart (outerCodeChart S.charts s) (Np.ambChart t))
    (orderedProductChart (Np.ambChart t) (outerCodeChart S.charts s)) :=
  CodeRanges.bank_besideEmb (Np.mix s t)

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The extended family placed by ranges** (Lemmas 15.17 and 17.24): the outer codes by their placement
on their class charts, the new codes by their ranges, and the passages of the outer codes through the new codes at the
ambient words, the reverse crossings their adjoints (`local_adjoint`). -/
def familyRanges : CodeRanges D period N.family N.V' N.W' :=
  CodeRanges.sumOn (V := fun m => (S.V m).toFrob) (W := fun m => (S.W m).toFrob) (V₂ := N.passV') (W₂ := N.passW')
    N.mixed (CodeRanges.ofPlacement (S.outerCodePlacement xfer roots)) Np.toCodeRanges Np.mixW Np.mixW_mem
    Np.mixW_eq (fun h => local_adjoint C conj keep h) N.V' N.W' N.chargedSel_pass_inl N.chargedSel_pass_inr

/-- **The identity of the range of every code of the extended family is a member**: the identity of the outer codes
and `full` for the new codes. -/
theorem familyRanges_full (x : Bool ⊕ N.τ) :
    (Np.familyRanges xfer roots C conj keep).emb x * ((Np.familyRanges xfer roots C conj keep).emb x)ᴴ ∈
      (Lp).currentCodeMapBank (shores ((Np.familyRanges xfer roots C conj keep).amb x))
        (shores ((Np.familyRanges xfer roots C conj keep).amb x))
        (currents ((Np.familyRanges xfer roots C conj keep).amb x))
        (currents ((Np.familyRanges xfer roots C conj keep).amb x))
        ((Np.familyRanges xfer roots C conj keep).ambChart x) ((Np.familyRanges xfer roots C conj keep).ambChart x) :=
  CodeRanges.sumOn_full _ _ _ _ _ _ _ _ _ _ _ (fun s => CodeRanges.proj_copy _ s) Np.full x

end Placement

variable {N}
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}

/-- **The placement of the new codes of Theorem 13.16 and Lemma 13.19 from chain-side data** (for Lemma 15.17):
the new codes placed by ranges with the identities of their ranges members, the passages of the outer codes through
the new codes as compressions of members between the class charts and the ambient words, and the source
identification. -/
def Placement.ofRanges (Cr : CodeRanges D period N.G N.passV' N.passW')
    (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
      (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
    (xfer : FineToLocal D period X hl hr)
    (mixW : ∀ s t, Matrix (Cr.I t × S.outer.X s) (S.outer.X s × Cr.I t) ℂ)
    (mixMem : ∀ s t, mixW s t ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (shores (Cr.amb t)))
      (Fin.append (shores (Cr.amb t)) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (currents (Cr.amb t)))
      (Fin.append (currents (Cr.amb t)) (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (Cr.ambChart t))
      (orderedProductChart (Cr.ambChart t) (outerCodeChart S.charts s)))
    (mixEq : ∀ s t, (Cr.emb t ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ))ᴴ * mixW s t *
      ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ Cr.emb t) = N.mixed.mix s t)
    (source : FrobCodeFamily.Carrier.Hom (N.passV' 1) (N.passW' 1) (core D.presentation)) :
    N.Placement where
  toCodeRanges := Cr
  full := full
  mix s t := by
    have h := (Lp).currentCodeMapBank_compress
      (orderedProductChart_isometry _ _ (outerCodeChart_iso S.charts s) (Cr.ambIso t))
      (orderedProductChart_isometry _ _ (Cr.ambIso t) (outerCodeChart_iso S.charts s))
      ((Lp).currentCodeMapBank_rangeProj_oneLeft (outerCode_wire xfer S.charts s) (full t)) (mixMem s t)
      ((Lp).currentCodeMapBank_rangeProj_oneRight (full t) (outerCode_wire xfer S.charts s))
    rw [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker, Matrix.mul_one] at h
    rw [← mixEq s t]
    exact h
  source := source

end FrobNewCodes

/-! ## The new codes of the literal route -/

/-- A member between two ordered products with a chart followed by the identity on either side. -/
theorem CodeRanges.bank_mul_one_beside {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {u : Fin (a + b) → Bool} {v : Fin (b + a) → Bool} {p : Fin (a + b) → (Lp).PortCurrent}
    {p' : Fin (b + a) → (Lp).PortCurrent} {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {X : Matrix (J × I) (I × J) ℂ}
    (h : X ∈ (Lp).currentCodeMapBank u v p p' (orderedProductChart A B) (orderedProductChart B A)) :
    X ∈ (Lp).currentCodeMapBank u v p p' (orderedProductChart A (B * (1 : Matrix J J ℂ)))
      (orderedProductChart (B * (1 : Matrix J J ℂ)) A) := by
  rwa [Matrix.mul_one]

/-- The half-passages of the new codes of Theorem 13.16 and Lemma 13.19 of the literal route at a
kept grade are those of the literal
route. -/
theorem NewCodes.toFrob_passV' (N : NewCodes S) (m : Charged.KeptGrade period) :
    N.toFrob.passV' m.1 = (N.passV m.1).toFrob :=
  N.toFrob.passV'_kept m

/-- At a kept grade, the extended left passage of the new codes as Frobenius codes is the left passage made Frobenius.
-/
theorem NewCodes.toFrob_passW' (N : NewCodes S) (m : Charged.KeptGrade period) :
    N.toFrob.passW' m.1 = (N.passW m.1).toFrob :=
  N.toFrob.passW'_kept m

namespace NewCodes.Placement

variable {N : NewCodes S}

variable (Np : N.Placement)

/-- At a letter of charge `±1` the half-passages of the new codes of the literal route are those of their codes of
Theorem 13.16 and Lemma 13.19. -/
theorem toFrob_passSel (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) (t : N.τ) :
    (chargedSel period (fun m => (N.passV m).toFrob) (fun m => (N.passW m).toFrob) (Charged.chargeOf period a)).pass
        t = (chargedSel period N.toFrob.passV' N.toFrob.passW' (Charged.chargeOf period a)).pass t := by
  unfold chargedSel
  split
  · rw [N.toFrob_passV' ⟨_, Charged.isKeptGrade_grade period ha⟩]
  · rw [N.toFrob_passW' ⟨_, Charged.isKeptGrade_val period ha⟩]

include Np in
/-- **The source identification of the new codes of the literal route at their codes of
Theorem 13.16 and Lemma 13.19**: the source
clause at the kept grade one, and any matrix at the literal carriers. -/
theorem toFrob_source : FrobCodeFamily.Carrier.Hom (N.toFrob.passV' 1) (N.toFrob.passW' 1) (core D.presentation) := by
  by_cases h : Charged.IsKeptGrade period 1
  · rw [N.toFrob_passV' ⟨1, h⟩, N.toFrob_passW' ⟨1, h⟩]
    exact Np.source.toFrob
  · unfold FrobNewCodes.passV' FrobNewCodes.passW'
    rw [dite_eq_right h, dite_eq_right h]
    exact FrobCodeFamily.Carrier.literalC_hom _

/-- **A placement of the new codes of the literal route is a placement of its new codes as codes of
Theorem 13.16 and Lemma 13.19**: the
placement by ranges with the identities as isometries (`CodeRanges.ofPlacement`), the identities of the ranges members
since the codes are COPY codes, the same passages of the outer codes and source identification. -/
def toFrob : N.toFrob.Placement where
  toCodeRanges := (CodeRanges.ofPlacement Np.toChargedCodePlacement).congrKept _ _ toFrob_passSel
  full t := CodeRanges.proj_copy (CodeRanges.ofPlacement Np.toChargedCodePlacement) t
  mix s t := CodeRanges.bank_mul_one_beside (Np.mix s t)
  source := Np.toFrob_source

end NewCodes.Placement

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport

/-!
# Lemma 15.75 (T2b): the inverse of the transport along a string at the lifts of words

* `strGraphW`: the graph of the transport along a string, the pairs of maps of the calculus at `e` and at `ẽ` related by
  the rule along the string;
* `wordInvTransport`: **the inverse transport** `τ` from the matrices at `ẽ` to those at `e`: on the maps of the calculus
  at `ẽ`, the map at `e` whose transport it is (the transport along the dual string), extended linearly by a fixed
  projection onto the maps at `ẽ`;
* `wordInvTransport_rel`, `wordInvTransport_mem`, `wordInvTransport_onto`, `wordInvTransport_inj`.

Paper: Lemma 15.75 (T2b); the proof, *properties* (v).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


section Graph

variable (xs : List (Cs.X pieceSort)) (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (e f : Fin k → ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CWe" => calcW M xfer roots conj keep positive d lxfer hpc hper R B B'

/-- **The graph of the transport along a string** at the lifts of the words `U`, `U′`. -/
def strGraphW : Submodule ℂ (CWe e × CWe f) where
  carrier := {p | StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e p.1.1 p.2.1}
  add_mem' := fun ha hb => strRelW_add M xfer roots conj keep positive d lxfer hpc R ha hb
  zero_mem' := strRelW_zero M xfer roots conj keep positive d lxfer hpc R e
  smul_mem' := fun c _ hp => strRelW_smul M xfer roots conj keep positive d lxfer hpc R c hp

/-- The map at `e` of a pair of the graph. -/
def strGraphWFst : strGraphW M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f →ₗ[ℂ] CWe e :=
  (LinearMap.fst ℂ _ _).comp (strGraphW M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f).subtype

/-- The map at `ẽ` of a pair of the graph. -/
def strGraphWSnd : strGraphW M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f →ₗ[ℂ] CWe f :=
  (LinearMap.snd ℂ _ _).comp (strGraphW M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f).subtype

/-- A fixed linear projection of the matrices onto the maps of the calculus at `ẽ`. -/
def calcWProj : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ →ₗ[ℂ] CWe f :=
  Submodule.projectionOnto (CWe f) (Submodule.exists_isCompl (CWe f)).choose
    (Submodule.exists_isCompl (CWe f)).choose_spec

theorem calcWProj_mem (h : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ)
    (hh : h ∈ CWe f) : calcWProj M xfer roots conj keep positive d lxfer hpc hper R B B' f h = ⟨h, hh⟩ :=
  Submodule.projectionOnto_apply_left _ ⟨h, hh⟩

open Classical in
/-- **The inverse of the transport along a string** at the lifts of the words `U`, `U′` (Lemma 15.75 (T2b)): when the
graph of the transport is the graph of a bijection, the map at `e` whose transport is the projection of a matrix onto
the maps at `ẽ`; zero otherwise. -/
noncomputable def wordInvTransport :
    Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ →ₗ[ℂ]
      Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ :=
  if hb : Function.Bijective (strGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f) then
    (CWe e).subtype ∘ₗ strGraphWFst M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f ∘ₗ
      (LinearEquiv.ofBijective _ hb).symm.toLinearMap ∘ₗ calcWProj M xfer roots conj keep positive d lxfer hpc hper R B B' f
  else 0

variable {xs B B' e f}

/-- On a map `h′` of the calculus at `ẽ`, `τ h′` is a map at `e` whose transport is `h′`. -/
theorem wordInvTransport_rel
    (hb : Function.Bijective (strGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f))
    {h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh' : h' ∈ CWe f) :
    wordInvTransport M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f h' ∈ CWe e ∧
      StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e
        (wordInvTransport M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f h') h' := by
  unfold wordInvTransport
  rw [dite_cond_eq_true (eq_true hb)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
  rw [calcWProj_mem M xfer roots conj keep positive d lxfer hpc hper R B B' f h' hh']
  set γ := (LinearEquiv.ofBijective _ hb).symm ⟨h', hh'⟩ with hγ
  have hs : strGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f γ = ⟨h', hh'⟩ :=
    (LinearEquiv.ofBijective _ hb).apply_symm_apply _
  have hrel := γ.2
  have e2 : γ.1.2.1 = h' := congrArg Subtype.val hs
  refine ⟨γ.1.1.2, ?_⟩
  change StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e γ.1.1.1 γ.1.2.1 at hrel
  rw [e2] at hrel
  exact hrel

set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **The graph of the transport along a string is the graph of a bijection** (Lemma 15.75 (T2a), (T2b)), from the
transport through every piece at the cuts of the chain (`hone`) and the counting (`hsurj`, `onePieceW_onto`). -/
theorem strGraphW_bijective {O : OuterOpening (shoreFamily M)}
    (hone : ∀ (x : Cs.X pieceSort) (e e' : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e →
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
      OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' e)
    (hsurj : ∀ (x : Cs.X pieceSort) (e e' : Fin k → ℂ),
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e' →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e →
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
      ∀ h₁ ∈ CWe e', ∃ h ∈ CWe e, OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h₁)
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f) :
    Function.Bijective (strGraphWFst M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f) ∧
      Function.Bijective (strGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R xs B B' e f) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨⟨⟨h, hh⟩, ⟨h', hh'⟩⟩, hr⟩ hk
    have h0 : h = 0 := congrArg Subtype.val hk
    subst h0
    have := strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R xs he hch hh' hr
    subst this
    rfl
  · rintro ⟨h, hh⟩
    obtain ⟨h', hh', hr⟩ := strW_exists M xfer roots conj keep positive d lxfer hpc hper R (O := O) hone xs e f he hch h hh
    exact ⟨⟨(⟨h, hh⟩, ⟨h', hh'⟩), hr⟩, rfl⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨⟨⟨h, hh⟩, ⟨h', hh'⟩⟩, hr⟩ hk
    have h0 : h' = 0 := congrArg Subtype.val hk
    subst h0
    have := strW_snd_zero M xfer roots conj keep positive d lxfer hpc hper R (O := O) hone xs e f he hch h hh hr
    subst this
    rfl
  · rintro ⟨h', hh'⟩
    obtain ⟨h, hh, hr⟩ := strW_surj M xfer roots conj keep positive d lxfer hpc hper R (O := O) hsurj xs e f he hch h' hh'
    exact ⟨⟨(⟨h, hh⟩, ⟨h', hh'⟩), hr⟩, rfl⟩

end Graph

end SymPlGH.Paper.Section15Steps

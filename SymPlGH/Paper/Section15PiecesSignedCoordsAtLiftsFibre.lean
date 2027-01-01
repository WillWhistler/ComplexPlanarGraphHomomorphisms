module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCalc
public import SymPlGH.Paper.Section15PiecesLiftGenerators

/-!
# Lemma 15.44(iii) at the calculus of words over the lifts: the unitary super fibre

The proof of Lemma 15.72 (*the calculus of the lifts*). For the calculus of words over the lifts (`wordLiftCalc`)
with the passages of its letters (`liftPassages`):

* `LiftDuals`: a conjugate letter of every letter with a cup and a cap among the maps of the calculus of the lifts at
  the cut, satisfying the two snake equations (the product `⊗_𝒩` of the lifts, the identities `L_e ⊗ 1`);
  `wordLiftDuals`: the conjugates of the letters of the calculus of words (`NumberedCalculus.Duals`);
* `exists_unitarySuperFibre_lifts`: **Lemma 15.44(iii) at the lifts**: with units of the letters with nonzero Grams
  and closed diagrams scalar on the cut, the ranges of the central words have a unitary super fibre whose parity is
  the identity on every range whose cups are exchanged by the symmetry;
* `exists_unitarySuperFibre_genBundle`: the same at the generating wire of the printed family (`genBundle`, letters
  `Bool`), whose units are those of Lemma 15.44(iii) at the cut (`liftGenerators_unit`).

Paper: Lemma 15.44(iii); the proof of Lemma 15.72 (*the calculus of the lifts*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

variable (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)
  {κ : Type} (gl : κ → LiftObj M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => liftTT M xfer roots conj keep positive d lxfer hpc R gl E

set_option quotPrecheck false in
set_option hygiene false in
local notation "LD" => wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl

set_option quotPrecheck false in
set_option hygiene false in
local notation "LK" => liftPassages M xfer roots conj keep positive d lxfer hpc hper R E gl

/-- **The conjugates of the letters at the lifts**: a conjugate letter of every letter, with a cup and a cap among the
maps of the calculus of the lifts at the cut satisfying the two snake equations. -/
structure LiftDuals where
  dual : κ → κ
  coev : ∀ a, Matrix (LL k [gl a, gl (dual a)]) (LL k []) ℂ
  ev : ∀ a, Matrix (LL k []) (LL k [gl (dual a), gl a]) ℂ
  coev_mem : ∀ a, coev a ∈ (CL E.e).maps [] [gl a, gl (dual a)]
  ev_mem : ∀ a, ev a ∈ (CL E.e).maps [gl (dual a), gl a] []
  zig : ∀ a, @HMul.hMul (Matrix (LL k [gl (dual a)]) (LL k [gl (dual a), gl a, gl (dual a)]) ℂ)
    (Matrix (LL k [gl (dual a), gl a, gl (dual a)]) (LL k [gl (dual a)]) ℂ)
    (Matrix (LL k [gl (dual a)]) (LL k [gl (dual a)]) ℂ) _
    (@id (Matrix (LL k [gl (dual a)]) (LL k [gl (dual a), gl a, gl (dual a)]) ℂ) (LWP (ev a) (Lf [gl (dual a)] E.e)))
    (@id (Matrix (LL k [gl (dual a), gl a, gl (dual a)]) (LL k [gl (dual a)]) ℂ) (LWP (Lf [gl (dual a)] E.e) (coev a))) =
      Lf [gl (dual a)] E.e
  zag : ∀ a, @HMul.hMul (Matrix (LL k [gl a]) (LL k [gl a, gl (dual a), gl a]) ℂ)
    (Matrix (LL k [gl a, gl (dual a), gl a]) (LL k [gl a]) ℂ)
    (Matrix (LL k [gl a]) (LL k [gl a]) ℂ) _
    (@id (Matrix (LL k [gl a]) (LL k [gl a, gl (dual a), gl a]) ℂ) (LWP (Lf [gl a] E.e) (ev a)))
    (@id (Matrix (LL k [gl a, gl (dual a), gl a]) (LL k [gl a]) ℂ) (LWP (coev a) (Lf [gl a] E.e))) =
      Lf [gl a] E.e

variable {M xfer roots conj keep positive d lxfer hpc hper R E gl} in
/-- **The conjugates of the letters of the calculus of words**, read from those at the lifts. -/
def wordLiftDuals (Q : LiftDuals M xfer roots conj keep positive d lxfer hpc hper R E gl) : Duals LC where
  conj := Q.dual
  coev a := TT (rfl : ([] : List κ).map gl = []) (rfl : [a, Q.dual a].map gl = [gl a, gl (Q.dual a)]) (Q.coev a)
  ev a := TT (rfl : [Q.dual a, a].map gl = [gl (Q.dual a), gl a]) (rfl : ([] : List κ).map gl = []) (Q.ev a)
  coev_mor a := liftTT_mem_mors M xfer roots conj keep positive d lxfer hpc hper R E gl (Q.coev_mem a)
  ev_mor a := liftTT_mem_mors M xfer roots conj keep positive d lxfer hpc hper R E gl (Q.ev_mem a)
  zig a := by
    dsimp only [wordLiftCalc]
    rw [idw_wordLiftData,
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
        (wordLeft_cut_comm M xfer roots conj keep positive d lxfer hpc R E ([Q.dual a].map gl)),
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
        (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E (Q.coev_mem a)).1]
    refine (liftTT_mul M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _).trans ?_
    exact congrArg _ (Q.zig a)
  zag a := by
    dsimp only [wordLiftCalc]
    rw [idw_wordLiftData,
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
        (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E (Q.ev_mem a)).1,
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
        (wordLeft_cut_comm M xfer roots conj keep positive d lxfer hpc R E ([a].map gl))]
    refine (liftTT_mul M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _).trans ?_
    exact congrArg _ (Q.zag a)

/-- **Lemma 15.44(iii) at the calculus of words over the lifts**: if every letter has a conjugate (`LiftDuals`) and
a unit among the maps of the calculus of the lifts at the cut with a nonzero Gram, the cut is nonzero and the closed
diagrams are scalars on the cut, then the ranges of the central words have a unitary super fibre whose parity is the
identity on every range whose cups are exchanged by the symmetry. -/
theorem exists_unitarySuperFibre_lifts [Fintype κ]
    (Q : LiftDuals M xfer roots conj keep positive d lxfer hpc hper R E gl) (he : E.e ≠ 0)
    (hcl : ∀ h ∈ (CL E.e).maps [] [], ∃ c : ℂ, h = c • Lf [] E.e)
    (hunit : ∀ a, ∃ u : Matrix (LL k [gl a]) (LL k []) ℂ, u ∈ (CL E.e).maps [] [gl a] ∧
      ∃ c : ℂ, c ≠ 0 ∧ uᴴ * u = c • Lf [] E.e) :
    ∃ ω : UnitarySuperFibre
        (CentralRanges
          ((LK).centralLetters (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E gl)))
        (DaggerKaroubi.monoidalDagger (centralDagger
          ((LK).centralLetters (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E gl)))),
      ∀ (X : CentralRanges
          ((LK).centralLetters (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E gl)))
        (P : ConjugatePair (DaggerKaroubi.monoidalDagger
          (centralDagger
            ((LK).centralLetters (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E gl)))) X),
          P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1 := by
  choose u hu hg using hunit
  refine exists_unitarySuperFibre_calculus (LK)
    (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E gl) (wordLiftDuals Q)
    (wordLiftCalc_e_ne M xfer roots conj keep positive d lxfer hpc hper R E gl he)
    (wordLiftCalc_closedScalars M xfer roots conj keep positive d lxfer hpc hper R E gl hcl) (g := id)
    (fun a => TT (rfl : ([] : List κ).map gl = []) (rfl : [a].map gl = [gl a]) (u a))
    (fun a => liftTT_mem_mors M xfer roots conj keep positive d lxfer hpc hper R E gl (hu a)) (fun a => ?_)
    (fun a => ⟨[a], idw LD [a], 1, one_ne_zero, IsMor.idw _, ?_⟩)
  · obtain ⟨c, hc, hcu⟩ := hg a
    refine ⟨c, hc, ?_⟩
    show _ = c • idw LD []
    rw [liftTT_conjTranspose, liftTT_mul, hcu, idw_wordLiftData]
    rfl
  · show (idw LD [a])ᴴ * idw LD [a] = (1 : ℂ) • idw LD [a]
    rw [idw_herm, idw_idem, one_smul]

/-- **Lemma 15.44(iii) at the generating wire of the printed family** (`genBundle`, letters `Bool`): the units are
those of the generating wire at the cut (`liftGenerators_unit`). -/
theorem exists_unitarySuperFibre_genBundle
    (Q : LiftDuals M xfer roots conj keep positive d lxfer hpc hper R E (genBundle M xfer roots conj keep positive d hpc))
    (he : E.e ≠ 0) (hcl : ∀ h ∈ (CL E.e).maps [] [], ∃ c : ℂ, h = c • Lf [] E.e) :
    ∃ ω : UnitarySuperFibre
        (CentralRanges
          ((liftPassages M xfer roots conj keep positive d lxfer hpc hper R E
            (genBundle M xfer roots conj keep positive d hpc)).centralLetters
            (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E
              (genBundle M xfer roots conj keep positive d hpc))))
        (DaggerKaroubi.monoidalDagger (centralDagger
          ((liftPassages M xfer roots conj keep positive d lxfer hpc hper R E
            (genBundle M xfer roots conj keep positive d hpc)).centralLetters
            (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E
              (genBundle M xfer roots conj keep positive d hpc))))),
      ∀ (X : CentralRanges
          ((liftPassages M xfer roots conj keep positive d lxfer hpc hper R E
            (genBundle M xfer roots conj keep positive d hpc)).centralLetters
            (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E
              (genBundle M xfer roots conj keep positive d hpc))))
        (P : ConjugatePair (DaggerKaroubi.monoidalDagger
          (centralDagger
            ((liftPassages M xfer roots conj keep positive d lxfer hpc hper R E
              (genBundle M xfer roots conj keep positive d hpc)).centralLetters
              (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E
                (genBundle M xfer roots conj keep positive d hpc))))) X),
          P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1 :=
  exists_unitarySuperFibre_lifts M xfer roots conj keep positive d lxfer hpc hper R E _ Q he hcl
    (fun b => liftGenerators_unit M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.leftMulR_herm b)

end SymPlGH.Paper.Section15Steps.SignedCoordsAt

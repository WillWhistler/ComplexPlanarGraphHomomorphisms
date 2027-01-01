module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairFam
public import SymPlGH.Evaluation.Odd.Structure.ShorePairMirror
public import SymPlGH.Evaluation.Odd.Detectors.PairCoordinatesFam
public import SymPlGH.Evaluation.Odd.Detectors.LiftGramChain
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The total-zero lifts at every shore of the support pair and their Gram identity (Section 44)

Lemma 15.16 (the lift of `P_B B` is the range of the projection that `P_B` induces on the corresponding word in
`P`), Section 44 (the full chain at every old position on each shore) and Lemma 43.6 (the Gram identity of the
total-zero lifts).

At the matrices `M : ShoreMatrices`, a `FineCodeData` `d` at the fine palette of `M` with both charts of `M`, on a
joint old opening, at the inputs at every cell (Lemma 15.16, `ShoreMatrices.pairFam`), on the chain datum of a cell
with
the projection letters (`famExtDatum`):

* `ShoreMatrices.famLetter`, `famPairCode`: the coordinates of the two letters of the probe at every shore of the
  family, on the span of `1` and its total-zero pair: `P_DD` at the left shores (`leftPDD`), its conjugate at the
  mirror shores (`rightPDD`);
* `ShoreMatrices.famLift`: **the total-zero lift at every shore**, the range of the projection that the total-zero
  pair induces on the square of the probe, given that this projection is a supported actual map of the words
  (`FamBank`); it has length `2` and fixes the tensor of the units (`famLift_n`, `famLift_fix`);
* `ShoreMatrices.famGram`: **the Gram identity of the total-zero lifts** (Section 44), from the COPY sandwich
  `s⁻¹` of the total-zero pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.ReadWords
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.TwoSorted

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

variable (pair) in
/-- The fine labels at a shore of the family: the right support at the left shores (`true`), the left support at
the mirror shores (`false`). -/
def famLetter (b : Bool) : Type := ↥(cond b pair.rightSupport pair.leftSupport)

/-- `famLetter pair b` is finite. -/
instance famLetter_fintype (b : Bool) : Fintype (famLetter pair b) :=
  Finset.Subtype.fintype (cond b pair.rightSupport pair.leftSupport)

/-- Equality on `famLetter pair b` is decidable. -/
instance famLetter_decidableEq (b : Bool) : DecidableEq (famLetter pair b) :=
  inferInstanceAs (DecidableEq ↥(cond b pair.rightSupport pair.leftSupport))

open scoped Record.Notation.Fm

/-- **Coordinates of the two letters of the probe at every shore of the family** (Lemma 15.16):
on the span of `1` and the total-zero pair, `P_DD` at the left shores and its conjugate at the mirror shores. -/
def famPairCode : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, PairCode ((Fm).toShores.sh k).S.X BimCat.allMaps
    (famLetter pair k.isLeft)
  | .inl j => M.leftSide.shorePairCode (M.leftPDD d) O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j) fun _ => True
  | .inr l => M.rightSide.shorePairCode (M.rightPDD d) O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1
      pRv (M.outerFamily.sort_slotAt false l) fun _ => True

/-- The total-zero pair at a shore of the family. -/
def famPDD : ∀ b : Bool, Matrix (famLetter pair b × famLetter pair b) (famLetter pair b × famLetter pair b) ℂ
  | true => (M.leftPDD d).P
  | false => (M.rightPDD d).P

/-- The number of atoms of the maximal code at a shore of the family. -/
def famAtoms : Bool → ℕ
  | true => (M.leftPDD d).s
  | false => (M.rightPDD d).s

/-- The total-zero projections of the family are natural for the pair codes. -/
theorem famPDD_natural : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL,
    (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv k).natural (M.famPDD d k.isLeft)
  | .inl _ => ⟨0, 1, by simp [famPDD]⟩
  | .inr _ => ⟨0, 1, by simp [famPDD]⟩

/-- The total-zero projections of the family are self-adjoint. -/
theorem famPDD_conjTranspose : ∀ b, (M.famPDD d b)ᴴ = M.famPDD d b
  | true => (M.leftPDD d).conjTranspose
  | false => (M.rightPDD d).conjTranspose

/-- The total-zero projections of the family are idempotent. -/
theorem famPDD_idem : ∀ b, M.famPDD d b * M.famPDD d b = M.famPDD d b
  | true => (M.leftPDD d).idem
  | false => (M.rightPDD d).idem

/-- Each matrix `P_DD` of the family fixes the all-ones vector. -/
theorem famPDD_fix : ∀ b, M.famPDD d b *ᵥ (fun _ => 1) = fun _ => 1
  | true => (M.leftPDD d).fix
  | false => (M.rightPDD d).fix

/-- Each atom count of the family is positive. -/
theorem famAtoms_pos : ∀ b, 0 < M.famAtoms d b
  | true => (M.leftPDD d).s_pos
  | false => (M.rightPDD d).s_pos

/-- **The Gram identity for the total-zero pairs**: `s` times the COPY sandwich is the identity. -/
theorem famPDD_gram : ∀ b, ((M.famAtoms d b : ℝ) : ℂ) • copySandwich (M.famPDD d b) = 1
  | true => by
    have hs : ((M.leftPDD d).s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (M.leftPDD d).s_pos.ne'
    change (((M.leftPDD d).s : ℝ) : ℂ) • copySandwich (M.leftPDD d).P = 1
    rw [(M.leftPDD d).copy, smul_smul, Complex.ofReal_natCast, mul_inv_cancel₀ hs, one_smul]
  | false => by
    have hs : ((M.rightPDD d).s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (M.rightPDD d).s_pos.ne'
    change (((M.rightPDD d).s : ℝ) : ℂ) • copySandwich (M.rightPDD d).P = 1
    rw [(M.rightPDD d).copy, smul_smul, Complex.ofReal_natCast, mul_inv_cancel₀ hs, one_smul]

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  (rl : ∀ a, RangeLetterData act₀ ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.read a))
  (cup_actual : (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.liftWire.cup ∈
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (cap_actual : (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.liftWire.cap ∈
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (seed_actual : (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.liftWire.seed ∈
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (zL_actual : ∀ i, (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.hmU
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).zL i) ∈
      ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (zR_actual : ∀ j, (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.hmU
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).zR j) ∈
      ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (ha : ∀ k, (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.ShoreActual k
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl))
  (h₀ : ActualFiniteRays act₀)
  (c₀ : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

/-- **The coordinates of the square of the probe at every shore of the family**, on the chain datum of the cell
`c₀` with the projection letters. -/
abbrev famCoords :=
  famCoordinates (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀
    (Y := fun k => famLetter pair k.isLeft) (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

/-- The coordinates of the family at each shore are natural for the corresponding `P_DD`. -/
theorem famCoords_natural : ∀ k, (M.famCoords d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual
    cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ k).natural (M.famPDD d k.isLeft)
  | .inl j => M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j)
  | .inr l => M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l)

/-- **The total-zero lift at every shore of the family** (Lemma 15.16): the range of the
projection that the total-zero pair induces on the square of the probe, given that this projection is a supported
actual map of the words. -/
def famLift (hb : ∀ k, (M.famCoords d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual
      seed_actual zL_actual zR_actual ha h₀ c₀ k).bank (M.famPDD d k.isLeft)) (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    TotalZeroLift (famExtSides (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ k) :=
  (M.famCoords d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual zL_actual
    zR_actual ha h₀ c₀ k).lift (M.famPDD d k.isLeft)
    (M.famCoords_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual
      zL_actual zR_actual ha h₀ c₀ k) (hb k)
    (M.famPDD_conjTranspose d k.isLeft) (M.famPDD_idem d k.isLeft)

/-- The lifts of the family have exponent two. -/
theorem famLift_n (hb) (k) :
    (M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual zL_actual
      zR_actual ha h₀ c₀ hb k).n = 2 := rfl

/-- **The total-zero lifts fix the tensor of the units** (Lemma 15.16). -/
theorem famLift_fix (hb) (k) :
    (famExtSides (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ k).unitPow
        (M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual zL_actual
          zR_actual ha h₀ c₀ hb k).n ≫
      (M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual zL_actual
        zR_actual ha h₀ c₀ hb k).proj =
    (famExtSides (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀ k).unitPow
      (M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual zL_actual
        zR_actual ha h₀ c₀ hb k).n :=
  ProbeCoordinates.lift_fix _ _ _ _ _ _ (M.famPDD_fix d k.isLeft)

/-- **The Gram identity of the total-zero lifts at all the shores** (Section 44), for any indexing `side` of the
lifts by the shores. -/
theorem famGram (hb) {Ξ : Type} (side : Ξ → Fin (Fm).hR ⊕ Fin (Fm).hL) :
    Detectors.Alpha.Gram (S := famExtSides (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀)
      (side := side)
      (fun x => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual
        zL_actual zR_actual ha h₀ c₀ hb (side x))
      (fun x => M.famLift_n d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual
        zL_actual zR_actual ha h₀ c₀ hb (side x)) :=
  gram_of_coordinates (S := famExtSides (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀)
    (side := side) (L := fun x => famLetter pair (side x).isLeft)
    (fun x => M.famCoords d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual
      zL_actual zR_actual ha h₀ c₀ (side x))
    (fun x => fam_products (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀
      (Y := fun k => famLetter pair k.isLeft) (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv) (side x))
    (fun x => M.famPDD d (side x).isLeft)
    (fun x => M.famCoords_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual
      seed_actual zL_actual zR_actual ha h₀ c₀ (side x)) (fun x => hb (side x))
    (fun x => M.famPDD_conjTranspose d (side x).isLeft) (fun x => M.famPDD_idem d (side x).isLeft)
    (fun x => (M.famAtoms d (side x).isLeft : ℝ)) (fun x => Nat.cast_pos.mpr (M.famAtoms_pos d (side x).isLeft))
    (fun x => M.famPDD_gram d (side x).isLeft)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd

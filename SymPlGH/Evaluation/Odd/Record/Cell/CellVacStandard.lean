module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairStrands
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumTrace
public import SymPlGH.Evaluation.Odd.Fine.FlatCornerClosures
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The flat units of the vacua at the cell are standard (Section 15)

Lemma 15.17 (the squared norm of the unit of a block is its dimension), Lemma 15.16 (the vacua of the two probes),
Section 15 (the realized units of the probes, of positive scalar squared norm on `K` by the constant multiplicity;
the vacuum `P₀` of classes of size `s`).

* `ReadWords.inlHom_letter_hom`: a map between two letters read on the words with more letters is the same map;
* `ChainData.UnitRealization.unit_gram`: **a realized unit has the Gram `|κ|² n`**, `κ` its scale and `n` the Gram of
  the nested cup;
* `flatNorm_of_gram`: for an isometry `ι` onto the range of a projection fixing a vector `η` of Gram `λ`, the vector
  `k ι^* η w` has the squared norm `|k|² λ ‖w‖²`;
* `LiftVacuum.flatStandard_of_gram`: **the flat unit of a vacuum algebra is standard when the trace of the vacuum is
  `s λ τ(1)`**, `s` the closure scale and `λ` the Gram of the unit of the probe: the flat unit is `k'(s)` times the
  unit of the probe read in the letter, of squared norm `s λ τ(1)`, and the dimension of the letter is the trace of the
  vacuum.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`:

* `cellUnitReal_gram`, `cellProbeUnit_gram`: the realized units of the two probes have the Grams `|S|` and `|T|`
  (`cellVacSupport`), from `ShoreSide.side_unit_scale_normSq`, so the units of the probes have these Grams;
* `cellVacE_trace`, `cellLastVacuum_trace`: the vacuum of each probe has `s Tr Π₀ = |S| τ(1)`
  (`ShoreSide.probeVac_trace`), with the closure scale `1 / s` (`cellLastVacuum_s`);
* `cellLast_vacuum_flatStandard`: **the flat units of the two vacuum algebras at the cell are standard**, the input of
  `cellLast_cutCupClosures`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Maps of letters on the words with more letters -/

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {L Ξ : Type} {B : L → C} {B' : Ξ → C}

/-- **A map between two letters read on the words with more letters is the same map.** -/
theorem inlHom_letter_hom {a b : L} (f : @Quiver.Hom (Words B) _ (Word.letter a) (Word.letter b)) :
    (inlHom (B' := B') f).hom = f.hom := by
  rw [inlHom_hom]
  exact (Category.id_comp _).trans (Category.comp_id _)

end SymPlGH.Evaluation.Odd.Chains.ReadWords

/-! ### The Gram of a realized unit -/

namespace SymPlGH.Evaluation.Odd.Chains.ChainData.UnitRealization

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
  {s : D.ProbeSide} (U : D.UnitRealization s)

/-- **The Gram of a realized unit** (Section 15): the unit of the probe followed by its adjoint is `|κ|² n` times the
identity of the unit, `κ` the scale of the realized unit and `n` the Gram of the nested cup. -/
theorem unit_gram : s.probe.unit ≫ d.adjoint s.probe.unit = (U.κ * (starRingEnd ℂ) U.κ * U.n) • 𝟙 (𝟙_ C) := by
  calc s.probe.unit ≫ d.adjoint s.probe.unit
      = (s.probe.unit ≫ U.incl) ≫ d.adjoint (s.probe.unit ≫ U.incl) := by
        rw [d.adjoint_comp, Category.assoc, reassoc_of% U.incl_iso]
    _ = (U.κ • D.nestedCup U.pos) ≫ d.adjoint (U.κ • D.nestedCup U.pos) := by rw [U.unit_eq]
    _ = (U.κ * (starRingEnd ℂ) U.κ * U.n) • 𝟙 (𝟙_ C) := by
        rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, U.norm_eq, smul_smul, smul_smul]

end SymPlGH.Evaluation.Odd.Chains.ChainData.UnitRealization

/-! ### Standard flat units of vacuum algebras -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

/-- **The squared norm of a compressed unit**: for an isometry `ι` onto the range of a projection `E` fixing `η`, a
vector `η` of Gram `λ` and a scalar `k` with `|k|² = s`, the vector `k ι^* η w` has the squared norm `s λ ‖w‖²`. -/
theorem flatNorm_of_gram {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq p]
    (ι : Matrix n m ℂ) (η : Matrix n p ℂ) (E : Matrix n n ℂ) (w : Matrix p Unit ℂ) {k s lam : ℂ}
    (hproj : ι * ιᴴ = E) (hfix : E * η = η) (hg : ηᴴ * η = lam • 1) (hk : star k * k = s) :
    ((k • (ιᴴ * η) * w)ᴴ * (k • (ιᴴ * η) * w)) () () = s * lam * (wᴴ * w) () () := by
  have e1 : (ιᴴ * η * w)ᴴ * (ιᴴ * η * w) = wᴴ * (ηᴴ * ((ι * ιᴴ) * η)) * w := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hk, e1, hproj, hfix,
    hg, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, Matrix.smul_apply, smul_eq_mul]

section ReadVacua

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} {Pk : Type}
  {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk} {X : ∀ x, TotalZeroLift (S (side x))}

/-- **The flat unit of a vacuum algebra is standard when the trace of the vacuum is `s λ τ(1)`** (Lemma 15.17: the
squared norm of the unit is the dimension): for a unit of the probe of Gram `λ`, the flat unit of the vacuum algebra
is `k'(s)` times the unit of the probe read in the letter, of squared norm `s λ τ(1)`, and the dimension of the letter
is the trace of the vacuum. -/
theorem LiftVacuum.flatStandard_of_gram {x : Ξ} (V : LiftVacuum X x) {lam : ℂ}
    (hgram : (S (side x)).probe.unit ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint
      (S (side x)).probe.unit = lam • 𝟙 _)
    (htr : (V.s : ℂ) * lam * F.τ 1 = (BimCat.mat V.E.hom).trace) :
    Fine.FlatStandard V.alg.unit.hom.hom := by
  have hiso : (BimCat.mat V.ι.hom)ᴴ * BimCat.mat V.ι.hom = 1 := congrArg (fun f => BimCat.mat f.hom) V.iso
  have hproj : BimCat.mat V.ι.hom * (BimCat.mat V.ι.hom)ᴴ = BimCat.mat V.E.hom :=
    congrArg (fun f => BimCat.mat f.hom) V.proj
  have hfix : BimCat.mat V.E.hom * BimCat.mat (S (side x)).probe.unit.hom =
      BimCat.mat (S (side x)).probe.unit.hom := by
    have h : (S (side x)).probe.unit ≫ V.E = (S (side x)).probe.unit := by
      rw [← V.proj, ← Category.assoc, V.unit]
      exact V.state
    exact congrArg (fun f => BimCat.mat f.hom) h
  have hg : (BimCat.mat (S (side x)).probe.unit.hom)ᴴ * BimCat.mat (S (side x)).probe.unit.hom = lam • 1 :=
    congrArg (fun f => BimCat.mat f.hom) hgram
  have hk : star (RangeClosure.k' V.s) * RangeClosure.k' V.s = (V.s : ℂ) := by
    rw [RangeClosure.k', Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt V.closure.pos.le]
  have key := flatNorm_of_gram (BimCat.mat V.ι.hom) (BimCat.mat (S (side x)).probe.unit.hom) (BimCat.mat V.E.hom)
    (Fine.refOne F) hproj hfix hg hk
  rw [Fine.refOne_normSq, htr] at key
  have hcard : (BimCat.mat V.E.hom).trace =
      (Fintype.card (SymPlGH.Decision.Spaces.Words.real read (X x).range).bim.ι : ℂ) := by
    rw [← hproj, Matrix.trace_mul_comm, hiso, Matrix.trace_one]
  unfold Fine.FlatStandard
  exact key.trans hcard

end ReadVacua

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.ExtC RNatCell.Notation.EDagC Notation.UReal_cellJ RNatCell.Notation.VacE Notation.Vac

/-- The size of the fine support of the shore of each probe at the cell: `|S|` of the left shore (`false`), `|T|` of
the mirror shore (`true`). -/
def cellVacSupport : Bool → ℕ
  | false => M.leftSide.S.card
  | true => M.rightSide.S.card

/-- **The Grams of the realized units of the two probes at the cell** (Section 15): `|κ|² n = |S|` at the left probe
and `|T|` at the mirror probe. -/
theorem cellUnitReal_gram : ∀ b, ((UReal) b).κ * (starRingEnd ℂ) ((UReal) b).κ * ((UReal) b).n = cellVacSupport M b
  | false => M.leftSide.side_unit_scale_normSq
  | true => M.rightSide.side_unit_scale_normSq

/-- **The trace of the vacuum of each probe at the cell** (Lemmas 15.16 and 15.17): `s Tr Π₀ = |S| τ(1)`, `s` the
size of the vacuum block. -/
theorem cellVacE_trace : ∀ b, (cellVacScale M d b : ℂ) * (BimCat.mat ((VacE) b).hom).trace =
    cellVacSupport M b * (cornerRefFrobenius hV).τ 1
  | false => by
    rw [show ((VacE) false).hom = cellProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false from
      ReadWords.inlHom_letter_hom _]
    exact M.leftSide.probeVac_trace (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _
  | true => by
    rw [show ((VacE) true).hom = cellProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true from
      ReadWords.inlHom_letter_hom _]
    exact M.rightSide.probeVac_trace (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _

/-- The closure scale of the vacuum of each probe at the cell is `1 / s`. -/
theorem cellLastVacuum_s (p : Bool) : ((Vac) p).s = ((cellVacScale M d p : ℕ) : ℝ)⁻¹ := rfl

/-- The vacuum projection of the vacuum of each probe at the cell. -/
theorem cellLastVacuum_E (p : Bool) : ((Vac) p).E = (VacE) p := rfl

/-- **The unit of each probe at the cell has the Gram `|S|`** (Section 15). -/
theorem cellProbeUnit_gram (p : Bool) :
    ((ExtC).side p).probe.unit ≫ (EDagC).adjoint ((ExtC).side p).probe.unit = (cellVacSupport M p : ℂ) • 𝟙 _ :=
  (ChainData.UnitRealization.unit_gram ((UReal) p)).trans (congrArg (fun c : ℂ => c • 𝟙 _)
    (cellUnitReal_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw p))

/-- Solving `N T = S t` for `T`. -/
private theorem inv_mul_mul_eq {N S t T : ℂ} (hN : N ≠ 0) (ht : N * T = S * t) : N⁻¹ * S * t = T := by
  rw [mul_assoc, ← ht, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- **The vacuum of each probe at the cell has the trace `(1/s) |S| τ(1)`** (Lemma 15.16). -/
theorem cellLastVacuum_trace (p : Bool) :
    ((((Vac) p).s : ℝ) : ℂ) * (cellVacSupport M p : ℂ) * (cornerRefFrobenius hV).τ 1 =
      (BimCat.mat ((Vac) p).E.hom).trace := by
  rw [cellLastVacuum_s, cellLastVacuum_E, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact inv_mul_mul_eq (Nat.cast_ne_zero.2 (cellVacScale_pos M d p).ne')
    (cellVacE_trace M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw p)

/-- **The flat units of the two vacuum algebras at the cell are standard** (Lemma 15.17): the squared norm of the image
of `1_K` is the dimension of the letter of the vacuum lift, from the Gram `|S|` of the realized unit, the closure scale
`1 / s` and the trace `|S| τ(1) / s` of the vacuum. -/
theorem cellLast_vacuum_flatStandard (p : Bool) : Fine.FlatStandard ((Vac) p).alg.unit.hom.hom :=
  Detectors.Alpha.LiftVacuum.flatStandard_of_gram ((Vac) p)
    (cellProbeUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw p)
    (cellLastVacuum_trace M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw p)

end SymPlGH.Evaluation.Odd.Record

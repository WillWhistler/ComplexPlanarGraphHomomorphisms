module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCopy
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundlePass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreOldProducer
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of a code of the cell on an isometry are central and opened bimodule maps (Lemma 15.17)

Lemma 15.17 (the lifted block unit `p̂_i` as an opened bimodule map), Lemmas 13.19 and 15.17 (opened points).

For a code `Kc` placed as the code of the sort `zs` and read through a matrix `ρ` into the coordinates of the opened
word of `U` (`CellSortCopy`), with the isometry `ε = emb ρ` of `Kc` into the opened word:

* the word vector of the copy at the slot `i` is central at the new word as soon as every new code passes the bundle
  columns as it crosses `Kc` (`SortBundlePass`, `sortCentralNewRegroup_of_pass`), and at the old word as soon as every
  old code does (`SortOldPass`, `sortCentralOld_of_pass`);
* the bundle columns are the regular projection of the old word after the range column at the labels of the last two
  slots (`sortBundleMat_eq_tupCol`), which on the old word of the last two slots is `ε` (`tupCol_sortRangeCol`); so the
  old codes pass them when `ε ε†` is old-natural and the crossing of an old code with `Kc` is its passage through the
  opened word restricted to `ε` (`sortBundlePassOld_of`), and the new codes pass them when their passages through the
  opened word slide along `ε` into their crossings with `Kc` (`sortBundlePass_opened`);
* `obimod_sortCopy_opened`: **at the codes of the cell realized in opened words, the copy of a code on the isometry
  `ε` at every slot is an opened bimodule map** (the opened-points property of Lemma 15.17 for any sort whose code is
  read through an isometry into the opened word of its word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord)
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat)

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Notation.LObjY Notation.YB Notation.AlphY Notation.Rn Notation.RLaws Notation.NW Notation.OW Notation.ZH_Z0
  Notation.HC

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

section Generic

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u} {Kc : FrobCode}
  (ρ : Matrix K.code.H Kc.H ℂ) (zs : N.τ) (hZ : N.G.code zs = Kc)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-! ### Centrality from the two parts of the frame word -/

/-- **Centrality at the columns of the new word** beside the unit of the old word. -/
def SortCentralNew (root : ℂ) (nh : Kc.H → Matrix ((N.family).word (NW)) Unit ℂ) : Prop :=
  ∀ n : Matrix ((N.family).word (NW)) Unit ℂ, (N.family).WordCentral (hostCarrier Y N R' X E (U := U))
    ((NW) ++ OW) (sortWordVec Y N ρ root nh)
      (FrobCodeFamily.appCol (NW) (OW) n (mat ((N.family).wordUnit (OW))))

/-- **Centrality at the columns of the old word** beside the unit of the new word. -/
def SortCentralOld (root : ℂ) (nh : Kc.H → Matrix ((N.family).word (NW)) Unit ℂ) : Prop :=
  ∀ x : Matrix ((N.family).word (OW)) Unit ℂ, (N.family).WordCentral
    (hostCarrier Y N R' X E (U := U)) ((NW) ++ OW) (sortWordVec Y N ρ root nh)
      (FrobCodeFamily.appCol (NW) (OW) (mat ((N.family).wordUnit (NW))) x)

/-- **The word vector is central once it is central for the two parts of the frame word**, when every code of the
family is on its whole space. -/
theorem sortCentral_of_parts (hP : ∀ s, (N.family.code s).P = 1) (root : ℂ)
    (nh : Kc.H → Matrix ((N.family).word (NW)) Unit ℂ) (hN : SortCentralNew Y N R' ρ X E root nh)
    (hO : SortCentralOld Y N R' ρ X E root nh) : SortCentral Y N R' ρ X E root nh := fun u =>
  FrobCodeFamily.wordCentral_of_parts (N.family) (hostCarrier Y N R' X E (U := U)) (NW) (OW)
    (FrobCodeFamily.wordProj_eq_one (N.family) hP _) _ hN hO u

/-- **Centrality at the new word through the old word and the host carrier**: the regrouped word vector is central at
every column of the new word for the cable of the tensor of the word carrier of the old word with the host carrier. -/
def SortCentralNewRegroup (root : ℂ) (nh : Kc.H → Matrix ((N.family).word (NW)) Unit ℂ) : Prop :=
  ∀ n : Matrix ((N.family).word (NW)) Unit ℂ,
    (N.family).WordCentral (((N.family).codeWordCarrier (OW)).tensor
      (hostCarrier Y N R' X E (U := U))) (NW)
      ((sortWordVec Y N ρ root nh).submatrix ((N.family).appRegroup (NW) (OW) _).symm id) n

/-- **Centrality at the new word from its regrouping**, when every code of the family is on its whole space. -/
theorem sortCentralNew_of_regroup (hP : ∀ s, (N.family.code s).P = 1) (root : ℂ)
    (nh : Kc.H → Matrix ((N.family).word (NW)) Unit ℂ) (h : SortCentralNewRegroup Y N R' ρ X E root nh) :
    SortCentralNew Y N R' ρ X E root nh := fun n =>
  FrobCodeFamily.wordCentral_unitRight_of_regroup (N.family) (NW) (OW) hP
    (hostCarrier Y N R' X E (U := U)) _ n (h n)

/-! ### The new codes and the bundle columns -/

/-- **The bundle column of a coordinate on the old word and the host**: the tuples of the opening on the old word
against the bundle column over the whole old reference at the unit. -/
def sortBundleCol (a : Kc.H) (y : (N.family).word (OW) × ZH) : ℂ :=
  ∑ ξ, Y.O.res.ι (CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort y.1) ξ *
    (sortCol Y ρ a * (Y.O.res.unitCol ⊗ₖ (1 : Matrix (Z0) (Z0) ℂ))) (ξ, y.2) default

/-- **The bundle columns**, on the coordinates of the code of the sort. -/
def sortBundleMat : Matrix ((N.family).word (OW) × ZH) ((N.family).code (Sum.inr zs)).H ℂ :=
  Matrix.of fun y a => sortBundleCol Y N ρ (cast (sortH_eq N zs hZ) a) y

/-- **Every new code passes the bundle columns as it crosses the code of the sort** (Lemma 15.17, the checking rule). -/
def SortBundlePass : Prop :=
  ∀ s ∈ NW, ∀ a b, passageBlock ((((N.family).codeWordCarrier (OW)).tensor
      (hostCarrier Y N R' X E (U := U))).pass s) a b * sortBundleMat Y N ρ zs hZ =
    sortBundleMat Y N ρ zs hZ * passageBlock ((N.family).T s (Sum.inr zs)) a b

/-- **The regrouped word vector of the copy at the slot `i`** is the bundle columns applied to the copy of the
coproduct of the unit of the code at its slot. -/
theorem regroup_sortWordVec_eq (root : ℂ) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (sortWordVec Y N ρ root (sortSlotCol N zs hZ i)).submatrix
        ((N.family).appRegroup (NW) (OW) _).symm id =
      ((1 : Matrix ((N.family).word (NW)) ((N.family).word (NW)) ℂ) ⊗ₖ sortBundleMat Y N ρ zs hZ) *
        ((root • (N.family).slotCopyVec (NW)
          (FrameChain.newPos S.outer N.G N.mixed Cd ⟨zs, (Fintype.equivFin (Cd.X (Sum.inr zs))).symm i⟩)
          (Sum.inr zs) (FrameChain.newWord_get S.outer N.G N.mixed Cd ⟨zs, (Fintype.equivFin _).symm i⟩)) *
          Matrix.of fun (_ : Unit) (_ : Unit × Z0) => (1 : ℂ)) := by
  ext ⟨pn, po, zz⟩ k
  have hL : (sortWordVec Y N ρ root (sortSlotCol N zs hZ i)).submatrix
      ((N.family).appRegroup (NW) (OW) _).symm id (pn, po, zz) k =
      ∑ h, ∑ h', root * sortCopyVec Kc (h, h') () *
        centreSlotIns N zs i pn ((wordOne (fun s => ((N.family).code s).H) (Sum.inr zs)).symm
          (cast (sortH_eq N zs hZ).symm h)) * sortBundleCol Y N ρ h' (po, zz) := by
    refine (FrameChain.copyWordVec_append_apply S.outer N.G N.mixed Y.O _ _ _ pn po zz k).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    rw [sortBundleCol, Subsingleton.elim k default, ← mul_assoc]
    rfl
  rw [hL, FrobCodeFamily.kron_one_mul_smul_row_apply]
  exact (N.family).sum_slotCopy_of_eq (NW) _ (Sum.inr zs) _ hZ root pn (fun h' => sortBundleCol Y N ρ h' (po, zz))

/-- **Centrality at the new word, regrouped, from the passage of the new codes through the bundle columns**, when
every code of the family is on its whole space. -/
theorem sortCentralNewRegroup_of_pass (hP : ∀ s, (N.family.code s).P = 1) (root : ℂ)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : SortBundlePass Y N R' ρ zs hZ X E) :
    SortCentralNewRegroup Y N R' ρ X E root (sortSlotCol N zs hZ i) := fun n => by
  rw [regroup_sortWordVec_eq Y N ρ zs hZ root i]
  refine FrobCodeFamily.wordCentral_of_cable_comm (NW)
    (FrobCodeFamily.Carrier.cable_comm_of_mem (V := (N.family).codeLetterCarrier (Sum.inr zs))
      (V' := ((N.family).codeWordCarrier (OW)).tensor (hostCarrier Y N R' X E (U := U)))
      (M := sortBundleMat Y N ρ zs hZ) (NW) fun s hs a b => h s hs a b) ?_
  refine FrobCodeFamily.wordCentral_mul_right ?_ _
  refine FrobCodeFamily.wordCentral_smul_vec root ?_
  exact (N.family).wordCentral_slotCopy hP (NW) _ (Sum.inr zs) _ n

/-! ### The old codes and the bundle columns -/

/-- The coordinates of the code of the sort, as those of `Kc`. -/
abbrev sortCast : (N.family.code (Sum.inr zs)).H ≃ Kc.H := Equiv.cast (sortH_eq N zs hZ)

/-- **The bundle column of a coordinate on the old word**: `(ι ⊗ 1) col_h (u ⊗ 1)`. -/
abbrev sortOldCol (h : (N.family.code (Sum.inr zs)).H) : Matrix ((N.family).word (OW) × ZH) (Unit × Z0) ℂ :=
  (FrameChain.oldIota S.outer N.G N.mixed Y.O ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
    (sortCol Y ρ (sortCast N zs hZ h) * (Y.O.res.unitCol ⊗ₖ (1 : Matrix (Z0) (Z0) ℂ)))

/-- **The old codes cross the bundle columns** (Lemma 15.17). -/
def SortOldPass : Prop :=
  ∀ (q₁ : (N.family).word (OW)) (h' : (N.family.code (Sum.inr zs)).H),
    (frobeniusLeftAction ((N.family).wordM (OW)) (FrobCodeFamily.wordVecCol (FrobCodeFamily.wordPoint q₁)) ⊗ₖ
        (1 : Matrix (ZH) (ZH) ℂ)) * sortOldCol Y N ρ zs hZ h' =
      ∑ h₂, ∑ q₂, (N.family).letterCodeCable (Sum.inr zs) (OW) (h₂, q₂) (q₁, h') •
        (FrobCodeFamily.cableAct (hostCarrier Y N R' X E (U := U)) (OW) (FrobCodeFamily.wordPoint q₂) *
          sortOldCol Y N ρ zs hZ h₂)

/-- The coefficients of the copy, on the coordinates of the code of the sort. -/
abbrev sortCoeff (root : ℂ) (h h' : (N.family.code (Sum.inr zs)).H) : ℂ :=
  root * sortCopyVec Kc (sortCast N zs hZ h, sortCast N zs hZ h') ()

/-- **The word vector of the copy as placements**: `Σ_{h,h'} c (m^* η)(h,h') (γ_i e_h ⊗ (ι ⊗ 1) col_{h'}(u ⊗ 1))`. -/
theorem sortWordVec_eq_place (root : ℂ) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    sortWordVec Y N ρ root (sortSlotCol N zs hZ i) =
      ∑ h, ∑ h', sortCoeff N zs hZ root h h' •
        ((N.family).appPlace (ZH) (NW) (OW) ((N.family).slotVec (centreSlotDiag N zs i) h) *
          sortOldCol Y N ρ zs hZ h') := by
  refine (FrameChain.copyWordVec_eq_place S.outer N.G N.mixed Y.O _ _ _).trans ?_
  refine (Fintype.sum_equiv ((sortCast N zs hZ).symm.prodCongr (sortCast N zs hZ).symm) _
    (fun x : (N.family.code (Sum.inr zs)).H × (N.family.code (Sum.inr zs)).H => sortCoeff N zs hZ root x.1 x.2 •
      ((N.family).appPlace (ZH) (NW) (OW) ((N.family).slotVec (centreSlotDiag N zs i) x.1) *
        sortOldCol Y N ρ zs hZ x.2)) fun k => ?_).trans (Fintype.sum_prod_type'
      (fun h h' : (N.family.code (Sum.inr zs)).H => sortCoeff N zs hZ root h h' •
        ((N.family).appPlace (ZH) (NW) (OW) ((N.family).slotVec (centreSlotDiag N zs i) h) *
          sortOldCol Y N ρ zs hZ h')))
  simp only [sortCoeff, sortOldCol, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]
  rfl

/-- **The two legs of the copy pass every letter of the old word**, for a code on its whole space. -/
theorem sortCoeff_oldWord_pass (hKc : Kc.P = 1) (root : ℂ) : ∀ s ∈ OW,
    ∀ (h₁ h₂ : (N.family.code (Sum.inr zs)).H) (p p₂ : (N.family.code s).H),
    ∑ h, ∑ h', ∑ p₁, sortCoeff N zs hZ root h h' * N.family.T s (Sum.inr zs) (h₁, p₁) (p, h) *
        N.family.T s (Sum.inr zs) (h₂, p₂) (p₁, h') =
      sortCoeff N zs hZ root h₁ h₂ * if p₂ = p then 1 else 0 := by
  intro s hs h₁ h₂ p p₂
  obtain ⟨c, rfl⟩ := FrameChain.mem_oldWord Y.O.sort hs
  have e := N.family.coproduct_unit_pass_of_eq (Sum.inl c) (Sum.inr zs) hZ (family_outer_P N c) hKc
    (sortCast N zs hZ h₁) (sortCast N zs hZ h₂) p p₂
  rw [← (sortCast N zs hZ).sum_comp] at e
  simp only [← (sortCast N zs hZ).sum_comp (fun h' => ∑ a₁, _)] at e
  simp only [sortCast, Equiv.cast_apply, cast_cast, cast_eq] at e
  simp only [sortCoeff, sortCast, Equiv.cast_apply, mul_assoc, ← Finset.mul_sum]
  rw [← e]
  simp only [Finset.mul_sum, mul_assoc]

/-- **The word vector of the copy is central at the unit of the new word beside every column of the old word** as
soon as the old codes cross the bundle columns (`SortOldPass`), for a code on its whole space, when every code of the
family is on its whole space. -/
theorem sortCentralOld_of_pass (hP : ∀ s, (N.family.code s).P = 1) (hKc : Kc.P = 1) (root : ℂ)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (hpass : SortOldPass Y N R' ρ zs hZ X E) :
    SortCentralOld Y N R' ρ X E root (sortSlotCol N zs hZ i) := fun x => by
  rw [sortWordVec_eq_place Y N ρ zs hZ root i]
  exact FrobCodeFamily.wordCentral_unitLeft_of_pass (N.family) hP (hostCarrier Y N R' X E (U := U)) (NW) (OW)
    (centreSlotDiag N zs i) (sortCoeff N zs hZ root) (sortOldCol Y N ρ zs hZ)
    (sortCoeff_oldWord_pass Y N zs hZ hKc root) hpass x

/-- **Every old code passes the bundle columns as it crosses the code of the sort.** -/
def SortBundlePassOld : Prop :=
  ∀ s ∈ OW, ∀ a b, passageBlock ((((N.family).codeWordCarrier (OW)).tensor
      (hostCarrier Y N R' X E (U := U))).pass s) a b * sortBundleMat Y N ρ zs hZ =
    sortBundleMat Y N ρ zs hZ * passageBlock ((N.family).T s (Sum.inr zs)) a b

/-- **The bundle columns of `SortOldPass` are the bundle columns.** -/
theorem sortOldCol_eq_bundle (c : Unit × Z0) :
    (Matrix.of fun r h => sortOldCol Y N ρ zs hZ h r c) = sortBundleMat Y N ρ zs hZ := by
  ext ⟨p, z⟩ h
  obtain ⟨⟨⟩, c₂⟩ := c
  have hc : c₂ = default := Subsingleton.elim _ _
  subst hc
  simp only [Matrix.of_apply, sortOldCol, sortBundleMat, sortBundleCol, sortCast, Equiv.cast_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, FrameChain.oldIota,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- **The old codes cross the bundle columns** (`SortOldPass`) as soon as every old code passes the bundle columns
as it crosses the code of the sort, when every code of the family is on its whole space. -/
theorem sortOldPass_of_bundle (hP : ∀ s, (N.family.code s).P = 1)
    (h : SortBundlePassOld Y N R' ρ zs hZ X E) : SortOldPass Y N R' ρ zs hZ X E := by
  have hΦ : ∀ (c : Unit × Z0), ∀ s ∈ OW, ∀ (a b : ((N.family).code s).H),
      passageBlock ((((N.family).codeWordCarrier (OW)).tensor (hostCarrier Y N R' X E (U := U))).pass s) a b *
          Matrix.of (fun r h => sortOldCol Y N ρ zs hZ h r c) =
        Matrix.of (fun r h => sortOldCol Y N ρ zs hZ h r c) *
          passageBlock (((N.family).codeLetterCarrier (Sum.inr zs)).pass s) a b := by
    intro c s hs a b
    have e := sortOldCol_eq_bundle Y N ρ zs hZ c
    have h1 := h s hs a b
    rw [← e] at h1
    exact h1
  intro q₁ h'
  exact FrobCodeFamily.oldPass_of_hom (N.family) hP (hostCarrier Y N R' X E (U := U)) (OW) (Sum.inr zs)
    (sortOldCol Y N ρ zs hZ) hΦ q₁ h'

/-! ### The bundle columns from the range column at the last two slots -/

/-- The range column of the code at the labels of the last two slots beside the host word. -/
abbrev sortRangeCol : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × ZH) ((N.family).code (Sum.inr zs)).H ℂ :=
  Matrix.of fun x h => ρ x (sortCast N zs hZ h)

/-- The isometry of the code into the opened word reads `ρ` at the coordinates of the kept word. -/
theorem sortEmb_apply (o : openedIdx S (keptWord Y U)) (g : Kc.H) :
    (K.emb * ρ) o g = ρ (keptIdxEquiv Y U o) g := by
  refine (Matrix.mul_apply (M := K.emb) (N := ρ)).trans ?_
  refine (Fintype.sum_eq_single (keptIdxEquiv Y U o) fun c hc => ?_).trans ?_
  · show SymPlGH.OrderedCoordinateMatrix.ofEquiv (keptIdxEquiv Y U).symm o c * _ = 0
    rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply]
    split_ifs with h
    · exact absurd (by rw [h, Equiv.apply_symm_apply]) hc
    · exact zero_mul _
  · show SymPlGH.OrderedCoordinateMatrix.ofEquiv (keptIdxEquiv Y U).symm o _ * _ = _
    rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply, Equiv.symm_apply_apply]
    simp

/-- **The range column on the old word of the last two slots is the isometry `emb ρ` of the code into its opened
word.** -/
theorem tupCol_sortRangeCol :
    FrameChain.tupCol S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) (sortRangeCol Y N ρ zs hZ) =
      (K.emb * ρ).submatrix (pinsHostEquiv Y N (U := U)) (sortCast N zs hZ) := by
  ext ⟨p, z⟩ h
  have hk : keptIdxEquiv Y U (pinsHostEquiv Y N (U := U) (p, z)) =
      (CopyFrame.tupWord S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) p, z) := by
    simp only [keptIdxEquiv, pinsHostEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  rw [Matrix.submatrix_apply, sortEmb_apply Y ρ, hk]
  rfl

/-- The bundle column at the unit is the stacked compressed vectors. -/
theorem sortCol_unitCol_apply (a : Kc.H) (ξ : Fin Y.O.k) (z : ZH) :
    (sortCol Y ρ a * (Y.O.res.unitCol ⊗ₖ (1 : Matrix (Z0) (Z0) ℂ))) (ξ, z) default = sortColVec Y ρ a z ξ () := by
  have e := congrFun (congrFun (fcol_sortCol Y ρ a z default) ξ) ()
  rw [← e]
  refine (Matrix.mul_apply).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  refine (Fintype.sum_eq_single default fun y hy => absurd (Subsingleton.elim _ _) hy).trans ?_
  show _ * (Y.O.res.unitCol ξ' () * (1 : Matrix (Z0) (Z0) ℂ) default default) = _
  rw [Matrix.one_apply_eq, mul_one]
  rfl

/-- **The bundle columns are the regular projection of the old word after the range column at the labels of the last
two slots** (Lemma 15.17). -/
theorem sortBundleMat_eq_tupCol :
    sortBundleMat Y N ρ zs hZ = (mat ((N.family).injProj (OW)) ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
      FrameChain.tupCol S.outer N.G N.mixed Y.O.sort (sortRangeCol Y N ρ zs hZ) := by
  ext ⟨p, z⟩ h
  have hP := FrameChain.injProj_tup S.outer N.G N.mixed Y.O
  have hι := Y.O.res.range
  have hL : sortBundleMat Y N ρ zs hZ (p, z) h =
      ∑ τ, S.outer.regularProjectionOn Y.O.sort (CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort p) τ *
        ρ (Fine.cellTup S.outer Y.O.sort τ, z) (sortCast N zs hZ h) := by
    simp only [sortBundleMat, sortBundleCol, Matrix.of_apply]
    simp only [sortCol_unitCol_apply]
    simp only [sortColVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.mul_sum]
    rw [← hι]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [show (sortCast N zs hZ) h = cast (sortH_eq N zs hZ) h from rfl]
    ring
  have hR : ((mat ((N.family).injProj (OW)) ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
      FrameChain.tupCol S.outer N.G N.mixed Y.O.sort (sortRangeCol Y N ρ zs hZ)) (p, z) h =
      ∑ τ, S.outer.regularProjectionOn Y.O.sort (CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort p) τ *
        ρ (Fine.cellTup S.outer Y.O.sort τ, z) (sortCast N zs hZ h) := by
    refine (Matrix.mul_apply).trans ?_
    refine (Fintype.sum_prod_type _).trans ?_
    refine Fintype.sum_equiv (CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort) _ _ fun p' => ?_
    have e := congrFun (congrFun hP (CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort p))
      (CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort p')
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
    refine (Fintype.sum_eq_single z fun z' hz => ?_).trans ?_
    · show mat ((N.family).injProj (OW)) p p' * (1 : Matrix (ZH) (ZH) ℂ) z z' * _ = 0
      rw [Matrix.one_apply_ne (Ne.symm hz), mul_zero, zero_mul]
    · show mat ((N.family).injProj (OW)) p p' * (1 : Matrix (ZH) (ZH) ℂ) z z * _ = _
      rw [Matrix.one_apply_eq, mul_one, e]
      rfl
  exact hL.trans hR.symm

/-- **The crossing of an old code with the code of the sort is its passage through the opened word restricted to
`emb ρ`** (Lemma 15.17). -/
def SortMixOld : Prop :=
  ∀ (s : Bool) (a b : S.outer.X s), passageBlock ((N.family).T (Sum.inl s) (Sum.inr zs)) a b =
    (passageBlock (oldMix S Kc (keptWord Y U) (K.emb * ρ) s) a b).submatrix (sortCast N zs hZ) (sortCast N zs hZ)

/-- **The passage of an old code through the opened word carries the range `emb ρ` to itself by the crossing of the
old code with the code** (Lemma 15.17), when `emb ρ` is an isometry with an old-natural range. -/
theorem oldCable_mul_sortEmb (hiso : (K.emb * ρ)ᴴ * (K.emb * ρ) = 1)
    (hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      ((K.emb * ρ) * (K.emb * ρ)ᴴ)) (s : Bool) (a b : S.outer.X s) :
    passageBlock (oldCable S s (keptWord Y U)) a b * (K.emb * ρ) =
      (K.emb * ρ) * passageBlock (oldMix S Kc (keptWord Y U) (K.emb * ρ) s) a b := by
  have hE' := hE s a b
  rw [Record.passageBlock_oldMix S Kc (keptWord Y U) (K.emb * ρ) s a b]
  calc passageBlock (oldCable S s (keptWord Y U)) a b * (K.emb * ρ)
      = passageBlock (oldCable S s (keptWord Y U)) a b * ((K.emb * ρ) * (K.emb * ρ)ᴴ) * (K.emb * ρ) := by
        rw [Matrix.mul_assoc _ ((K.emb * ρ) * (K.emb * ρ)ᴴ), Matrix.mul_assoc (K.emb * ρ), hiso, Matrix.mul_one]
    _ = (K.emb * ρ) * ((K.emb * ρ)ᴴ * passageBlock (oldCable S s (keptWord Y U)) a b * (K.emb * ρ)) := by
        rw [show passageBlock (oldCable S s (keptWord Y U)) a b * ((K.emb * ρ) * (K.emb * ρ)ᴴ) =
          (K.emb * ρ) * (K.emb * ρ)ᴴ * passageBlock (oldCable S s (keptWord Y U)) a b from hE']
        simp only [Matrix.mul_assoc]

/-- **The range column at the labels of the last two slots passes the old codes** as they cross the code. -/
theorem sortRangeCol_pins (hiso : (K.emb * ρ)ᴴ * (K.emb * ρ) = 1)
    (hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      ((K.emb * ρ) * (K.emb * ρ)ᴴ)) (hmix : SortMixOld Y N ρ zs hZ) (s : Bool) (a b : S.outer.X s) :
    passageBlock ((((N.family).codeWordCarrier (oldWord N.τ (Fine.lastTwo Y.O.sort))).tensor
        (hostCarrier Y N R' X E (U := U))).pass (Sum.inl s)) a b *
        FrameChain.tupCol S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) (sortRangeCol Y N ρ zs hZ) =
      FrameChain.tupCol S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) (sortRangeCol Y N ρ zs hZ) *
        passageBlock ((N.family).T (Sum.inl s) (Sum.inr zs)) a b := by
  have e0 := pinsHost_pass_block Y N R' X E (U := U) s a b
  have e1 := tupCol_sortRangeCol Y N ρ zs hZ
  have e2 := hmix s a b
  have e3 := oldCable_mul_sortEmb Y ρ hiso hE s a b
  calc _ = (passageBlock (oldCable S s (keptWord Y U)) a b).submatrix (pinsHostEquiv Y N (U := U))
          (pinsHostEquiv Y N (U := U)) * (K.emb * ρ).submatrix (pinsHostEquiv Y N (U := U)) (sortCast N zs hZ) :=
        congrArg₂ (· * ·) e0 e1
    _ = (passageBlock (oldCable S s (keptWord Y U)) a b * (K.emb * ρ)).submatrix (pinsHostEquiv Y N (U := U))
          (sortCast N zs hZ) := Matrix.submatrix_mul_equiv _ _ _ _ _
    _ = ((K.emb * ρ) * passageBlock (oldMix S Kc (keptWord Y U) (K.emb * ρ) s) a b).submatrix
          (pinsHostEquiv Y N (U := U)) (sortCast N zs hZ) := by rw [e3]
    _ = (K.emb * ρ).submatrix (pinsHostEquiv Y N (U := U)) (sortCast N zs hZ) *
          (passageBlock (oldMix S Kc (keptWord Y U) (K.emb * ρ) s) a b).submatrix (sortCast N zs hZ)
            (sortCast N zs hZ) := (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
    _ = _ := (congrArg₂ (· * ·) e1 e2).symm

/-- **Every old code passes the bundle columns as it crosses the code of the sort**, when every code of the family is
on its whole space. -/
theorem sortBundlePassOld_of (hP : ∀ s, (N.family.code s).P = 1) (hiso : (K.emb * ρ)ᴴ * (K.emb * ρ) = 1)
    (hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      ((K.emb * ρ) * (K.emb * ρ)ᴴ)) (hmix : SortMixOld Y N ρ zs hZ) : SortBundlePassOld Y N R' ρ zs hZ X E := by
  intro s hs a b
  obtain ⟨c, rfl⟩ := FrameChain.mem_oldWord Y.O.sort hs
  have ht := FrameChain.tupCol_hom S.outer N.G N.mixed (hostCarrier Y N R' X E (U := U)) zs Y.O.sort
    (sortRangeCol Y N ρ zs hZ) (fun s a b => sortRangeCol_pins Y N R' ρ zs hZ X E hiso hE hmix s a b) c a b
  have hd := FrobCodeFamily.codeWordCarrier_tensor_block_diag (N.family) hP (OW) ((N.family).injProj (OW))
    (hostCarrier Y N R' X E (U := U)) (Sum.inl c) a b
  have e := sortBundleMat_eq_tupCol Y N ρ zs hZ
  calc _ = passageBlock ((((N.family).codeWordCarrier (OW)).tensor (hostCarrier Y N R' X E (U := U))).pass
          (Sum.inl c)) a b * ((mat ((N.family).injProj (OW)) ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
            FrameChain.tupCol S.outer N.G N.mixed Y.O.sort (sortRangeCol Y N ρ zs hZ)) := congrArg _ e
    _ = passageBlock ((((N.family).codeWordCarrier (OW)).tensor (hostCarrier Y N R' X E (U := U))).pass
          (Sum.inl c)) a b * (mat ((N.family).injProj (OW)) ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
            FrameChain.tupCol S.outer N.G N.mixed Y.O.sort (sortRangeCol Y N ρ zs hZ) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = (mat ((N.family).injProj (OW)) ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
          passageBlock ((((N.family).codeWordCarrier (OW)).tensor (hostCarrier Y N R' X E (U := U))).pass
            (Sum.inl c)) a b * FrameChain.tupCol S.outer N.G N.mixed Y.O.sort (sortRangeCol Y N ρ zs hZ) :=
        congrArg (· * _) hd
    _ = (mat ((N.family).injProj (OW)) ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
          (FrameChain.tupCol S.outer N.G N.mixed Y.O.sort (sortRangeCol Y N ρ zs hZ) *
            passageBlock ((N.family).T (Sum.inl c) (Sum.inr zs)) a b) :=
        (Matrix.mul_assoc _ _ _).trans (congrArg _ ht)
    _ = (mat ((N.family).injProj (OW)) ⊗ₖ (1 : Matrix (ZH) (ZH) ℂ)) *
          FrameChain.tupCol S.outer N.G N.mixed Y.O.sort (sortRangeCol Y N ρ zs hZ) *
            passageBlock ((N.family).T (Sum.inl c) (Sum.inr zs)) a b := (Matrix.mul_assoc _ _ _).symm
    _ = _ := congrArg (· * _) e.symm

/-- **Every new code passes the bundle columns as it crosses the code of the sort**, when the bundle columns are the
regular projection of the old word after a column through the labels of the last two slots, and the new codes pass
that column on the old word of the last two slots beside the host word. -/
theorem sortBundlePass_of_lastTwo (hP : ∀ s, (N.family.code s).P = 1)
    (hbase : ∀ (t : N.τ) (a b : (N.G.code t).H),
      passageBlock ((((N.family).codeWordCarrier (oldWord N.τ (Fine.lastTwo Y.O.sort))).tensor
          (hostCarrier Y N R' X E (U := U))).pass (Sum.inr t)) a b *
        FrameChain.tupCol S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) (sortRangeCol Y N ρ zs hZ) =
      FrameChain.tupCol S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) (sortRangeCol Y N ρ zs hZ) *
        passageBlock ((N.family).T (Sum.inr t) (Sum.inr zs)) a b) :
    SortBundlePass Y N R' ρ zs hZ X E := by
  intro s hs a b
  obtain ⟨t, rfl⟩ := mem_newWord_inr' N hs
  have hT := FrameChain.tupCol_hom_new S.outer N.G N.mixed (hostCarrier Y N R' X E (U := U)) zs Y.O.sort
    (sortRangeCol Y N ρ zs hZ) hbase t a b
  have hD := (N.family).codeWordCarrier_tensor_block_diag hP (OW) ((N.family).injProj (OW))
    (hostCarrier Y N R' X E (U := U)) (Sum.inr t) a b
  have hJ := sortBundleMat_eq_tupCol Y N ρ zs hZ
  refine (congrArg (_ * ·) hJ).trans ?_
  refine (Matrix.mul_assoc _ _ _).symm.trans ?_
  refine (congrArg (· * _) hD).trans ?_
  refine (Matrix.mul_assoc _ _ _).trans ?_
  refine (congrArg (_ * ·) hT).trans ?_
  refine (Matrix.mul_assoc _ _ _).symm.trans ?_
  exact congrArg (· * _) hJ.symm

/-- **The word vector of the copy is central** (Lemma 15.17), when every code of the family and the code of the sort are
on their whole spaces, the new codes pass the bundle columns, `emb ρ` is an isometry with an old-natural range and the
old codes cross the code of the sort by their passages through the opened word restricted to `emb ρ`. -/
theorem sortCentral_of_pass (hP : ∀ s, (N.family.code s).P = 1) (hKc : Kc.P = 1)
    (hiso : (K.emb * ρ)ᴴ * (K.emb * ρ) = 1)
    (hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      ((K.emb * ρ) * (K.emb * ρ)ᴴ)) (hmix : SortMixOld Y N ρ zs hZ) (hnew : SortBundlePass Y N R' ρ zs hZ X E)
    (root : ℂ) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    SortCentral Y N R' ρ X E root (sortSlotCol N zs hZ i) :=
  sortCentral_of_parts Y N R' ρ X E hP root _
    (sortCentralNew_of_regroup Y N R' ρ X E hP root _ (sortCentralNewRegroup_of_pass Y N R' ρ zs hZ X E hP root i hnew))
    (sortCentralOld_of_pass Y N R' ρ zs hZ X E hP hKc root i
      (sortOldPass_of_bundle Y N R' ρ zs hZ X E hP (sortBundlePassOld_of Y N R' ρ zs hZ X E hP hiso hE hmix)))

end Generic

/-- A matrix sliding along a column map into a reindexed block slides along the reindexed column map into the
block. -/
theorem submatrix_slide {A A' B B' : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] (Pm : Matrix A A ℂ)
    (J : Matrix A B ℂ) (Tb : Matrix B' B' ℂ) (e : A' ≃ A) (c : B' ≃ B) (h : Pm * J = J * Tb.submatrix c.symm c.symm) :
    Pm.submatrix e e * J.submatrix e c = J.submatrix e c * Tb := by
  rw [Matrix.submatrix_mul_equiv, h, ← Matrix.submatrix_mul_equiv J (Tb.submatrix c.symm c.symm) e c c,
    Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-! ### The codes of the cell realized in opened words -/

open scoped Notation.NO

/-- **At the codes of the cell realized in opened words, every new code passes the bundle columns as it crosses the
code of the sort**, when the passages of the new codes through the opened word of `U` slide along `emb ρ` into their
crossings with the code of the sort (Lemma 15.17). -/
theorem sortBundlePass_opened {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (NO).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NO).letterSort c)}
    {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NO).charged)
      (NO).letterSort (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u} {Kc : FrobCode}
    (ρ : Matrix K.code.H Kc.H ℂ) (zs : τ) (hZ : (NO).G.code zs = Kc) (hP : ∀ s, ((NO).family.code s).P = 1)
    (hslide : ∀ (t : τ) (a b : (Dt t).code.H),
      passageBlock ((Dt t).cable (keptWord Y U)) a b * (K.emb * ρ) =
        (K.emb * ρ) * (passageBlock ((NO).family.T (Sum.inr t) (Sum.inr zs)) a b).submatrix
          (sortCast (NO) zs hZ).symm (sortCast (NO) zs hZ).symm) :
    SortBundlePass Y (NO) R' ρ zs hZ X E := by
  refine sortBundlePass_of_lastTwo Y (NO) R' ρ zs hZ X E hP ?_
  intro t a b
  have hc := tupCol_sortRangeCol Y (NO) ρ zs hZ
  have hB := newPinsHost_pass_block Y Dt L R' X E U t a b
  have h := submatrix_slide (passageBlock ((Dt t).cable (keptWord Y U)) a b) (K.emb * ρ)
    (passageBlock ((NO).family.T (Sum.inr t) (Sum.inr zs)) a b) (pinsHostEquiv Y (NO) (U := U))
    (sortCast (NO) zs hZ) (hslide t a b)
  exact (congrArg₂ (· * ·) hB hc).trans (h.trans (congrArg (· * _) hc.symm))

/-- **At the codes of the cell realized in opened words, the copy of a code on the isometry `emb ρ` at every slot is
an opened bimodule map** (Lemma 15.17; the opened-points property): when every code of the family and the
code of the sort are on their whole spaces, `emb ρ` is an isometry with an old-natural range, the old codes cross the
code of the sort by their passages through the opened word restricted to `emb ρ`, and the passages of the new codes
slide along `emb ρ` into their crossings with the code of the sort. -/
theorem obimod_sortCopy_opened {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (NO).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NO).letterSort c)}
    {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NO).charged)
      (NO).letterSort (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u} {Kc : FrobCode}
    (ρ : Matrix K.code.H Kc.H ℂ) (zs : τ) (hZ : (NO).G.code zs = Kc)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NO).G (NO).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
    (hP : ∀ s, ((NO).family.code s).P = 1) (hKc : Kc.P = 1) (hiso : (K.emb * ρ)ᴴ * (K.emb * ρ) = 1)
    (hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      ((K.emb * ρ) * (K.emb * ρ)ᴴ)) (hmix : SortMixOld Y (NO) ρ zs hZ)
    (hslide : ∀ (t : τ) (a b : (Dt t).code.H),
      passageBlock ((Dt t).cable (keptWord Y U)) a b * (K.emb * ρ) =
        (K.emb * ρ) * (passageBlock ((NO).family.T (Sum.inr t) (Sum.inr zs)) a b).submatrix
          (sortCast (NO) zs hZ).symm (sortCast (NO) zs hZ).symm)
    (hF : SortCopyField Y (NO) R' ρ zs hZ X) (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (X.adjoinWireDatum E false).OBimod (X.adjoinWireDatum_laws E false) (sortCopy E hK hO hF root i) :=
  obimod_sortCopy_of_sortCentral Y (NO) R' ρ zs hZ X E hK hO hF root i
    (sortCentral_of_pass Y (NO) R' ρ zs hZ X E hP hKc hiso hE hmix
      (sortBundlePass_opened Y Dt L R' X E ρ zs hZ hP hslide) (X.L.complexEmbedding root) i)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces
public import SymPlGH.Evaluation.Odd.Record.CompReaderParts
public import SymPlGH.Evaluation.Odd.Codes.CopyRowAction
public import SymPlGH.Evaluation.Odd.Codes.OpenedHeadCut
public import SymPlGH.Evaluation.Odd.Codes.PassedPartitionCut
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaceReaderRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The head cuts of the fused pairs at the copied points of the old codes (Section 15)

Lemma 15.17 (the reference points cross every code literally), Lemmas 13.19 and 15.17.

The old code of the shore `o` acts on the pair word of a fused letter by the blocks `B_p = B_(r_o p)` of its passage
through the head letter at its copied point `r_o`, beside the identity on the rest of the pair
(`ResolvedChargedData.headAction`): an action by places of the COPY code (`headAction_placeAction`), whose place cut
is the head cut `D^o_i = Σ_p Z_o(p, i) ⊗ B_pᴴ ⊗ I_V`.

When the copied points cross every code literally (the point flips of the outer codes and the literal blocks of the
passages of the outer codes through the opened words of the new codes), the action is natural for the passage of every
code through the pair (`headAction_natural`), so its place cuts are right linear (`headCut_right`). The images of the
points of two codes at their places cross by the crossing of the codes, and the half-braid at the copied point gives
`B_p S_x = Σ C_((u, r), (p, x)) S_u B_r`; with the unitarity of the crossing the opened readers commute
(`FrameResolution.actionReader_copyImage_comm`). So the head cuts of the two old codes commute
(`headCut_comm_headCut`), and each commutes with the opened reader of a comparison code whose slices are passed
partitions through the head letter, once the head blocks commute with its middle actions (`headCut_comm_opened`).
With the entries of the products in the record field these are the head cuts of the fused pairs
(`ExtendedReaders.HeadCuts.ofCopied`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The opened readers of two codes commute** when the slices cross by the crossing of the codes,
`B_p Θ_x = Σ_(u, r) T_((u, r), (p, x)) Θ_u B_r` (for Lemma 15.17): the images of the points cross by the same crossing,
which is unitary. -/
theorem actionReader_copyImage_comm (s t : σ) (i : Fin (Fintype.card (C.X s))) (i' : Fin (Fintype.card (C.X t)))
    (B : (F.code s).H → Matrix Y Y ℂ) (Θ : (F.code t).H → Matrix Y Y ℂ)
    (hB : ∀ p x, B p * Θ x = ∑ ur : (F.code t).H × (F.code s).H, F.T s t ur (p, x) • (Θ ur.1 * B ur.2)) :
    actionReader R.toSlotFrame.mul (R.copyImage t i') (fun x => (Θ x)ᴴ) *
        actionReader R.toSlotFrame.mul (R.copyImage s i) (fun p => (B p)ᴴ) =
      actionReader R.toSlotFrame.mul (R.copyImage s i) (fun p => (B p)ᴴ) *
        actionReader R.toSlotFrame.mul (R.copyImage t i') (fun x => (Θ x)ᴴ) := by
  unfold actionReader
  simp only [R.rightMulM_copyImage]
  exact openedPass_comm_headCut _ _ Θ B (F.T s t) (F.laws s t).coiso
    (fun x p => (R.sum_cross_smul_z s t p x _ _).symm) hB

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

/-- A crossing form of two families of blocks persists beside the identity. -/
theorem kronecker_one_cross_form {P Q Y Z : Type} [Fintype P] [Fintype Q] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (C : Matrix (Q × P) (P × Q) ℂ) (B : P → Matrix Y Y ℂ) (S : Q → Matrix Y Y ℂ)
    (h : ∀ p x, B p * S x = ∑ ur : Q × P, C ur (p, x) • (S ur.1 * B ur.2)) (p : P) (x : Q) :
    (B p ⊗ₖ (1 : Matrix Z Z ℂ)) * (S x ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ∑ ur : Q × P, C ur (p, x) • ((S ur.1 ⊗ₖ (1 : Matrix Z Z ℂ)) * (B ur.2 ⊗ₖ (1 : Matrix Z Z ℂ))) := by
  simp only [← mul_kronecker_mul, Matrix.one_mul, h p x]
  ext a b
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

section Literal

variable (r : ∀ s, S.outer.X s) (flips : ∀ s, S.outer.PointFlips s (r s))
  (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
    if x = r o then 1 else 0)

include flips hflip

/-- **The copied point of an old code crosses every code literally**, in the rows of the crossings into the old code:
`T_(t, o) (r_o, u) = e_(u, r_o)`. -/
theorem openedNewCodes_copied_col (o : Bool) (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (u : ((openedNewCodes Dt L).family.code t).H)
    (i : ((openedNewCodes Dt L).family.code t).H × ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    (openedNewCodes Dt L).family.T t (Sum.inl o) (r o, u) i =
      if i = @Prod.mk ((openedNewCodes Dt L).family.code t).H ((openedNewCodes Dt L).family.code (Sum.inl o)).H u
        (r o) then 1 else 0 := by
  rcases t with o' | t'
  · exact flips o o' u i
  · rcases i with ⟨i₁, i₂⟩
    change star (passageBlock (oldMix S (Dt t').code (Dt t').word (Dt t').emb o) i₂ (r o) i₁ u) = _
    rw [hflip t' o i₂]
    by_cases h₂ : i₂ = r o
    · rw [ite_eq_left (show @Eq (S.outer.X o) i₂ (r o) from h₂)]
      by_cases h₁ : i₁ = u
      · subst h₁
        rw [ite_eq_left (congrArg (Prod.mk i₁) h₂),
          show (1 : Matrix (Dt t').code.H (Dt t').code.H ℂ) i₁ i₁ = 1 from Matrix.one_apply_eq _]
        simp
      · rw [ite_eq_right (fun h => h₁ (congrArg Prod.fst h)),
          show (1 : Matrix (Dt t').code.H (Dt t').code.H ℂ) i₁ u = 0 from Matrix.one_apply_ne h₁]
        simp
    · rw [ite_eq_right (show ¬ @Eq (S.outer.X o) i₂ (r o) from h₂),
        ite_eq_right (fun h => h₂ (congrArg Prod.snd h)),
        show (0 : Matrix (Dt t').code.H (Dt t').code.H ℂ) i₁ u = 0 from rfl]
      simp

/-- **The copied point of an old code crosses every code literally**, in the columns of the crossings out of the old
code: `T_(o, t) e_(r_o, v) = e_(v, r_o)`. -/
theorem openedNewCodes_copied_colOut (o : Bool) (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (v : ((openedNewCodes Dt L).family.code t).H)
    (a : ((openedNewCodes Dt L).family.code t).H × ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    (openedNewCodes Dt L).family.T (Sum.inl o) t a (r o, v) =
      if a = @Prod.mk ((openedNewCodes Dt L).family.code t).H ((openedNewCodes Dt L).family.code (Sum.inl o)).H v
        (r o) then 1 else 0 := by
  rcases t with o' | t'
  · change S.outer.cross o o' a (r o, v) = _
    rw [S.outer.opposite o' o]
    change star (S.outer.cross o' o (r o, v) a) = _
    rw [flips o o' v a]
    split_ifs with h h' h' <;> first | exact absurd h h' | exact absurd h' h | simp
  · rcases a with ⟨a₁, a₂⟩
    change (passageBlock (oldMix S (Dt t').code (Dt t').word (Dt t').emb o) a₂ (r o) a₁ v) = _
    rw [hflip t' o a₂]
    by_cases h₂ : a₂ = r o
    · rw [ite_eq_left (show @Eq (S.outer.X o) a₂ (r o) from h₂)]
      by_cases h₁ : a₁ = v
      · subst h₁
        rw [ite_eq_left (congrArg (Prod.mk a₁) h₂),
          show (1 : Matrix (Dt t').code.H (Dt t').code.H ℂ) a₁ a₁ = 1 from Matrix.one_apply_eq _]
      · rw [ite_eq_right (fun h => h₁ (congrArg Prod.fst h)),
          show (1 : Matrix (Dt t').code.H (Dt t').code.H ℂ) a₁ v = 0 from Matrix.one_apply_ne h₁]
    · rw [ite_eq_right (show ¬ @Eq (S.outer.X o) a₂ (r o) from h₂),
        ite_eq_right (fun h => h₂ (congrArg Prod.snd h)),
        show (0 : Matrix (Dt t').code.H (Dt t').code.H ℂ) a₁ v = 0 from rfl]

/-- **The copied point of an old code crosses every code literally**, in the rows of the crossings out of the old code
(by unitarity): `T_(o, t) (v, r_o) = e_(r_o, v)ᵀ`. -/
theorem openedNewCodes_copied_row (o : Bool) (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (v : ((openedNewCodes Dt L).family.code t).H)
    (b : ((openedNewCodes Dt L).family.code (Sum.inl o)).H × ((openedNewCodes Dt L).family.code t).H) :
    (openedNewCodes Dt L).family.T (Sum.inl o) t (v, r o) b =
      if b = @Prod.mk ((openedNewCodes Dt L).family.code (Sum.inl o)).H ((openedNewCodes Dt L).family.code t).H (r o)
        v then 1 else 0 :=
  row_literal_of_col ((openedNewCodes Dt L).family.laws (Sum.inl o) t).iso (v, r o) (r o, v)
    (fun a => openedNewCodes_copied_colOut r flips hflip o t v a) b

end Literal

variable {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)

namespace ResolvedChargedData

variable (r : ∀ s, S.outer.X s)

/-- **The action of an old code on the pair word of a fused letter at its copied point**: the slice at `p` is the
block `B_(r_o p)` of the passage of the code through the head letter, beside the identity on the rest of the pair. -/
abbrev headAction (o : Bool) (j : Fin 2) :
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j))
      (((openedNewCodes Dt L).family.code (Sum.inl o)).H ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) ℂ :=
  copyRowAction ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
    (r o) (Fin qP × Unit)

/-- **The action of an old code at its copied point is an action by places** (for Lemma 15.17). -/
theorem headAction_placeAction (o : Bool) (j : Fin 2) :
    ((openedNewCodes Dt L).family.code (Sum.inl o)).PlaceAction (headAction (Dt := Dt) (L := L) r o j) :=
  copyRowAction_placeAction (FrobCode.copy_isCopy _)
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).laws (Sum.inl o)) (r o)

variable (flips : ∀ s, S.outer.PointFlips s (r s))
  (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
    if x = r o then 1 else 0)

include flips hflip in
/-- **The action of an old code at its copied point is natural for the passage of every code through the pair**
(Lemma 15.17): the copied point crosses every code literally. -/
theorem headAction_natural (o : Bool) (j : Fin 2) (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inl o)) (placeSlice (headAction (Dt := Dt) (L := L) r o j)) := by
  have h1 := passReaderNatural_of_halfBraid
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).braid t (Sum.inl o)) (r o)
    (openedNewCodes_copied_col (L := L) r flips hflip o t)
  have h2 := passReaderNatural_successive_kronecker_one h1
    (B := ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' (Charged.chargeOf period
      (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))))).tensor
      (FrobCodeFamily.Carrier.unitC (openedNewCodes Dt L).family)).pass t)
  have e : placeSlice (headAction (Dt := Dt) (L := L) r o j) = fun p =>
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (r o) p ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) :=
    funext fun p => placeSlice_copyRowAction _ _ _
  rw [e]
  exact h2

include flips hflip in
/-- **The head cut of an old code at its copied point is right linear** for the right action of the reference
through the inverse passage of the pair word. -/
theorem headCut_right (o : Bool) (j : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inl o)))) :
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl o) i)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r o j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul
          (R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j))ᴴ =
      rightActThrough R'.toSlotFrame.mul
          (R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j))ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl o) i)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r o j) h)ᴴ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) :=
  R'.actionReader_copyImage_right (headAction_placeAction r o j)
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j)
    (headAction_natural r flips hflip o j) i

include flips hflip in
/-- **The head cuts of the two old codes commute** (the mixed half-braid at the copied points). -/
theorem headCut_comm_headCut (j : Fin 2) (iL : Fin (Fintype.card (Cd.X (Sum.inl false))))
    (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) iL)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r false j) h)ᴴ) *
      actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) iR)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r true j) h)ᴴ) =
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) iR)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r true j) h)ᴴ) *
      actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) iL)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r false j) h)ᴴ) := by
  have h := R'.actionReader_copyImage_comm (Sum.inl false) (Sum.inl true) iL iR
    (placeSlice (headAction (Dt := Dt) (L := L) r false j)) (placeSlice (headAction (Dt := Dt) (L := L) r true j))
    (fun p x => kronecker_one_cross_form (Z := Fin qP × Unit)
      ((openedNewCodes Dt L).family.T (Sum.inl false) (Sum.inl true))
      (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl false)) (r false))
      (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl true)) (r true))
      (fun p x => refRow_mul_half
        ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).braid (Sum.inl false)
          (Sum.inl true)) (r false) (openedNewCodes_copied_row (L := L) r flips hflip false (Sum.inl true)) p
          (r true) x) p x)
  exact h.symm

include flips hflip in
/-- **The head cut of an old code commutes with the opened reader of a comparison code** whose slices are the passed
partitions `Θ_x = Σ_l Q_l (S_(l x) ⊗ 1)` through the head letter, when the head blocks commute with the middle actions
`Q_l`. -/
theorem headCut_comm_opened (J : OpenedCompReaders Dt L R')
    (Qm : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H →
      Matrix (Fin qP × (Fin qP × Unit)) (Fin qP × (Fin qP × Unit)) ℂ)
    (hJ : ∀ j h, placeSlice (J.ρ j) h = refPassedPartition
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr (RNatSort.comp j))) id (Qm j) h)
    (hQ : ∀ j o c l, (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl o)) (r o) c ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ)) * Qm j l =
      Qm j l * (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl o)) (r o) c ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ)))
    (o : Bool) (j : Fin 2) (iO : Fin (Fintype.card (Cd.X (Sum.inl o))))
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j))))) :
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl o) iO)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r o j) h)ᴴ) *
      actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp j)) i)
        (fun h => (placeSlice (J.ρ j) h)ᴴ) =
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp j)) i)
        (fun h => (placeSlice (J.ρ j) h)ᴴ) *
      actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl o) iO)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r o j) h)ᴴ) := by
  have h := R'.actionReader_copyImage_comm (Sum.inl o) (Sum.inr (RNatSort.comp j)) iO i
    (placeSlice (headAction (Dt := Dt) (L := L) r o j))
    (fun h => refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
      (Sum.inr (RNatSort.comp j))) id (Qm j) h)
    (fun p x => refRowCut_mul_passedPartition
        ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).braid (Sum.inl o)
          (Sum.inr (RNatSort.comp j))) (r o) (openedNewCodes_copied_row (L := L) r flips hflip o _) id (Qm j)
        (hQ j o) p x)
  have e : actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp j)) i)
        (fun h => (placeSlice (J.ρ j) h)ᴴ) =
      actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp j)) i) (fun h => (refPassedPartition
        ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
          (Sum.inr (RNatSort.comp j))) id (Qm j) h)ᴴ) := by
    unfold actionReader
    exact Finset.sum_congr rfl fun h _ =>
      congrArg (fun M => rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp j)) i h) ⊗ₖ M)
        (congrArg conjTranspose (hJ j h))
  rw [e]
  exact h.symm

section Cuts

variable {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : OpenedCompReaders Dt L R')

include flips hflip in
/-- **The head cuts of the fused pairs at the copied points of the old codes** (for Lemma 15.17): at
the readers of the fused letters from the action of the comparison codes, whose slices are passed
partitions through the head letter with middle actions commuting with the head blocks, the cuts
`E_(i_L, i_R) = D^L_(i_L) D^R_(i_R)` of the old codes at their copied points, with entries in the record field. -/
def ExtendedReaders.HeadCuts.ofCopied
    (hmem : ∀ j (i : Fin (X.base.slots ((srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (srtJ (L := L)) (Λ := ΛJ (L := L)) X.imgJ (X.actJ J))
    (hpass : ∀ a, X.pairPass a =
      R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a))
    (Qm : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H →
      Matrix (Fin qP × (Fin qP × Unit)) (Fin qP × (Fin qP × Unit)) ℂ)
    (hJ : ∀ j h, placeSlice (J.ρ j) h = refPassedPartition
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr (RNatSort.comp j))) id (Qm j) h)
    (hQ : ∀ j o c l, (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl o)) (r o) c ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ)) * Qm j l =
      Qm j l * (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl o)) (r o) c ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ)))
    (hmemCut : ∀ j iL iR p q,
      (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) r false j) iL *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) r true j) iR) p q ∈ X.L.complexEmbedding.range) :
    (X.extendedReadersOfOpened J hmem hright).HeadCuts :=
  ExtendedReaders.HeadCuts.ofPlaces (X.extendedReadersOfOpened J hmem hright) (Sum.inl false) (Sum.inl true)
    (fun j => headAction (Dt := Dt) (L := L) r false j) (fun j => headAction (Dt := Dt) (L := L) r true j)
    (fun j => headAction_placeAction r false j) (fun j => headAction_placeAction r true j)
    (fun j iL iR => headCut_comm_headCut R' r flips hflip j iL iR)
    (fun j iL i => headCut_comm_opened R' r flips hflip J Qm hJ hQ false j iL i)
    (fun j iR i => headCut_comm_opened R' r flips hflip J Qm hJ hQ true j iR i)
    (fun j iL => by rw [hpass j]; exact headCut_right R' r flips hflip false j iL)
    (fun j iR => by rw [hpass j]; exact headCut_right R' r flips hflip true j iR)
    hmemCut

end Cuts

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record

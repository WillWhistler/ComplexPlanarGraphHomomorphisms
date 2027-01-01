module

public import SymPlGH.Evaluation.Odd.Record.RefinedExtended
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces

/-!
# Head cuts refined by one more leg (Lemmas 15.17 and 13.19)

Lemma 15.17 (both ends of a letter carry one position of `Z`), Lemmas 15.17 and 13.19.

Head cuts `E_c` of the fused pairs with legs (`HeadCuts.Legs`) read on their legs (`HeadCuts.LegReads`) are refined
by a family of cuts `D_x` over the slots `x` of one more sort `s` (`HeadCuts.refineLeg`): the cuts `E_c D_x` over the
pairs `(c, x)`, with the slot action `(c, x) ↦ (g c, g_s x)`. The new cuts are head cuts once the `D_x` are
self-adjoint, orthogonal, sum to one, commute with the left multiplications, the cuts `E_c`, the old pieces `E_c Θ_i`
of the readers of the fused letters (only on their range: no commutation with `Θ_i` alone is needed) and the right
action through the inverse passage of the pair word, are moved by the slot action as the slots, and the products `E_c D_x` read in the record field. The legs are those of `E_c` followed by the slot `x`
(`HeadCuts.refineLegLegs`), and when each `D_x` is the opened reader `∑_μ R(img x μ) ⊗ act μ` the refined cuts are read
on their legs (`HeadCuts.refineLegReads`). At a cell this refines the head cuts of the two old place pairs by the
copies of the centre at the slots of its sort; the per-piece central idempotent of the piece `(c, x)` is `E_c D_x`
(`HeadCuts.refineLeg_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd}

namespace ExtendedReaders

variable {E : X.ExtendedReaders}

namespace HeadCuts

/-- The slot of a one-sort leg. -/
def singleLeg (s : X.base.sorts) (x : Fin (X.base.slots s)) :
    (t : Fin [s].length) → Fin (X.base.slots ([s].get t))
  | ⟨0, _⟩ => x
  | ⟨n + 1, h⟩ => absurd h (by simp)

/-- The legs of a one-sort leg are distinct. -/
theorem singleLeg_injective (s : X.base.sorts) : Function.Injective (singleLeg (X := X) s) := fun x x' h =>
  congrFun h ⟨0, by simp⟩

/-- Every family of legs on one sort is a single leg. -/
theorem singleLeg_surjective (s : X.base.sorts) : Function.Surjective (singleLeg (X := X) s) := fun l =>
  ⟨l ⟨0, by simp⟩, funext fun t => match t with
    | ⟨0, _⟩ => rfl
    | ⟨n + 1, h⟩ => absurd h (by simp)⟩

/-- The leg of a moved slot is the moved leg. -/
theorem singleLeg_act (s : X.base.sorts) (g : X.base.Perms) (x : Fin (X.base.slots s)) :
    ∀ t, singleLeg (X := X) s (g s x) t = g ([s].get t) (singleLeg s x t)
  | ⟨0, _⟩ => rfl
  | ⟨n + 1, h⟩ => absurd h (by simp)

variable (H : E.HeadCuts) (s : X.base.sorts)
  (Dc : ∀ j, Fin (X.base.slots s) → Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
    (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ)

/-- **Head cuts refined by the cuts of one more sort** (Lemma 15.17): the cuts `E_c D_x` over the pairs `(c, x)` of
a head cut and a slot of the sort `s`, with the slot action `(c, x) ↦ (g c, g_s x)`. -/
def refineLeg
    (hleft : ∀ j x (y : Fin X.base.rdim → ℂ),
      (leftMulM X.mB y ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) * Dc j x =
        Dc j x * (leftMulM X.mB y ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)))
    (hherm : ∀ j x, (Dc j x)ᴴ = Dc j x)
    (horth : ∀ j x x', Dc j x * Dc j x' = if x = x' then Dc j x else 0)
    (hsum : ∀ j, ∑ x, Dc j x = 1)
    (hcross : ∀ j c x, H.cut j c * Dc j x = Dc j x * H.cut j c)
    (hcomm : ∀ j c x i, Dc j x * (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) * Dc j x)
    (hright : ∀ j x, (show Matrix (Fin k × WordIdx X.base.letterDim (X.pairOf j))
        (Fin k × WordIdx X.base.letterDim (X.pairOf j)) ℂ from Dc j x) * rightActThrough Fr.mul (X.pairPass j)ᴴ =
      rightActThrough Fr.mul (X.pairPass j)ᴴ * ((show Matrix (Fin k × WordIdx X.base.letterDim (X.pairOf j))
        (Fin k × WordIdx X.base.letterDim (X.pairOf j)) ℂ from Dc j x) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hmoves : ∀ (g : X.base.Perms) j x,
      (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
          Dc j x =
        Dc j (g s x) *
          (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)))
    (hmem : ∀ j c x p q, (H.cut j c * Dc j x) p q ∈ X.L.complexEmbedding.range) :
    E.HeadCuts where
  Cut j := H.Cut j × Fin (X.base.slots s)
  cut j c := H.cut j c.1 * Dc j c.2
  left j c y := mul_comm_of_comm _ _ _ (H.left j c.1 y) (hleft j c.2 y)
  herm j c := by
    rw [Matrix.conjTranspose_mul, hherm, H.herm, hcross]
  orth j c c' := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Dc j c.2), ← hcross j c'.1 c.2, Matrix.mul_assoc,
      ← Matrix.mul_assoc (H.cut j c.1), H.orth, horth]
    obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  sum j := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hsum, Matrix.mul_one]
    exact H.sum j
  comm j c i := by
    calc H.cut j c.1 * Dc j c.2 * X.legPairReader E.srt E.rs E.img E.act j i
        = Dc j c.2 * (H.cut j c.1 * X.legPairReader E.srt E.rs E.img E.act j i) := by
          rw [hcross j c.1 c.2, Matrix.mul_assoc]
      _ = H.cut j c.1 * X.legPairReader E.srt E.rs E.img E.act j i * Dc j c.2 := hcomm j c.1 c.2 i
      _ = X.legPairReader E.srt E.rs E.img E.act j i * (H.cut j c.1 * Dc j c.2) := by
          rw [H.comm j c.1 i, Matrix.mul_assoc]
  right j c := mul_rightAct_of_rightAct _ _ _ (H.right j c.1) (hright j c.2)
  cutAct g j c := (H.cutAct g j c.1, g s c.2)
  cutAct_one j c := by
    obtain ⟨a, b⟩ := c
    exact Prod.ext (H.cutAct_one j a) rfl
  cutAct_mul g h j c := by
    obtain ⟨a, b⟩ := c
    exact Prod.ext (H.cutAct_mul g h j a) rfl
  moves g j c := by
    rw [← Matrix.mul_assoc, H.moves, Matrix.mul_assoc, hmoves, ← Matrix.mul_assoc]
  cutL j c p q := (RingHom.mem_range.1 (hmem j c.1 c.2 p q)).choose
  cutL_emb j c p q := (RingHom.mem_range.1 (hmem j c.1 c.2 p q)).choose_spec

variable {H s Dc}
variable {hleft : ∀ j x (y : Fin X.base.rdim → ℂ),
      (leftMulM X.mB y ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) * Dc j x =
        Dc j x * (leftMulM X.mB y ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ))}
  {hherm : ∀ j x, (Dc j x)ᴴ = Dc j x}
  {horth : ∀ j x x', Dc j x * Dc j x' = if x = x' then Dc j x else 0}
  {hsum : ∀ j, ∑ x, Dc j x = 1}
  {hcross : ∀ j c x, H.cut j c * Dc j x = Dc j x * H.cut j c}
  {hcomm : ∀ j c x i, Dc j x * (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) * Dc j x}
  {hright : ∀ j x, (show Matrix (Fin k × WordIdx X.base.letterDim (X.pairOf j))
        (Fin k × WordIdx X.base.letterDim (X.pairOf j)) ℂ from Dc j x) * rightActThrough Fr.mul (X.pairPass j)ᴴ =
      rightActThrough Fr.mul (X.pairPass j)ᴴ * ((show Matrix (Fin k × WordIdx X.base.letterDim (X.pairOf j))
        (Fin k × WordIdx X.base.letterDim (X.pairOf j)) ℂ from Dc j x) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))}
  {hmoves : ∀ (g : X.base.Perms) j x,
      (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
          Dc j x =
        Dc j (g s x) *
          (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ))}
  {hmem : ∀ j c x p q, (H.cut j c * Dc j x) p q ∈ X.L.complexEmbedding.range}

/-- **The legs of the refined head cuts**: the legs of `E_c`, then the slot `x` of the sort `s`. -/
def refineLegLegs (HL : H.Legs) (hnodup : ∀ j, ((E.rs j).w ++ (HL.w j ++ [s])).Nodup) :
    (H.refineLeg s Dc hleft hherm horth hsum hcross hcomm hright hmoves hmem).Legs where
  w j := HL.w j ++ [s]
  legs j c := ReaderSystem.appendLegs (HL.legs j c.1) (singleLeg s c.2)
  legs_injective j c c' h := by
    obtain ⟨h1, h2⟩ := ReaderSystem.appendLegs_injective h
    exact Prod.ext (HL.legs_injective j h1) (singleLeg_injective s h2)
  legs_surjective j l := by
    obtain ⟨a, b, rfl⟩ := ReaderSystem.appendLegs_surjective l
    obtain ⟨c, rfl⟩ := HL.legs_surjective j a
    obtain ⟨x, rfl⟩ := singleLeg_surjective s b
    exact ⟨(c, x), rfl⟩
  legs_act g j c t :=
    ReaderSystem.appendLegs_act g _ _ _ _ (fun t => HL.legs_act g j c.1 t) (fun t => singleLeg_act s g c.2 t) t
  nodup := hnodup

/-- The images of the coordinates at a one-sort leg. -/
def singleImg {Λs : Type} (img : Fin (X.base.slots s) → Λs → Fin X.base.rdim → ℂ) :
    ∀ t : Fin [s].length, Fin (X.base.slots ([s].get t)) → Λs → Fin X.base.rdim → ℂ
  | ⟨0, _⟩ => img
  | ⟨n + 1, h⟩ => absurd h (by simp)

/-- **The refined head cuts read on their legs**: when each cut `D_x` is the opened reader
`∑_μ R(img x μ) ⊗ act μ`, the refined cut `E_c D_x` is the product along the legs of `E_c` and the slot `x`. -/
def refineLegReads (HL : H.Legs) (hnodup : ∀ j, ((E.rs j).w ++ (HL.w j ++ [s])).Nodup) (LR : H.LegReads HL)
    {Λs : Type} [Fintype Λs] [DecidableEq Λs] (img : Fin (X.base.slots s) → Λs → Fin X.base.rdim → ℂ)
    (act : ∀ j, Λs → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hD : ∀ j x, Dc j x = actionReader X.mB (img x) (act j)) :
    (H.refineLeg s Dc hleft hherm horth hsum hcross hcomm hright hmoves hmem).LegReads
      (refineLegLegs HL hnodup) where
  Λ j := ReaderSystem.appendTy (LR.Λ j) (fun _ : Fin [s].length => Λs)
  fintypeΛ j t := ReaderSystem.appendTy.instFintype t
  decEqΛ j t := ReaderSystem.appendTy.instDecidableEq t
  img j := ReaderSystem.appendImg (LR.img j) (singleImg (s := s) img)
  act j := ReaderSystem.appendAct (LR.act j) (fun _ : Fin [s].length => act j)
  cut_eq j c := by
    show H.cut j c.1 * Dc j c.2 = finProdM (HL.w j ++ [s]).length (fun t => actionReader X.mB
      (ReaderSystem.appendImg (LR.img j) (singleImg (s := s) img) t
        (ReaderSystem.appendLegs (HL.legs j c.1) (singleLeg s c.2) t))
      (ReaderSystem.appendAct (LR.act j) (fun _ : Fin [s].length => act j) t))
    rw [finProdM_append]
    simp only [ReaderSystem.actionReader_append_left, ReaderSystem.actionReader_append_right]
    rw [← LR.cut_eq j, hD]
    rfl

end HeadCuts

end ExtendedReaders

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

variable {E : X.ExtendedReaders} (H : E.HeadCuts) (sZ : Bool ⊕ (openedNewCodes Dt L).τ)
  (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
    (((openedNewCodes Dt L).family.code sZ).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
  (hρZ : ∀ j, ((openedNewCodes Dt L).family.code sZ).PlaceAction (ρZ j))

/-- **Head cuts refined by the places of one more code** (Lemma 15.17): the cuts `E_c D^Z_x` over
the pairs `(c, x)` of a head cut and a place `x` of the sort `s_Z`, `D^Z_x = ∑_h R(h_(x,h)) ⊗ ρ_hᴴ` the place cut of an
action `ρ` of the code of `s_Z` on the pair words. At a cell, `s_Z` is the sort of the centre and `D^Z_x` the copy of
the centre at its slot `x`. -/
def refinePlace
    (hcross : ∀ j c x, H.cut j c * X.placeCut sZ (ρZ j) x = X.placeCut sZ (ρZ j) x * H.cut j c)
    (hcomm : ∀ j c x i, X.placeCut sZ (ρZ j) x * (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) * X.placeCut sZ (ρZ j) x)
    (hright : ∀ j x, actionReader R'.toSlotFrame.mul (R'.copyImage sZ x) (fun h => (placeSlice (ρZ j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sZ x) (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hmem : ∀ j c x p q, (H.cut j c * X.placeCut sZ (ρZ j) x) p q ∈ X.L.complexEmbedding.range) :
    E.HeadCuts :=
  H.refineLeg sZ (fun j x => X.placeCut sZ (ρZ j) x) (fun _ x y => X.placeCut_left x y)
    (fun j x => X.placeCut_herm (hρZ j) x) (fun j x x' => X.placeCut_orth (hρZ j) x x')
    (fun j => X.placeCut_sum (hρZ j)) hcross hcomm hright (fun g _ x => X.placeCut_moves g x) hmem

variable {H sZ ρZ hρZ}
variable {hcross : ∀ j c x, H.cut j c * X.placeCut sZ (ρZ j) x = X.placeCut sZ (ρZ j) x * H.cut j c}
  {hcomm : ∀ j c x i, X.placeCut sZ (ρZ j) x * (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) * X.placeCut sZ (ρZ j) x}
  {hright : ∀ j x, actionReader R'.toSlotFrame.mul (R'.copyImage sZ x) (fun h => (placeSlice (ρZ j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sZ x) (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ))}
  {hmem : ∀ j c x p q, (H.cut j c * X.placeCut sZ (ρZ j) x) p q ∈ X.L.complexEmbedding.range}

/-- **The legs of the head cuts refined by the places of one more code**: the legs of `E_c`, then the place. -/
def refinePlaceLegs (HL : H.Legs) (hnodup : ∀ j, ((E.rs j).w ++ (HL.w j ++ ([sZ] : List X.base.sorts))).Nodup) :
    (H.refinePlace sZ ρZ hρZ hcross hcomm hright hmem).Legs :=
  refineLegLegs HL hnodup

/-- **The head cuts refined by the places of one more code, read on their legs**: the place cut is the opened reader
of the copy images of the code at the place and the adjoint slices of the action. -/
def refinePlaceReads (HL : H.Legs) (hnodup : ∀ j, ((E.rs j).w ++ (HL.w j ++ ([sZ] : List X.base.sorts))).Nodup)
    (LR : H.LegReads HL) :
    (H.refinePlace sZ ρZ hρZ hcross hcomm hright hmem).LegReads (refinePlaceLegs HL hnodup) :=
  refineLegReads HL hnodup LR (R'.copyImage sZ) (fun j h => (placeSlice (ρZ j) h)ᴴ) (fun _ _ => rfl)

end ResolvedChargedData.ExtendedReaders.HeadCuts

end SymPlGH.Evaluation.Odd.Record

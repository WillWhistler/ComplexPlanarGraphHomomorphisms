module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCutBridge
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadingsHom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of the new codes at a cell from the bridges of its codes (Section 15)

Lemma 15.17 (the crossings of the codes are those of the lifts on their ranges; the
squares of the crossings over two independent slot pairs), Lemma 15.16 (the projection rule over
the whole bank), Lemma 15.17.

A code of the cell is bridged to the anchored range of the word of two lifts (`CellSortBridge`): a range `k` of a
projection `e` of the word of the lifts carried by its passages through the letters, a realization `ι` of that range in
the word of the realization list of the code with `ιᴴ ι = Π` and `ι ιᴴ = 1`, and the passages of the code through the
letters, cut by `Π`, carried along `ι` to the passages of the range. The grade code is bridged to the word of the two
total-zero lifts (`gradeSortBridge`). For a bridged code:

* `CellSortBridge.cutCab_square`: its cut crossing forms a square with every map of trees of letters whose realization
  the word passages of the lifts of the cell carry;
* `CellSortBridge.cutCab_natural`: so it is natural for every idempotent map of a tree of letters supported over the
  whole bank (the projection rule);
* `CellSortBridge.proj_idem`: its projection on the word of the realization list is idempotent.

With bridges for all codes of the cell, the squares of the crossings with the ranges and the projections of the codes
have their frame readings (`sortBridge_readings`), and the data of the new codes at the reading of the cell
(`cellPremisesOfBridges`) and the inputs of the new codes (`cellInputsOfBridges`) follow from the self-passage laws,
the squares with the passages of the codes through the letters and the symmetry of the crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- A map `r i` with `i r = 1` is idempotent. -/
theorem idem_of_retract {A B : 𝒞} (r : A ⟶ B) (i : B ⟶ A) (hi : i ≫ r = 𝟙 B) (P : A ⟶ A) (hP : r ≫ i = P) :
    P ≫ P = P := by
  rw [← hP, Category.assoc, reassoc_of% hi]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.AlphY Notation.LObjY Notation.RY Notation.EWY Notation.FullCY
  Notation.EActY Notation.RngY

/-! ### The bridge of a code of the cell to the anchored range of the word of two lifts -/

set_option maxHeartbeats 1400000 in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **A code of the cell bridged to the anchored range of the word of two lifts** (Lemma 15.17): a range `k` of a
projection `e` of the word of the lifts `a`, `b`, carried by the passages of the word through the letters; a
realization `ι` of the range in the word of the realization list of the code, with `ιᴴ ι = Π` and `ι ιᴴ = 1`; and the
passage of the code through each letter, cut by `Π` on both sides, the passage of the range carried along `ι`. -/
structure CellSortBridge (c : Y.CellSortCode) where
  /-- The first lift of the word. -/
  a : Bool ⊕ Bool
  /-- The second lift of the word. -/
  b : Bool ⊕ Bool
  /-- The anchored range. -/
  R : EWY
  /-- The inclusion of the range into the word of the lifts. -/
  k : R ⟶ Y.liftPairWord a b
  /-- The projection of the word of the lifts on the range. -/
  e : Y.liftPairWord a b ⟶ Y.liftPairWord a b
  hk : k ≫ (EDagY).adjoint k = 𝟙 R
  hke : (EDagY).adjoint k ≫ k = e
  he : ∀ β, (e ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β = Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ e)
  /-- The realization of the range in the word of the realization list of the code. -/
  ι : R ⟶ Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList c)).obj
  hE : (EDagY).adjoint ι ≫ ι = (Y.sortProj c).hom.hom
  hι : ι ≫ (EDagY).adjoint ι = 𝟙 R
  hb : ∀ β, ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ (Y.sortPass c β).hom.hom ≫
      ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom) =
    ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ ((EDagY).adjoint ι ▷ (ExtCY).letter β) ≫
      ((k ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ (EDagY).adjoint k)) ≫
        ((ExtCY).letter β ◁ ι) ≫ ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom)

set_option maxHeartbeats 1200000 in
/-- **The projection `j e jᴴ` of the word of two lifts is natural for its passages** when `j` intertwines the passages
of the lifts with the passages of the code. -/
theorem ofIncl_he (c : Y.CellSortCode) (a b : Bool ⊕ Bool)
    (j : Y.liftPairWord a b ⟶ Detectors.Alpha.aread (AlphY).obj c.U)
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β)) (c.Pw.pass β) j) (β : Bool) :
    ((j ≫ c.e.hom ≫ (EDagY).adjoint j) ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β =
      Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ (j ≫ c.e.hom ≫ (EDagY).adjoint j)) := by
  have h₁ : ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β)) (c.Pw.pass β) (j ≫ c.e.hom) :=
    (hn β).comp (show ObjNatural (c.Pw.pass β) (c.Pw.pass β) c.e.hom from c.Pw.natE β)
  have h₂ : ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β))
      (((Y.cellCodeFamily).pairLetters a b) (.inl β)) ((j ≫ c.e.hom) ≫ (EDagY).adjoint j) :=
    ObjNatural.comp h₁ (hn β).adjoint
  rw [Category.assoc] at h₂
  exact h₂

/-- **A code of the cell bridged through an isometry of the word of two lifts into its word** (Lemma 15.17): for an
actual isometry `j` of the word of the lifts into the word of the code with `e jᴴ j = e = jᴴ j e`, intertwining the
passages of the word of the lifts with the passages of the code, the range `k` of `j e jᴴ`, carried by the passages
of the lifts, realized along `k j ι`. -/
def CellSortBridge.ofIncl (c : Y.CellSortCode) (a b : Bool ⊕ Bool)
    (j : Y.liftPairWord a b ⟶ Detectors.Alpha.aread (AlphY).obj c.U) (hj : j ≫ (EDagY).adjoint j = 𝟙 _)
    (hjA : j ∈ (EActY).actual) (h1 : c.e.hom ≫ (EDagY).adjoint j ≫ j = c.e.hom)
    (h2 : (EDagY).adjoint j ≫ j ≫ c.e.hom = c.e.hom)
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters a b) (.inl β)) (c.Pw.pass β) j) :
    Y.CellSortBridge c :=
  have hE : c.e.hom ≫ c.e.hom = c.e.hom := congrArg InducedCategory.Hom.hom (CellWordCode.e_idem c.K)
  have heA : c.e.hom ∈ (EActY).actual := CellWordCode.he c.K
  have hea : (EDagY).adjoint c.e.hom = c.e.hom := congrArg InducedCategory.Hom.hom (CellWordCode.e_adj c.K)
  have hA : j ≫ c.e.hom ≫ (EDagY).adjoint j ∈ (EActY).actual :=
    (EActY).comp_mem hjA ((EActY).comp_mem heA ((EActY).adjoint_mem hjA))
  let Sp := ReadWords.extSplit (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) (j ≫ c.e.hom ≫ (EDagY).adjoint j)
    hA (compressProj_idem _ _ hE h2) (compressProj_adjoint _ _ hea)
  { a := a
    b := b
    R := _
    k := Sp.incl
    e := j ≫ c.e.hom ≫ (EDagY).adjoint j
    hk := Sp.incl_iso
    hke := Sp.incl_proj
    he := Y.ofIncl_he c a b j hn
    ι := Sp.incl ≫ j ≫ (Y.sortIota c).hom
    hE := anchor_range' _ _ _ h1 h2 _ Sp.incl_proj _ (Y.sortProj_hom_hom c)
    hι := anchor_iso _ (Y.sortIota_iso c) _ _ hj Sp.incl_iso
    hb := fun β => Y.sortPass_range_bridge c β j h1 h2 Sp.incl Sp.incl_proj _ (hn β) }

variable {Y}

/-- **The cut crossing of a bridged code forms a square with every map of trees of letters whose realization the word
passages of the lifts of the cell carry** (Lemma 15.17). -/
theorem CellSortBridge.cutCab_square {c : Y.CellSortCode} (B : Y.CellSortBridge c) (hper : 2 < period)
    (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x')
    (hψ : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    ((RY).wire (Y.sortRealized c hper).l ◁ ψ) ≫ (Y.sortRealized c hper).cutCab x' =
      (Y.sortRealized c hper).cutCab x ≫ (ψ ▷ (RY).wire (Y.sortRealized c hper).l) :=
  Y.sortCutCab_square c B.a B.b B.hk B.hke B.he B.hE B.hι B.hb x x' ψ (fun y _ => hψ y)

/-- **A code with a bridge is bridged** (Lemma 15.17): the cut crossing of its realization forms a square with every
map of passive words whose realization the word passages of the lifts carry. -/
theorem CellSortBridge.sortBridged {c : Y.CellSortCode} (B : Y.CellSortBridge c) (hper : 2 < period) :
    Y.SortBridged c hper :=
  fun T T' ψ hψ => B.cutCab_square hper T.tree T'.tree ψ hψ

/-- **The cut crossing of a bridged code is natural for every idempotent map of a tree of letters supported over the
whole bank** (Lemma 15.17, the projection rule Lemma 15.16 for the lifts of the cell). -/
theorem CellSortBridge.cutCab_natural {c : Y.CellSortCode} (B : Y.CellSortBridge c) (hper : 2 < period)
    (x : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x)
    (hA : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual)
    (hI : (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom) :
    ((RY).wire (Y.sortRealized c hper).l ◁ ψ) ≫ (Y.sortRealized c hper).cutCab x =
      (Y.sortRealized c hper).cutCab x ≫ (ψ ▷ (RY).wire (Y.sortRealized c hper).l) :=
  B.cutCab_square hper x x ψ fun y => Y.codeLifts_projRule_full y _ _ hA hI

/-- **The projection of a bridged code on the word of its realization list is idempotent**: `Π = ιᴴ ι` with
`ι ιᴴ = 1`. -/
theorem CellSortBridge.proj_idem {c : Y.CellSortCode} (B : Y.CellSortBridge c) :
    Y.sortProj c ≫ Y.sortProj c = Y.sortProj c := by
  refine ObjectProperty.hom_ext _ (InducedCategory.hom_ext ?_)
  simp only [rcomp_hom]
  exact idem_of_retract _ _ B.hι _ B.hE

/-- **The frame readings of the squares of the cut crossing of a bridged code with the range of a bridged code**
(Lemma 15.17): the range is an idempotent actual map of the word of its realization list, and the cut crossing is
natural for every idempotent map of that word supported over the whole bank. -/
theorem sortBridge_readings {cs ct : Y.CellSortCode} (Bs : Y.CellSortBridge cs) (Bt : Y.CellSortBridge ct)
    (hper : 2 < period) :
    FrameReadings Y (secondPair Y) ((RY).wire (Y.sortRealized cs hper).l) (Y.sortRealized ct hper).range
      ((Y.sortRealized cs hper).cutCab (WireTree.ofList (Y.sortRealized ct hper).l))
      ((Y.sortRealized cs hper).cutCab (WireTree.ofList (Y.sortRealized ct hper).l)) :=
  frameReadings_of_natural Y (secondPair Y) (Y.sortRealized ct hper).range_act Bt.proj_idem
    ((Y.sortRealized cs hper).cutCab_act _) fun ψ hA hI => Bs.cutCab_natural hper _ ψ hA hI

variable (Y)

/-- **The grade code is bridged to the anchored range of the word of the two total-zero lifts** (Lemma 15.17). -/
def gradeSortBridge (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) :
    Y.CellSortBridge (Y.gradeSortCode Hd) where
  a := .inr true
  b := .inr false
  R := _
  k := Y.gradeRange.incl
  e := Y.gradeLiftProj
  hk := Y.gradeRange.incl_iso
  hke := Y.gradeRange.incl_proj
  he β := Y.gradeLiftProj_natural β
  ι := Y.gradeAnchor Hd
  hE := Y.gradeAnchor_range Hd
  hι := Y.gradeAnchor_iso Hd
  hb β := Y.sortPass_proj_bridge Hd β

/-- **A map of words in the wire whose slot-conjugate class the lifts of the cell carry** (for
Lemma 15.17): the realization of the map, and of every map supported over the whole bank whose opened transport is a
conjugate of that of the map by one or two slot permutations, is natural for the word passages of the lifts. -/
def ConjLiftNatural {T T' : (RY).𝒜} (h : T ⟶ T') : Prop :=
  (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize h.hom.hom)) ∧
    (∀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : T ⟶ T',
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) → (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) ∧
    ∀ g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : T ⟶ T',
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) →
        (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
          ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)

variable {Y} in
/-- **The frame readings of the square of the cut crossing of a bridged code with a map of trees whose slot-conjugate
class the lifts carry** (Lemmas 15.17 and 15.16). -/
theorem sortBridge_readings_of_conj {cs : Y.CellSortCode} (Bs : Y.CellSortBridge cs) (hper : 2 < period)
    {x x' : WireTree} {h : (RY).evalTree x ⟶ (RY).evalTree x'} (hh : (RY).act h) (H : Y.ConjLiftNatural h) :
    FrameReadings Y (secondPair Y) ((RY).wire (Y.sortRealized cs hper).l) h ((Y.sortRealized cs hper).cutCab x)
      ((Y.sortRealized cs hper).cutCab x') :=
  frameReadings_of_conj Y (secondPair Y) hh ((Y.sortRealized cs hper).cutCab_act _)
    ((Y.sortRealized cs hper).cutCab_act _) (Bs.cutCab_square hper x x' h H.1)
    (fun g₀ g₁ ψ tψ fψ => Bs.cutCab_square hper x x' ψ (H.2.2 g₀ g₁ ψ tψ fψ))
    (fun g₁ ψ tψ fψ => Bs.cutCab_square hper x x' ψ (H.2.1 g₁ ψ tψ fψ))

/-! ### The unit of a code passes the letters -/

/-! ### The data of the new codes at the cell -/

section Cell

variable (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y)

/-- **The bridges of the codes of the cell at the sorts**: the grade code on the word of the two total-zero lifts,
the code of the centre and the comparison codes by given bridges. -/
def cellSortBridges (Bz : Y.CellSortBridge (Y.centreSortCode Hz)) (Bc : ∀ j, Y.CellSortBridge (comp j)) :
    ∀ t, Y.CellSortBridge (Y.cellSorts Hg Hz comp t)
  | .grade => Y.gradeSortBridge Hg
  | .centre => Bz
  | .comp j => Bc j

variable (hper : 2 < period)

open scoped Notation.XY_DtY

/-- **The squares of the cut crossings with the passages of the codes through the letters at two slot pairs from
the bridges** (for Lemma 15.17): when the lifts of the cell carry the slot-conjugate class of every
passage of every code of the cell through a letter. -/
theorem cellSorts_sqPass (Bt : ∀ t, Y.CellSortBridge (Y.cellSorts Hg Hz comp t))
    (hpass : ∀ t b, Y.ConjLiftNatural ((XY t).pass b)) (s t : RNatSort) (b : Bool) :
    (kPairRead Y).beside ((RY).wire (XY s).l) ((XY t).pass b) ≫
        (kPairRead Y).place ((XY s).cutCab (.tensor (.letter b) (WireTree.ofList (XY t).l))) =
      (kPairRead Y).place ((XY s).cutCab (.tensor (WireTree.ofList (XY t).l) (.letter b))) ≫
        (kPairRead Y).beside' ((RY).wire (XY s).l) ((XY t).pass b) :=
  kPairRead_sqPass_of_readings Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp)) (XY)
    (fun s t b => sortBridge_readings_of_conj (Bt s) hper (x := .tensor (WireTree.ofList (XY t).l) (.letter b))
      (x' := .tensor (.letter b) (WireTree.ofList (XY t).l)) ((XY t).pass_act b) (hpass t b)) s t b

/-- **The realized data of the full codes at the reading of a cell from the bridges of its codes**
(for Lemma 15.17), at a period above `2`: the grade code, the code of the centre and the
comparison codes realized on the words of their realization lists, with their products from the self-passage laws,
the reading over two independent slot pairs with the squares of the crossings with the ranges and the projections
from the bridges, the squares with the passages of the codes through the letters and the symmetry of the
crossings. -/
noncomputable def cellPremisesOfBridges (hgrade : (Y.gradeSortCode Hg).SelfPassMul)
    (hcomp : ∀ j, (comp j).SelfPassMul) (Bt : ∀ t, Y.CellSortBridge (Y.cellSorts Hg Hz comp t))
    (sqPass : ∀ s t b, (kPairRead Y).beside ((RY).wire (XY s).l) ((XY t).pass b) ≫
        (kPairRead Y).place ((XY s).cutCab (.tensor (.letter b) (WireTree.ofList (XY t).l))) =
      (kPairRead Y).place ((XY s).cutCab (.tensor (WireTree.ofList (XY t).l) (.letter b))) ≫
        (kPairRead Y).beside' ((RY).wire (XY s).l) ((XY t).pass b))
    (Dt : RNatSort → OpenedCode S) (hDt : Dt = DtY)
    (symm : ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
      (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P)) :
    CellRealizedPremises Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp)) where
  Kp := kPairRead Y
  X := XY
  Mt := Y.sortsRealizedMul hper (Y.cellSorts Hg Hz comp) (Y.cellSorts_selfPassMul Hg Hz comp hgrade hcomp)
  sqE := kPairRead_sqE_of_readings Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp)) (XY)
    fun s t => sortBridge_readings (Bt s) (Bt t) hper
  sqP := kPairRead_sqP_of_readings Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp)) (XY)
    fun s t => sortBridge_readings (Bt s) (Bt t) hper
  sqPass := sqPass
  symm := hDt ▸ symm

end Cell

end RNatCell

end SymPlGH.Evaluation.Odd.Record

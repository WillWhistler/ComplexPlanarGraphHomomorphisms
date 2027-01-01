module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeBridge
public import SymPlGH.Evaluation.Odd.Detectors.BridgeSymm
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyWordNatural
public import SymPlGH.Evaluation.Odd.Detectors.BridgeTransport
public import SymPlGH.Evaluation.Odd.Detectors.BridgeNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The crossings of the sort codes cut by their projections, through every tree of letters (Lemma 15.17)

Lemma 15.17 (the passages of the codes through the letters are those of the lifts, carried
along the anchored range), Lemma 15.16 (the passages of the lifts are natural for the maps whose
realizations they carry).

At the cell, the passages of a sort code through the letters, cut by its projection `Π` at the output
(`RNatCell.sortCutPass`), cabled through a tree of letters, cut by `Π` at the input, are bridged to the cable of the
bridged passages (`RNatCell.liftCab`, `RNatCell.sortCutCab_bridge`). When the code is bridged to the anchored range of
the word of two lifts (`Π = r ι`, `ι r = 1`, a range `k` of a projection carried by the passages of the word), this
cable is the compression of the cabled passage of the word (`RNatCell.liftCab_compress`), which is the passage of the
word through the word of the tree over the alphabet of the code lifts (`RNatCell.liftCab_eq_word`, along
`RNatCell.treeObj_eq`; the realizations over the two alphabets agree, `RNatCell.rincl_code_eq`,
`RNatCell.realize_code_eq`). So the cut crossing forms a square with every map of trees of letters whose realization
the passages of the two lifts carry (`RNatCell.sortCutCab_square`), through the square of the passage of the word
of the two lifts (`RNatCell.liftPairCab_natural`). For the grade code with the total-zero lifts
(`RNatCell.gradeCutCab_square`) and the projection rule of the lifts over the whole bank this is the hypothesis of the
frame readings (`RNatCell.gradeCutCab_natural`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- An endomorphism is carried by the passage through the unit. -/
theorem unitPass_carried {w : 𝒞} (e : w ⟶ w) :
    (e ▷ 𝟙_ 𝒞) ≫ (ρ_ w).hom ≫ (λ_ w).inv = ((ρ_ w).hom ≫ (λ_ w).inv) ≫ (𝟙_ 𝒞 ◁ e) := by
  rw [rightUnitor_naturality_assoc, Category.assoc, leftUnitor_inv_naturality]

/-- The passage through the unit compresses to a retract. -/
theorem unitPass_compress {w R : 𝒞} {k : R ⟶ w} {kh : w ⟶ R} (hk : k ≫ kh = 𝟙 R) :
    (ρ_ R).hom ≫ (λ_ R).inv = (k ▷ 𝟙_ 𝒞) ≫ ((ρ_ w).hom ≫ (λ_ w).inv) ≫ (𝟙_ 𝒞 ◁ kh) := by
  simp only [Category.assoc]
  rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc, ← whiskerLeft_comp, hk, whiskerLeft_id,
    Category.comp_id]

/-- **Crossings carried along equalities of the crossed objects form a square with a map** when the crossings form
the square with the carried map. -/
theorem transportCross_square {w T T' S S' : 𝒞} (h : T = S) (h' : T' = S') (P : w ⊗ S ⟶ S ⊗ w) (P' : w ⊗ S' ⟶ S' ⊗ w)
    {ψ : T ⟶ T'} (hP : (w ◁ (eqToHom h.symm ≫ ψ ≫ eqToHom h')) ≫ P' = P ≫ ((eqToHom h.symm ≫ ψ ≫ eqToHom h') ▷ w)) :
    (w ◁ ψ) ≫ Detectors.transportCross h' P' = Detectors.transportCross h P ≫ (ψ ▷ w) := by
  subst h h'
  simpa [Detectors.transportCross] using hP

end Generic

namespace WireTree

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {L : Type} {f : L → 𝒞}
  {Pw : ObjectProperty (Detectors.Alpha.AWords f)} [Pw.IsMonoidal]

/-- **The cable of passages of an object through the read letters of a full monoidal subcategory of words**, through
a tree of letters: the given passage through the unit and through each read letter, cabled through a tensor
product. -/
def readCable (ℓ : Bool → Pw.FullSubcategory) (W : 𝒞) (cu : W ⊗ 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞 ⊗ W)
    (cl : ∀ b, W ⊗ Detectors.Alpha.aread f (ℓ b).obj ⟶ Detectors.Alpha.aread f (ℓ b).obj ⊗ W) :
    ∀ x : WireTree, W ⊗ Detectors.Alpha.aread f (eval ℓ x).obj ⟶ Detectors.Alpha.aread f (eval ℓ x).obj ⊗ W
  | .unit => cu
  | .letter b => cl b
  | .tensor x y => (α_ _ _ _).inv ≫ (readCable ℓ W cu cl x ▷ Detectors.Alpha.aread f (eval ℓ y).obj) ≫
      (α_ _ _ _).hom ≫ (Detectors.Alpha.aread f (eval ℓ x).obj ◁ readCable ℓ W cu cl y) ≫ (α_ _ _ _).inv

end WireTree

section Lists

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞} {ac : ActualClass dg} (Dc : ChainData dg ac)

/-- A map of words of lists carried along equalities of the lists keeps the squares with a passage. -/
theorem wordNatural_transport {X : 𝒞} (pw : ∀ T, Passage dg X (Dc.wordObj T)) {l₁ l₁' l₂ l₂' : List Bool}
    (h₁ : l₁ = l₁') (h₂ : l₂ = l₂') {f : Dc.wordObj l₁ ⟶ Dc.wordObj l₂} (hf : Detectors.WordNatural pw f) :
    Detectors.WordNatural pw (eqToHom (congrArg Dc.wordObj h₁).symm ≫ f ≫ eqToHom (congrArg Dc.wordObj h₂)) := by
  subst h₁ h₂
  simpa using hf

/-- The realizations of two tensor factors compared along equalities of the factors and of the lists. -/
theorem heq_tensor_append {A₁ A₁' A₂ A₂' : 𝒞} {l₁ l₁' l₂ l₂' : List Bool} (hA₁ : A₁ = A₁') (hA₂ : A₂ = A₂')
    (hl₁ : l₁ = l₁') (hl₂ : l₂ = l₂') {r₁ : A₁ ⟶ Dc.wordObj l₁} {r₁' : A₁' ⟶ Dc.wordObj l₁'}
    {r₂ : A₂ ⟶ Dc.wordObj l₂} {r₂' : A₂' ⟶ Dc.wordObj l₂'} (H₁ : HEq r₁ r₁') (H₂ : HEq r₂ r₂') :
    HEq ((r₁ ⊗ₘ r₂) ≫ (Dc.appendIso l₁ l₂).inv) ((r₁' ⊗ₘ r₂') ≫ (Dc.appendIso l₁' l₂').inv) := by
  subst hA₁ hA₂ hl₁ hl₂
  rw [eq_of_heq H₁, eq_of_heq H₂]

end Lists

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY

/-- The word of a tree of letters at the cell, in the ambient. -/
abbrev treeObj (x : WireTree) : EWY := Detectors.Alpha.aread (LObjY) ((RY).evalTree x).obj

/-- **The word of a tree of letters over the alphabet of the code lifts.** -/
def liftTreeWord : WireTree → FreeMonoidalCategory (Bool ⊕ Bool ⊕ Bool ⊕ Bool)
  | .unit => .unit
  | .letter b => .of (.inl b)
  | .tensor x y => .tensor (liftTreeWord x) (liftTreeWord y)

/-- The word of a tree of letters is the same object over the two alphabets. -/
theorem treeObj_eq : ∀ x : WireTree,
    Y.treeObj x = Detectors.Alpha.aread (Y.cellCodeAlphabet).obj (liftTreeWord x)
  | .unit => rfl
  | .letter _ => rfl
  | .tensor x y => congrArg₂ (· ⊗ ·) (treeObj_eq x) (treeObj_eq y)

/-- The realization list of a tree of letters is the same over the two alphabets. -/
theorem rword_eq : ∀ x : WireTree,
    (Y.cellCodeAlphabet).rword (liftTreeWord x) = (AlphY).rword ((RY).evalTree x).obj
  | .unit => rfl
  | .letter _ => rfl
  | .tensor x y => congrArg₂ (· ++ ·) (rword_eq x) (rword_eq y)

/-- The identification of the realization words of a tree of letters over the two alphabets. -/
theorem wordObj_rword_eq (x : WireTree) :
    (ExtCY).wordObj ((Y.cellCodeAlphabet).rword (liftTreeWord x)) =
      (ExtCY).wordObj ((AlphY).rword ((RY).evalTree x).obj) :=
  congrArg (ExtCY).wordObj (Y.rword_eq x)

/-- The realizations of a tree of letters over the two alphabets agree. -/
theorem rincl_code_heq : ∀ x : WireTree,
    HEq ((Y.cellCodeAlphabet).rincl (liftTreeWord x)) ((AlphY).rincl ((RY).evalTree x).obj)
  | .unit => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor x y => heq_tensor_append (ExtCY) (Y.treeObj_eq x).symm (Y.treeObj_eq y).symm (Y.rword_eq x)
      (Y.rword_eq y) (rincl_code_heq x) (rincl_code_heq y)

/-- **The realization of a tree of letters over the code alphabet is its realization over the alphabet of the cell**,
carried along the identifications of the words. -/
theorem rincl_code_eq (x : WireTree) :
    (Y.cellCodeAlphabet).rincl (liftTreeWord x) =
      eqToHom (Y.treeObj_eq x).symm ≫ (AlphY).rincl ((RY).evalTree x).obj ≫ eqToHom (Y.wordObj_rword_eq x).symm :=
  (conj_eqToHom_iff_heq _ _ (Y.treeObj_eq x).symm (Y.wordObj_rword_eq x)).2 (Y.rincl_code_heq x)

set_option maxHeartbeats 5300000 in
/-- **The realization over the code alphabet of a map of trees of letters carried along the identification of the
words is its realization over the alphabet of the cell**, carried along the identification of the realization
words. -/
theorem realize_code_eq (x x' : WireTree) (g : Y.treeObj x ⟶ Y.treeObj x') :
    (Y.cellCodeAlphabet).realize (U := liftTreeWord x) (V := liftTreeWord x')
        (eqToHom (Y.treeObj_eq x).symm ≫ g ≫ eqToHom (Y.treeObj_eq x')) =
      eqToHom (Y.wordObj_rword_eq x) ≫ (AlphY).realize (U := ((RY).evalTree x).obj) (V := ((RY).evalTree x').obj) g ≫
        eqToHom (Y.wordObj_rword_eq x').symm := by
  unfold Detectors.Alpha.Realized.realize
  rw [Y.rincl_code_eq x, Y.rincl_code_eq x']
  simp only [Detectors.LiftDagger.adjoint_comp', adjoint_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rfl

section LiftCab

variable {W : EWY}

/-- **The cable of passages of an object through the letters, through a tree of letters.** -/
def liftCab (Pb : ∀ b, W ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ W) :
    ∀ x : WireTree, W ⊗ Y.treeObj x ⟶ Y.treeObj x ⊗ W :=
  WireTree.readCable (Pw := cellWireWords Y) (cellWireLetter Y) W ((ρ_ _).hom ≫ (λ_ _).inv) Pb

/-- **An endomorphism carried by the passages through the letters is carried by their cable through every tree.** -/
theorem liftCab_carried (Pb : ∀ b, W ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ W) {e : W ⟶ W}
    (he : ∀ b, (e ▷ (ExtCY).letter b) ≫ Pb b = Pb b ≫ ((ExtCY).letter b ◁ e)) :
    ∀ x : WireTree, (e ▷ Y.treeObj x) ≫ Y.liftCab Pb x = Y.liftCab Pb x ≫ (Y.treeObj x ◁ e)
  | .unit => unitPass_carried _
  | .letter b => he b
  | .tensor x y => carried_cable (liftCab_carried Pb he x) (liftCab_carried Pb he y)

/-- **The cable of the compressed passages is the compression of the cable**, for a retract whose idempotent the
passages carry. -/
theorem liftCab_compress (Pb : ∀ b, W ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ W) {R : EWY} {k : R ⟶ W}
    {kh : W ⟶ R} (hk : k ≫ kh = 𝟙 R) {e : W ⟶ W} (hkh : kh ≫ k = e)
    (he : ∀ b, (e ▷ (ExtCY).letter b) ≫ Pb b = Pb b ≫ ((ExtCY).letter b ◁ e)) :
    ∀ x : WireTree, Y.liftCab (fun b => (k ▷ (ExtCY).letter b) ≫ Pb b ≫ ((ExtCY).letter b ◁ kh)) x =
      (k ▷ Y.treeObj x) ≫ Y.liftCab Pb x ≫ (Y.treeObj x ◁ kh)
  | .unit => unitPass_compress hk
  | .letter _ => rfl
  | .tensor x y =>
    calc Y.liftCab (fun b => (k ▷ (ExtCY).letter b) ≫ Pb b ≫ ((ExtCY).letter b ◁ kh)) (.tensor x y)
        = (α_ _ _ _).inv ≫ (((k ▷ Y.treeObj x) ≫ Y.liftCab Pb x ≫ (Y.treeObj x ◁ kh)) ▷ Y.treeObj y) ≫
            (α_ _ _ _).hom ≫ (Y.treeObj x ◁ ((k ▷ Y.treeObj y) ≫ Y.liftCab Pb y ≫ (Y.treeObj y ◁ kh))) ≫
              (α_ _ _ _).inv := by
          rw [← liftCab_compress Pb hk hkh he x, ← liftCab_compress Pb hk hkh he y]
          rfl
      _ = _ := (compress_cable hk hkh (Y.liftCab_carried Pb he y)).symm

/-- **The cable of the passages of a word over the code alphabet through the letters is its cabled passage through
the word of the tree**, carried along the identification of the words over the two alphabets. -/
theorem liftCab_eq_word {w : FreeMonoidalCategory (Bool ⊕ Bool ⊕ Bool ⊕ Bool)}
    (p : Detectors.Alpha.ALetters (EDagY) (Y.cellCodeAlphabet).obj (Detectors.Alpha.aread (Y.cellCodeAlphabet).obj w)) :
    ∀ x : WireTree, Y.liftCab (W := Detectors.Alpha.aread (Y.cellCodeAlphabet).obj w) (fun b => (p (.inl b)).map) x =
      transportCross (Y.treeObj_eq x) ((p.word (liftTreeWord x)).map)
  | .unit => (transportCross_refl _).symm
  | .letter _ => (transportCross_refl _).symm
  | .tensor x y =>
    calc Y.liftCab (W := Detectors.Alpha.aread (Y.cellCodeAlphabet).obj w) (fun b => (p (.inl b)).map) (.tensor x y)
        = (α_ _ _ _).inv ≫ (transportCross (Y.treeObj_eq x) ((p.word (liftTreeWord x)).map) ▷ Y.treeObj y) ≫
            (α_ _ _ _).hom ≫ (Y.treeObj x ◁ transportCross (Y.treeObj_eq y) ((p.word (liftTreeWord y)).map)) ≫
              (α_ _ _ _).inv := by
          rw [← liftCab_eq_word p x, ← liftCab_eq_word p y]
          rfl
      _ = _ := transport_cable _ _ _ _

end LiftCab

/-- Composites of maps of words read in the ambient. -/
theorem rcomp_hom {U V T : (RY).𝒜} (f : U ⟶ V) (g : V ⟶ T) : (f ≫ g).hom.hom = f.hom.hom ≫ g.hom.hom := rfl

/-- Maps of words beside a word read in the ambient. -/
theorem rwhiskerLeft_hom (U : (RY).𝒜) {V T : (RY).𝒜} (f : V ⟶ T) :
    (U ◁ f).hom.hom = (Detectors.Alpha.aread (LObjY) U.obj ◁ f.hom.hom) := rfl

/-- Maps of words in front of a word read in the ambient. -/
theorem rwhiskerRight_hom {V T : (RY).𝒜} (f : V ⟶ T) (U : (RY).𝒜) :
    (f ▷ U).hom.hom = (f.hom.hom ▷ Detectors.Alpha.aread (LObjY) U.obj) := rfl

/-- The passage of a sort code through a letter, cut by its projection at the output. -/
abbrev sortCutPass (c : Y.CellSortCode) (b : Bool) :
    (RY).wire (Y.sortList c) ⊗ (RY).letter b ⟶ (RY).letter b ⊗ (RY).wire (Y.sortList c) :=
  Y.sortPass c b ≫ ((RY).letter b ◁ Y.sortProj c)

/-- The cut passage of a sort code through a letter, read in the ambient. -/
theorem sortCutPass_hom (c : Y.CellSortCode) (b : Bool) :
    (Y.sortCutPass c b).hom.hom = (Y.sortPass c b).hom.hom ≫ ((ExtCY).letter b ◁ (Y.sortProj c).hom.hom) := rfl

set_option maxHeartbeats 300000 in
/-- **The crossing of a sort code through a tree of letters, cut by its projection, is bridged to the cable of the
bridged passages through the letters** (Lemma 15.17), from the bridges at the letters. -/
theorem sortCutCab_bridge (c : Y.CellSortCode) {L : EWY} {r : (Detectors.Alpha.aread (LObjY)
      ((RY).wire (Y.sortList c)).obj) ⟶ L} {ι : L ⟶ Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList c)).obj}
    (hE : r ≫ ι = (Y.sortProj c).hom.hom) (hι : ι ≫ r = 𝟙 L)
    (lb : ∀ b, L ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ L)
    (hb : ∀ b, ((Y.sortProj c).hom.hom ▷ (ExtCY).letter b) ≫ (Y.sortCutPass c b).hom.hom =
      ((Y.sortProj c).hom.hom ▷ (ExtCY).letter b) ≫ (r ▷ (ExtCY).letter b) ≫ lb b ≫ ((ExtCY).letter b ◁ ι) ≫
        ((ExtCY).letter b ◁ (Y.sortProj c).hom.hom)) :
    ∀ x : WireTree, ((Y.sortProj c).hom.hom ▷ Y.treeObj x) ≫ ((RY).cab (Y.sortCutPass c) x).hom.hom =
      ((Y.sortProj c).hom.hom ▷ Y.treeObj x) ≫ (r ▷ Y.treeObj x) ≫ Y.liftCab lb x ≫ (Y.treeObj x ◁ ι) ≫
        (Y.treeObj x ◁ (Y.sortProj c).hom.hom)
  | .unit => cutBridge_unit hE hι
  | .letter b => hb b
  | .tensor x y => cutBridge_tensor hE hι (sortCutCab_bridge c hE hι lb hb x) (sortCutCab_bridge c hE hι lb hb y)

/-- The word of two code lifts, in the ambient. -/
abbrev liftPairWord (a b : Bool ⊕ Bool) : EWY := (Y.codeLifts a).range ⊗ (Y.codeLifts b).range

/-- The passage of the word of two code lifts through a letter. -/
abbrev liftPairPass (a b : Bool ⊕ Bool) (β : Bool) :
    Y.liftPairWord a b ⊗ (ExtCY).letter β ⟶ (ExtCY).letter β ⊗ Y.liftPairWord a b :=
  (((Y.cellCodeFamily).pairLetters a b) (.inl β)).map

/-- **The passage of the word of two code lifts through trees of letters forms a square with every map of trees whose
realization the passages of the two lifts carry** (Lemma 15.16). -/
theorem liftPairCab_natural (a b : Bool ⊕ Bool) (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x')
    (hW : ∀ y ∈ [a, b], Detectors.WordNatural ((ExtCY).cablePassage ((Y.cellCodeFamily).q y))
      ((AlphY).realize (U := ((RY).evalTree x).obj) (V := ((RY).evalTree x').obj) ψ.hom.hom)) :
    (Y.liftPairWord a b ◁ ψ.hom.hom) ≫ Y.liftCab (Y.liftPairPass a b) x' =
      Y.liftCab (Y.liftPairPass a b) x ≫ (ψ.hom.hom ▷ Y.liftPairWord a b) := by
  set g' := eqToHom (Y.treeObj_eq x).symm ≫ ψ.hom.hom ≫ eqToHom (Y.treeObj_eq x') with hg'
  have hreal := Y.realize_code_eq x x' ψ.hom.hom
  have hW' : ∀ y ∈ [a, b], Detectors.WordNatural ((ExtCY).cablePassage ((Y.cellCodeFamily).q y))
      ((Y.cellCodeAlphabet).realize (U := liftTreeWord x) (V := liftTreeWord x') g') := by
    intro y hy
    rw [hreal]
    exact wordNatural_transport (ExtCY) _ (Y.rword_eq x).symm (Y.rword_eq x').symm (hW y hy)
  have ha := (Y.cellCodeAlphabet).relates_of_realize ((Y.cellCodeFamily).rule a) g' (hW' a (by simp))
  have hb' := (Y.cellCodeAlphabet).relates_of_realize ((Y.cellCodeFamily).rule b) g' (hW' b (by simp))
  have hP' := (Y.cellCodeFamily).pairLetters_word_natural a b (liftTreeWord x) (liftTreeWord x') ha hb'
  have e₁ : Y.liftCab (Y.liftPairPass a b) x =
      transportCross (Y.treeObj_eq x) ((((Y.cellCodeFamily).pairLetters a b).word (liftTreeWord x)).map) :=
    Y.liftCab_eq_word _ x
  have e₂ : Y.liftCab (Y.liftPairPass a b) x' =
      transportCross (Y.treeObj_eq x') ((((Y.cellCodeFamily).pairLetters a b).word (liftTreeWord x')).map) :=
    Y.liftCab_eq_word _ x'
  rw [e₁, e₂]
  exact transportCross_square (Y.treeObj_eq x) (Y.treeObj_eq x') _ _ hP'

/-- **The crossing of a sort code cut by its projection forms a square with every map of trees of letters whose
realization the passages of two lifts carry** (Lemmas 15.17 and 15.16), when the code is bridged to the anchored range
of the word of the two lifts: `Π = r ι`, `ι r = 1`, the range `k` of a projection `e` of the word carried by its
passages through the letters, and the passage of the code through each letter, cut by `Π` on both sides, the
passage of the range carried along `ι`. -/
theorem sortCutCab_square (c : Y.CellSortCode) (a b : Bool ⊕ Bool) {R : EWY}
    {k : R ⟶ Y.liftPairWord a b} {e : Y.liftPairWord a b ⟶ Y.liftPairWord a b}
    (hk : k ≫ (EDagY).adjoint k = 𝟙 R) (hke : (EDagY).adjoint k ≫ k = e)
    (he : ∀ β, (e ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β = Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ e))
    {ι : R ⟶ Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList c)).obj}
    (hE : (EDagY).adjoint ι ≫ ι = (Y.sortProj c).hom.hom) (hι : ι ≫ (EDagY).adjoint ι = 𝟙 R)
    (hb : ∀ β, ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ (Y.sortPass c β).hom.hom ≫
        ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom) =
      ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ ((EDagY).adjoint ι ▷ (ExtCY).letter β) ≫
        ((k ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ (EDagY).adjoint k)) ≫
          ((ExtCY).letter β ◁ ι) ≫
          ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom))
    (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x')
    (hW : ∀ y ∈ [a, b], Detectors.WordNatural ((ExtCY).cablePassage ((Y.cellCodeFamily).q y))
      ((AlphY).realize (U := ((RY).evalTree x).obj) (V := ((RY).evalTree x').obj) ψ.hom.hom)) :
    ((RY).wire (Y.sortList c) ◁ ψ) ≫ ((Y.sortProj c ▷ (RY).evalTree x') ≫ (RY).cab (Y.sortCutPass c) x') =
      ((Y.sortProj c ▷ (RY).evalTree x) ≫ (RY).cab (Y.sortCutPass c) x) ≫ (ψ ▷ (RY).wire (Y.sortList c)) := by
  have hP := Y.liftPairCab_natural a b x x' ψ hW
  have hl : (R ◁ ψ.hom.hom) ≫ Y.liftCab (fun β => (k ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β ≫
        ((ExtCY).letter β ◁ (EDagY).adjoint k)) x' =
      Y.liftCab (fun β => (k ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ (EDagY).adjoint k)) x ≫
        (ψ.hom.hom ▷ R) := by
    rw [Y.liftCab_compress _ hk hke he x, Y.liftCab_compress _ hk hke he x']
    exact compress_crossing_natural hP
  have hb' : ∀ β, ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ (Y.sortCutPass c β).hom.hom =
      ((Y.sortProj c).hom.hom ▷ (ExtCY).letter β) ≫ ((EDagY).adjoint ι ▷ (ExtCY).letter β) ≫
        ((k ▷ (ExtCY).letter β) ≫ Y.liftPairPass a b β ≫ ((ExtCY).letter β ◁ (EDagY).adjoint k)) ≫
          ((ExtCY).letter β ◁ ι) ≫ ((ExtCY).letter β ◁ (Y.sortProj c).hom.hom) := fun β => by
    rw [Y.sortCutPass_hom]
    exact hb β
  have bx := Y.sortCutCab_bridge c hE hι _ hb' x
  have bx' := Y.sortCutCab_bridge c hE hι _ hb' x'
  refine ObjectProperty.hom_ext _ (InducedCategory.hom_ext ?_)
  simp only [rcomp_hom, rwhiskerLeft_hom, rwhiskerRight_hom]
  exact square_of_cutBridge bx bx' hl

/-! ### The grade code -/

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

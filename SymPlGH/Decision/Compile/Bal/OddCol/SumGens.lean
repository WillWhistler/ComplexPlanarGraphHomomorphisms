module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumNat
public import SymPlGH.Decision.Compile.Bal.OddCol.NatConverse
public import SymPlGH.Decision.Compile.Bal.OddCol.DecTests

/-!
# The original generators of the graded table at the cut letters (Section 44)

Section 44 (the transported original maps suffice) with Section 43 and
Theorem 44.4: the coefficients of the rows of the column table of the inputs read maps of the word category
from the words of the representatives to the words of the rows, whose images are natural for the detectors (the
representatives of the realized table); with the two images of the cups of the carriers these are the original
generators of the decoding (`cutGens`), and every one of them is a realized map (`cutGens_nat`).

* `ogMap`: the original generator of a map of carrier words, read between the right-nested words of its codes;
* `ogZero`: the zero generator between the words of two code lists.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v w

section CupWord

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}

/-- **The cup of a letter followed by the inverse right unitor of the dual letter.** -/
def cupWordAt (D : ChainData dw act) (b : Bool) : 𝟙_ Cw ⟶ D.letter b ⊗ (D.letter (!b) ⊗ 𝟙_ Cw) :=
  letterCup D b ≫ (D.letter b ◁ (ρ_ (D.letter (!b))).inv)

/-- **The cup of a letter as a map of carrier words**, from the empty word to the word `b (!b)`. -/
def cupWordOf (D : ChainData dw act) (b : Bool) : D.wordObj [] ⟶ D.wordObj [b, !b] := cupWordAt D b

/-- **The image of the realized cup of a carrier is the realization of the cup as a map of carrier words.** -/
theorem cupHom_realCup {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw) (b : Bool) :
    L.cupHom b (TwistLines.realCup D Gw b) = L.wordHom (cupWordOf D b) := by
  have hρ : Gw.map (ρ_ (D.letter (!b))).inv ≫ (Gw.μ (D.letter (!b)) (𝟙_ Cw)).inv ≫
      ((L.ι (!b)).inv ⊗ₘ Gw.ε.inv) ≫ (ρ_ (Db.A (L.gC (!b)))).hom = (L.ι (!b)).inv := by
    rw [map_rightUnitor_inv Gw]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Iso.hom_inv_id, MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  show (Gw.ε.hom ≫ Gw.map (letterCup D b) ≫ (Gw.μ (D.letter b) (D.letter (!b))).inv) ≫
      ((L.ι b).inv ⊗ₘ (L.ι (!b)).inv) =
    Gw.ε.hom ≫ Gw.map (letterCup D b ≫ (D.letter b ◁ (ρ_ (D.letter (!b))).inv)) ≫
      (Gw.μ (D.letter b) (D.letter (!b) ⊗ 𝟙_ Cw)).inv ≫ ((L.ι b).inv ⊗ₘ ((Gw.μ (D.letter (!b)) (𝟙_ Cw)).inv ≫
        ((L.ι (!b)).inv ⊗ₘ Gw.ε.inv) ≫ (ρ_ (Db.A (L.gC (!b)))).hom))
  rw [Gw.map_comp, Gw.map_whiskerLeft']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hρ]

/-- **The image of the cup of a carrier is natural for a detector** (Section 44) when the image of the cup and the
comparisons of the embedding are: the cup, then the unitor and the comparisons. -/
theorem natural_map_cupWordAt {C : Type w} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {X : DetectorPassage d} (E : Cw ⥤ C)
    [E.Monoidal] (D : ChainData dw act) (b : Bool) (hcup : X.Natural (E.map (letterCup D b)))
    (hμ : ∀ A B : Cw, X.Natural (Functor.Monoidal.μIso E A B).hom)
    (hε : X.Natural (Functor.Monoidal.εIso E).hom) : X.Natural (E.map (cupWordAt D b)) := by
  have hδ : ∀ A B : Cw, X.Natural (Functor.OplaxMonoidal.δ E A B) := fun A B =>
    natural_iso_inv (Functor.Monoidal.μIso E A B) (hμ A B)
  have hμ' : ∀ A B : Cw, X.Natural (Functor.LaxMonoidal.μ E A B) := hμ
  have hε' : X.Natural (Functor.LaxMonoidal.ε E) := hε
  unfold cupWordAt
  rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor_inv]
  exact DetectorPassage.natural_comp hcup (DetectorPassage.natural_comp (hδ _ _) (DetectorPassage.natural_comp
    (DetectorPassage.natural_whiskerLeft _ (DetectorPassage.natural_comp
      (natural_iso_inv (ρ_ _) (DetectorPassage.natural_rightUnitor _))
      (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ hε') (hμ' _ _)))) (hμ' _ _)))

end CupWord

section Gens

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "NB" => GNat Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (brObs Od UB)
  (natCarrierIso I) (natCarrierIso_unitary I)

/-- **The original generator of a map of carrier words**, read between the right-nested words of the codes of its
words. -/
def ogMap {T T' : List Bool} (f : I.D.wordObj T ⟶ I.D.wordObj T') : OrigGen (tcSymReal Od G₀ e) R D z (OO) :=
  ⟨carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes T), carrierWord (tcSymReal Od G₀ e) R D z ((LL).codes T'),
    eqToHom (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 T) ≫ (LL).wordHom f ≫
      eqToHom (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 T').symm⟩

/-- The zero generator between the words of two code lists. -/
def ogZero (l l' : List ℕ) : OrigGen (tcSymReal Od G₀ e) R D z (OO) :=
  ⟨carrierWord (tcSymReal Od G₀ e) R D z l, carrierWord (tcSymReal Od G₀ e) R D z l', 0⟩

/-- **The realization of a map of carrier words whose image is natural is a realized map.** -/
theorem nat_wordHom {T T' : List Bool} (f : I.D.wordObj T ⟶ I.D.wordObj T') (hf : ∀ y, (Od.Xs y).Natural (I.E.map f)) :
    NB ((LL).wordHom f) :=
  natB_of_natural e R D I hz (gOb Od e R D Gs gc inp (brObs Od UB)) hO2 (I.E.map f) hf ((LL).wordHom f)
    (congrArg (fun t => ((LL).tau T).inv ≫ t ≫ ((LL).tau T').hom) (I.ψ_conj f).symm)

/-- **The original generator of a map of carrier words whose image is natural is a realized map.** -/
theorem nat_ogMap {T T' : List Bool} (f : I.D.wordObj T ⟶ I.D.wordObj T') (hf : ∀ y, (Od.Xs y).Natural (I.E.map f)) :
    NB (ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f).φ :=
  NatB.comp (NatB.eqToHom _) (NatB.comp (nat_wordHom Od G₀ e R D z Gs gc inp I UB hz hO2 f hf) (NatB.eqToHom _))

/-- The zero original generator is natural. -/
theorem nat_ogZero (l l' : List ℕ) : NB (ogZero Od G₀ e R D z Gs gc inp I UB l l').φ := NatB.zero

/-- **The original generator of the image of the cup of a carrier.** -/
def ogCup (b : Bool) : OrigGen (tcSymReal Od G₀ e) R D z (OO) :=
  ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 (cupWordOf I.D b)

/-- **The image of the cup of a carrier is natural** (Section 44): the cup, the unitor and the comparisons of the
embedding of the words. -/
theorem cupWord_natural (b : Bool) (y : Od.Γ) : (Od.Xs y).Natural (I.E.map (cupWordOf I.D b)) :=
  natural_map_cupWordAt I.E I.D b (I.cup_natural b y) (I.μE_natural y) (I.εE_natural y)

/-- The cup original generators are natural. -/
theorem nat_ogCup (b : Bool) : NB (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).φ :=
  nat_ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 _ (cupWord_natural Od G₀ I b)

variable (RT : I.RealTable)

/-- **The original generator of the term `j` of the row of a group of leaves**: the map from the representative of the
leaf `j` when it lies in the group, zero otherwise. -/
def ogLeaf (ρ : Option (OddLeafRow I.cc)) (j : ℕ) : OrigGen (tcSymReal Od G₀ e) R D z (OO) :=
  if h : j < I.m then
    if I.grp ⟨j, h⟩ = ρ then
      match RT.leafRep ⟨j, h⟩ with
      | none => ogZero Od G₀ e R D z Gs gc inp I UB [] ((LL).codes (leafWordD I.cc ρ))
      | some t => ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 t.2
    else ogZero Od G₀ e R D z Gs gc inp I UB [] ((LL).codes (leafWordD I.cc ρ))
  else ogZero Od G₀ e R D z Gs gc inp I UB [] ((LL).codes (leafWordD I.cc ρ))

/-- **The original generator of the term `j` of the join row of two columns**: the map from the representative of
the join as the first term, zero otherwise. -/
def ogJoin : ℕ → ℕ → ℕ → OrigGen (tcSymReal Od G₀ e) R D z (OO)
  | a + 1, b + 1, 0 =>
    if h : a < RT.reps.length ∧ b < RT.reps.length then
      match RT.joinRep ⟨a, h.1⟩ ⟨b, h.2⟩ with
      | none => ogZero Od G₀ e R D z Gs gc inp I UB []
          (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inl (a + 1, b + 1))))
      | some t => ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 t.2
    else ogZero Od G₀ e R D z Gs gc inp I UB []
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inl (a + 1, b + 1))))
  | a, b, _ => ogZero Od G₀ e R D z Gs gc inp I UB []
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inl (a, b))))

/-- **The original generator of the term `j` of the bend row of a column at a carrier.** -/
def ogBend (y : Bool) : ℕ → ℕ → OrigGen (tcSymReal Od G₀ e) R D z (OO)
  | a + 1, 0 =>
    if h : a < RT.reps.length then
      match RT.bendRep y ⟨a, h⟩ with
      | none => ogZero Od G₀ e R D z Gs gc inp I UB []
          (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inr (.inl (y, a + 1)))))
      | some t => ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 t.2
    else ogZero Od G₀ e R D z Gs gc inp I UB []
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inr (.inl (y, a + 1)))))
  | a, _ => ogZero Od G₀ e R D z Gs gc inp I UB []
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inr (.inl (y, a)))))

/-- **The original generator of the term `j` of a row of the column form.** -/
def ogAt : RowD → ℕ → OrigGen (tcSymReal Od G₀ e) R D z (OO)
  | .inl _, j => ogLeaf Od G₀ e R D z Gs gc inp I UB hz hO2 RT none j
  | .inr (.inl ab), j => ogJoin Od G₀ e R D z Gs gc inp I UB hz hO2 RT ab.1 ab.2 j
  | .inr (.inr (.inl ya)), j => ogBend Od G₀ e R D z Gs gc inp I UB hz hO2 RT ya.1 ya.2 j
  | .inr (.inr (.inr l)), j => ogLeaf Od G₀ e R D z Gs gc inp I UB hz hO2 RT (some (leafRowOf I.cc l)) j

/-- **The original generators of the decoding** (Section 44): the generators of all terms of all rows of the column
form, then the images of the cups of the two carriers. -/
def cutGens : List (OrigGen (tcSymReal Od G₀ e) R D z (OO)) :=
  ((rowDs (RT.reps.length + 1) (oddLeafD I.cc).length).flatMap fun dd =>
    (List.range (I.m + 1)).map (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd)) ++
  [ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 false, ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 true]

/-- **Case analysis of the generator of a leaf term** together with its term. -/
theorem ogLeaf_cases (P : OrigGen (tcSymReal Od G₀ e) R D z (OO) → FM × ℕ → Prop) (ρ : Option (OddLeafRow I.cc))
    (h0 : P (ogZero Od G₀ e R D z Gs gc inp I UB [] ((LL).codes (leafWordD I.cc ρ))) (0, 0))
    (hm : ∀ (a : Fin RT.reps.length) (W : List Bool) (f : I.D.wordObj (RT.reps.get a).2.wd ⟶ I.D.wordObj W),
      W = leafWordD I.cc ρ → (∀ y, (Od.Xs y).Natural (I.E.map f)) →
        P (ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f) ((LL).readMap f, a.1 + 1)) (j : ℕ) :
    P (ogLeaf Od G₀ e R D z Gs gc inp I UB hz hO2 RT ρ j) ((LL).rowT RT ρ j) := by
  unfold ogLeaf CarrierLetters.rowT CarrierLetters.leafTerm
  split_ifs with h hg
  · rcases hr : RT.leafRep ⟨j, h⟩ with _ | t
    · exact h0
    · exact hm t.1 _ t.2 (congrArg (leafWordD I.cc) hg) (RT.leafRep_some _ t hr).1
  · exact h0
  · exact h0

/-- **Case analysis of the generator of a join term** together with its term. -/
theorem ogJoin_cases (P : OrigGen (tcSymReal Od G₀ e) R D z (OO) → FM × ℕ → Prop) (a b j : ℕ)
    (h0 : P (ogZero Od G₀ e R D z Gs gc inp I UB []
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inl (a, b))))) (0, 0))
    (hm : ∀ (a₁ b₁ a' : Fin RT.reps.length), a = a₁.1 + 1 → b = b₁.1 + 1 →
      ∀ f : I.D.wordObj (RT.reps.get a').2.wd ⟶ I.D.wordObj ((RT.reps.get a₁).2.wd ++ (RT.reps.get b₁).2.wd),
      (∀ y, (Od.Xs y).Natural (I.E.map f)) →
        P (ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f) ((LL).readMap f, a'.1 + 1)) :
    P (ogJoin Od G₀ e R D z Gs gc inp I UB hz hO2 RT a b j) ((LL).joinT RT a b j) := by
  match a, b, j, h0, hm with
  | a + 1, b + 1, 0, h0, hm =>
    simp only [ogJoin, CarrierLetters.joinT, CarrierLetters.joinTerm]
    split_ifs with h
    · rcases hr : RT.joinRep ⟨a, h.1⟩ ⟨b, h.2⟩ with _ | t
      · exact h0
      · exact hm ⟨a, h.1⟩ ⟨b, h.2⟩ t.1 rfl rfl t.2 (RT.joinRep_some _ _ t hr).1
    · exact h0
  | 0, _, _, h0, _ => exact h0
  | _ + 1, 0, _, h0, _ => exact h0
  | _ + 1, _ + 1, _ + 1, h0, _ => exact h0

/-- **Case analysis of the generator of a bend term** together with its term. -/
theorem ogBend_cases (P : OrigGen (tcSymReal Od G₀ e) R D z (OO) → FM × ℕ → Prop) (y : Bool) (a j : ℕ)
    (h0 : P (ogZero Od G₀ e R D z Gs gc inp I UB []
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inr (.inl (y, a)))))) (0, 0))
    (hm : ∀ (a₁ a' : Fin RT.reps.length), a = a₁.1 + 1 →
      ∀ f : I.D.wordObj (RT.reps.get a').2.wd ⟶ I.D.wordObj (y :: ((RT.reps.get a₁).2.wd ++ [!y])),
      (∀ y', (Od.Xs y').Natural (I.E.map f)) →
        P (ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f) ((LL).readMap f, a'.1 + 1)) :
    P (ogBend Od G₀ e R D z Gs gc inp I UB hz hO2 RT y a j) ((LL).bendT RT y a j) := by
  match a, j, h0, hm with
  | a + 1, 0, h0, hm =>
    simp only [ogBend, CarrierLetters.bendT, CarrierLetters.bendTerm]
    split_ifs with h
    · rcases hr : RT.bendRep y ⟨a, h⟩ with _ | t
      · exact h0
      · exact hm ⟨a, h⟩ t.1 rfl t.2 (RT.bendRep_some y _ t hr).1
    · exact h0
  | 0, _, h0, _ => exact h0
  | _ + 1, _ + 1, h0, _ => exact h0

/-- The leaf original generators are natural. -/
theorem nat_ogLeaf (ρ : Option (OddLeafRow I.cc)) (j : ℕ) :
    NB (ogLeaf Od G₀ e R D z Gs gc inp I UB hz hO2 RT ρ j).φ :=
  ogLeaf_cases Od G₀ e R D z Gs gc inp I UB hz hO2 RT (fun og _ => NB og.φ) ρ
    (nat_ogZero Od G₀ e R D z Gs gc inp I UB _ _)
    (fun _ _ f _ hf => nat_ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f hf) j

/-- The join original generators are natural. -/
theorem nat_ogJoin (a b j : ℕ) : NB (ogJoin Od G₀ e R D z Gs gc inp I UB hz hO2 RT a b j).φ :=
  ogJoin_cases Od G₀ e R D z Gs gc inp I UB hz hO2 RT (fun og _ => NB og.φ) a b j
    (nat_ogZero Od G₀ e R D z Gs gc inp I UB _ _)
    (fun _ _ _ _ _ f hf => nat_ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f hf)

/-- The bend original generators are natural. -/
theorem nat_ogBend (y : Bool) (a j : ℕ) : NB (ogBend Od G₀ e R D z Gs gc inp I UB hz hO2 RT y a j).φ :=
  ogBend_cases Od G₀ e R D z Gs gc inp I UB hz hO2 RT (fun og _ => NB og.φ) y a j
    (nat_ogZero Od G₀ e R D z Gs gc inp I UB _ _)
    (fun _ _ _ f hf => nat_ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f hf)

/-- Every original generator of a row is natural. -/
theorem nat_ogAt : ∀ (dd : RowD) (j : ℕ), NB (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j).φ
  | .inl _, j => nat_ogLeaf Od G₀ e R D z Gs gc inp I UB hz hO2 RT none j
  | .inr (.inl ab), j => nat_ogJoin Od G₀ e R D z Gs gc inp I UB hz hO2 RT ab.1 ab.2 j
  | .inr (.inr (.inl ya)), j => nat_ogBend Od G₀ e R D z Gs gc inp I UB hz hO2 RT ya.1 ya.2 j
  | .inr (.inr (.inr l)), j => nat_ogLeaf Od G₀ e R D z Gs gc inp I UB hz hO2 RT (some (leafRowOf I.cc l)) j

/-- **The original generators of the decoding are realized maps** (Theorem 44.4: the representatives of the realized
table and the cups of the carriers have natural images). -/
theorem cutGens_nat : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT, NB og.φ := by
  intro og hog
  rcases List.mem_append.1 hog with h | h
  · obtain ⟨dd, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
    exact nat_ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j
  · rcases List.mem_pair.1 h with rfl | rfl
    · exact nat_ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 false
    · exact nat_ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 true

end Gens

end SymPlGH.Decision.Compile.Bal.OddCol

module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeCol
public import Mathlib.Data.List.Flatten

/-!
# The further identities of a completion within listed identities computed from codes

Theorem 45.2 (for a bound on the remaining shape, natural entries are enumerated up to the bound) with
Sections 43 and 44: the further identities of the completion of a skeleton by the column table and a graded
table (`exOf`) are found among identities computed from codes alone: the shape of the skeleton, the extended
shape, the grading part, the layout of the column part, the cyclic datum and two slot numbers
(`exSup`). Two of their lists are selected by facts about the matrices: the identities of the decoding slots
(`decIds`, those slots that hold the factor) are among the identities of all slots after the base (`decIdsAll`), and
the slot identities of a covered skeleton (`coverIds`, one chosen generator of the whole category for each generator
of the plain calculus) are among all its slot identities (`Shape.slotEqIds`). Hence `exOf` is a sublist of `exSup`
(`exOf_sublist`), whose size bounds that of `exOf` (`tyNorm_le_of_sublist`).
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
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Sublists -/

/-- A flat map is a sublist of another when each image is a sublist of the other image. -/
theorem flatMap_sublist_of_forall {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, List.Sublist (f a) (g a)) : List.Sublist (l.flatMap f) (l.flatMap g) :=
  List.Sublist.flatMap_right l h

/-- **The size of a sublist is at most the size of the list.** -/
theorem tyNorm_le_of_sublist (a : Ty) {l l' : List a.denote} (h : List.Sublist l l') :
    tyNorm (.list a) l ≤ tyNorm (.list a) l' := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih =>
    rw [tyNorm_cons]
    omega
  | cons_cons x _ ih =>
    rw [tyNorm_cons, tyNorm_cons]
    omega

/-! ### The listed identities computed from codes -/

/-- **The identities of all slots after the base** with the factors of the decoding entries. -/
def decIdsAll (S : Shape) (g : GPart) (lay : Cols.ColsLayout) (base n : ℕ) : List (List MTok × List MTok) :=
  (decEntsLay S g lay).flatMap fun e => [e.2.2.1, e.2.2.2].flatMap fun ts =>
    (List.range n).map fun j => ([(0, base + j, 0)], ts)

/-- **The further identities of the decoding checks computed from codes**: the map tests of the original generators
and the identities of the answer tests. -/
def decExC (S : Shape) (g : GPart) (lay : Cols.ColsLayout) : List (List MTok × List MTok) :=
  (origGens lay).flatMap (fun e => rdIds (ltabOf S g) (olc e.1) (olc e.2.1) e.2.2) ++
    (ansTestsAll S g lay).flatMap Prod.snd

/-- **The further identities of the grading part computed from codes.** -/
def gradExC (S : Shape) (g : GPart) : List (List MTok × List MTok) :=
  reqIds S g ++ (slotsG S g).flatMap (fun x => rdIds (ltabOf S g) x.1 x.2.1 x.2.2) ++
    g.ans.flatMap (ansIds (ltabOf S g) g.lets g.fac) ++ brgIds (ltabOf S g) g.brg

/-- **The header and the further identities of the column part** at a skeleton and a layout. -/
def exAtC (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (cc : CycCode) : List (List MTok × List MTok) :=
  headerPair (Encodable.encode lay) :: colEx cc (s.withOuter g.outer) lay

/-- **The listed identities of a completion computed from codes**: at the skeleton `s₀`, the extended shape `S`, the
grading part `g`, the layout `lay`, the cyclic datum `cc`, the first decoding slot `base` and the number `nd` of
decoding slots; last the slot identities of the generators of the plain calculus of the skeleton. -/
def exSup (s₀ S : Shape) (g : GPart) (lay : Cols.ColsLayout) (cc : CycCode) (base nd : ℕ) :
    List (List MTok × List MTok) :=
  exAtC s₀ g lay cc ++ ((decExC S g lay ++ decIdsAll S g lay base nd ++ gradExC S g) ++ s₀.slotEqIds)

/-- The decoding identities are a sublist of the identities computed from codes. -/
theorem decIds_sublist (S : Shape) (A : ℕ → FM) (g : GPart) (lay : Cols.ColsLayout) (base n : ℕ) :
    List.Sublist (decIds S A g lay base n) (decIdsAll S g lay base n) := by
  unfold decIds decIdsAll
  refine flatMap_sublist_of_forall fun e _ => flatMap_sublist_of_forall fun ts _ => ?_
  exact (List.filter_sublist).map _

/-- **The slot identities of a covered skeleton are among its slot identities computed from codes.** -/
theorem coverIds_sublist (s : Shape) (A : ℕ → FM) : List.Sublist (coverIds s A) s.slotEqIds := by
  classical
  unfold coverIds Shape.slotEqIds
  rw [List.filterMap_eq_flatMap_toList]
  refine flatMap_sublist_of_forall fun x _ => ?_
  split_ifs with h1 h2
  · exact List.nil_sublist _
  · obtain ⟨he, h3, h4, -⟩ := Classical.choose_spec h1
    exact List.singleton_sublist.2 (List.mem_map.2 ⟨Classical.choose h1,
      List.mem_filter.2 ⟨he, by simp [h3, h4, h2]⟩, rfl⟩)
  · exact List.nil_sublist _

/-! ### The identities of the decoding and of the grading part -/

section Grad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  (hz : 𝟙 z = 0) (T : GradTab G R D z O Gs)

/-- **The further identities of the decoding checks are those computed from codes.** -/
theorem decEx_eq (S : Shape) (k N₀ : ℕ) (ms : List MemC) (lay : Cols.ColsLayout) :
    T.decEx hz S k N₀ ms lay = decExC S (T.gpartOf hz k N₀ ms) lay := rfl

/-- **The further identities of the grading part are those computed from codes.** -/
theorem gradEx_eq (S : Shape) (k N₀ : ℕ) (ms : List MemC) :
    T.gradEx hz S k N₀ ms = gradExC S (T.gpartOf hz k N₀ ms) := rfl

end Grad

/-! ### The further identities of a completion -/

section Completion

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
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀

/-- **The further identities of the completion are among the listed identities computed from codes** (`exSup`) at the
skeleton, the completion without further identities, the grading part, the layout of the column part, the cyclic datum,
the first decoding slot and the number of decoding slots. -/
theorem exOf_sublist :
    List.Sublist (exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
      (exSup s₀ (s₀.extend (TL) []).fillUniv (GP) (LAY) I.cc
        (s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀).length)
        (decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).length) := by
  unfold exOf exSup gexOf
  rw [decEx_eq hz T, gradEx_eq hz T]
  exact (List.Sublist.refl _).append ((((List.Sublist.refl _).append (decIds_sublist _ _ _ _ _ _)).append
    (List.Sublist.refl _)).append (coverIds_sublist s₀ A₀))

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol

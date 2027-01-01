module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatBridges
public import SymPlGH.Decision.Compile.Bal.OddCol.ReadTab
public import SymPlGH.Decision.Spaces.Graded.TransportInputs
public import SymPlGH.Decision.Spaces.Graded.TransportMono
public import SymPlGH.Decision.Loops.Cut.SymMove
public import SymPlGH.Decision.Compile.Bal.Graded.BrComb

@[expose] public section

attribute [local simp] Function.swap

/-!
# Graded checks of the natural category carried into the balanced word category with outer letters

See Sections 43 and 44 and Theorem 44.4. Graded checks and input letters in
the symmetric ranges of a unit projection `e` of `T_c`, moved into the natural category, over the moved generators of
the shape, are read in the balanced word category of the shape with outer letters:

* `ObjName`, `objV`, `objList`: the objects of the graded data named by single letters (the objects `s`, `s̄` of the
  grading letters, the objects `B_r` of the legal rules, the input letters `Z` and the objects `A_Z`), listed;
* `gOb`: the outer letters, the named objects widened, then any further ranges;
* `gV`, `gcode`, `natLetter_gcode`: the names of the letters of the shape and of the named objects, coded by the
  letters of the shape and the outer letters, whose names are the widened objects;
* `gΨ`: the word functor of the realized ranges of the natural category after the widening, read on the names;
* `gNames`, `gChecks`: the names of the graded checks and **the graded checks carried along `gΨ`**;
* `mapGens_symMove_listed`: the carried generators are the listed generators of the shape carried into the balanced
  data when `gΨ` carries every moved map of the shape to the map of the shape.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v' u₂ v₂

/-! ### The named objects of graded data -/

section Named

/-- **The objects of graded data named by single letters**: the objects `s`, `s̄` of the grading letters, the objects
`B_r` of the rules, the input letters `Z` and the objects `A_Z`. -/
inductive ObjName (n : ℕ) (ι : Type) : Type
  | s (a : GLetter n)
  | sb (a : GLetter n)
  | B (r : Rule n)
  | Z (z : ι)
  | A (z : ι)

/-- The grading letters `(i, true)`, `(i, false)` in order. -/
def letsOf (n : ℕ) : List (GLetter n) := (List.finRange n).flatMap fun i => [(i, true), (i, false)]

/-- Every grading letter over `n` factors is listed. -/
theorem mem_letsOf {n : ℕ} (a : GLetter n) : a ∈ letsOf n := by
  obtain ⟨i, b⟩ := a
  simp only [letsOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨i, by cases b <;> simp⟩

variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {κ Λ : Type} {R' : κ → C'} {D' : Λ → C'} {G' : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R' D') X ⟶ real (gl R' D') Y)}
  (gc : GradedChecks (d := d') G') (inp : GradedInputs G' gc)

/-- **The named objects.** -/
def objV : ObjName gc.Φ.n inp.ι → C'
  | .s a => (gc.ltr a).g.s
  | .sb a => (gc.ltr a).g.sb
  | .B r => if h : r.Legal gc.Φ then (gc.Rs.B r h).X else 𝟙_ C'
  | .Z z => inp.Z z
  | .A z => (inp.A z).X

/-- The legal rule of a listed rule code. -/
def ruleOfCode {x : RuleC} (h : x ∈ allRules (FactorsC.fac gc.Φ)) : Rule gc.Φ.n :=
  Classical.choose (FactorsC.exists_of_mem_allRules gc.Φ h)

/-- Decoding the code of a legal rule gives the rule. -/
theorem ruleOfCode_cr {r : Rule gc.Φ.n} (hr : r.Legal gc.Φ) : ruleOfCode gc (FactorsC.cr_mem_allRules gc.Φ hr) = r :=
  cr_injective gc.Φ (Classical.choose_spec (FactorsC.exists_of_mem_allRules gc.Φ
    (FactorsC.cr_mem_allRules gc.Φ hr))).2.symm

variable [Fintype inp.ι]

/-- **The list of the named objects**: the objects `s`, then `s̄`, of the grading letters, the objects `B_r` of the
listed rule codes, the input letters and their objects `A_Z`. -/
def objList : List (ObjName gc.Φ.n inp.ι) :=
  (letsOf gc.Φ.n).map .s ++ (letsOf gc.Φ.n).map .sb ++
    (allRules (FactorsC.fac gc.Φ)).attach.map (fun x => .B (ruleOfCode gc x.2)) ++
    (Finset.univ : Finset inp.ι).toList.map .Z ++ (Finset.univ : Finset inp.ι).toList.map .A

/-- The grading letter object of every graded letter is a named object. -/
theorem s_mem_objList (a : GLetter gc.Φ.n) : ObjName.s a ∈ objList gc inp := by
  simp only [objList, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a, mem_letsOf a, rfl⟩)))

/-- The conjugate grading letter object of every graded letter is a named object. -/
theorem sb_mem_objList (a : GLetter gc.Φ.n) : ObjName.sb a ∈ objList gc inp := by
  simp only [objList, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, mem_letsOf a, rfl⟩)))

/-- The object `B_r` of every legal rule is a named object. -/
theorem B_mem_objList {r : Rule gc.Φ.n} (hr : r.Legal gc.Φ) : ObjName.B r ∈ objList gc inp := by
  simp only [objList, List.mem_append, List.mem_map]
  refine Or.inl (Or.inl (Or.inr ⟨⟨_, FactorsC.cr_mem_allRules gc.Φ hr⟩, List.mem_attach _ _, ?_⟩))
  rw [ruleOfCode_cr gc hr]

/-- The object `Z` of every input letter is a named object. -/
theorem Z_mem_objList (y : inp.ι) : ObjName.Z y ∈ objList gc inp := by
  simp only [objList, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨y, Finset.mem_toList.2 (Finset.mem_univ y), rfl⟩)

/-- The object `A` of every input letter is a named object. -/
theorem A_mem_objList (y : inp.ι) : ObjName.A y ∈ objList gc inp := by
  simp only [objList, List.mem_append, List.mem_map]
  exact Or.inr ⟨y, Finset.mem_toList.2 (Finset.mem_univ y), rfl⟩

/-- The position of a named object in the list. -/
def objIdx (o : ObjName gc.Φ.n inp.ι) : ℕ := by
  classical
  exact (objList gc inp).idxOf o

/-- The index of a named object is below the number of named objects. -/
theorem objIdx_lt {o : ObjName gc.Φ.n inp.ι} (h : o ∈ objList gc inp) : objIdx gc inp o < (objList gc inp).length := by
  classical
  exact List.idxOf_lt_length_of_mem h

/-- The object list at the index of a listed object name is that name. -/
theorem getElem_objIdx {o : ObjName gc.Φ.n inp.ι} (h : o ∈ objList gc inp) :
    (objList gc inp)[objIdx gc inp o]'(objIdx_lt gc inp h) = o := by
  classical
  exact List.getElem_idxOf _

/-- The name of a named object in the list. -/
def objFin {o : ObjName gc.Φ.n inp.ι} (h : o ∈ objList gc inp) : Fin (objList gc inp).length :=
  ⟨objIdx gc inp o, objIdx_lt gc inp h⟩

/-- The object at the position of a named object is that object. -/
theorem objV_objFin {o : ObjName gc.Φ.n inp.ι} (h : o ∈ objList gc inp) :
    objV gc inp ((objList gc inp).get (objFin gc inp h)) = objV gc inp o :=
  congrArg (objV gc inp) (List.get_eq_getElem.trans (getElem_objIdx gc inp h))

attribute [irreducible] objList objIdx

end Named

/-! ### Listed generators carried along a word functor -/

section ListedCarry

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'} {κ Λ : Type} {R₀ : κ → C₀} {D₀ : Λ → C₀} {R : κ → C} {D : Λ → C}
  {R' : κ → C'} {D' : Λ → C'}
  (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x) (Gs : List (Σ X Y : Word (Λ ⊕ κ), real (gl R₀ D₀) X ⟶ real (gl R₀ D₀) Y))
  (φ : ∀ {X Y : Word (Λ ⊕ κ)}, (real (gl R₀ D₀) X ⟶ real (gl R₀ D₀) Y) → (real (gl R D) X ⟶ real (gl R D) Y))
  (ψ : ∀ {X Y : Word (Λ ⊕ κ)}, (real (gl R₀ D₀) X ⟶ real (gl R₀ D₀) Y) → (real (gl R' D') X ⟶ real (gl R' D') Y))

/-- **Listed generators sent into a category and carried along a word functor** are the listed generators sent
directly, when the word functor carries every sent map to the directly sent map. -/
theorem mapGens_listed_of (h : ∀ {X Y : Word (Λ ⊕ κ)} (g : real (gl R₀ D₀) X ⟶ real (gl R₀ D₀) Y),
      mapA Ψ ix hV hW (φ g) = ψ g) :
    mapGens Ψ ix hV hW (fun X Y => {f | ∃ g ∈ listedGens Gs X Y, f = φ g}) =
      listedGens (Gs.map fun e => ⟨e.1, e.2.1, ψ e.2.2⟩) := by
  funext X Y
  ext f
  constructor
  · rintro ⟨f', ⟨g, ⟨i, hi, hg⟩, rfl⟩, rfl⟩
    refine ⟨i, by rw [List.length_map]; exact hi, ?_⟩
    rw [h g, List.getElem_map, hg]
  · rintro ⟨i, hi, hf⟩
    have hi' : i < Gs.length := by rw [List.length_map] at hi; exact hi
    simp only [List.getElem_map] at hf
    generalize hgi : Gs[i] = p at hf
    obtain ⟨X₀, Y₀, g₀⟩ := p
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 hf
    subst h₁
    obtain ⟨h₃, h₄⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₂)
    subst h₃
    exact ⟨_, ⟨g₀, ⟨i, hi', hgi⟩, rfl⟩, (h g₀).trans (eq_of_heq h₄)⟩

end ListedCarry

/-! ### The graded checks carried into the balanced data -/

section Carry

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
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob' : List (natRanges Od))

local notation "nT" => List.length (bimDims (tcSymReal Od G₀ e) R D z)

/-- **The outer letters after the carriers**: the named objects widened, then further ranges. -/
abbrev gOb : List (natRanges Od) := (objList gc inp).map (fun o => widen (objV gc inp o)) ++ Ob'

/-- **The letters of the balanced data** with the carriers and the outer letters `gOb`. -/
abbrev gEA : ℕ → BimCat F := extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))

/-- **The names of the letters of the shape and of the named objects.** -/
abbrev GNm : Type := (Bool ⊕ κ) ⊕ Fin (objList gc inp).length

/-- The objects of the names: the moved letters of the shape and the named objects. -/
def gV : GNm Od e R D Gs gc inp → TargetRanges (symDagger (naturalDagger Od.Xs) e.hom)
  | .inl x => gl (fun i => symMove e (R i)) (fun a => symMove e (D a)) x
  | .inr j => objV gc inp ((objList gc inp).get j)

/-- **The codes of the names**: the codes of the letters of the shape, and the outer letters after the carriers. -/
def gcode : GNm Od e R D Gs gc inp → ℕ
  | .inl x => lcode (bimE (tcSymReal Od G₀ e) R D z) x
  | .inr j => nT + (j + 2)

/-- The name of an outer letter after the carriers. -/
theorem natLetter_obj (j : Fin (objList gc inp).length) :
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob') (nT + (j + 2)) =
      widen (objV gc inp ((objList gc inp).get j)) := by
  have h₁ : ¬ nT + (j + 2) < nT := by omega
  have h₂ : ¬ nT + (j + 2) - nT = 0 := by omega
  have h₃ : ¬ nT + (j + 2) - nT = 1 := by omega
  have h₄ : nT + (j + 2) - nT - 2 < (gOb Od e R D Gs gc inp Ob').length := by
    simp only [gOb, List.length_append, List.length_map]
    omega
  simp only [natLetter, h₁, h₂, h₃, h₄, ↓reduceIte, ↓reduceDIte]
  have h₅ : nT + (j + 2) - nT - 2 = j := by omega
  simp only [h₅, gOb, List.getElem_append_left (by simp : (j : ℕ) < ((objList gc inp).map _).length),
    List.getElem_map, List.get_eq_getElem]

/-- **The names of the names are the widened objects.** -/
theorem natLetter_gcode : ∀ l : GNm Od e R D Gs gc inp,
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob') (gcode Od G₀ e R D z Gs gc inp l) =
      widen (gV Od e R D Gs gc inp l)
  | .inl x => (natLetter_lcode Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob') x).trans (by cases x <;> rfl)
  | .inr j => natLetter_obj Od G₀ e R D z Gs gc inp Wc Ob' j

variable (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

/-- **The word functor of the named objects**: the widening, then the word functor of the realized ranges of the
natural category read on the codes of the names. -/
def gΨ : WordFunctor (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))))
    (gV Od e R D Gs gc inp)
    (fun l => cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
      (gcode Od G₀ e R D z Gs gc inp l)) :=
  (widenWF (gV Od e R D Gs gc inp)).comp
    (wfPrecomp (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv)
      (natLetter_gcode Od G₀ e R D z Gs gc inp Wc Ob'))

/-- On original letters, the letter map `gV` is the moved realization of the letter. -/
theorem gV_inl (x : Bool ⊕ κ) :
    gV Od e R D Gs gc inp (.inl x) = gl (fun i => symMove e (R i)) (fun a => symMove e (D a)) x := rfl

/-- On original letters, the realization in the extended data at the code of a letter is the
    realized letter. -/
theorem gW_inl (x : Bool ⊕ κ) :
    cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
        (gcode Od G₀ e R D z Gs gc inp (.inl x)) =
      gl (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
        (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))) x := by
  cases x <;> rfl

/-- **The names of the graded checks**: the single names of the objects `s`, `s̄` and `B_r`. -/
def gNames : ChecksNames (gV Od e R D Gs gc inp) gc where
  s a := .inr (objFin gc inp (s_mem_objList gc inp a))
  sb a := .inr (objFin gc inp (sb_mem_objList gc inp a))
  hs a := (objV_objFin gc inp (s_mem_objList gc inp a)).symm
  hsb a := (objV_objFin gc inp (sb_mem_objList gc inp a)).symm
  B r h := .letter (.inr (objFin gc inp (B_mem_objList gc inp h)))
  hB r h := by
    show _ = objV gc inp ((objList gc inp).get (objFin gc inp (B_mem_objList gc inp h)))
    rw [objV_objFin gc inp (B_mem_objList gc inp h)]
    simp only [objV, h, ↓reduceDIte]

/-- **The graded checks carried into the balanced data with outer letters.** -/
abbrev gChecks : GradedChecks (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
      (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))))
    (mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs))) :=
  (gNames Od e R D Gs gc inp).mapC (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
    (gW_inl Od G₀ e R D z Gs gc inp Oc Ob')

/-- **The carried generators are the listed generators of the shape carried into the balanced data** when the word
functor carries every moved map of the shape to the map of the shape. -/
theorem mapGens_symMove_listed
    (h : ∀ {X Y : Word (Bool ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y),
      mapA (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
          (gW_inl Od G₀ e R D z Gs gc inp Oc Ob')
          (eqToHom (real_symMove e R D X) ≫ symMoveMap e g ≫ eqToHom (real_symMove e R D Y).symm) =
        extCast (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))
          ((extΦ (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))).map g)) :
    mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs)) =
      listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')) Gs) :=
  mapGens_listed_of (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
    (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') Gs
    (fun {X Y} g => eqToHom (real_symMove e R D X) ≫ symMoveMap e g ≫ eqToHom (real_symMove e R D Y).symm)
    (fun g => extCast (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))
      ((extΦ (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))).map g)) h

end Carry

end SymPlGH.Decision.Compile.Bal.OddCol

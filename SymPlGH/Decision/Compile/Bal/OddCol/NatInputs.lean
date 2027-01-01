module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatNames

@[expose] public section

attribute [local simp] Function.swap

/-!
# Input letters of the natural category carried into the balanced word category at new objects

See Section 44.
The input letters of graded data in the symmetric ranges of the natural category, carried along the word functor of
the named objects (`gΨ`), are read at new objects:

* `carriedE`: the embeddings of input letters with named objects carried along a word functor, isometries up to the
  scalars (`carriedE_iso`) with admissible range projections (`carriedE_proj`);
* `reNamedInputs`: **input letters at new objects**: every input letter at an object unitarily isomorphic to its
  carried object, with the carried presented object, string and scalar and the embedding precomposed with the unitary;
  and further input letters at zero objects, with the empty string, the unit word and the zero embedding;
* `gnZ`, `gnA`, `gInputs`: the single names of the input letters of graded data of the natural category and of their
  objects `A_Z`, and the input letters at new objects in the balanced data with outer letters.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v'

/-- **The zero map is admissible at every strand.** -/
theorem GStrand.adm_zero {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'} {τ : Type} {L : τ → C'}
    {T : WordCat L d'} (S : GStrand T) {A B : PObj T} : S.Adm (A := A) (B := B) 0 := by
  unfold GStrand.Adm
  have h : S.bend (0 : A.X ⊗ S.V ⟶ B.X ⊗ S.V) = 0 := by
    simp only [GStrand.bend, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  rw [h]
  exact Mem.zero

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'} {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x) {gc : GradedChecks (d := d) G} (nc : ChecksNames V gc)
  (inp : GradedInputs G gc) {Zc Ac : inp.ι → C'} (nZ : ∀ y, NPair V W (inp.Z y) (Zc y))
  (nA : ∀ y, NPair V W (inp.A y).X (Ac y))

/-- **The carried embedding of an input letter with named objects.** -/
def carriedE (y : inp.ι) : Zc y ⟶ ((inp.A y).mapW Ψ ix hV hW (nA y)).X ⊗
    (Spaces.Graded.strS (nc.mapC Ψ ix hV hW).ltr (inp.v y)).V :=
  tm Ψ (nZ y) ((nA y).tensor (nc.strC Ψ ix hV hW (inp.v y)).nV) (inp.e y)

/-- **The carried embeddings are isometries up to the scalars.** -/
theorem carriedE_iso (y : inp.ι) :
    carriedE Ψ ix hV hW nc inp nZ nA y ≫ d'.adjoint (carriedE Ψ ix hV hW nc inp nZ nA y) = (inp.c y : ℂ) • 𝟙 _ := by
  unfold carriedE
  rw [← tm_adjoint, ← tm_comp, inp.e_iso, tm_smul, tm_id]

/-- **The range projections of the carried embeddings are admissible.** -/
theorem carriedE_proj (y : inp.ι) : (Spaces.Graded.strS (nc.mapC Ψ ix hV hW).ltr (inp.v y)).Adm
    (A := (inp.A y).mapW Ψ ix hV hW (nA y)) (B := (inp.A y).mapW Ψ ix hV hW (nA y))
    (d'.adjoint (carriedE Ψ ix hV hW nc inp nZ nA y) ≫ carriedE Ψ ix hV hW nc inp nZ nA y) := by
  have h := GStrand.Adm.corr (nc.strC Ψ ix hV hW (inp.v y)) (PObj.Corr.mapW Ψ ix hV hW (inp.A y) (nA y))
    (PObj.Corr.mapW Ψ ix hV hW (inp.A y) (nA y)) (inp.proj y)
  rw [tm_comp _ (nZ y), tm_adjoint] at h
  exact h

variable {ι₀ : Type} (Z₀ : ι₀ → C') (h₀ : ∀ y, 𝟙 (Z₀ y) = 0) (Zs : inp.ι → C') (uZ : ∀ y, Zs y ≅ Zc y)
  (huZ : ∀ y, d'.adjoint (uZ y).hom = (uZ y).inv)

/-- **Input letters at new objects**: the input letters at objects unitarily isomorphic to their carried objects,
with the carried presented objects, strings and scalars and the carried embeddings after the unitaries; and input
letters at zero objects, with the empty string, the unit word and the zero embedding. -/
def reNamedInputs : GradedInputs (mapGens Ψ ix hV hW G) (nc.mapC Ψ ix hV hW) where
  ι := inp.ι ⊕ ι₀
  Z := Sum.elim Zs Z₀
  A := Sum.elim (fun y => (inp.A y).mapW Ψ ix hV hW (nA y)) fun _ => PObj.ofWord _ .empty
  v := Sum.elim inp.v fun _ => []
  v_valid t := by
    rcases t with y | y
    · exact inp.v_valid y
    · intro a ha
      exact absurd ha List.not_mem_nil
  e t := match t with
    | .inl y => (uZ y).hom ≫ carriedE Ψ ix hV hW nc inp nZ nA y
    | .inr _ => 0
  c := Sum.elim inp.c fun _ => 1
  c_pos t := by
    rcases t with y | y
    · exact inp.c_pos y
    · exact one_pos
  e_iso t := by
    rcases t with y | y
    · show ((uZ y).hom ≫ carriedE Ψ ix hV hW nc inp nZ nA y) ≫
          d'.adjoint ((uZ y).hom ≫ carriedE Ψ ix hV hW nc inp nZ nA y) = (inp.c y : ℂ) • 𝟙 (Zs y)
      rw [d'.adjoint_comp, huZ y, Category.assoc, ← Category.assoc (carriedE Ψ ix hV hW nc inp nZ nA y),
        carriedE_iso, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
    · show (0 : Z₀ y ⟶ _) ≫ d'.adjoint 0 = ((1 : ℝ) : ℂ) • 𝟙 (Z₀ y)
      rw [Limits.zero_comp, h₀ y, smul_zero]
  proj t := by
    rcases t with y | y
    · show (Spaces.Graded.strS (nc.mapC Ψ ix hV hW).ltr (inp.v y)).Adm
          (A := (inp.A y).mapW Ψ ix hV hW (nA y)) (B := (inp.A y).mapW Ψ ix hV hW (nA y))
          (d'.adjoint ((uZ y).hom ≫ carriedE Ψ ix hV hW nc inp nZ nA y) ≫
            (uZ y).hom ≫ carriedE Ψ ix hV hW nc inp nZ nA y)
      rw [d'.adjoint_comp, huZ y, Category.assoc, Iso.inv_hom_id_assoc]
      exact carriedE_proj Ψ ix hV hW nc inp nZ nA y
    · show (Spaces.Graded.strS (nc.mapC Ψ ix hV hW).ltr []).Adm (A := PObj.ofWord _ .empty)
          (B := PObj.ofWord _ .empty) (d'.adjoint 0 ≫ 0)
      rw [Limits.comp_zero]
      exact GStrand.adm_zero _

/-- The renamed inputs have zero map `e` at the added indices. -/
theorem reNamedInputs_e_inr (y : ι₀) : (reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ).e (.inr y) = 0 :=
  rfl

end Generic

section Inputs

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
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

local notation "EA" => gEA Od G₀ e R D z Gs gc inp Oc Ob'

/-- The single name of an input letter. -/
@[reducible] def gnZ (y : inp.ι) : NPair (gV Od e R D Gs gc inp) (fun l => cLet id EA (gcode Od G₀ e R D z Gs gc inp l))
    (inp.Z y) (cLet id EA (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y))))) :=
  ⟨.letter (.inr (objFin gc inp (Z_mem_objList gc inp y))), (objV_objFin gc inp (Z_mem_objList gc inp y)).symm, rfl⟩

/-- The single name of the object `A_Z` of an input letter. -/
@[reducible] def gnA (y : inp.ι) : NPair (gV Od e R D Gs gc inp) (fun l => cLet id EA (gcode Od G₀ e R D z Gs gc inp l))
    (inp.A y).X (cLet id EA (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (A_mem_objList gc inp y))))) :=
  ⟨.letter (.inr (objFin gc inp (A_mem_objList gc inp y))), (objV_objFin gc inp (A_mem_objList gc inp y)).symm, rfl⟩

variable {ι₀ : Type} (Z₀ : ι₀ → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (h₀ : ∀ y, 𝟙 (Z₀ y) = 0)
  (Zs : inp.ι → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
  (uZ : ∀ y, Zs y ≅ cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
    (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (huZ : ∀ y, (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob')).adjoint (uZ y).hom =
    (uZ y).inv)

/-- **The input letters of graded data of the natural category at new objects of the balanced data with outer
letters.** -/
def gInputs : GradedInputs (mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs)))
    (gChecks Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) :=
  reNamedInputs (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
    (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (gNames Od e R D Gs gc inp) inp (gnZ Od G₀ e R D z Gs gc inp Oc Ob')
    (gnA Od G₀ e R D z Gs gc inp Oc Ob') Z₀ h₀ Zs uZ huZ

end Inputs

end SymPlGH.Decision.Compile.Bal.OddCol

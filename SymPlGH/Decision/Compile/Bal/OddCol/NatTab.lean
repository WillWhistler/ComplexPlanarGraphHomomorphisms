module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatInputs
public import SymPlGH.Decision.Compile.Bal.OddCol.GradTab

@[expose] public section

attribute [local simp] Function.swap

/-!
# Graded tables of the natural category in the balanced word category with outer letters

See Section 44. Graded checks and input
letters of the natural category, carried along the word functor of the named objects (`gΨ`) and read over the listed
generators of the shape, with bridges of the balanced data on single letters, form a graded table (`gTab`):

* `brObs`, `bridgeCode`, `bridgeCode'`, `natLetter_bridgeCode`, `natLetter_bridgeCode'`: the outer letters of the
  bridges of a part of the unit of the ranges of the natural category, on the identity ranges, after the named
  objects, and their codes;
* `gBridges`: **the bridges carried into the balanced data**, on the single letters of their codes;
* `gTab`: **the graded table** of carried graded checks, input letters at new objects and bridges, with the codes of
  the grading letters and the bridges and the exponent strings of the input letters.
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

universe u v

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
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F)

local notation "nT" => List.length (bimDims (tcSymReal Od G₀ e) R D z)

/-! ### The outer letters of the bridges -/

section Bridges

variable (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
  (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))

/-- The numbering of the bridge indices. -/
abbrev brNum : Fin (@Fintype.card UB.I UB.fin) ≃ UB.I := (@Fintype.equivFin UB.I UB.fin).symm

/-- **The outer letters of the bridges**: the identity ranges of the bridges `D_i`, then of the bridges `D'_i`, in
the order of the numbering. -/
def brObs : List (natRanges Od) :=
  List.ofFn (fun j => natUnit Od (UB.Db (brNum Od UB j))) ++ List.ofFn fun j => natUnit Od (UB.Db' (brNum Od UB j))

/-- There are two bridge objects for each bridge index. -/
theorem length_brObs : (brObs Od UB).length = 2 * @Fintype.card UB.I UB.fin := by
  simp only [brObs, List.length_append, List.length_ofFn]
  omega

/-- The code of the bridge `D_i`. -/
def bridgeCode (i : UB.I) : ℕ := nT + ((objList gc inp).length + ((brNum Od UB).symm i : ℕ) + 2)

/-- The code of the bridge `D'_i`. -/
def bridgeCode' (i : UB.I) : ℕ :=
  nT + ((objList gc inp).length + (@Fintype.card UB.I UB.fin + ((brNum Od UB).symm i : ℕ)) + 2)

/-- The name of an outer letter after the named objects. -/
theorem natLetter_after (Ob' : List (natRanges Od)) {m : ℕ} (hm : m < Ob'.length) :
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob') (nT + ((objList gc inp).length + m + 2)) = Ob'[m] := by
  have h₁ : ¬ nT + ((objList gc inp).length + m + 2) < nT := by omega
  have h₂ : ¬ nT + ((objList gc inp).length + m + 2) - nT = 0 := by omega
  have h₃ : ¬ nT + ((objList gc inp).length + m + 2) - nT = 1 := by omega
  have h₄ : nT + ((objList gc inp).length + m + 2) - nT - 2 < (gOb Od e R D Gs gc inp Ob').length := by
    simp only [gOb, List.length_append, List.length_map]
    omega
  simp only [natLetter, h₁, h₂, h₃, h₄, ↓reduceIte, ↓reduceDIte]
  have h₅ : nT + ((objList gc inp).length + m + 2) - nT - 2 = m + ((objList gc inp).map
      (fun o => widen (objV gc inp o))).length := by
    simp only [List.length_map]
    omega
  simp only [h₅, gOb]
  exact (List.getElem_append_right' _ hm).symm

/-- **The name of the code of a bridge `D_i` is its identity range.** -/
theorem natLetter_bridgeCode (i : UB.I) :
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB)) (bridgeCode Od G₀ e R D z Gs gc inp UB i) =
      natUnit Od (UB.Db i) := by
  have hm : ((brNum Od UB).symm i : ℕ) < (brObs Od UB).length := by
    rw [length_brObs]
    omega
  unfold bridgeCode
  rw [natLetter_after Od G₀ e R D z Gs gc inp Wc (brObs Od UB) hm]
  simp only [brObs, List.getElem_append_left (by simp : ((brNum Od UB).symm i : ℕ) < (List.ofFn
    (fun j => natUnit Od (UB.Db (brNum Od UB j)))).length), List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply]

/-- **The name of the code of a bridge `D'_i` is its identity range.** -/
theorem natLetter_bridgeCode' (i : UB.I) :
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB)) (bridgeCode' Od G₀ e R D z Gs gc inp UB i) =
      natUnit Od (UB.Db' i) := by
  have hm : @Fintype.card UB.I UB.fin + ((brNum Od UB).symm i : ℕ) < (brObs Od UB).length := by
    rw [length_brObs]
    omega
  unfold bridgeCode'
  rw [natLetter_after Od G₀ e R D z Gs gc inp Wc (brObs Od UB) hm]
  have hl : (List.ofFn (fun j => natUnit Od (UB.Db (brNum Od UB j)))).length = @Fintype.card UB.I UB.fin :=
    List.length_ofFn
  simp only [brObs]
  rw [List.getElem_append_right (by rw [hl]; omega)]
  simp only [hl, Nat.add_sub_cancel_left, List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply]

variable (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

/-- **The bridges carried into the balanced data with outer letters**, on the single letters of their codes. -/
abbrev gBridges : Bridges (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB)))
    (woR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))))
    (woD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))) :=
  Bridges.mapNames (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp (brObs Od UB)) cv hcv)
    (natUB Od UB (Empty.elim : Empty → natRanges Od) Wc) (bridgeCode Od G₀ e R D z Gs gc inp UB)
    (bridgeCode' Od G₀ e R D z Gs gc inp UB) (fun i => (natLetter_bridgeCode Od G₀ e R D z Gs gc inp Wc UB i).symm)
    (fun i => (natLetter_bridgeCode' Od G₀ e R D z Gs gc inp Wc UB i).symm) _ _

end Bridges

/-! ### The graded table -/

section Tab

variable (Ob' : List (natRanges Od)) (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b)
  (hcv : ∀ b, adj (cv b).hom = (cv b).inv)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')) Gs))
  {ι₀ : Type} [Fintype ι₀] (Z₀ : ι₀ → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (h₀ : ∀ y, 𝟙 (Z₀ y) = 0)
  (Zs : inp.ι → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
  (uZ : ∀ y, Zs y ≅ cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
    (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (huZ : ∀ y, (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob')).adjoint (uZ y).hom = (uZ y).inv)
  (br : Bridges (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
    (woR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
    (woD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))))
  (cD cD' : br.I → ℕ) (hD : ∀ i, br.Db i = ⟨.letter (cD i)⟩) (hD' : ∀ i, br.Db' i = ⟨.letter (cD' i)⟩)
  (exps : inp.ι ⊕ ι₀ → List ℤ)
  (hv : ∀ x, ((gInputs Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv Z₀ h₀ Zs uZ huZ).v x).map (FactorsC.cl gc.Φ) =
    ansStr (FactorsC.fac gc.Φ) (exps x))

/-- **The graded table of the carried graded data**: the carried graded checks and the input letters at new objects
over the listed generators of the shape, the bridges, the numberings, the codes of the grading letters and of the
bridges, and the exponent strings of the input letters. -/
def gTab : GradTab (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')) Gs where
  gc := (gChecks Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv).ofGens hEq
  inp := (gInputs Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv Z₀ h₀ Zs uZ huZ).ofGens hEq
  br := br
  nZ := Fintype.card (inp.ι ⊕ ι₀)
  eZ := (Fintype.equivFin (inp.ι ⊕ ι₀)).symm
  nI := @Fintype.card br.I br.fin
  eI := (@Fintype.equivFin br.I br.fin).symm
  cS a := gcode Od G₀ e R D z Gs gc inp ((gNames Od e R D Gs gc inp).s a)
  cSb a := gcode Od G₀ e R D z Gs gc inp ((gNames Od e R D Gs gc inp).sb a)
  hS _ := rfl
  hSb _ := rfl
  cD := cD
  cD' := cD'
  hD := hD
  hD' := hD'
  exps := exps
  hv := hv

end Tab

end SymPlGH.Decision.Compile.Bal.OddCol

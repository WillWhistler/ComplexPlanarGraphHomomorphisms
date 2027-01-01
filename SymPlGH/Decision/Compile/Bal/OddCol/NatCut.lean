module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatTab
public import SymPlGH.Decision.Compile.Bal.OddCol.CutIns
public import SymPlGH.Decision.Loops.Cut.GradedRules

@[expose] public section

attribute [local simp] Function.swap

/-!
# The graded table of the natural category at the cut letters of its bridges

The cut paths `D_i`, `D'_i` give the new input letters `L(X) = D'_i X D_j` at `o`, for a cut letter or a unit
path `X : i → j` (Section 44). The
input letters of the graded table are the cut letters of its bridges (`GradTab.CutIns`) when every cut letter of a
chosen set is the input letter of the graded data at a unitarily isomorphic object, and the other cut letters are zero
objects:

* `tmIso`, `tmIso_unitary`, `one_eq_zero_of_tm`: unitary isomorphisms and zero objects carried along a word functor;
* `expsOf`, `map_cl_normStr`: the normal string of a grade read as the answer string of its exponents;
* `CLu`, `cutWord`, `real_cutWord`, `cutNP`: the cut letters of the bridges, as words of codes, named in the ranges of
  the natural category;
* `cutUZ`, `cutιc`, `cutTab`, `cutTabCutIns`: **the graded table at the cut letters**, its input letters the cut
  letters of its bridges.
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

/-! ### Isomorphisms carried along a word functor -/

section Iso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'} (Ψ : WordFunctor d d' V W)

/-- **An isomorphism between named objects carried along the word functor.** -/
def tmIso {X Y : C} {X' Y' : C'} (a : NPair V W X X') (b : NPair V W Y Y') (f : X ≅ Y) : X' ≅ Y' where
  hom := tm Ψ a b f.hom
  inv := tm Ψ b a f.inv
  hom_inv_id := by rw [← tm_comp, Iso.hom_inv_id, tm_id]
  inv_hom_id := by rw [← tm_comp, Iso.inv_hom_id, tm_id]

/-- **Unitary isomorphisms are carried to unitary isomorphisms.** -/
theorem tmIso_unitary {X Y : C} {X' Y' : C'} (a : NPair V W X X') (b : NPair V W Y Y') (f : X ≅ Y)
    (hf : d.adjoint f.hom = f.inv) : d'.adjoint (tmIso Ψ a b f).hom = (tmIso Ψ a b f).inv := by
  show d'.adjoint (tm Ψ a b f.hom) = tm Ψ b a f.inv
  rw [← tm_adjoint, hf]

include Ψ in
/-- **Zero objects are carried to zero objects.** -/
theorem one_eq_zero_of_tm {X : C} {X' : C'} (a : NPair V W X X') (h : 𝟙 X = 0) : 𝟙 X' = 0 := by
  rw [← tm_id (Ψ := Ψ) a, h, tm_zero]

end Iso

/-! ### Exponent strings of normal strings -/

section Exps

/-- **The exponents of the normal string of a grade**: the grade at infinite factors, its residue at finite ones. -/
def expsOf (Φ : Factors) (c : Fin Φ.n → ℤ) : List ℤ :=
  List.ofFn fun i => if Φ.ord i = 0 then c i else c i % (Φ.ord i : ℤ)

/-- **The normal string of a grade is the answer string of its exponents.** -/
theorem map_cl_normStr (Φ : Factors) (c : Fin Φ.n → ℤ) :
    (normStr Φ c).map (FactorsC.cl Φ) = ansStr (FactorsC.fac Φ) (expsOf Φ c) := by
  unfold normStr ansStr
  rw [FactorsC.length_fac, List.map_flatMap, ← List.map_coe_finRange, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have hg : (expsOf Φ c).getD (i : ℕ) 0 = if Φ.ord i = 0 then c i else c i % (Φ.ord i : ℤ) := by
    simp only [expsOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [i.isLt]
  rw [hg]
  by_cases ho : Φ.ord i = 0
  · simp only [ho, ↓reduceIte]
    by_cases hc : 0 ≤ c i
    · simp only [hc, ↓reduceIte, List.map_replicate, FactorsC.cl, decide_true]
      congr 1
      omega
    · simp only [hc, ↓reduceIte, List.map_replicate, FactorsC.cl, decide_false]
      congr 1
      omega
  · have hpos : 0 ≤ c i % (Φ.ord i : ℤ) := Int.emod_nonneg _ (by exact_mod_cast ho)
    simp only [ho, ↓reduceIte, List.map_replicate, FactorsC.cl, hpos, decide_true]
    congr 1
    omega

/-- The answer string of the empty exponent list is empty. -/
theorem ansStr_nil (fac : List ℕ) : ansStr fac [] = [] := by
  simp [ansStr]

end Exps

/-! ### The graded table at the cut letters -/

section Cut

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
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))

local notation "nT" => List.length (bimDims (tcSymReal Od G₀ e) R D z)

/-- **The cut letters of the bridges**: a carrier with two bridge indices, or two bridge indices. -/
def CLu : Type := ((Bool ⊕ Empty) × UB.I × UB.I) ⊕ (UB.I × UB.I)

/-- `CLu Od UB` is finite. -/
instance instFintypeCLu : Fintype (CLu Od UB) := by
  letI := UB.fin
  unfold CLu
  infer_instance

/-- **The word of codes of a cut letter**: `D'_i`, the carrier and `D_k`, or `D'_i` and `D_k`. -/
def cutWord : CLu Od UB → Word ℕ
  | .inl (.inl b, i, k) => .tensor (.letter (bridgeCode' Od G₀ e R D z Gs gc inp UB i))
      (.tensor (.tensor (.letter (nT + b.toNat)) .empty) (.letter (bridgeCode Od G₀ e R D z Gs gc inp UB k)))
  | .inl (.inr x, _, _) => x.elim
  | .inr (i, k) => .tensor (.letter (bridgeCode' Od G₀ e R D z Gs gc inp UB i))
      (.tensor .empty (.letter (bridgeCode Od G₀ e R D z Gs gc inp UB k)))

/-- The cut letter as a range of the natural category: its word of codes read by the names. -/
abbrev LcN (t : CLu Od UB) : natRanges Od :=
  real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB))) (cutWord Od G₀ e R D z Gs gc inp UB t)

variable (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

/-- **The object of a cut letter is the reading of its word of codes.** -/
theorem real_cutWord : ∀ t : CLu Od UB,
    real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB))) (cutWord Od G₀ e R D z Gs gc inp UB t) =
      Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) t
  | .inl (.inl _, _, _) => rfl
  | .inl (.inr x, _, _) => x.elim
  | .inr (_, _) => rfl

/-- The name of a cut letter. -/
@[reducible] def cutNP (t : CLu Od UB) : NPair (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB)))
    (cLet id (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB))) (LcN Od G₀ e R D z Gs gc inp Wc UB t)
    (Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) t) :=
  ⟨cutWord Od G₀ e R D z Gs gc inp UB t, rfl, (real_cutWord Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv t).symm⟩

variable (NZc : CLu Od UB → Prop) [DecidablePred NZc] (eJ : inp.ι ≃ {t // NZc t})
  (Rz : ∀ y, LcN Od G₀ e R D z Gs gc inp Wc UB (eJ y).1 ≅
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB))
      (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (hRz : ∀ y, (natRangesDagger Od).adjoint (Rz y).hom = (Rz y).inv)
  (hz₀ : ∀ t, ¬ NZc t → 𝟙 (LcN Od G₀ e R D z Gs gc inp Wc UB t) = 0)

/-- **The unitary of a chosen cut letter** onto the carried input letter of the graded data. -/
def cutUZ (y : inp.ι) : Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (eJ y).1 ≅
    cLet id (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB))
      (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))) :=
  tmIso (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp (brObs Od UB)) cv hcv)
    (cutNP Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv (eJ y).1) (NPair.letter _ _ _) (Rz y)

include hRz in
/-- The cut identification `cutUZ` at every input letter is unitary. -/
theorem cutUZ_unitary (y : inp.ι) :
    (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB))).adjoint
      (cutUZ Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz y).hom =
        (cutUZ Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz y).inv :=
  tmIso_unitary _ _ _ _ (hRz y)

include hz₀ in
/-- The cut object of a zero token has zero identity. -/
theorem cut_zero (t : {t // ¬ NZc t}) :
    𝟙 (Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) t.1) = 0 :=
  one_eq_zero_of_tm (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp (brObs Od UB)) cv hcv)
    (cutNP Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv t.1) (hz₀ t.1 t.2)

/-- **The numbering of the input letters by the cut letters**: the chosen ones by the input letters of the graded
data, the others by themselves. -/
def cutιc : CLu Od UB ≃ inp.ι ⊕ {t // ¬ NZc t} :=
  (Equiv.sumCompl NZc).symm.trans (Equiv.sumCongr eJ.symm (Equiv.refl _))

variable (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs))
  (grade : inp.ι → Fin gc.Φ.n → ℤ) (hvG : ∀ y, inp.v y = normStr gc.Φ (grade y))

/-- The exponent strings of the input letters at the cut letters. -/
def cutExps : inp.ι ⊕ {t // ¬ NZc t} → List ℤ
  | .inl y => expsOf gc.Φ (grade y)
  | .inr _ => []

/-- **The graded table at the cut letters**: the carried graded data, the chosen cut letters at the input letters of
the graded data, the other cut letters at zero objects, the bridges carried into the balanced data. -/
def cutTab : GradTab (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs :=
  gTab Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv hEq
    (fun t : {t // ¬ NZc t} => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) t.1)
    (cut_zero Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc hz₀)
    (fun y => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (eJ y).1)
    (cutUZ Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz)
    (cutUZ_unitary Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz)
    (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (bridgeCode Od G₀ e R D z Gs gc inp UB)
    (bridgeCode' Od G₀ e R D z Gs gc inp UB) (fun _ => rfl) (fun _ => rfl)
    (cutExps Od e R D Gs gc inp UB NZc grade) (by
      rintro (y | y)
      · show (inp.v y).map (FactorsC.cl gc.Φ) = ansStr (FactorsC.fac gc.Φ) (expsOf gc.Φ (grade y))
        rw [hvG y, map_cl_normStr]
      · exact (ansStr_nil _).symm)

/-- The codes of the left bridge letters are distinct. -/
theorem bridgeCode_injective : Function.Injective (bridgeCode Od G₀ e R D z Gs gc inp UB) := by
  intro i j h
  have h' : ((brNum Od UB).symm i : ℕ) = ((brNum Od UB).symm j : ℕ) := by
    unfold bridgeCode at h
    omega
  exact (brNum Od UB).symm.injective (Fin.ext h')

/-- The codes of the right bridge letters are distinct. -/
theorem bridgeCode'_injective : Function.Injective (bridgeCode' Od G₀ e R D z Gs gc inp UB) := by
  intro i j h
  have h' : ((brNum Od UB).symm i : ℕ) = ((brNum Od UB).symm j : ℕ) := by
    unfold bridgeCode' at h
    omega
  exact (brNum Od UB).symm.injective (Fin.ext h')

/-- **The input letters of the graded table at the cut letters are the cut letters of its bridges.** -/
def cutTabCutIns : (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).CutIns where
  ιc := cutιc Od e R D Gs gc inp UB NZc eJ
  hZ := fun (t : CLu Od UB) => by
    by_cases h : NZc t
    · show Sum.elim (fun y => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (eJ y).1)
          (fun t : {t // ¬ NZc t} => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) t.1)
          (cutιc Od e R D Gs gc inp UB NZc eJ t) = _
      simp only [cutιc, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.elim_inl, Equiv.apply_symm_apply]
      rfl
    · show Sum.elim (fun y => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (eJ y).1)
          (fun t : {t // ¬ NZc t} => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) t.1)
          (cutιc Od e R D Gs gc inp UB NZc eJ t) = _
      simp only [cutιc, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.elim_inr, Equiv.refl_apply]
      rfl
  cD_inj := bridgeCode_injective Od G₀ e R D z Gs gc inp UB
  cD'_inj := bridgeCode'_injective Od G₀ e R D z Gs gc inp UB

end Cut

end SymPlGH.Decision.Compile.Bal.OddCol

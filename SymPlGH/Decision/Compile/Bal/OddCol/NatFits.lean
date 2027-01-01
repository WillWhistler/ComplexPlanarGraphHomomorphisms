module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatCut
public import SymPlGH.Decision.Compile.Bal.OddCol.GradRdInst

@[expose] public section

attribute [local simp] Function.swap

/-!
# The codes of the graded table at the cut letters fit its letter table

See Section 44. The codes of the graded table at the cut letters (`cutTab`) are letters of the shape and outer
letters, its carriers are the first two outer letters, every presented object has a summand when every presented
object of the graded data has one, and there is a bridge when there is a simple unit (`cutTab_fits`).

* `GRules.ofGens_B_X`, `nonempty_ofGens_B`: the objects `B_r` and their summands over an equal family of generators;
* `wflatU_cutWord_le`: the codes of the cut letters;
* `cutTab_fits`: **the graded table at the cut letters fits its letter table.**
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

/-! ### Carried graded data over an equal family of generators -/

section OfGens

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'} {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R' D') X ⟶ real (gl R' D') Y)}
  (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x) {gc : GradedChecks (d := d) G} (nc : ChecksNames V gc)
  (h : mapGens Ψ ix hV hW G = G₂)

/-- Transferring graded data keeps the nonemptiness of the wrap of the unit. -/
theorem ofGens_mapC_unit (a : GLetter gc.Φ.n) :
    Nonempty (((nc.mapC Ψ ix hV hW).ofGens h).ltr a).W.unit.ι ↔ Nonempty (gc.ltr a).W.unit.ι :=
  Iff.rfl

/-- Transferring graded data keeps the nonemptiness of the wrap of every letter. -/
theorem ofGens_mapC_letter (a : GLetter gc.Φ.n) (l : Λ ⊕ κ) :
    Nonempty ((((nc.mapC Ψ ix hV hW).ofGens h).ltr a).W.letter l).ι ↔ Nonempty ((gc.ltr a).W.letter l).ι :=
  Iff.rfl

/-- Transferring graded data keeps the nonemptiness of the object `B_r` of every legal rule. -/
theorem ofGens_mapC_B (r : Rule gc.Φ.n) (hr : r.Legal gc.Φ) :
    Nonempty (((nc.mapC Ψ ix hV hW).ofGens h).Rs.B r hr).ι ↔ Nonempty (gc.Rs.B r hr).ι := by
  subst h
  rfl

/-- The object `B_r` of the carried rules is the realization of the object `B_r` of the natural
    rules. -/
theorem ofGens_mapC_B_X (r : Rule gc.Φ.n) (hr : r.Legal gc.Φ) :
    (((nc.mapC Ψ ix hV hW).ofGens h).Rs.B r hr).X = real W (nc.B r hr) := by
  subst h
  rfl

variable (inp : GradedInputs G gc) {Zc Ac : inp.ι → C'} (nZ : ∀ y, NPair V W (inp.Z y) (Zc y))
  (nA : ∀ y, NPair V W (inp.A y).X (Ac y))
  {ι₀ : Type} (Z₀ : ι₀ → C') (h₀ : ∀ y, 𝟙 (Z₀ y) = 0) (Zs : inp.ι → C') (uZ : ∀ y, Zs y ≅ Zc y)
  (huZ : ∀ y, d'.adjoint (uZ y).hom = (uZ y).inv)

end OfGens

/-! ### The codes of the graded table at the cut letters -/

section Fits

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

/-- The natural outer list has two entries plus one per named object and two per bridge index. -/
theorem length_natOuter_gOb :
    (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))).length =
      2 + ((objList gc inp).length + 2 * @Fintype.card UB.I UB.fin) := by
  simp only [natOuter, List.length_append, List.length_cons, List.length_nil, List.length_map, gOb, length_brObs]

/-- Every left bridge code lies within the letters of the table. -/
theorem bridgeCode_lt (i : UB.I) : bridgeCode Od G₀ e R D z Gs gc inp UB i + 1 ≤
    nT + (2 + ((objList gc inp).length + 2 * @Fintype.card UB.I UB.fin)) := by
  have := ((brNum Od UB).symm i).isLt
  unfold bridgeCode
  omega

/-- Every right bridge code lies within the letters of the table. -/
theorem bridgeCode'_lt (i : UB.I) : bridgeCode' Od G₀ e R D z Gs gc inp UB i + 1 ≤
    nT + (2 + ((objList gc inp).length + 2 * @Fintype.card UB.I UB.fin)) := by
  have := ((brNum Od UB).symm i).isLt
  unfold bridgeCode'
  omega

/-- **The codes of a cut letter** are letters of the shape and outer letters. -/
theorem wflatU_cutWord_le : ∀ (t : CLu Od UB), ∀ c ∈ wflatU (cutWord Od G₀ e R D z Gs gc inp UB t),
    c ≤ nT + (2 + ((objList gc inp).length + 2 * @Fintype.card UB.I UB.fin))
  | .inl (.inl b, i, k), c, hc => by
    have h₁ := bridgeCode_lt Od G₀ e R D z Gs gc inp UB k
    have h₂ := bridgeCode'_lt Od G₀ e R D z Gs gc inp UB i
    have h₃ : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [cutWord, wflatU, List.mem_append, List.mem_singleton] at hc
    omega
  | .inl (.inr x, _, _), _, _ => x.elim
  | .inr (i, k), c, hc => by
    have h₁ := bridgeCode_lt Od G₀ e R D z Gs gc inp UB k
    have h₂ := bridgeCode'_lt Od G₀ e R D z Gs gc inp UB i
    simp only [cutWord, wflatU, List.mem_append, List.mem_singleton] at hc
    omega

variable (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)
  (NZc : CLu Od UB → Prop) [DecidablePred NZc] (eJ : inp.ι ≃ {t // NZc t})
  (Rz : ∀ y, LcN Od G₀ e R D z Gs gc inp Wc UB (eJ y).1 ≅
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB))
      (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (hRz : ∀ y, (natRangesDagger Od).adjoint (Rz y).hom = (Rz y).inv)
  (hz₀ : ∀ t, ¬ NZc t → 𝟙 (LcN Od G₀ e R D z Gs gc inp Wc UB t) = 0)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs))
  (grade : inp.ι → Fin gc.Φ.n → ℤ) (hvG : ∀ y, inp.v y = normStr gc.Φ (grade y))

local notation "TT" => cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG
local notation "NO" => List.length (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))

/-- The strand codes of the cut table lie within its letters. -/
theorem cutTab_fits_s : ∀ a, (TT).cS a + 1 ≤ nT + NO ∧
    (TT).cSb a + 1 ≤ nT + NO := by
  intro a
  have h₁ := objIdx_lt gc inp (s_mem_objList gc inp a)
  have h₂ := objIdx_lt gc inp (sb_mem_objList gc inp a)
  have e₁ : (TT).cS a = nT + (objIdx gc inp (.s a) + 2) := rfl
  have e₂ : (TT).cSb a = nT + (objIdx gc inp (.sb a) + 2) := rfl
  rw [e₁, e₂, length_natOuter_gOb]
  omega

/-- The codes of every object `B_r` of the cut table lie within its letters. -/
theorem cutTab_fits_B : ∀ x h, ∀ c ∈ wflatU ((TT).gc.Rs.B x h).X.word, c ≤ nT + NO := by
  intro x h c hc
  have h₁ := objIdx_lt gc inp (B_mem_objList gc inp h)
  have e₁ : ((TT).gc.Rs.B x h).X.word = .letter (nT + (objIdx gc inp (.B x) + 2)) :=
    congrArg BalObj.word (ofGens_mapC_B_X (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl
      (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (gNames Od e R D Gs gc inp)
      hEq x h)
  rw [e₁, wflatU_letter, List.mem_singleton] at hc
  rw [length_natOuter_gOb]
  omega

/-- The codes of every input letter of the cut table lie within its letters. -/
theorem cutTab_fits_Z : ∀ i, ∀ c ∈ wflatU ((TT).inp.Z i).word, c ≤ nT + NO := by
  intro i c hc
  rw [length_natOuter_gOb]
  rcases i with y | y
  · have e₁ : ((TT).inp.Z (.inl y)).word = cutWord Od G₀ e R D z Gs gc inp UB (eJ y).1 :=
      congrArg BalObj.word ((real_cutWord Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv (eJ y).1).symm.trans
        (real_cLet _))
    rw [e₁] at hc
    exact wflatU_cutWord_le Od G₀ e R D z Gs gc inp UB _ c hc
  · have e₁ : ((TT).inp.Z (.inr y)).word = cutWord Od G₀ e R D z Gs gc inp UB y.1 :=
      congrArg BalObj.word ((real_cutWord Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv y.1).symm.trans
        (real_cLet _))
    rw [e₁] at hc
    exact wflatU_cutWord_le Od G₀ e R D z Gs gc inp UB _ c hc

/-- The codes of every object `A_Z` of the cut table lie within its letters. -/
theorem cutTab_fits_A : ∀ i, ∀ c ∈ wflatU ((TT).inp.A i).X.word, c ≤ nT + NO := by
  intro i c hc
  rw [length_natOuter_gOb]
  rcases i with y | y
  · have h₁ := objIdx_lt gc inp (A_mem_objList gc inp y)
    have e₁ : ((TT).inp.A (.inl y)).X.word = .letter (nT + (objIdx gc inp (.A y) + 2)) := rfl
    rw [e₁, wflatU_letter, List.mem_singleton] at hc
    omega
  · have e₁ : ((TT).inp.A (.inr y)).X.word = .empty := rfl
    rw [e₁, wflatU_empty, List.mem_singleton] at hc
    omega

/-- The bridge codes of the cut table lie within its letters. -/
theorem cutTab_fits_D : ∀ i, (TT).cD i + 1 ≤ nT + NO ∧ (TT).cD' i + 1 ≤ nT + NO := by
  intro i
  rw [length_natOuter_gOb]
  exact ⟨bridgeCode_lt Od G₀ e R D z Gs gc inp UB i, bridgeCode'_lt Od G₀ e R D z Gs gc inp UB i⟩

/-- The wraps of the unit of the cut table are nonempty when those of the original are. -/
theorem cutTab_fits_unitNe (hU : ∀ a, Nonempty (gc.ltr a).W.unit.ι) :
    ∀ a, Nonempty ((TT).gc.ltr a).W.unit.ι := fun a =>
  (ofGens_mapC_unit (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl
    (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (gNames Od e R D Gs gc inp)
    hEq a).2 (hU a)

/-- The wraps of the letters of the cut table are nonempty when those of the original are. -/
theorem cutTab_fits_letterNe (hL : ∀ a l, Nonempty ((gc.ltr a).W.letter l).ι) :
    ∀ a l, Nonempty (((TT).gc.ltr a).W.letter l).ι := fun a l =>
  (ofGens_mapC_letter (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl
    (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (gNames Od e R D Gs gc inp)
    hEq a l).2 (hL a l)

/-- The objects `B_r` of the cut table are nonempty when those of the original are. -/
theorem cutTab_fits_BNe (hB : ∀ r h, Nonempty (gc.Rs.B r h).ι) :
    ∀ x h, Nonempty ((TT).gc.Rs.B x h).ι := fun x h =>
  (ofGens_mapC_B (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl
    (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (gNames Od e R D Gs gc inp)
    hEq x h).2 (hB x h)

/-- The objects `A_Z` of the cut table are nonempty when those of the original are. -/
theorem cutTab_fits_ANe (hA : ∀ y, Nonempty (inp.A y).ι) : ∀ i, Nonempty ((TT).inp.A i).ι := by
  intro i
  rcases i with y | y
  · exact hA y
  · exact ⟨()⟩

/-- **The graded table at the cut letters fits its letter table**, when every presented object of the graded data
has a summand and there is a simple unit. -/
theorem cutTab_fits (hU : ∀ a, Nonempty (gc.ltr a).W.unit.ι) (hL : ∀ a l, Nonempty ((gc.ltr a).W.letter l).ι)
    (hB : ∀ r h, Nonempty (gc.Rs.B r h).ι) (hA : ∀ y, Nonempty (inp.A y).ι)
    (hI : 0 < @Fintype.card UB.I UB.fin) : (TT).Fits :=
  ⟨cutTab_fits_s Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG,
    cutTab_fits_B Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG,
    cutTab_fits_Z Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG,
    cutTab_fits_A Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG,
    cutTab_fits_D Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG,
    by rw [length_natOuter_gOb]; omega,
    cutTab_fits_unitNe Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hU,
    cutTab_fits_letterNe Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hL,
    cutTab_fits_BNe Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hB,
    cutTab_fits_ANe Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hA, hI⟩

end Fits

end SymPlGH.Decision.Compile.Bal.OddCol

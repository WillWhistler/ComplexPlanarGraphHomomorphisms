module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumLen
public import SymPlGH.Decision.Compile.Bal.OddCol.MemLeaves

@[expose] public section

attribute [local simp] Function.swap

/-!
# The simple units, the unit paths and the leaves at the cut table (Section 44)

Section 44: the new input letters `Z` at `o` are `L(X) = D'_i X D_j` for a cut letter `X` or a unit
path, with the normal string of an exponent vector:

* `normStr_eq_nil`: the normal string of an exponent vector vanishing modulo the orders is empty;
* `card_le_of_orthIdem`, `unitSplit_m_le`: nonzero orthogonal idempotents of an object are at most its realized
  coordinates, so the unit splits into at most `F.k` simple units (Section 44);
* `cnt_unitToks`: the count of the cut path of a unit path vanishes;
* `cutTab_leaves`: the presented objects and the strings of the input letters of the graded table at the cut letters
  are those of the carried graded data;
* `cutTab_hv0`: at the graded table at the cut letters, the input letter of the unit path at a bridge has the empty
  string when the grade of its exponent vector vanishes modulo the orders (`cutιc_pos`, `cutιc_neg`: the numbering
  of the cut letters by the input letters).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- **The normal string of an exponent vector vanishing modulo the orders is empty** (for Theorem 44.4). -/
theorem normStr_eq_nil {Φ : Factors} {c : Fin Φ.n → ℤ} (h : ∀ i, c i % (Φ.ord i : ℤ) = 0) : normStr Φ c = [] := by
  unfold normStr
  refine List.flatMap_eq_nil_iff.2 fun i _ => ?_
  have hi := h i
  split_ifs with h0 hc
  · rw [h0, Nat.cast_zero, Int.emod_zero] at hi
    simp [hi]
  · rw [h0, Nat.cast_zero, Int.emod_zero] at hi
    simp [hi]
  · simp [hi]

/-! ### The number of simple units -/

section Units

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Nonzero orthogonal idempotents of an object number at most its realized coordinates**: their realized matrices
are nonzero orthogonal idempotents, and a nonzero vector in the image of each gives a linearly independent family. -/
theorem card_le_of_orthIdem {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'} (H : BimFunctor d' F) {X : C'}
    {m : ℕ} (o : Fin m → (X ⟶ X)) (hne : ∀ i, o i ≠ 0) (hidem : ∀ i, o i ≫ o i = o i)
    (horth : ∀ i j, i ≠ j → o i ≫ o j = 0) : m ≤ Fintype.card (H.obj X).bim.ι := by
  classical
  have hPP : ∀ i, mat (H.map (o i)) * mat (H.map (o i)) = mat (H.map (o i)) := fun i => by
    rw [← mat_comp, ← H.map_comp, hidem]
  have hPQ : ∀ i j, i ≠ j → mat (H.map (o j)) * mat (H.map (o i)) = 0 := fun i j h => by
    rw [← mat_comp, ← H.map_comp, horth i j h, map_zero, mat_zero]
  have hv : ∀ i, ∃ v, mat (H.map (o i)) *ᵥ v ≠ 0 := by
    intro i
    by_contra h
    refine hne i (H.injective (mat_injective (Matrix.ext fun a b => ?_)))
    have h0 : mat (H.map (o i)) *ᵥ Pi.single b 1 = 0 := by
      by_contra h2
      exact h ⟨_, h2⟩
    have h1 := congrFun h0 a
    rw [Matrix.mulVec_single_one] at h1
    simpa [map_zero, mat_zero] using h1
  choose v hv using hv
  have hself : ∀ i, mat (H.map (o i)) *ᵥ (mat (H.map (o i)) *ᵥ v i) = mat (H.map (o i)) *ᵥ v i := fun i => by
    rw [Matrix.mulVec_mulVec, hPP]
  have hother : ∀ i j, i ≠ j → mat (H.map (o j)) *ᵥ (mat (H.map (o i)) *ᵥ v i) = 0 := fun i j h => by
    rw [Matrix.mulVec_mulVec, hPQ i j h, Matrix.zero_mulVec]
  have hli : LinearIndependent ℂ fun i => mat (H.map (o i)) *ᵥ v i := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrArg (fun u => mat (H.map (o j)) *ᵥ u) hg
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at h1
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [hother i j hij, smul_zero]) (by simp), hself] at h1
    exact (smul_eq_zero.1 h1).resolve_right (hv j)
  have h2 := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h2

/-- **The unit splits into at most `F.k` simple units** at a realization over a reference of dimension `F.k`
(Section 44): the realized simple units are nonzero orthogonal idempotents of
the realized unit, which has `F.k` coordinates. -/
theorem unitSplit_m_le {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'} (H : BimFunctor d' F)
    (Us : UnitSplit d') : Us.m ≤ F.k := by
  have h := card_le_of_orthIdem H Us.o (fun i => (Us.simple i).ne_zero) (fun i => (Us.simple i).proj.idem)
    (fun i j h => Us.orth i j h)
  rwa [card_unit_obj_eq H] at h

end Units

/-! ### The count of a unit path -/

section UnitPath

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The count of the cut path of a unit path vanishes** (for Theorem 44.4): the path `D'_i D_i`
reads the edge string of
`D_i` and its inverse. -/
theorem cnt_unitToks {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d) (org : Fin Us.m → Fin Us.m)
    (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (ℓ : ℕ) {r : Fin (L.graph Us ℓ).nv}
    (Tr : LoopGraph.SpanTree (L.graph Us ℓ) r) (i : Fin Us.m) :
    Tr.cnt (edgeStr (L.setting Us ℓ).lab (unitToks L Us org horg i)) = fun _ => 0 := by
  funext e'
  show Tr.cnt (edgeStr (L.setting Us ℓ).lab (dualW Tok.dual (brToks L Us org horg i) ++ brToks L Us org horg i))
    e' = 0
  rw [ChainLengths.edgeStr_append, (L.setting Us ℓ).edgeStr_dualW, Tr.cnt_append, Tr.cnt_inv]
  omega

end UnitPath

/-! ### The unit paths at the cut table -/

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
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)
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

/-- The numbering of a chosen cut letter is its input letter of the graded data. -/
theorem cutιc_pos {t : CLu Od UB} (h : NZc t) :
    cutιc Od e R D Gs gc inp UB NZc eJ t = .inl (eJ.symm ⟨t, h⟩) := by
  simp only [cutιc, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h, Equiv.sumCongr_apply, Sum.map_inl]

/-- The numbering of another cut letter is itself. -/
theorem cutιc_neg {t : CLu Od UB} (h : ¬ NZc t) : cutιc Od e R D Gs gc inp UB NZc eJ t = .inr ⟨t, h⟩ := by
  simp only [cutιc, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.refl_apply]

/-- **The input letter of a unit path has the empty string** (for Theorem 44.4) when the grade of the exponent vector of
every chosen unit path vanishes modulo the orders. -/
theorem cutTab_hv0 (h0 : ∀ y i, (eJ y).1 = .inr (i, i) → ∀ j, grade y j % (gc.Φ.ord j : ℤ) = 0) (i : UB.I) :
    (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).inp.v
      ((cutTabCutIns Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).ιc
        (.inr (i, i))) = [] := by
  show Sum.elim inp.v (fun _ => []) (cutιc Od e R D Gs gc inp UB NZc eJ (.inr (i, i))) = []
  by_cases h : NZc (.inr (i, i))
  · rw [cutιc_pos Od e R D Gs gc inp UB NZc eJ h, Sum.elim_inl, hvG]
    exact normStr_eq_nil (h0 _ i (by rw [Equiv.apply_symm_apply]))
  · rw [cutιc_neg Od e R D Gs gc inp UB NZc eJ h, Sum.elim_inr]

/-- **The presented objects of the graded table at the cut letters** have the summands of those of the carried graded
data, and its input letters the strings of the carried ones (the new input letters: the empty word and string). -/
theorem cutTab_leaves {M S : ℕ} (hM : 1 ≤ M) (hU : ∀ a, LeavesLe M (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe M ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe M (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe M (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S) :
    (∀ a, LeavesLe M ((cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).gc.ltr
        a).W.unit.obj) ∧
      (∀ a l, LeavesLe M (((cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).gc.ltr
        a).W.letter l).obj) ∧
      (∀ r h, LeavesLe M ((cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).gc.Rs.B
        r h)) ∧
      (∀ t, LeavesLe M ((cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).inp.A t)) ∧
      ∀ t, ((cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).inp.v t).length ≤ S :=
  ⟨fun a i => hU a i, fun a l i => hL a l i, fun r h => leavesLe_ofGens_B hEq _ r h (fun i => hB r h i),
    fun t => match t with
      | .inl y => fun i => hA y i
      | .inr _ => leavesLe_ofWord_empty hM,
    fun t => match t with
      | .inl y => hv y
      | .inr _ => Nat.zero_le _⟩

end Cut

end SymPlGH.Decision.Compile.Bal.OddCol

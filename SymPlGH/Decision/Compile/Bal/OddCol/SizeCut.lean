module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatFits
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeGP

@[expose] public section

attribute [local simp] Function.swap

/-!
# The size parameters of the graded table at the cut letters

See Section 44. The graded table at the cut letters (`cutTab`) carries the graded data
of a realization along the word functor of the named objects: its presented objects have the summands of the carried
ones, and their objects are words of at most three named letters; its input letters are the carried ones and the cut
letters at zero objects; its bridges are those of the unit split. Hence the table is within the size parameters `P`
(`GradTab.Sizes`) when the carried data are within `N` summands of `W` leaves and strings of `S` letters, the factor
list and the counts of the bridges and the input letters are within `P`, and the letters of the shape and the outer
letters are realized within the size `P.Dm` (`cutTab_sizes`).

* `natAbs_le_length_normStr`: the exponent of an infinite factor is at most the length of the normal string;
* `cutTab_sizes`: **the graded table at the cut letters is within the size parameters.**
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

/-- **The exponent of an infinite factor is at most the length of the normal string.** -/
theorem natAbs_le_length_normStr (Φ : Factors) (c : Fin Φ.n → ℤ) {i : Fin Φ.n} (hi : Φ.ord i = 0) :
    (c i).natAbs ≤ (normStr Φ c).length := by
  unfold normStr
  rw [List.length_flatMap]
  have hmem : (if Φ.ord i = 0 then (if 0 ≤ c i then List.replicate (c i).toNat (i, true)
      else List.replicate (-c i).toNat (i, false)) else List.replicate (c i % (Φ.ord i : ℤ)).toNat (i, true)).length ∈
      (List.finRange Φ.n).map fun j => (if Φ.ord j = 0 then (if 0 ≤ c j then List.replicate (c j).toNat (j, true)
        else List.replicate (-c j).toNat (j, false))
        else List.replicate (c j % (Φ.ord j : ℤ)).toNat (j, true)).length :=
    List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  refine le_trans ?_ (List.le_sum_of_mem hmem)
  simp only [hi, ↓reduceIte]
  split_ifs with h
  · rw [List.length_replicate]
    omega
  · rw [List.length_replicate]
    omega

/-- The objects `B_r` over an equal family of generators have the same summands. -/
theorem presLe_ofGens_B {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ Λ : Type} {R : κ → C} {D : Λ → C}
    {G₁ G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} (h : G₁ = G₂) {Φ : Factors}
    {ltr : GLetter Φ.n → GLetS (d := d) G₁} (Rs : GRules ltr) (r : Rule Φ.n) (hr : r.Legal Φ) {N W : ℕ}
    (hB : Fintype.card (Rs.B r hr).ι ≤ N ∧ ∀ i, wleaves ((Rs.B r hr).P i) ≤ W) :
    Fintype.card ((Rs.ofGens h).B r hr).ι ≤ N ∧ ∀ i, wleaves (((Rs.ofGens h).B r hr).P i) ≤ W := by
  subst h
  exact hB

/-- The dimension list of the corner has two more entries than there are remainder letters. -/
theorem length_bimDims' {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    {d : MonoidalDagger C} {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) :
    (bimDims G R D z).length = 2 + Fintype.card κ := by
  simp [bimDims]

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

local notation "TT" => cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG

/-- The word of the wrap of the unit of the cut table is the strand letter, the empty word and the
    barred strand letter. -/
theorem cutTab_wrapUnit_word (a : GLetter (TT).gc.Φ.n) : (((TT).gc.ltr a).W.unit.obj.X).word =
    .tensor (.letter ((TT).cS a)) (.tensor .empty (.letter ((TT).cSb a))) := rfl

/-- The word of the wrap of a letter of the cut table is the strand letter, the letter and the
    barred strand letter. -/
theorem cutTab_wrapLetter_word (a : GLetter (TT).gc.Φ.n) (l : Bool ⊕ κ) : ((((TT).gc.ltr a).W.letter l).obj.X).word =
    .tensor (.letter ((TT).cS a)) (.tensor (.letter (lcode (bimE (tcSymReal Od G₀ e) R D z) l))
      (.letter ((TT).cSb a))) := by
  cases l <;> rfl

/-- Every cut word has at most four letters. -/
theorem length_wflatU_cutWord_le : ∀ t : CLu Od UB, (wflatU (cutWord Od G₀ e R D z Gs gc inp UB t)).length ≤ 4
  | .inl (.inl _, _, _) => by simp [cutWord, wflatU]
  | .inl (.inr x, _, _) => x.elim
  | .inr (_, _) => by simp [cutWord, wflatU]

/-- The number of input letters of the cut table is within the size parameter. -/
theorem cutTab_nZ {P : TabSz} (hZ : Fintype.card inp.ι + Fintype.card (CLu Od UB) ≤ P.N) : (TT).nZ ≤ P.N := by
  show Fintype.card (inp.ι ⊕ {t // ¬ NZc t}) ≤ P.N
  rw [Fintype.card_sum]
  have := Fintype.card_subtype_le (fun t : CLu Od UB => ¬ NZc t)
  omega

/-- The wraps of the cut table are presented within the size parameters. -/
theorem cutTab_wrap {P : TabSz} {N W : ℕ} (hN : N ≤ P.N) (hW : W ≤ P.W) (hW4 : 4 ≤ P.W)
    (hwU : ∀ a, Fintype.card (gc.ltr a).W.unit.obj.ι ≤ N ∧ ∀ i, wleaves ((gc.ltr a).W.unit.obj.P i) ≤ W)
    (hwL : ∀ a l, Fintype.card ((gc.ltr a).W.letter l).obj.ι ≤ N ∧ ∀ i, wleaves (((gc.ltr a).W.letter l).obj.P i) ≤ W) :
    ∀ a, PresB P.N P.W ((TT).gc.ltr a).W.unit.obj ∧ ∀ l, PresB P.N P.W (((TT).gc.ltr a).W.letter l).obj := by
  intro a
  refine ⟨⟨(hwU a).1.trans hN, fun i => ((hwU a).2 i).trans hW, ?_⟩, fun l =>
    ⟨(hwL a l).1.trans hN, fun i => ((hwL a l).2 i).trans hW, ?_⟩⟩
  · rw [cutTab_wrapUnit_word]
    simp only [wflatU, List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [cutTab_wrapLetter_word]
    simp only [wflatU, List.length_append, List.length_cons, List.length_nil]
    omega

/-- The rule objects of the cut table are presented within the size parameters. -/
theorem cutTab_rule {P : TabSz} {N W : ℕ} (hN : N ≤ P.N) (hW : W ≤ P.W) (hW4 : 4 ≤ P.W)
    (hB : ∀ r h, Fintype.card (gc.Rs.B r h).ι ≤ N ∧ ∀ i, wleaves ((gc.Rs.B r h).P i) ≤ W) :
    ∀ r h, PresB P.N P.W ((TT).gc.Rs.B r h) := by
  intro r h
  have hb : Fintype.card ((TT).gc.Rs.B r h).ι ≤ N ∧ ∀ i, wleaves (((TT).gc.Rs.B r h).P i) ≤ W :=
    presLe_ofGens_B hEq _ r h (hB r h)
  refine ⟨hb.1.trans hN, fun i => (hb.2 i).trans hW, ?_⟩
  have e₁ : ((TT).gc.Rs.B r h).X.word = .letter (List.length (bimDims (tcSymReal Od G₀ e) R D z) +
      (objIdx gc inp (.B r) + 2)) :=
    congrArg BalObj.word (ofGens_mapC_B_X (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl
      (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (gNames Od e R D Gs gc inp)
      hEq r h)
  rw [e₁]
  simp only [wflatU, List.length_cons, List.length_nil]
  omega

/-- The answer objects of the cut table are presented within the size parameters. -/
theorem cutTab_ans {P : TabSz} {N W : ℕ} (hN : N ≤ P.N) (hN1 : 1 ≤ P.N) (hW : W ≤ P.W) (hW4 : 4 ≤ P.W)
    (hA : ∀ y, Fintype.card (inp.A y).ι ≤ N ∧ ∀ i, wleaves ((inp.A y).P i) ≤ W) :
    ∀ t, PresB P.N P.W ((TT).inp.A t) := by
  intro t
  rcases t with y | y
  · refine ⟨(hA y).1.trans hN, fun i => ((hA y).2 i).trans hW, ?_⟩
    show (wflatU (Word.letter _)).length ≤ P.W
    simp only [wflatU, List.length_cons, List.length_nil]
    omega
  · refine ⟨?_, fun _ => by show 1 ≤ P.W; omega, ?_⟩
    · show Fintype.card Unit ≤ P.N
      simpa using hN1
    · show (wflatU Word.empty).length ≤ P.W
      simp only [wflatU, List.length_cons, List.length_nil]
      omega

/-- Every input letter of the cut table has at most `W` letters. -/
theorem cutTab_inZ {P : TabSz} (hW4 : 4 ≤ P.W) : ∀ t, (wflatU ((TT).inp.Z t).word).length ≤ P.W := by
  intro t
  rcases t with y | y
  · have e₁ : ((TT).inp.Z (.inl y)).word = cutWord Od G₀ e R D z Gs gc inp UB (eJ y).1 :=
      congrArg BalObj.word ((real_cutWord Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv (eJ y).1).symm.trans
        (real_cLet _))
    rw [e₁]
    exact (length_wflatU_cutWord_le Od G₀ e R D z Gs gc inp UB _).trans hW4
  · have e₁ : ((TT).inp.Z (.inr y)).word = cutWord Od G₀ e R D z Gs gc inp UB y.1 :=
      congrArg BalObj.word ((real_cutWord Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv y.1).symm.trans
        (real_cLet _))
    rw [e₁]
    exact (length_wflatU_cutWord_le Od G₀ e R D z Gs gc inp UB _).trans hW4

/-- The exponent lists of the cut table are within the string size parameter. -/
theorem cutTab_str {P : TabSz} {S : ℕ} (hnF : (FactorsC.fac gc.Φ).length ≤ P.nF)
    (hfB : ∀ f ∈ FactorsC.fac gc.Φ, f ≤ P.fB) (hS : S ≤ P.S) (hSF : P.nF ≤ P.S) (hSB : P.fB ≤ P.S)
    (hv : ∀ y, (inp.v y).length ≤ S) :
    ∀ t, ((TT).exps t).length ≤ P.S ∧ ∀ x ∈ (TT).exps t, x.natAbs ≤ P.S := by
  intro t
  rcases t with y | y
  · show (expsOf gc.Φ (grade y)).length ≤ P.S ∧ ∀ x ∈ expsOf gc.Φ (grade y), x.natAbs ≤ P.S
    refine ⟨?_, fun x hx => ?_⟩
    · rw [expsOf, List.length_ofFn, ← FactorsC.length_fac]
      omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      by_cases h0 : gc.Φ.ord i = 0
      · simp only [h0, ↓reduceIte]
        have := natAbs_le_length_normStr gc.Φ (grade y) h0
        rw [← hvG y] at this
        have := hv y
        omega
      · simp only [h0, ↓reduceIte]
        have hpos : (0 : ℤ) < gc.Φ.ord i := by exact_mod_cast Nat.pos_of_ne_zero h0
        have h1 := Int.emod_nonneg (grade y i) hpos.ne'
        have h2 := Int.emod_lt_of_pos (grade y i) hpos
        have hm : gc.Φ.ord i ∈ FactorsC.fac gc.Φ := List.mem_ofFn.2 ⟨i, rfl⟩
        have h3 := hfB _ hm
        omega
  · exact ⟨by show 0 ≤ P.S; omega, fun x hx => by cases hx⟩

/-- The listed strings of the input letters of the cut table are within the string size parameter. -/
theorem cutTab_strV {P : TabSz} {S : ℕ} (hS : S ≤ P.S) (hv : ∀ y, (inp.v y).length ≤ S) :
    ∀ t, ((TT).inp.v t).length ≤ P.S := by
  intro t
  rcases t with y | y
  · exact (hv y).trans hS
  · exact Nat.zero_le _

/-- **The graded table at the cut letters is within the size parameters** `P` when the carried graded data have at
most `N` summands of at most `W` leaves and strings of at most `S` letters, the factors, the input letters, the cut
letters and the bridges are within `P`, and the letters of the shape and the outer letters are realized within
`P.Dm`. -/
theorem cutTab_sizes {P : TabSz} {N W S : ℕ} (hκ : 2 + Fintype.card κ ≤ P.nT)
    (hdimL : ∀ c ∈ bimDims (tcSymReal Od G₀ e) R D z, c ≤ P.Dm)
    (hnO : 2 + ((objList gc inp).length + 2 * @Fintype.card UB.I UB.fin) ≤ P.nO)
    (hdimO : ∀ M ∈ natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)), Fintype.card M.bim.ι ≤ P.Dm)
    (hk : F.k ≤ P.Dm) (hnF : (FactorsC.fac gc.Φ).length ≤ P.nF) (hfB : ∀ f ∈ FactorsC.fac gc.Φ, f ≤ P.fB)
    (hZ : Fintype.card inp.ι + Fintype.card (CLu Od UB) ≤ P.N) (hI : @Fintype.card UB.I UB.fin ≤ P.N)
    (hN : N ≤ P.N) (hN1 : 1 ≤ P.N) (hW : W ≤ P.W) (hW4 : 4 ≤ P.W) (hS : S ≤ P.S) (hSF : P.nF ≤ P.S)
    (hSB : P.fB ≤ P.S)
    (hwU : ∀ a, Fintype.card (gc.ltr a).W.unit.obj.ι ≤ N ∧ ∀ i, wleaves ((gc.ltr a).W.unit.obj.P i) ≤ W)
    (hwL : ∀ a l, Fintype.card ((gc.ltr a).W.letter l).obj.ι ≤ N ∧ ∀ i, wleaves (((gc.ltr a).W.letter l).obj.P i) ≤ W)
    (hB : ∀ r h, Fintype.card (gc.Rs.B r h).ι ≤ N ∧ ∀ i, wleaves ((gc.Rs.B r h).P i) ≤ W)
    (hA : ∀ y, Fintype.card (inp.A y).ι ≤ N ∧ ∀ i, wleaves ((inp.A y).P i) ≤ W)
    (hv : ∀ y, (inp.v y).length ≤ S) :
    GradTab.Sizes (TT) P :=
  ⟨by rw [length_bimDims']; exact hκ, hdimL, by rw [length_natOuter_gOb]; exact hnO, hdimO, hk, hnF, hfB,
    cutTab_nZ Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hZ, hI, hN1, by omega,
    cutTab_wrap Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hN hW hW4 hwU hwL,
    cutTab_rule Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hN hW hW4 hB,
    cutTab_ans Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hN hN1 hW hW4 hA,
    cutTab_inZ Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hW4,
    cutTab_str Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hnF hfB hS hSF hSB hv,
    cutTab_strV Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hS hv⟩

end Cut

end SymPlGH.Decision.Compile.Bal.OddCol

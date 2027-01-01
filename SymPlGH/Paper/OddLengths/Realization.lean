module

public import SymPlGH.Paper.OddLengths.Lens
public import SymPlGH.Decision.Loops.Cut.PartDims

/-!
# The graded realization at a sum of simple units, at any admissible lengths

The graded realization of the odd data at the sum of an orthogonal family of simple units
(`oddGradedRealizationSumAt` of the library), with the five lengths of the loop calculus as a parameter
`Λ : OddLengths` satisfying `Λ.Valid`:

* `exists_loopPaths_le`: generating loops of at most `nG` arrows give fitting cut paths of at most
  `nG + (nG + 1)(k - 1)` parts;
* `chainRow_wrapL_le`, `chainRow_ruleL_le`, `chainRow_inputL_le`: the parts of the wraps, of the objects `u v^∨` of
  the steps and of the objects `Z v^∨` of the carried wires are chain rows, for cut paths of at most `nW` parts, at
  the chain lengths `2 nW + b`, `cutBound k ℓ (2 nS nW)` and `cutBound k ℓ (2k + 1 + S nW)`;
* `card_sL_le_of_le`: the realized sizes of an extended grading letter;
* `odd_graded_realization_sum_at_l`, `odd_graded_realization_sum_l`: **the graded realization at the sum** with the bounds
  `oddNSL Λ`, `oddWL Λ`, `oddWoL Λ`, `oddDmSL Λ` and the reduced grade words of the carried wires of at most
  `Λ.word k ℓ` letters, from generating loops of at most `2k (k² + k² ℓ)` arrows (`exists_loopFactors_short`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Bounded SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Tensor.Symmetry
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v u' v'

/-! ### Cut paths of bounded length -/

section Odd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m) [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))


/-- **The cut paths of the grading letters**: a path at the simple unit realizing the edge word of each grading
letter, of at most `nG + (nG + 1)(k - 1)` parts when the generating loops have at most `nG` arrows. -/
theorem exists_loopPaths_le (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    {n nG : ℕ} (gens : List (List g.Letter)) (hgen : ∀ v ∈ gens, v.length ≤ nG)
    (hw : ∀ x : Fin n × Bool, LoopGraph.ewL gens x ≠ [] ∧ g.Path (cls a) (cls a) (LoopGraph.ewL gens x)) :
    ∃ Xp : Fin n × Bool → List (Tok m Od.Γ),
      (∀ x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a (Xp x)) ∧
      (∀ x, edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xp x) =
        LoopGraph.ewL gens x) ∧
      (∀ x, (Xp x).length ≤ nG + (nG + 1) * (k - 1)) ∧
      ∀ x, Nonempty ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups a (Xp x)) := by
  have h : ∀ x : Fin n × Bool, ∃ X : List (Tok m Od.Γ),
      (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a X ∧
      edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab X = LoopGraph.ewL gens x ∧
      X.length ≤ nG + (nG + 1) * (k - 1) ∧
      Nonempty ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups a X) := by
    intro x
    obtain ⟨X, hX, hXe, hXl, hPc⟩ := LL.loopLetter a (LoopGraph.ewL gens x) (hw x).1 (hw x).2
    refine ⟨X, hX, hXe, hXl.trans ?_, hPc⟩
    have h1 := LoopGraph.length_ewL_le hgen x
    have h2 := Nat.mul_le_mul_right (k - 1) (Nat.add_le_add_right h1 1)
    omega
  choose Xp h1 h2 h3 h4 using h
  exact ⟨Xp, h1, h2, h3, h4⟩


end Odd

/-! ### Chain rows of the parts -/

section Extended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} {Od : OddDetectorData d}
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (fac : Fin N → List ℕ) (hne : ∀ j, ∀ f ∈ fac j, f ≠ 1)
  (Xp : ∀ j, GLetter (LoopGraph.loopΦ (fac j) (hne j)).n → List (Tok m Od.Γ))
  (hXp : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj j) (aj j) (Xp j x))
  (hXp0 : ∀ j x, Xp j x ≠ [])

omit [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))] in
theorem length_XkL_le_of_le {nW : ℕ} (hXl : ∀ j x, (Xp j x).length ≤ nW) (c : Fin N)
    (x : GLetter (sumΦ fac hne).n) : (XkL fac hne Xp c x).length ≤ nW := by
  unfold XkL
  split_ifs with h
  · exact hXl c _
  · exact Nat.zero_le _


end Extended

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {fac : Fin N → List ℕ} {hne : ∀ j, ∀ f ∈ fac j, f ≠ 1}
  {Xp : ∀ j, GLetter (LoopGraph.loopΦ (fac j) (hne j)).n → List (Tok m Od.Γ)}
  {hXp : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj j) (aj j) (Xp j x)}
  {hXp0 : ∀ j x, Xp j x ≠ []}
  {nW : ℕ} (hXl : ∀ j x, (Xp j x).length ≤ nW)

include F sums hXl in
/-- **The part of a wrap at a corner is a chain row**:
the wrap of the part of the alphabet by the cut path of the letter in its own corner, the part itself elsewhere. -/
theorem chainRow_wrapL_le (x : GLetter (sumΦ fac hne).n) (c : Fin N)
    {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))} {b : ℕ}
    (hA : ChainRow Od (aj c) A b) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x) ⊗
      (A ⊗ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PbkL fac hne Xp hXp hXp0 c x)))
      (2 * nW + b) := by
  by_cases h : blkL fac hne x = c
  · rw [show PkL fac hne Xp hXp hXp0 c x = _ from dite_eq_left_of_eq_true (eq_true h),
      show PbkL fac hne Xp hXp hXp0 c x = _ from dite_eq_left_of_eq_true (eq_true h)]
    refine ChainRow.mono Od (aj c) (chainRow_wrap Od (aj c) F sums (hXp c _) (hXp0 c _) hA) ?_
    have := hXl c (locL fac hne c x h)
    omega
  · rw [show PkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false h),
      show PbkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false h)]
    refine ChainRow.of_isometry (a := aj c) (e := (λ_ (A ⊗ 𝟙_ _)).hom ≫ (ρ_ A).hom) ?_
      (ChainRow.mono Od (aj c) hA (by omega))
    show ((λ_ (A ⊗ 𝟙_ _)).hom ≫ (ρ_ A).hom) ≫ (DaggerKaroubi.monoidalDagger
      (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint ((λ_ (A ⊗ 𝟙_ _)).hom ≫ (ρ_ A).hom) = 𝟙 _
    rw [(DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint_comp,
      (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint_leftUnitor,
      (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))).adjoint_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

variable {gens : Fin N → List (List g.Letter)} {normal : ∀ j, List g.Letter → Fin (fac j).length → ℤ}
  (hgenP : ∀ j, ∀ v ∈ gens j, g.Path (cls (aj j)) (cls (aj j)) v)
  (hadd : ∀ j w w', g.Path (cls (aj j)) (cls (aj j)) w → g.Path (cls (aj j)) (cls (aj j)) w' → ∀ i,
    (normal j (w ++ w') i - (normal j w i + normal j w' i)) % ((fac j).get i : ℤ) = 0)
  (htriv : ∀ j w w', g.Path (cls (aj j)) (cls (aj j)) w → g.Path (cls (aj j)) (cls (aj j)) w' →
    ((∀ i, (normal j w i - normal j w' i) % ((fac j).get i : ℤ) = 0) ↔
      ∃ N, g.StepIn (cls (aj j)) (cls (aj j)) N (w ++ g.inv w') []))
  (hsingle : ∀ j (i : Fin (fac j).length), normal j ((gens j).getD i []) = Pi.single i 1)
  (hbound : ∀ j w, g.Path (cls (aj j)) (cls (aj j)) w → (∀ i, normal j w i % ((fac j).get i : ℤ) = 0) →
    ∃ M ≤ LoopGraph.Nbound k ℓ w.length, g.StepIn (cls (aj j)) (cls (aj j)) M w [])
  (hXe : ∀ j x, edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xp j x) =
    LoopGraph.ewL (gens j) x)

include F sums hXl hgenP hadd htriv hsingle hbound hXe in
/-- **The part of the object `u v̄` of a rule at a corner is a chain row**: the strings have the same
exponents at the factors of the corner, so the cut path of the letters of the corner has a derivation. -/
theorem chainRow_ruleL_le (c : Fin N) (u v : List (GLetter (sumΦ fac hne).n))
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) u t ≡ expoLo (hne c) (lkL fac hne c) v t
      [ZMOD ((fac c).get t : ℤ)])
    {nS : ℕ} (huv : u.length + v.length ≤ 2 * nS) :
    ChainRow Od (aj c) (rprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x)) u ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (cutBound k ℓ (2 * nS * nW)) := by
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U with hSdef
  have hE : edgeStr S.lab (u.flatMap (XkL fac hne Xp c) ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))) =
      ELo (gens c) (lkL fac hne c) u ++ g.inv (ELo (gens c) (lkL fac hne c) v) := by
    rw [ChainLengths.edgeStr_append, S.edgeStr_dualW, edgeStr_flatMap, edgeStr_flatMap]
    have hfun : (fun x => edgeStr S.lab (XkL fac hne Xp c x)) =
        fun x => (lkL fac hne c x).elim [] (LoopGraph.ewL (gens c)) :=
      funext fun x => edgeStr_XkL fac hne Xp hXe c x
    rw [hfun]
    rfl
  obtain ⟨M, hMb, hM⟩ := exists_ELo_derivation (hgenP c) (hadd c) (htriv c) (hsingle c) (hne c) (hbound c)
    (lkL fac hne c) u v hexp
  rw [← hE] at hM hMb
  have hlen : (u.flatMap (XkL fac hne Xp c) ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))).length ≤
      2 * nS * nW := by
    rw [List.length_append, length_dualW]
    have h1 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le_of_le fac hne Xp hXl c) u
    have h2 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le_of_le fac hne Xp hXl c) v
    have h3 := Nat.mul_le_mul_left nW huv
    rw [Nat.mul_add] at h3
    have h4 : nW * (2 * nS) = 2 * nS * nW := Nat.mul_comm _ _
    omega
  exact chainRow_prod F sums (Pk := PkL fac hne Xp hXp hXp0 c) (Pbk := PbkL fac hne Xp hXp hXp0 c)
    (Xk := XkL fac hne Xp c) (fun _ => ⟨𝟙 _, isIso_id _⟩) (fun _ => ⟨𝟙 _, isIso_id _⟩)
    (exists_iso_PkL fac hne Xp hXp hXp0 c) (exists_iso_PbkL fac hne Xp hXp hXp0 c) u v
    (CL_of_derivation Od F sums hM hMb hlen)

include F sums hXl hgenP hadd htriv hsingle hbound hXe in
/-- **The part of the object `Z v̄` of an input letter at its corner is a chain row**: the string has the exponents of
the normal vector of the label of the cut path of `Z` at the factors of the corner. -/
theorem chainRow_inputL_le (c : Fin N) (X : List (Tok m Od.Γ))
    (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj c) (aj c) X)
    (hXl' : X.length ≤ 2 * k + 1) {lgw : ℕ} (v : List (GLetter (sumΦ fac hne).n)) (hvl : v.length ≤ lgw)
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) v t ≡
      normal c (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab X) t
        [ZMOD ((fac c).get t : ℤ)]) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner (aj c) X hX) ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (cutBound k ℓ (2 * k + 1 + lgw * nW)) := by
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U with hSdef
  set wX := edgeStr S.lab X with hwX
  have hpath : g.Path (cls (aj c)) (cls (aj c)) wX := S.vertex X hX
  have hpv := path_ELo (hgenP c) (lkL fac hne c) v
  have hnorm : ∀ j, normal c (wX ++ g.inv (ELo (gens c) (lkL fac hne c) v)) j % ((fac c).get j : ℤ) = 0 := by
    intro j
    have h1 := LoopGraph.normal_append (hadd c) hpath (LoopGraph.Path.inv hpv) j
    have h2 := LoopGraph.normal_inv (hadd c) (htriv c) hpv j
    have h3 := normal_ELo (hgenP c) (hadd c) (htriv c) (hsingle c) (hne c) (lkL fac hne c) v j
    have h6 := h1.trans ((Int.ModEq.refl _).add (h2.trans ((h3.trans (hexp j)).neg)))
    have e : normal c wX j + -normal c wX j = 0 := by ring
    rw [e] at h6
    have h7 : _ % ((fac c).get j : ℤ) = 0 % ((fac c).get j : ℤ) := h6
    rwa [Int.zero_emod] at h7
  obtain ⟨M, hMb, hM⟩ := hbound c _ (LoopGraph.Path.append hpath (LoopGraph.Path.inv hpv)) hnorm
  have he : edgeStr S.lab (X ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))) =
      wX ++ g.inv (ELo (gens c) (lkL fac hne c) v) := by
    have hfun : (fun x => edgeStr S.lab (XkL fac hne Xp c x)) =
        fun x => (lkL fac hne c x).elim [] (LoopGraph.ewL (gens c)) :=
      funext fun x => edgeStr_XkL fac hne Xp hXe c x
    rw [ChainLengths.edgeStr_append, S.edgeStr_dualW, edgeStr_flatMap, hfun]
    rfl
  have hlen : (X ++ dualW Tok.dual (v.flatMap (XkL fac hne Xp c))).length ≤
      2 * k + 1 + lgw * nW := by
    rw [List.length_append, length_dualW]
    have h1 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le_of_le fac hne Xp hXl c) v
    have h2 := Nat.mul_le_mul_left nW hvl
    rw [Nat.mul_comm lgw]
    omega
  obtain ⟨e0, he0⟩ := S.exists_iso_inCorner (aj c) X hX
  rw [← he] at hM hMb
  exact chainRow_prodInput F sums (Pbk := PbkL fac hne Xp hXp hXp0 c) (Xk := XkL fac hne Xp c)
    (fun _ => ⟨𝟙 _, isIso_id _⟩) (exists_iso_PbkL fac hne Xp hXp hXp0 c) _ e0 he0 _
    (CL_of_derivation Od F sums hM hMb hlen)

end Rows

section ExtendedParts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} {Od : OddDetectorData d}
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {N : ℕ} {aj : Fin N → Fin m}
  [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))]
  (fac : Fin N → List ℕ) (hne : ∀ j, ∀ f ∈ fac j, f ≠ 1)
  (Xp : ∀ j, GLetter (LoopGraph.loopΦ (fac j) (hne j)).n → List (Tok m Od.Γ))
  (hXp : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj j) (aj j) (Xp j x))
  (hXp0 : ∀ j x, Xp j x ≠ [])
  (Pc : ∀ j x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups (aj j) (Xp j x))
  (e : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs)) [Fact (UnitProj (naturalDagger Od.Xs) e)]
  (h : ∀ j (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (aj j)) X →
    SymRange (naturalDagger Od.Xs) e X)
  (horth : ∀ j j', j ≠ j' → oN (aj j) ≫ oN (aj j') = 0) (he : e = ∑ j, oN (aj j))
  (sums : HasOrthSums (naturalDagger Od.Xs))

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}

/-- **The realized size of the cut path of a letter in its own corner**: a nonempty path, so at most `p^n`, `n` its
number of parts (Theorem 44.4, Step 2). -/
theorem card_PkL_le (Gn : BimFunctor (naturalDagger Od.Xs) Fr) {p : ℕ}
    (hpt : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      p)
    {c : Fin N} {x : GLetter (sumΦ fac hne).n} (hb : blkL fac hne x = c) :
    Fintype.card (Gn.ranges.obj (PkL fac hne Xp hXp hXp0 c x).obj).bim.ι ≤ max 1 p ^ (XkL fac hne Xp c x).length ∧
      Fintype.card (Gn.ranges.obj (PbkL fac hne Xp hXp hXp0 c x).obj).bim.ι ≤
        max 1 p ^ (XkL fac hne Xp c x).length := by
  have hne0 : XkL fac hne Xp c x ≠ [] := by
    rw [show XkL fac hne Xp c x = _ from dite_eq_left_of_eq_true (eq_true hb)]
    exact hXp0 c _
  have hpt' : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      max 1 p := fun t => (hpt t).trans (le_max_right _ _)
  obtain ⟨e', he'⟩ := exists_iso_PkL fac hne Xp hXp hXp0 c x
  obtain ⟨e'', he''⟩ := exists_iso_PbkL fac hne Xp hXp hXp0 c x
  refine ⟨(card_le_of_isometry Gn.ranges e' he').trans (card_path_le_of_ne Gn _ hpt' _ hne0), ?_⟩
  refine (card_le_of_isometry Gn.ranges e'' he'').trans ?_
  rw [← length_dualW Tok.dual (XkL fac hne Xp c x)]
  exact card_path_le_of_ne Gn _ hpt' _
    ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).dualW_ne_nil hne0)

include he horth in
/-- **The realized sizes of an extended grading letter and of its conjugate** (Table tab:45.bounds, row 21: at most
`n_P^{l_s} + n_num`): at most the size `p^{n}` of the cut path of its letter in its own corner, a path of at most `n`
parts, plus the size of the reference. -/
theorem card_sL_le_of_le (Gn : BimFunctor (naturalDagger Od.Xs) Fr) {p kr nW : ℕ}
    (hpt : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      p)
    (hkr : Fr.k ≤ kr) (hXl : ∀ j x, (Xp j x).length ≤ nW) (x : GLetter (sumΦ fac hne).n) :
    Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges.obj
        (sL fac hne Xp hXp hXp0 Pc e h sums x)).bim.ι ≤ max 1 p ^ nW + kr ∧
      Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges.obj
        (sbL fac hne Xp hXp hXp0 Pc e h sums x)).bim.ι ≤ max 1 p ^ nW + kr := by
  have hlen : max 1 p ^ (XkL fac hne Xp (blkL fac hne x) x).length ≤ max 1 p ^ nW :=
    Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
      (length_XkL_le_of_le fac hne Xp hXl (blkL fac hne x) x)
  have hP := card_PkL_le fac hne Xp hXp hXp0 Gn hpt (c := blkL fac hne x) (x := x) rfl
  constructor
  · refine (card_extObj_le (e := e) (h := h) (horth := horth) (he := he)
      (G := (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges)
      (O := extDecomp e _ sums (famL fac hne Xp hXp hXp0 Pc e x)) (hY0 := rfl) (j0 := blkL fac hne x)
      (hYc := fun c hc => bndC_fst_ne fac hne Xp hXp hXp0 Pc x (Ne.symm hc))).trans (Nat.add_le_add ?_ hkr)
    refine (card_ranges_le _ _).trans ?_
    change Fintype.card (Gn.ranges.obj (bndC fac hne Xp hXp hXp0 Pc x (blkL fac hne x)).1.obj.X.obj).bim.ι ≤
      max 1 p ^ nW
    rw [bndC_fst]
    exact hP.1.trans hlen
  · refine (card_extObj_le (e := e) (h := h) (horth := horth) (he := he)
      (G := (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges)
      (O := extDualDecomp e _ sums (famL fac hne Xp hXp hXp0 Pc e x)) (hY0 := rfl) (j0 := blkL fac hne x)
      (hYc := fun c hc => bndC_dual_ne fac hne Xp hXp hXp0 Pc x (Ne.symm hc))).trans (Nat.add_le_add ?_ hkr)
    refine (card_ranges_le _ _).trans ?_
    change Fintype.card (Gn.ranges.obj (bndC fac hne Xp hXp hXp0 Pc x (blkL fac hne x)).2.dual.obj.X.obj).bim.ι ≤
      max 1 p ^ nW
    rw [bndC_dual]
    exact hP.2.trans hlen

/-- **The parts of a letter at a corner are good** at the number of parts of its cut path there: the unit of the
corner outside its own corner, a nonempty path of at most `p^n` coordinates in it. -/
theorem flatGood_PkL (Gn : BimFunctor (naturalDagger Od.Xs) Fr) {p : ℕ}
    (hpt : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      p) (c : Fin N) (x : GLetter (sumΦ fac hne).n) :
    FlatGood e (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges h c (max 1 p)
        (XkL fac hne Xp c x).length (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
          (PkL fac hne Xp hXp hXp0 c x)) ∧
      FlatGood e (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges h c (max 1 p)
        (XkL fac hne Xp c x).length (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
          (PbkL fac hne Xp hXp hXp0 c x)) := by
  by_cases hb : blkL fac hne x = c
  · have hP := card_PkL_le fac hne Xp hXp hXp0 Gn hpt hb
    exact ⟨Or.inr ((card_ranges_le _ _).trans hP.1), Or.inr ((card_ranges_le _ _).trans hP.2)⟩
  · rw [show PkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false hb),
      show PbkL fac hne Xp hXp hXp0 c x = _ from dite_eq_right_of_eq_false (eq_false hb)]
    exact ⟨Or.inl ⟨Iso.refl _⟩, Or.inl ⟨Iso.refl _⟩⟩

/-- **The corner object of an input letter is good** at its number of occurrences: the unit of the corner for the
empty path, a nonempty path of at most `p^n` coordinates otherwise. -/
theorem flatGood_inCorner (Gn : BimFunctor (naturalDagger Od.Xs) Fr) {p : ℕ}
    (hpt : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      p) (c : Fin N) :
    ∀ (X : List (Tok m Od.Γ)) (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj c) (aj c) X),
      FlatGood e (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges h c (max 1 p) X.length
        (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
          ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner (aj c) X hX))
  | [], _ => Or.inl ⟨Iso.refl _⟩
  | t :: X, hX => by
    refine Or.inr ((card_ranges_le _ _).trans ?_)
    obtain ⟨e', he'⟩ := (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).exists_iso_inCorner (aj c)
      (t :: X) hX
    exact (card_le_of_isometry Gn.ranges e' he').trans (card_path_le_of_ne Gn _
      (fun t => (hpt t).trans (le_max_right _ _)) _ (List.cons_ne_nil _ _))

/-- A sum of at most `b` along a list is at most `b` times its length. -/
theorem sum_map_le_length_mul {α : Type*} (f : α → ℕ) {b : ℕ} (hf : ∀ x, f x ≤ b) :
    ∀ w : List α, (w.map f).sum ≤ w.length * b
  | [] => Nat.zero_le _
  | x :: w => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_map_le_length_mul f hf w
    have := hf x
    omega

include he horth in
/-- **The realized size of the object `u v̄` of a step at the sum** (the wire `D` of a relation, Table tab:45.bounds,
row 24): a range with parts whose part at every corner is the product of the parts of the letters of `u` and of the
conjugates of the letters of `v`, a direct sum over the corners of paths of at most `2 n nW` parts, has at most
`kr p^{2 n nW}` coordinates. -/
theorem card_le_of_parts_rule (Gn : BimFunctor (naturalDagger Od.Xs) Fr) {p kr nW : ℕ}
    (hpt : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      p)
    (hkr : Fr.k ≤ kr) (hXl : ∀ j x, (Xp j x).length ≤ nW) {X : TargetRanges (symDagger (naturalDagger Od.Xs) e)}
    (S : SumParts e h X) (u v : List (GLetter (sumΦ fac hne).n))
    (hP : ∀ c, S.P c = rprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
      (PkL fac hne Xp hXp hXp0 c x)) u ⊗ lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs)
        (o := oN (aj c))) (PbkL fac hne Xp hXp hXp0 c x)) v)
    {n : ℕ} (huv : u.length + v.length ≤ 2 * n) :
    Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges.obj X).bim.ι ≤
      kr * max 1 p ^ (2 * n * nW) := by
  have hq : 1 ≤ max 1 p := le_max_left _ _
  have hlen : ∀ c x, (XkL fac hne Xp c x).length ≤ nW := fun c x => length_XkL_le_of_le fac hne Xp hXl c x
  refine (SumParts.card_le_of_good _ horth he S hq (n := 2 * n * nW) fun c => ?_).trans
    (Nat.mul_le_mul_right _ hkr)
  rw [hP c]
  refine (((FlatGood.rprodL hq (fun x => (flatGood_PkL fac hne Xp hXp hXp0 e h Gn hpt c x).1) u).tensor hq
    (FlatGood.lprodL hq (fun x => (flatGood_PkL fac hne Xp hXp hXp0 e h Gn hpt c x).2) v))).mono hq ?_
  have h1 := sum_map_le_length_mul (fun x => (XkL fac hne Xp c x).length) (hlen c) u
  have h2 := sum_map_le_length_mul (fun x => (XkL fac hne Xp c x).length) (hlen c) v
  have h3 := Nat.mul_le_mul_right nW huv
  rw [Nat.add_mul] at h3
  omega

include he horth in
/-- **The realized size of the object `Z v̄` of a carried wire at the sum** (the wire `A_C`, Table tab:45.bounds,
row 24): the flattened corner object of an input letter of at most `2k + 1` occurrences followed by a range with
parts whose part at its corner is the product of the conjugates of the letters of `v`, one path of at most
`2k + 1 + lgw nW` parts, has at most `kr p^{2k + 1 + lgw nW}` coordinates. -/
theorem card_le_of_parts_input (Gn : BimFunctor (naturalDagger Od.Xs) Fr) {p kr nW : ℕ}
    (hpt : ∀ t, Fintype.card (Gn.obj ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).tobj t)).bim.ι ≤
      p)
    (hkr : Fr.k ≤ kr) (hXl : ∀ j x, (Xp j x).length ≤ nW) (c : Fin N) {k : ℕ} (X : List (Tok m Od.Γ))
    (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj c) (aj c) X)
    (hXl' : X.length ≤ 2 * k + 1) {V : TargetRanges (symDagger (naturalDagger Od.Xs) e)} (S : SumParts e h V)
    (v : List (GLetter (sumΦ fac hne).n))
    (hP : S.P c = lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
      (PbkL fac hne Xp hXp hXp0 c x)) v) {lgw : ℕ} (hv : v.length ≤ lgw) :
    Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges.obj
      (flatSAt e h c (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner (aj c) X hX)) ⊗ V)).bim.ι ≤
      kr * max 1 p ^ (2 * k + 1 + lgw * nW) := by
  have hq : 1 ≤ max 1 p := le_max_left _ _
  have hlen : ∀ x, (XkL fac hne Xp c x).length ≤ nW := fun x => length_XkL_le_of_le fac hne Xp hXl c x
  have hV : FlatGood e (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) e)).ranges h c (max 1 p)
      (lgw * nW) (S.P c) := by
    rw [hP]
    refine (FlatGood.lprodL hq (fun x => (flatGood_PkL fac hne Xp hXp hXp0 e h Gn hpt c x).2) v).mono hq ?_
    have h1 := sum_map_le_length_mul (fun x => (XkL fac hne Xp c x).length) hlen v
    exact h1.trans (Nat.mul_le_mul_right _ hv)
  have hZ := (flatGood_inCorner e h Gn hpt c X hX).mono hq hXl'
  exact (card_flat_tensor_le_of_good _ horth he _ S hq hZ hV).trans (Nat.mul_le_mul_right _ hkr)

end ExtendedParts

variable (Λ : OddLengths)

section RealizationAux

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ}
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  {ι : Type} [Fintype ι] (a : ι → Fin m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (oN (a c)))]
  (horthι : ∀ c c', c ≠ c' → oN (a c) ≫ oN (a c') = 0)
  (Dc : ∀ c, Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (eN : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))
  (Ds : Bool → TargetRanges (symDagger (naturalDagger Od.Xs) eN))
  (Rs : κ → TargetRanges (symDagger (naturalDagger Od.Xs) eN))
  (Gs : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl Rs Ds) X ⟶ real (gl Rs Ds) Y))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)

include F sums hPD horthι in
/-- **The graded realization at the sum of an orthogonal family of simple units, at admissible lengths `Λ`**, at any
unit endomorphism `e_N` equal to the sum of the units:
the cyclic factors of the loop groups at the classes of the units `o_{a c}`, concatenated (`sumFac`); the grading
letters of the cut paths of their generator loops at `o_{a c}`, each extended by the unit of the other corners and of
the complement of the sum (`extPair`), so that its cup has `d d* = λ`, with presented wraps in the alphabet of the
sum; the rules of the nested cups with `B_r = u v̄` presented in the alphabet of the sum; the input letters `L(X)` of
the token paths `Xz y` at `o_{a (cJ y)}` with `A_Z = Z v̄`; all memberships with expressions of at most `E₀`
constructors from the bounded expressions `GenAll` of all maps at the alphabet of the sum, and the bounds `oddNSL Λ`,
`oddWL Λ`, `oddWoL Λ`, `oddDmSL Λ` under the restriction of a realization `Gn` of the natural category to the
symmetric ranges of the sum; there are no bridges. The string `v` of an input letter is the normal string of the grade
`G c` of its component at the count, in a spanning tree `T c` at the class of `o_{a c}`, of the label of its path; `G
c` vanishes modulo the orders on the lattice of the relators of `T c` and is additive modulo the orders. Every
presented object has a summand (`Pres.pad`: a zero object is presented by the zero map into the empty word). -/
theorem odd_graded_realization_sum_at_l (hΛ : Λ.Valid)
    (heo : eN = oSum fun c => oN (a c))
    (hjι : ∀ c (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (a c)) X →
      SymRange (naturalDagger Od.Xs) eN X)
    (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    (hc : g.Checks) (hk : g.nv ≤ k) (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) (h1ℓ : 1 ≤ ℓ)
    {a' : ℕ} (hAlpha : ∀ c, AlphabetCL Od (tcUnit (oN (a c))) (Dc c) (Rc c) a')
    (hN : ∀ c, NormalColumns Od (tcUnit (oN (a c))) (Rc c) (Dc c) Zc)
    (hκ : Fintype.card κ ≤ 2 ^ (Fintype.card Od.Γ + 1))
    (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) (Ds b) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) eN
        hjι (cornerEnum ι j) (aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b))
    (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) (Rs x) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) eN
        hjι (cornerEnum ι j) (aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      eN)) Rs Ds Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg) (hd : oddD0L Λ k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok m Od.Γ))
    (hXz : ∀ y, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (a (cJ y)) (a (cJ y)) (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      eN)).ranges.obj (gl Rs Ds l)).bim.ι ≤ c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧ (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          eN)) Rs Ds Gs
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            eN)).ranges
          (sumFac fac) (oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddWL Λ k ℓ a') (oddWoL Λ k ℓ) E₀
          (oddDmSL Λ k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => oN (a c)) eN hjι (cJ (e z')) (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a (cJ (e z'))))) ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner
              (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ Λ.word k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)))
            (G : ι → (Fin g.nv × g.Pos → ℤ) → Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            ∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xz (e z'))))) := by
  classical
  -- the parts of `d₀`
  simp only [oddD0L, max_le_iff] at hd
  have hd1 := hd.1
  have hd2 := hd.2.1
  have hd3 := hd.2.2.1
  have hd4 := hd.2.2.2.1
  have hd5 := hd.2.2.2.2
  clear hd
  let S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U
  -- the corners, enumerated
  have he : eN = ∑ j, oN (a (cornerEnum ι j)) := by
    rw [heo, oSum]
    exact (Fintype.sum_equiv (cornerEnum ι) (fun j => oN (a (cornerEnum ι j))) (fun c => oN (a c))
      fun _ => rfl).symm
  have horth : ∀ j j' : Fin (Fintype.card ι), j ≠ j' →
      oN (a (cornerEnum ι j)) ≫ oN (a (cornerEnum ι j')) = 0 :=
    fun j j' hjj => horthι _ _ ((cornerEnum ι).injective.ne hjj)
  have hUe : Fact (UnitProj (naturalDagger Od.Xs) eN) :=
    ⟨by rw [heo]; exact unitProj_oSum (fun c => Fact.out) horthι⟩
  have hj : ∀ j (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (oN (a (cornerEnum ι j))) X →
      SymRange (naturalDagger Od.Xs) eN X :=
    fun j => hjι (cornerEnum ι j)
  -- the loop factors and the cut paths of the grading letters of every corner
  have HF := fun j : Fin (Fintype.card ι) =>
    LoopGraph.exists_loopFactors_short hc (cls (a (cornerEnum ι j))) hk hℓ
  choose fac gens normal hfl hfb hgl hgen hsingle hadd htriv hbound hne hnb Tr gm hgm hgmL hgmA using HF
  have hgenP : ∀ j, ∀ v ∈ gens j, g.Path (cls (a (cornerEnum ι j))) (cls (a (cornerEnum ι j))) v :=
    fun j v hv => (hgen j v hv).1
  have hgenL : ∀ j, ∀ v ∈ gens j, v.length ≤ LoopGraph.genLoopShort k ℓ := fun j v hv => (hgen j v hv).2
  have HP := fun j : Fin (Fintype.card ι) => exists_loopPaths_le Od (a (cornerEnum ι j)) LL
    (n := (fac j).length) (gens j) (hgenL j)
    (fun x => ⟨LoopGraph.ewL_ne_nil (hadd j) (hsingle j) (hne j) x, LoopGraph.path_ewL (hgenP j) x⟩)
  choose Xp hXp hXe hXl0 hPc using HP
  have hXl : ∀ j x, (Xp j x).length ≤ Λ.wire k ℓ := fun j x => (hXl0 j x).trans (hΛ.wire_le h1ℓ)
  have hXp0 : ∀ j x, Xp j x ≠ [] := fun j x h =>
    LoopGraph.ewL_ne_nil (hadd j) (hsingle j) (hne j) x (by rw [← hXe j x, h]; rfl)
  -- the cups of the grading letters of the corners
  have Pc : ∀ j x, S.PathCups (a (cornerEnum ι j)) (Xp j x) := fun j x => (hPc j x).some
  -- the realization of the symmetric ranges of the sum and the hom spaces
  have hfin : ∀ A B : TargetRanges (symDagger (naturalDagger Od.Xs) eN), FiniteDimensional ℂ (A ⟶ B) :=
    finiteDimensional_hom_of_bim (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges
  have hTw : ∀ L, 2 * (L + 2) ≤ d₀ → ∀ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
      ∀ Q ∈ listWords (τ := Bool ⊕ κ) (L + 1), ∀ f : real (gl Rs Ds) P ⟶ real (gl Rs Ds) Q,
        f ∈ (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs).S P Q :=
    fun L hL P hP Q hQ f => (hall P Q (by
      have := wleaves_of_mem_listWords hP
      have := wleaves_of_mem_listWords hQ
      omega) f).generated
  -- presentations from chain rows of the parts
  have presOf : ∀ (X : TargetRanges (symDagger (naturalDagger Od.Xs) eN)) (Sp : SumParts eN hj X) (L : ℕ),
      2 * (L + 2) ≤ d₀ → (∀ j, ChainRow Od (a (cornerEnum ι j)) (Sp.P j) L) →
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs) X,
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
          Module.finrank ℂ (X ⟶ real (gl Rs Ds) P)) ∧ (∀ i, wleaves (pr.P i) ≤ L + 2) ∧ Nonempty pr.ι := by
    intro X Sp L hL hrow
    choose ls hls hR using fun j => ChainRow.toWords hPD (hN (cornerEnum ι j)) (hrow j)
    refine RowIso.exists_pres_words_pad _ (hTw L hL) ?_ (SumParts.rowIso OR OD he Sp hR)
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨j, -, hj'⟩ := List.mem_flatMap.1 hl
      exact hls j l hj'
    · rw [List.mem_singleton] at hl
      rw [hl]
      exact Nat.zero_le _
  -- the presented wraps of the extended grading letters
  have hwL : 2 * (2 * Λ.wire k ℓ + a' + 2) ≤ d₀ := by unfold wrapLenL at hd1; omega
  have hpU : ∀ x : GLetter (sumΦ fac hne).n,
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗ (𝟙_ _ ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * Λ.wire k ℓ + a' + 1),
          Module.finrank ℂ ((sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗
            (𝟙_ _ ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ 2 * Λ.wire k ℓ + a' + 2) ∧ Nonempty pr.ι := by
    intro x
    refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
      ((SumParts.unit eN hj).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL
      fun cc => ?_
    change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
      (𝟙_ _ ⊗ (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
    simp only [partsL_P, partsLb_P]
    exact ChainRow.mono Od _ (chainRow_wrapL_le Od F sums hXl x cc (chainRow_unit Od (a (cornerEnum ι cc))))
      (by omega)
  have hpL : ∀ (x : GLetter (sumΦ fac hne).n) (l : Bool ⊕ κ),
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗ (gl Rs Ds l ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * Λ.wire k ℓ + a' + 1),
          Module.finrank ℂ ((sL fac hne Xp hXp hXp0 Pc eN hj sums x ⊗
            (gl Rs Ds l ⊗ sbL fac hne Xp hXp hXp0 Pc eN hj sums x)) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ 2 * Λ.wire k ℓ + a' + 2) ∧ Nonempty pr.ι := by
    intro x l
    rcases l with b | x'
    · refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
        ((SumParts.ofDecomp (Y := fun j => aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b) horth he
          (OD b)).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL fun cc => ?_
      change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
        (aD Od (a (cornerEnum ι cc)) (Dc (cornerEnum ι cc)) b ⊗
          (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
      simp only [partsL_P, partsLb_P]
      exact chainRow_wrapL_le Od F sums hXl x cc (chainRow_move Od (a (cornerEnum ι cc)) ((hAlpha _).1 b))
    · refine presOf _ ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).tensor horth he
        ((SumParts.ofDecomp (Y := fun j => aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x') horth he
          (OR x')).tensor horth he (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x))) _ hwL fun cc => ?_
      change ChainRow Od (a (cornerEnum ι cc)) ((partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc ⊗
        (aR Od (a (cornerEnum ι cc)) (Rc (cornerEnum ι cc)) x' ⊗
          (partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x).P cc)) _
      simp only [partsL_P, partsLb_P]
      exact chainRow_wrapL_le Od F sums hXl x cc (chainRow_move Od (a (cornerEnum ι cc)) ((hAlpha _).2 x'))
  choose pU hpUc hpUl hpUn using hpU
  choose pL hpLc hpLl hpLn using hpL
  -- the word lengths of the wraps
  have hw1 : 1 ≤ wrapLenL Λ k ℓ a' := by unfold wrapLenL; omega
  have hw3 : 3 * (2 * Λ.wire k ℓ + a' + 2) ≤ d₀ := hd1
  have hw1' : 1 + (2 * Λ.wire k ℓ + a' + 2) ≤ d₀ := by unfold wrapLenL at hd1; omega
  have hwg : (2 * Λ.wire k ℓ + a' + 2) * mg ≤ d₀ := hd2
  -- the lengths of the sides of the rules
  have hfbAll : ∀ f ∈ sumFall fac, f ≤ LoopGraph.facBound k ℓ := by
    intro f hf
    obtain ⟨j, -, hj'⟩ := List.mem_flatMap.1 hf
    exact hfb j f hj'
  have hnr : ∀ r : Rule (sumΦ fac hne).n, r.Legal (sumΦ fac hne) →
      (r.lhs (sumΦ fac hne)).length ≤ Λ.side k ℓ ∧ r.rhs.length ≤ Λ.side k ℓ := by
    intro r _
    have h2 := hΛ.two_le_side k ℓ
    have hf := hΛ.facBound_le_side (k := k) h1ℓ
    cases r with
    | exch x y => simp only [Rule.lhs, Rule.rhs, List.length_cons, List.length_nil]; constructor <;> omega
    | cancel i s' => simp only [Rule.lhs, Rule.rhs, List.length_cons, List.length_nil]; constructor <;> omega
    | del i =>
      have := hfbAll _ (List.get_mem (sumFall fac) i)
      simp only [Rule.lhs, Rule.rhs, List.length_replicate, List.length_nil]
      constructor <;> omega
  -- the grades of the components and the strings of the input letters
  have hcl : ∀ c : ι, cls (a (cornerEnum ι ((cornerEnum ι).symm c))) = cls (a c) := fun c => by
    rw [Equiv.apply_symm_apply]
  have hTex : ∃ Tι : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)), ∀ c,
      (Tι c).cnt = (Tr ((cornerEnum ι).symm c)).cnt ∧ (Tι c).InL = (Tr ((cornerEnum ι).symm c)).InL :=
    ⟨fun c => cast (congrArg (LoopGraph.SpanTree g) (hcl c)) (Tr ((cornerEnum ι).symm c)),
      fun c => spanTree_cast (hcl c) (Tr ((cornerEnum ι).symm c))⟩
  obtain ⟨Tι, hTι⟩ := hTex
  have hvex : ∃ vS : J → List (GLetter (sumΦ fac hne).n), ∀ y, vS y = normStr (sumΦ fac hne)
      (gradeS fac hne ((cornerEnum ι).symm (cJ y)) (gm ((cornerEnum ι).symm (cJ y)))
        ((Tι (cJ y)).cnt (edgeStr S.lab (Xz y)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨vS, hvSd⟩ := hvex
  have hvS : ∀ y, (vS y).length ≤ Λ.word k ℓ := by
    intro y
    rw [hvSd]
    refine (length_normStr_gradeS fac hne _ _ _ (B := LoopGraph.normBound k ℓ * (2 * k + 2)) (fun t => ?_)
      (fun i => hfbAll _ (List.get_mem _ i))).trans ?_
    · rw [(hTι (cJ y)).1, ← hgm]
      refine (hnb _ _ t).trans ?_
      have hwl : (edgeStr S.lab (Xz y)).length ≤ 2 * k + 1 := (S.length_edgeStr_le (Xz y)).trans (hXzl y)
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : (edgeStr S.lab (Xz y)).length + 1 ≤ 2 * k + 2))
        (Nat.cast_nonneg _)
    · exact (Nat.mul_le_mul_right _ (hfl _)).trans (hΛ.word_le h1ℓ)
  have hexpS : ∀ y t, expoLo (hne ((cornerEnum ι).symm (cJ y))) (lkL fac hne ((cornerEnum ι).symm (cJ y))) (vS y) t ≡
      normal ((cornerEnum ι).symm (cJ y)) (edgeStr S.lab (Xz y)) t
        [ZMOD ((fac ((cornerEnum ι).symm (cJ y))).get t : ℤ)] := by
    intro y t
    rw [expoLo_lkL, hvSd, (hTι (cJ y)).1]
    have h1 := expo_normStr_modEq (Φ := sumΦ fac hne) (gradeS fac hne ((cornerEnum ι).symm (cJ y))
      (gm ((cornerEnum ι).symm (cJ y))) ((Tr ((cornerEnum ι).symm (cJ y))).cnt (edgeStr S.lab (Xz y))))
      (globL fac hne ((cornerEnum ι).symm (cJ y)) (t, true)).1
    rw [gradeS_globL, ord_globL, ← hgm] at h1
    exact h1
  -- the presented objects `Z v̄` of the input letters, from the chain row of their part at their corner
  have hdIn : 2 * (Λ.carCL k ℓ + 2) ≤ d₀ := by omega
  have presOf1 : ∀ (j : Fin (Fintype.card ι))
      (Z' : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (a (cornerEnum ι j)))))
      (V : TargetRanges (symDagger (naturalDagger Od.Xs) eN)) (Sp : SumParts eN hj V) (L : ℕ),
      2 * (L + 2) ≤ d₀ → ChainRow Od (a (cornerEnum ι j)) (Z' ⊗ Sp.P j) L →
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        (flatSAt eN hj j Z' ⊗ V),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (L + 1),
          Module.finrank ℂ ((flatSAt eN hj j Z' ⊗ V) ⟶ real (gl Rs Ds) P)) ∧ (∀ i, wleaves (pr.P i) ≤ L + 2) ∧
        Nonempty pr.ι := by
    intro j Z' V Sp L hL hrow
    have hrw := ChainRow.toWords hPD (hN (cornerEnum ι j)) hrow
    obtain ⟨ls, hls, hR⟩ := hrw
    exact RowIso.exists_pres_words_pad _ (hTw L hL) hls (rowIso_whiskerLeft_part (h := hj) eN OR OD Z' Sp hR)
  -- the sizes
  have hpt : ∀ t, Fintype.card (Gn.obj (S.tobj t)).bim.ι ≤ p := by
    rintro (⟨i, u, j⟩ | ⟨i, q, j⟩)
    · exact hU u
    · exact hC q
  have hsL := fun x => card_sL_le_of_le fac hne Xp hXp hXp0 Pc eN hj horth he sums Gn hpt hkr hXl x
  -- the counts
  have hA : Fintype.card (Bool ⊕ κ) ≤ alphSize (Fintype.card Od.Γ) := card_alphabet_le hκ
  have hN1 : wrapCount (alphSize (Fintype.card Od.Γ)) (2 * Λ.wire k ℓ + a') c kr (letDimSL Λ k ℓ p kr) ≤
      oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN2 : presCount (Fintype.card Od.Γ) (Λ.relCL k ℓ) c kr (ruleDimSL Λ k ℓ p kr) ≤
      oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN3 : presCount (Fintype.card Od.Γ) (Λ.carCL k ℓ) c kr (inDimSL Λ k ℓ p kr) ≤
      oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN0 : 1 ≤ oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c := le_max_left _ _
  have hB1 : Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (𝟙_ _)).bim.ι ≤ max kr c := by
    rw [card_unit_obj_eq]
    exact hkr.trans (le_max_left _ _)
  have hW1 : wrapLenL Λ k ℓ a' ≤ oddWL Λ k ℓ a' := le_max_left _ _
  have hW2 : Λ.relCL k ℓ + 2 ≤ oddWL Λ k ℓ a' := (le_max_left _ _).trans (le_max_right _ _)
  have hW3 : Λ.carCL k ℓ + 2 ≤ oddWL Λ k ℓ a' := (le_max_right _ _).trans (le_max_right _ _)
  -- the input letters and their sizes
  let Zf : J → TargetRanges (symDagger (naturalDagger Od.Xs) eN) := fun y =>
    flatSAt (o := fun c => oN (a c)) eN hjι (cJ y) (incl (Corner.dagger (d := naturalDagger Od.Xs)
      (o := oN (a (cJ y)))) (S.inCorner (a (cJ y)) (Xz y) (hXz y)))
  -- the grading letters of the sum
  let ltrS : GLetter (sumΦ fac hne).n →
      GLetS (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs := fun x =>
    GLetS.ofPair (pairL fac hne Xp hXp hXp0 Pc eN hj sums x) (lamL_pos fac hne Xp hXp hXp0 Pc x)
      (pairL_r_gram fac hne Xp hXp hXp0 Pc eN hj he sums x) ⟨pU x, pL x⟩ (hpUl x) (fun l => hpLl x l) hall
      hw3 hw1' hwg hG
  have hU' : ∀ x i, wleaves ((ltrS x).W.unit.P i) ≤ wrapLenL Λ k ℓ a' := fun x i => hpUl x i
  have hL' : ∀ x l i, wleaves (((ltrS x).W.letter l).P i) ≤ wrapLenL Λ k ℓ a' := fun x l i => hpLl x l i
  -- the rules: the strands of the two sides and the conjugate strand, with their parts
  have hpR : ∀ (r : Rule (sumΦ fac hne).n) (_ : r.Legal (sumΦ fac hne)),
      ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
        ((strS ltrS (r.lhs (sumΦ fac hne))).V ⊗ (strS ltrS r.rhs).Vb),
        Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (Λ.relCL k ℓ + 1),
          Module.finrank ℂ (((strS ltrS (r.lhs (sumΦ fac hne))).V ⊗ (strS ltrS r.rhs).Vb) ⟶ real (gl Rs Ds) P)) ∧
        (∀ i, wleaves (pr.P i) ≤ Λ.relCL k ℓ + 2) ∧ Nonempty pr.ι := by
    intro r hr
    refine presOf _ ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).tensor horth he
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs)) _
      (by omega) fun cc => ?_
    change ChainRow Od (a (cornerEnum ι cc))
      ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).P cc ⊗
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs).P cc) _
    have e0 := SumParts.strandV_P horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      (r.lhs (sumΦ fac hne))
    have e0' := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      r.rhs
    simp only [e0, e0', partsL_P, partsLb_P]
    refine ChainRow.mono Od _ (chainRow_ruleL_le Od F sums hXl hgenP hadd htriv hsingle hbound hXe cc _ _
      (fun t => ?_) ?_) (hΛ.relCL_le h1ℓ)
    · rw [expoLo_lkL, expoLo_lkL]
      have := (sumΦ fac hne).rule_expo r hr (globL fac hne cc (t, true)).1
      rwa [ord_globL] at this
    · have := hnr r hr
      omega
  choose pR hpRc hpRl hpRn using hpR
  let Rls := cupRules (Φ := sumΦ fac hne) ltrS pR
  have hB : ∀ r h i, wleaves ((Rls.B r h).P i) ≤ Λ.relCL k ℓ + 2 := fun r h i => hpRl r h i
  let gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs :=
    ⟨sumΦ fac hne, ltrS, Rls, nchecks_of_genAll hall hw1 hU' hL' Rls hB hd3 hnr,
      overlapTests_of_genAll hall hw1 hU' hL' Rls hB (fun r h => (hnr r h).1) hd4⟩
  have hpA : ∀ y : J, ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger
      (symDagger (naturalDagger Od.Xs) eN)) Gs) (Zf y ⊗ (strS ltrS (vS y)).Vb),
      Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (Λ.carCL k ℓ + 1),
        Module.finrank ℂ ((Zf y ⊗ (strS ltrS (vS y)).Vb) ⟶ real (gl Rs Ds) P)) ∧
      (∀ i, wleaves (pr.P i) ≤ Λ.carCL k ℓ + 2) ∧ Nonempty pr.ι := by
    intro y
    have key : ∀ (c : ι) (hc : cornerEnum ι ((cornerEnum ι).symm (cJ y)) = c)
        (hX : S.FitsFrom (a c) (a c) (Xz y)),
        ∃ pr : Pres (genWordCat (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) eN)) Gs)
          (flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗ (strS ltrS (vS y)).Vb),
          Fintype.card pr.ι ≤ max 1 (∑ P ∈ listWords (τ := Bool ⊕ κ) (Λ.carCL k ℓ + 1),
            Module.finrank ℂ ((flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger
              (d := naturalDagger Od.Xs) (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗
                (strS ltrS (vS y)).Vb) ⟶ real (gl Rs Ds) P)) ∧
          (∀ i, wleaves (pr.P i) ≤ Λ.carCL k ℓ + 2) ∧ Nonempty pr.ι := by
      intro c hc hX
      subst hc
      refine presOf1 ((cornerEnum ι).symm (cJ y)) (incl (Corner.dagger (d := naturalDagger Od.Xs)
        (o := oN (a (cornerEnum ι ((cornerEnum ι).symm (cJ y)))))) (S.inCorner _ (Xz y) hX)) _
        (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) (vS y))
        _ hdIn ?_
      have e0 := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        ((cornerEnum ι).symm (cJ y)) (vS y)
      simp only [e0, partsLb_P]
      exact ChainRow.mono Od _ (chainRow_inputL_le Od F sums hXl hgenP hadd htriv hsingle hbound hXe _ (Xz y) hX
        (hXzl y) (vS y) (hvS y) (hexpS y)) (hΛ.carCL_le h1ℓ)
    exact key (cJ y) (Equiv.apply_symm_apply _ _) (hXz y)
  choose pA hpAc hpAl hpAn using hpA
  have hvl : ∀ y, wrapLenL Λ k ℓ a' ^ (vS y).length ≤ wrapLenL Λ k ℓ a' ^ Λ.word k ℓ := fun y =>
    Nat.pow_le_pow_right hw1 (hvS y)
  let inp := cupInputs gc Zf vS (fun y => by rw [hvSd]; exact valid_normStr _) pA (fun y => (memN_of_genAll hall
    (hpAl y) (tensor_leaves (hpAl y) (pv_leaves hU' hL' _)) (by have := hvl y; omega) _).mem)
  have hsS : ∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (ltrS x).g.s).bim.ι ≤ letDimSL Λ k ℓ p kr := fun x => (hsL x).1
  have hsbS : ∀ x, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (ltrS x).g.sb).bim.ι ≤ letDimSL Λ k ℓ p kr := fun x => (hsL x).2
  have hBdim : ∀ r h, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (Rls.B r h).X).bim.ι ≤ ruleDimSL Λ k ℓ p kr := by
    intro r hr
    refine card_le_of_parts_rule fac hne Xp hXp hXp0 eN hj horth he Gn hpt hkr hXl
      ((SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).tensor horth he
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs))
      (r.lhs (sumΦ fac hne)) r.rhs (fun cc => ?_) (n := Λ.side k ℓ) (by have := hnr r hr; omega)
    change (SumParts.strandV horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        (r.lhs (sumΦ fac hne))).P cc ⊗
      (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) r.rhs).P cc = _
    have e0 := SumParts.strandV_P horth he ltrS (fun x => partsL fac hne Xp hXp hXp0 Pc eN hj horth he sums x) cc
      (r.lhs (sumΦ fac hne))
    have e0' := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
      cc r.rhs
    simp only [e0, e0', partsL_P, partsLb_P]
  have hAdim : ∀ y, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (inp.A y).X).bim.ι ≤ inDimSL Λ k ℓ p kr := by
    intro (y : J)
    change Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
      (Zf y ⊗ (strS ltrS (vS y)).Vb)).bim.ι ≤ _
    have key : ∀ (c : ι) (hc : cornerEnum ι ((cornerEnum ι).symm (cJ y)) = c)
        (hX : S.FitsFrom (a c) (a c) (Xz y)),
        Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj
          (flatSAt (o := fun c => oN (a c)) eN hjι c (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a c))) (S.inCorner (a c) (Xz y) hX)) ⊗ (strS ltrS (vS y)).Vb)).bim.ι ≤
          inDimSL Λ k ℓ p kr := by
      intro c hc hX
      subst hc
      refine card_le_of_parts_input fac hne Xp hXp hXp0 eN hj horth he Gn hpt hkr hXl _ (Xz y) hX (hXzl y)
        (SumParts.strandVb horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x) (vS y))
        (vS y) ?_ (hvS y)
      have e0 := SumParts.strandVb_P horth he ltrS (fun x => partsLb fac hne Xp hXp hXp0 Pc eN hj horth he sums x)
        ((cornerEnum ι).symm (cJ y)) (vS y)
      simp only [e0, partsLb_P]
    exact key (cJ y) (Equiv.apply_symm_apply _ _) (hXz y)
  have hwrapN : ∀ x (B : TargetRanges (symDagger (naturalDagger Od.Xs) eN)),
      Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs) eN)).ranges.obj B).bim.ι ≤ max kr c →
      ∑ P ∈ listWords (τ := Bool ⊕ κ) (2 * Λ.wire k ℓ + a' + 1), Module.finrank ℂ
        ((ltrS x).g.F B ⟶ real (gl Rs Ds) P) ≤ oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c :=
    fun x B hB => (sum_finrank_wrap_le _ Rs Ds (ltrS x).g B hcc hkr (hsS x) (hsbS x) hB).trans
      ((wrapCount_mono hA le_rfl le_rfl).trans hN1)
  refine ⟨fun c => fac ((cornerEnum ι).symm c), fun c => hfl _, fun c => hfb _,
    ⟨gc, inp, none, ?_, ‹Fintype J›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, rfl, hpUn, hpLn, hpRn, hpAn, Equiv.refl J, fun y => ⟨rfl, hvS y⟩, Tι,
    fun c => gradeS fac hne ((cornerEnum ι).symm c) (gm ((cornerEnum ι).symm c)), fun c v hv i => ?_,
    fun c v v' i => ?_, fun y => hvSd y⟩
  · -- the factors
    refine (List.ofFn_get (sumFall fac)).trans ?_
    have e : (fun j => fac ((cornerEnum ι).symm (cornerEnum ι j))) = fac :=
      funext fun j => by rw [Equiv.symm_apply_apply]
    show sumFall fac = (List.finRange (Fintype.card ι)).flatMap fun j => fac ((cornerEnum ι).symm (cornerEnum ι j))
    rw [e]
  · -- the input letters
    exact hJ.trans ((le_max_left _ _).trans (le_max_right _ _))
  · -- no bridges
    intro br hbr
    cases hbr
  · -- the presented wraps
    intro x
    exact ⟨⟨(hpUc x).trans (max_le hN0 (hwrapN x _ hB1)), fun i => (hU' x i).trans hW1⟩,
      fun l => ⟨(hpLc x l).trans (max_le hN0 (hwrapN x _ ((hcc l).trans (le_max_right _ _)))),
        fun i => (hL' x l i).trans hW1⟩⟩
  · -- the objects of the rules
    intro r h
    refine ⟨(hpRc r h).trans (max_le hN0 ?_), fun i => (hB r h i).trans hW2⟩
    exact (sum_finrank_listWords_le _ Rs Ds _ hcc hkr (Λ.relCL k ℓ + 1)).trans
      ((le_presCount hA (hBdim r h)).trans hN2)
  · -- the objects of the input letters
    intro y
    refine ⟨(hpAc y).trans (max_le hN0 ?_), fun i => (hpAl y i).trans hW3⟩
    exact (sum_finrank_listWords_le _ Rs Ds _ hcc hkr (Λ.carCL k ℓ + 1)).trans
      ((le_presCount hA (hAdim y)).trans hN3)
  · -- the grading letters
    intro x
    exact ⟨(hsS x).trans (le_max_left _ _), (hsbS x).trans (le_max_left _ _)⟩
  · intro r h
    exact (hBdim r h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro y
    exact (hAdim y).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro br hbr
    cases hbr
  · intro x
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hU' x)) (hU' x) (by omega) _
  · intro x
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hU' x)) (hU' x) (by omega) _
  · intro x l
    exact memN_of_genAll hall (tensor_leaves (hL' x l) (hU' x)) (hL' x l) (by omega) _
  · intro x l
    exact memN_of_genAll hall (tensor_leaves (hU' x) (hL' x l)) (hL' x l) (by omega) _
  · intro x X Y f hf
    exact memN_of_genAll hall (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) X)
      (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) Y)
      (by rw [← Nat.mul_add]; exact (Nat.mul_le_mul_left _ (hG X Y f hf)).trans hd2) _
  · intro x
    exact memN_of_genAll hall (a := 1) (fun _ => le_rfl)
      (wp_leaves (ltrS x).W (ltrS x).hW (hU' x) (hL' x) .empty) (by simp only [wleaves]; omega) _
  · intro x
    exact ⟨projN_of_genAll hall (hU' x) (by omega), fun l => projN_of_genAll hall (hL' x l) (by omega)⟩
  · intro r h
    exact projN_of_genAll hall (hB r h) (by omega)
  · intro y
    exact projN_of_genAll hall (hpAl y) (by omega)
  · intro r h
    exact nmem_of_genAll hall hw1 hU' hL' Rls hB hd3 r h (hnr r h).1 (hnr r h).2
  · intro w hw s₁ s₂ x H Jp _ hJp
    exact ovl_of_genAll hall hw1 hU' hL' Rls hB hd4 hw s₁ s₂ x H Jp hJp _
  · intro y
    have h2 : wrapLenL Λ k ℓ a' ^ (inp.v y).length ≤ wrapLenL Λ k ℓ a' ^ Λ.word k ℓ := hvl y
    exact memN_of_genAll hall (hpAl y) (tensor_leaves (hpAl y) (pv_leaves hU' hL' _)) (by omega) _
  · -- the grades vanish on the lattices of the relators
    have hv' : (Tr ((cornerEnum ι).symm c)).InL v := by
      rw [← (hTι c).2]
      exact hv
    exact gradeS_emod fac hne _ _ v (hgmL _ v hv') i
  · -- the grades are additive
    exact gradeS_add fac hne _ _ (hgmA _) v v' i

end RealizationAux

section RealizationSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ}
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  {ι : Type} [Fintype ι] (a : ι → Fin m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (oN (a c)))]
  (horthι : ∀ c c', c ≠ c' → oN (a c) ≫ oN (a c') = 0)
  (Dc : ∀ c, Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c)))))
  (Ds : Bool → TargetRanges (symDagger (naturalDagger Od.Xs) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
  (Rs : κ → TargetRanges (symDagger (naturalDagger Od.Xs) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
  (Gs : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl Rs Ds) X ⟶ real (gl Rs Ds) Y))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)

include F sums hPD horthι in
/-- **The graded realization at the sum of an orthogonal family of simple units**:
`odd_graded_realization_sum_at_l` at the sum of the images of the units in `T_c`, whose underlying endomorphism of the
unit is the sum of the units. -/
theorem odd_graded_realization_sum_l (hΛ : Λ.Valid)
    (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    (hc : g.Checks) (hk : g.nv ≤ k) (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) (h1ℓ : 1 ≤ ℓ)
    {a' : ℕ} (hAlpha : ∀ c, AlphabetCL Od (tcUnit (oN (a c))) (Dc c) (Rc c) a')
    (hN : ∀ c, NormalColumns Od (tcUnit (oN (a c))) (Rc c) (Dc c) Zc)
    (hκ : Fintype.card κ ≤ 2 ^ (Fintype.card Od.Γ + 1))
    (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) (Ds b) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum horthι) (cornerEnum ι j) (aD Od (a (cornerEnum ι j)) (Dc (cornerEnum ι j)) b))
    (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) (Rs x) (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum horthι) (cornerEnum ι j) (aR Od (a (cornerEnum ι j)) (Rc (cornerEnum ι j)) x))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) Rs Ds Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg) (hd : oddD0L Λ k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok m Od.Γ))
    (hXz : ∀ y, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (a (cJ y)) (a (cJ y)) (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges.obj (gl Rs Ds l)).bim.ι ≤ c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧ (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)) Rs Ds Gs
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom)).ranges
          (sumFac fac) (oddNSL Λ nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddWL Λ k ℓ a') (oddWoL Λ k ℓ) E₀
          (oddDmSL Λ k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
            (symRange_tcSum horthι) (cJ (e z')) (incl (Corner.dagger (d := naturalDagger Od.Xs)
            (o := oN (a (cJ (e z'))))) ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner
              (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ Λ.word k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree g (cls (a c)))
            (G : ι → (Fin g.nv × g.Pos → ℤ) → Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            ∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xz (e z'))))) :=
  odd_graded_realization_sum_at_l Λ Od F sums hPD a horthι Dc Rc _ Ds Rs Gs Gn hΛ (oSum_tcUnit_hom _) (symRange_tcSum
      horthι) LL
    hc hk hℓ h1ℓ hAlpha hN hκ OD OR hall hG hd hJ cJ Xz hXz hXzl hU hC hkr hcc

end RealizationSum

end SymPlGH.Decision.Loops.Cut

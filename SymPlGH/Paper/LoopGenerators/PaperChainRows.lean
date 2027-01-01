module

public import SymPlGH.Decision.Loops.Cut.OddGradedParts
public import SymPlGH.Paper.LoopGenerators.PaperLengths

/-!
# The grade wires, conjugates, relations and carried wires with the lengths of Theorem 44.4

Step 4 of the proof of Theorem 44.4 at the odd data, with the lengths of `PaperLengths`:

* `exists_loopPaths_paper`: a grading letter whose generating loop has at most `n_arr` arrows is realized by a cut
  path of at most `l_grw` parts (the grade wire);
* `chainRow_wrapL_paper`, `chainRow_conj_le_conjLen`: the conjugate of a part by a grade wire is a chain row of
  length at most `2 l_grw + b`, so at most `l_cj` for a plain wire of chain length at most `2q + 2`;
* `chainRow_ruleL_paper`: the object `u v^∨` of a step of the reduction (at most `2 l_ord` grade letters) is a chain
  row of length at most `l_rel`;
* `chainRow_inputL_paper`: the object `Z v^∨` of a carried wire with a reduced grade word of at most `l_gw` letters
  is a chain row of length at most `l_rel`.

The relation and carried-wire bounds hold for every bound `nder` on the derivations of the two labels, in
particular for the closed formula `derLen` (`chainRow_ruleL_derLen`, `chainRow_inputL_derLen`).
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

universe u v

/-! ### Grade wires -/

section Odd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m)

/-- **The grade wires have at most `l_grw` parts** (Step 4 of the proof of Theorem 44.4): when the generating loops
have at most `n_arr` arrows, each grading letter is realized by a fitting cut path from the simple unit to itself,
with the edge word of its generating loop, at most `n_arr + (n_arr + 1) k` parts, and the two cups. -/
theorem exists_loopPaths_paper
    (LL : LoopLetterFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k)
    {n : ℕ} (gens : List (List g.Letter)) (hgen : ∀ v ∈ gens, v.length ≤ arrowBound k ℓ)
    (hw : ∀ x : Fin n × Bool, LoopGraph.ewL gens x ≠ [] ∧ g.Path (cls a) (cls a) (LoopGraph.ewL gens x)) :
    ∃ Xp : Fin n × Bool → List (Tok m Od.Γ),
      (∀ x, (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a (Xp x)) ∧
      (∀ x, edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab (Xp x) =
        LoopGraph.ewL gens x) ∧
      (∀ x, (Xp x).length ≤ gradeWireLen k ℓ) ∧
      ∀ x, Nonempty ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups a (Xp x)) := by
  have h : ∀ x : Fin n × Bool, ∃ X : List (Tok m Od.Γ),
      (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a X ∧
      edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab X = LoopGraph.ewL gens x ∧
      X.length ≤ gradeWireLen k ℓ ∧
      Nonempty ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).PathCups a X) := by
    intro x
    obtain ⟨X, hX, hXe, hXl, hPc⟩ := LL.loopLetter a (LoopGraph.ewL gens x) (hw x).1 (hw x).2
    refine ⟨X, hX, hXe, hXl.trans ?_, hPc⟩
    have h1 := LoopGraph.length_ewL_le hgen x
    have h2 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.sub_le k 1)
    unfold gradeWireLen
    omega
  choose Xp h1 h2 h3 h4 using h
  exact ⟨Xp, h1, h2, h3, h4⟩

end Odd

/-! ### Conjugates, relations and carried wires -/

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
  (hXl : ∀ j x, (Xp j x).length ≤ gradeWireLen k ℓ)

omit [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (oN (aj j)))] in
include hXl in
theorem length_XkL_le_gradeWireLen (c : Fin N) (x : GLetter (sumΦ fac hne).n) :
    (XkL fac hne Xp c x).length ≤ gradeWireLen k ℓ := by
  unfold XkL
  split_ifs with h
  · exact hXl c _
  · exact Nat.zero_le _

include F sums hXl in
/-- **The conjugate of a part by a grade wire** (Step 4 of the proof of Theorem 44.4): the part of a wrap at a
corner, by the cut path of the letter in its own corner and the part itself elsewhere, is a chain row of length at
most `2 l_grw + b` for a part of chain length at most `b`. -/
theorem chainRow_wrapL_paper (x : GLetter (sumΦ fac hne).n) (c : Fin N)
    {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))} {b : ℕ}
    (hA : ChainRow Od (aj c) A b) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x) ⊗
      (A ⊗ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PbkL fac hne Xp hXp hXp0 c x)))
      (2 * gradeWireLen k ℓ + b) := by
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

include F sums hXl in
/-- **The conjugate of a plain wire by a grade wire has chain length at most `l_cj`** (Step 4 of the proof of
Theorem 44.4): for a part of chain length at most `2q + 2`, the conjugate has chain length at most
`2 l_grw + 2q + 3`. -/
theorem chainRow_conj_le_conjLen (x : GLetter (sumΦ fac hne).n) (c : Fin N) {q : ℕ}
    {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))} {b : ℕ}
    (hA : ChainRow Od (aj c) A b) (hb : b ≤ 2 * q + 2) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x) ⊗
      (A ⊗ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c))) (PbkL fac hne Xp hXp hXp0 c x)))
      (conjLen k ℓ q) :=
  ChainRow.mono Od (aj c) (chainRow_wrapL_paper Od F sums hXl x c hA) (by unfold conjLen; omega)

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
/-- **The object `u v^∨` of a step of the reduction has chain length at most `l_rel`** (Step 4 of the proof of
Theorem 44.4): for strings `u`, `v` with the same exponents at the factors of a corner and at most `2 l_ord` letters
together, the part at the corner is a chain row of length at most `l_rel`, whenever `nder` bounds the derivations of
words of at most `2 l_ord l_grw` arrows. -/
theorem chainRow_ruleL_paper (c : Fin N) (u v : List (GLetter (sumΦ fac hne).n))
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) u t ≡ expoLo (hne c) (lkL fac hne c) v t
      [ZMOD ((fac c).get t : ℤ)])
    (huv : u.length + v.length ≤ 2 * ordLen k ℓ) {nder lgw : ℕ}
    (hder : LoopGraph.Nbound k ℓ (2 * ordLen k ℓ * gradeWireLen k ℓ) ≤ nder) :
    ChainRow Od (aj c) (rprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x)) u ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (relLen k ℓ nder lgw) := by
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
      2 * ordLen k ℓ * gradeWireLen k ℓ := by
    rw [List.length_append, length_dualW]
    have h1 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le_gradeWireLen Od hXl c) u
    have h2 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le_gradeWireLen Od hXl c) v
    have h3 := Nat.mul_le_mul_left (gradeWireLen k ℓ) huv
    rw [Nat.mul_add] at h3
    have h4 : gradeWireLen k ℓ * (2 * ordLen k ℓ) = 2 * ordLen k ℓ * gradeWireLen k ℓ := Nat.mul_comm _ _
    omega
  exact chainRow_prod F sums (Pk := PkL fac hne Xp hXp hXp0 c) (Pbk := PbkL fac hne Xp hXp hXp0 c)
    (Xk := XkL fac hne Xp c) (fun _ => ⟨𝟙 _, isIso_id _⟩) (fun _ => ⟨𝟙 _, isIso_id _⟩)
    (exists_iso_PkL fac hne Xp hXp hXp0 c) (exists_iso_PbkL fac hne Xp hXp hXp0 c) u v
    ((CL_of_derivation Od F sums hM hMb hlen).mono (cutBound_rule_le_relLen le_rfl hder))

include F sums hXl hgenP hadd htriv hsingle hbound hXe in
/-- **The object `Z v^∨` of a carried wire has chain length at most `l_rel`** (Step 4 of the proof of Theorem 44.4):
for a fitting cut path `Z` of at most `2k + 1` parts and a string `v` of at most `l_gw` letters with the exponents of
the normal vector of the label of `Z` at the factors of the corner, the part at the corner is a chain row of length
at most `l_rel`, whenever `nder` bounds the derivations of words of at most `2k + 1 + l_gw l_grw` arrows. -/
theorem chainRow_inputL_paper (c : Fin N) (X : List (Tok m Od.Γ))
    (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj c) (aj c) X)
    (hXl' : X.length ≤ 2 * k + 1) {lgw nder : ℕ} (v : List (GLetter (sumΦ fac hne).n)) (hvl : v.length ≤ lgw)
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) v t ≡
      normal c (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab X) t
        [ZMOD ((fac c).get t : ℤ)])
    (hder : LoopGraph.Nbound k ℓ (2 * k + 1 + lgw * gradeWireLen k ℓ) ≤ nder) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner (aj c) X hX) ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (relLen k ℓ nder lgw) := by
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
      2 * k + 1 + lgw * gradeWireLen k ℓ := by
    rw [List.length_append, length_dualW]
    have h1 := length_flatMap_le (XkL fac hne Xp c) (length_XkL_le_gradeWireLen Od hXl c) v
    have h2 := Nat.mul_le_mul_left (gradeWireLen k ℓ) hvl
    rw [Nat.mul_comm lgw]
    omega
  obtain ⟨e0, he0⟩ := S.exists_iso_inCorner (aj c) X hX
  rw [← he] at hM hMb
  exact chainRow_prodInput F sums (Pbk := PbkL fac hne Xp hXp hXp0 c) (Xk := XkL fac hne Xp c)
    (fun _ => ⟨𝟙 _, isIso_id _⟩) (exists_iso_PbkL fac hne Xp hXp hXp0 c) _ e0 he0 _
    ((CL_of_derivation Od F sums hM hMb hlen).mono (cutBound_input_le_relLen le_rfl hder))

include F sums hXl hgenP hadd htriv hsingle hbound hXe in
/-- **The object `u v^∨` of a step has chain length at most `l_rel` with the closed formula `derLen` for `n_der`.** -/
theorem chainRow_ruleL_derLen (c : Fin N) (u v : List (GLetter (sumΦ fac hne).n))
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) u t ≡ expoLo (hne c) (lkL fac hne c) v t
      [ZMOD ((fac c).get t : ℤ)])
    (huv : u.length + v.length ≤ 2 * ordLen k ℓ) (lgw : ℕ) :
    ChainRow Od (aj c) (rprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PkL fac hne Xp hXp hXp0 c x)) u ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (relLen k ℓ (derLen k ℓ lgw) lgw) :=
  chainRow_ruleL_paper Od F sums hXl hgenP hadd htriv hsingle hbound hXe c u v hexp huv
    (Nbound_le_derLen_rule le_rfl)

include F sums hXl hgenP hadd htriv hsingle hbound hXe in
/-- **The object `Z v^∨` of a carried wire has chain length at most `l_rel` with the closed formula `derLen` for
`n_der`.** -/
theorem chainRow_inputL_derLen (c : Fin N) (X : List (Tok m Od.Γ))
    (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom (aj c) (aj c) X)
    (hXl' : X.length ≤ 2 * k + 1) {lgw : ℕ} (v : List (GLetter (sumΦ fac hne).n)) (hvl : v.length ≤ lgw)
    (hexp : ∀ t, expoLo (hne c) (lkL fac hne c) v t ≡
      normal c (edgeStr (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).lab X) t
        [ZMOD ((fac c).get t : ℤ)]) :
    ChainRow Od (aj c) (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).inCorner (aj c) X hX) ⊗
      lprodL (fun x => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN (aj c)))
        (PbkL fac hne Xp hXp hXp0 c x)) v) (relLen k ℓ (derLen k ℓ lgw) lgw) :=
  chainRow_inputL_paper Od F sums hXl hgenP hadd htriv hsingle hbound hXe c X hX hXl' v hvl hexp
    (Nbound_le_derLen_input le_rfl)

end Rows

end SymPlGH.Decision.Loops.Cut

module

public import SymPlGH.Paper.Section44BlockColumnJ
public import SymPlGH.Paper.Section44SummedBlocks
public import SymPlGH.Decision.Spaces.Pair.CornerSumAlphabet

/-!
# The comparisons of the sum of the corners (Theorem 44.4, Step 2; rows 16 and (VB3))

For each product `R_i R_l` of two remainders the reduction `A ++ B ⟶ Z_{zs} P_T` is chosen once
in the uncut category (Section44CommonReduction), so every corner has a column of `2^{|zs|}`
comparisons with the same targets (`exists_blockColumnJO`). Summing the comparisons of the
corners at each common target (`summedBlock`) gives an isometric decomposition of the products
of two remainders of the sum (`exists_summedDecomp`): at most `2^{|Γ|}` comparisons for each
product, each into a standard string of at most `|Γ| + 2` exchangeable wires.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The target and the word of a block. -/
def blockKey {C : Type*} [Category C] [MonoidalCategory C] {κ Λ : Type} {R : κ → C} {D : Λ → C} {A : C}
    (x : Block R D A) : Option κ × Word Λ := (x.1, x.2.1)

theorem list_sum_map_eq_fin_sum {M : Type*} [AddCommMonoid M] {α : Type*} (L : List α) (ψ : α → M) {m : ℕ}
    (h : L.length = m) : (L.map ψ).sum = ∑ t : Fin m, ψ (L[t.1]'(h ▸ t.2)) := by
  subst h
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

theorem map_blockKey_cornerDecomp (hsep : CornerSep o) (κ : ι) {κ' Λ : Type}
    {R : κ' → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o κ))} (E : Decompositions κ' Λ R D) (i : Option κ')
    (l : κ') : ((cornerDecomp hsep κ E).blocks i l).map blockKey = (E.blocks i l).map blockKey := by
  change (((E.blocks i l).map (flatBlock (o κ) R D i l)).map _).map blockKey = _
  simp only [List.map_map]
  rfl

section Summed

variable (hsep : CornerSep o) (sums : HasOrthSums d) {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → TargetRanges d)

/-- The target remainder and the word of a comparison block at a tag of the central column. -/
def tagF (T : List Γ) (εi εl : Bool) (s : Word Bool × Bool) : (Finset Γ × Bool) × Word Bool :=
  ((T.toFinset, (lTagJ εi (lTagJ εl s)).2), (lTagJ εi (lTagJ εl s)).1)

theorem blockTagJ_eq (T : List Γ) (εi εl : Bool) (s : Word Bool × Bool) :
    blockTagJ T εi εl s = (some (tagF T εi εl s).1, (tagF T εi εl s).2) := rfl

/-- **The comparisons of the sum of the corners** (Theorem 44.4, Step 2): an isometric decomposition of
the products of two remainders of the sum into remainders followed by words in the letters of the sum,
with at most `2^{|Γ|}` comparisons for each product, on words of at most `|Γ| + 2` letters. -/
theorem exists_summedDecomp (hZ : ∀ κ l, lact (unitK d (o κ)) (Zl l) = ract (unitK d (o κ)) (Zl l))
    (hPD : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt),
      E.Isometric (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) ∧
      (∀ i l, (E.blocks i l).length ≤ 2 ^ Fintype.card Γ) ∧
      (∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
      ∀ i l, ∃ k₁ k₂ : Option (Finset Γ × Bool), ∀ x ∈ E.blocks i l, x.1 = k₁ ∨ x.1 = k₂ := by
  classical
  -- one reduction for each product, and the columns of the corners at it
  have H : ∀ (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool), ∃ zs T : List Γ,
      zs.length ≤ Fintype.card Γ ∧ ∀ κ, ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
        rem ((U κ).remObjO lt (corner_has_orth_sums sums) Pc) i ⊗ (U κ).remObjO lt (corner_has_orth_sums sums) Pc l ⟶
          rem ((U κ).remObjO lt (corner_has_orth_sums sums) Pc) q.1 ⊗
            real ((U κ).letter lt (corner_has_orth_sums sums)) q.2),
        IsoColumn (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) c ∧
          c.map Sigma.fst = (tagsJ zs.length).map (blockTagJ T (PairSetup.remWord i).1 l.2) := by
    intro i l
    obtain ⟨zs, T, hT, hzs, hall⟩ := exists_commonReductionO lt Pc hPD (PairSetup.remWord i).2 (l.1.sort (· ≤ ·))
      (Finset.sortedLT_sort l.1).pairwise
    refine ⟨zs, T, hzs.trans (PairSetup.length_remWord_le i), fun κ => ?_⟩
    obtain ⟨g, hg⟩ := hall (o κ) (U κ) (hZ κ)
    exact (U κ).exists_blockColumnJO lt (corner_has_orth_sums sums) Pc i l hT g hg
  choose zs T hzs c hcI hcF using H
  -- the decompositions of the corners, flattened into the sum
  let E : ∀ κ, Decompositions (Finset Γ × Bool) Bool ((U κ).remObjO lt (corner_has_orth_sums sums) Pc)
      ((U κ).letter lt (corner_has_orth_sums sums)) := fun κ =>
    ⟨fun i l => (c i l κ).map fun x => ⟨x.1.1, x.1.2, x.2⟩⟩
  have hEi : ∀ κ, (E κ).Isometric (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) := by
    intro κ i l
    unfold IsIsometryList
    change (((c i l κ).map fun x => (⟨x.1.1, x.1.2, x.2⟩ : Block _ _ _)).map fun p => p.2.2 ≫ _).sum = _
    rw [List.map_map]
    exact hcI i l κ
  let Ef : ∀ j : Fin (Fintype.card ι), Decompositions (Finset Γ × Bool) Bool
      (fun x => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).remObjO lt (corner_has_orth_sums sums) Pc x))
      (fun b => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).letter lt (corner_has_orth_sums sums) b)) :=
    fun j => cornerDecomp hsep (cornerEnum ι j) (E (cornerEnum ι j))
  have hEfi : ∀ j, (Ef j).Isometric (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) := fun j =>
    cornerDecomp_isometric hsep (cornerEnum ι j) (hEi _)
  have hEfk : ∀ j i l, ((Ef j).blocks i l).map blockKey =
      (tagsJ (zs i l).length).map (blockTagJ (T i l) (PairSetup.remWord i).1 l.2) := by
    intro j i l
    rw [map_blockKey_cornerDecomp]
    change ((c i l (cornerEnum ι j)).map fun x => (⟨x.1.1, x.1.2, x.2⟩ : Block _ _ _)).map blockKey = _
    rw [List.map_map, ← hcF i l (cornerEnum ι j)]
    rfl
  have hlen : ∀ j i l, ((Ef j).blocks i l).length = (tagsJ (zs i l).length).length := by
    intro j i l
    have := congrArg List.length (hEfk j i l)
    simpa using this
  have hkey : ∀ j i l (t : Fin (tagsJ (zs i l).length).length),
      blockKey (((Ef j).blocks i l)[t.1]'(by rw [hlen j i l]; exact t.2)) =
        (some (tagF (T i l) (PairSetup.remWord i).1 l.2 ((tagsJ (zs i l).length)[t.1])).1,
          (tagF (T i l) (PairSetup.remWord i).1 l.2 ((tagsJ (zs i l).length)[t.1])).2) := by
    intro j i l t
    have h := List.getElem_of_eq (hEfk j i l) (by rw [List.length_map, hlen j i l]; exact t.2)
    simpa [List.getElem_map, blockTagJ_eq] using h
  -- the summed comparisons at the common targets
  let tg : ∀ i l, Fin (tagsJ (zs i l).length).length → (Finset Γ × Bool) × Word Bool := fun i l t =>
    tagF (T i l) (PairSetup.remWord i).1 l.2 ((tagsJ (zs i l).length)[t.1])
  let F : ∀ i l (t : Fin (tagsJ (zs i l).length).length) (j : Fin (Fintype.card ι)),
      rem (fun x => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).remObjO lt (corner_has_orth_sums sums) Pc x)) i ⊗
        flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).remObjO lt (corner_has_orth_sums sums) Pc l) ⟶
      flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).remObjO lt (corner_has_orth_sums sums) Pc (tg i l t).1) ⊗
        real (fun b => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).letter lt (corner_has_orth_sums sums) b))
          (tg i l t).2 := fun i l t j =>
    (((Ef j).blocks i l)[t.1]'(by rw [hlen j i l]; exact t.2)).2.2 ≫
      eqToHom (by
        have h := hkey j i l t
        simp only [blockKey, Prod.mk.injEq] at h
        exact congrArg₂ (normal _ _) h.1 h.2)
  have hF : ∀ i l j, ∑ t, F i l t j ≫ (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint (F i l t j) =
      𝟙 _ := by
    intro i l j
    have h1 := hEfi j i l
    unfold IsIsometryList at h1
    rw [list_sum_map_eq_fin_sum _ _ (hlen j i l)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [F, (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint_comp, adjoint_eqToHom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hzero : ∀ j k : Fin (Fintype.card ι), j ≠ k → ∀ (x y : Finset Γ × Bool),
      𝟙 (flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).remObjO lt (corner_has_orth_sums sums) Pc x) ⊗
        flatS o hsep (cornerEnum ι k) ((U (cornerEnum ι k)).remObjO lt (corner_has_orth_sums sums) Pc y)) = 0 :=
    fun _ _ hjk _ _ => flatS_tensor_zero hsep (cornerEnum_ne hjk) _ _
  refine ⟨⟨fun i l => List.ofFn fun t => ⟨some (tg i l t).1, (tg i l t).2,
      summedBlock (sumRemDecomp hsep sums U lt Pc) (sumLetterDecomp hsep sums U lt) i l (tg i l t).1 (tg i l t).2
        (F i l t)⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro i l
    unfold IsIsometryList
    rw [List.map_ofFn, List.sum_ofFn]
    exact summedBlocks_isometric (sumRemDecomp hsep sums U lt Pc) (sumLetterDecomp hsep sums U lt) hzero i l
      (tg i l) (F i l) (hF i l)
  · intro i l
    change (List.ofFn _).length ≤ _
    rw [List.length_ofFn, length_tagsJ]
    exact Nat.pow_le_pow_right (by norm_num) (hzs i l)
  · intro i l x hx
    change x ∈ List.ofFn _ at hx
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
    have h := wlen_blockTagJ_le (T i l) (PairSetup.remWord i).1 l.2 (List.getElem_mem t.2)
    have := hzs i l
    change wlen (tg i l t).2 ≤ _
    exact h.trans (by omega)
  · intro i l
    refine ⟨some ((T i l).toFinset, false), some ((T i l).toFinset, true), fun x hx => ?_⟩
    change x ∈ List.ofFn _ at hx
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
    change some (tg i l t).1 = _ ∨ some (tg i l t).1 = _
    simp only [tg, tagF]
    cases (lTagJ (PairSetup.remWord i).1 (lTagJ l.2 ((tagsJ (zs i l).length)[t.1]))).2
    · exact Or.inl rfl
    · exact Or.inr rfl

end Summed

end SymPlGH.Decision.Spaces.Pair

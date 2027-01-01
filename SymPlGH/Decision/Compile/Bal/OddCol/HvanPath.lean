module

public import SymPlGH.Decision.Compile.Bal.OddCol.CutProd
public import SymPlGH.Decision.Compile.Bal.OddCol.HvanNat
public import SymPlGH.Decision.Loops.Cut.ActualGrade
public import SymPlGH.Decision.Compile.Bal.OddCol.HvanStr

/-!
# A nonzero map between products of cut letters forces a relator count

See Section 44.

The cut letters of the odd column are read in the ranges of the natural category through unitary isomorphisms with
the identity ranges of their objects (`Lam`, `ψ`), and products of identity ranges are identity ranges of products
(`μ`). A nonzero map between the products `P(X)`, `P(Y)` of the cut letters along two words is then a nonzero map of
identity ranges (`prodNatIso`), hence a nonzero map of the products of the objects of the cut letters (`natUnitArrow`,
`natUnitArrow_ne_zero`), and by their isometric embeddings in the concatenated cut paths (`prodIsom`) a nonzero map
between these cut paths. When every cut letter is nonzero both paths fit from the chosen unit of the left end to
itself, their nonzero cut letters have that chosen unit at their left ends (`org_clEnds_of_nz`), and bending gives the
count of the label of `Y Xᵛ` in the lattice of the relator rows at a spanning tree of the class of that unit
(`inL_of_natMap`), at a cutoff bounding the two cut paths, `max 1 n` cut letters of at most `2m − 1` occurrences each
for a word of `n` letters (`length_cutLsI`). The grades of the cut letters read from their counts then have equal sums
along the two words modulo the orders (`sum_gr_modEq_of_natMap`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Spaces.Graded
open SymPlGH.Decision.Compile.Bal.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The cut letters along a word -/

section Along

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A word of `n` letters with `n - 1` inner indices has `max 1 n` cut letters**, the empty word one empty path. -/
theorem length_cutLsI {κo Λo : Type} {Ro : κo → C} {Do : Λo → C} (br : Bridges d Ro Do) :
    ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I), p.length = w.length - 1 →
      (GradRd.cutLsI br w i k p).length = max 1 w.length
  | [], _, _, _, _ => rfl
  | [_], _, _, _, _ => rfl
  | _ :: _ :: _, _, _, [], hp => absurd hp (by simp)
  | x :: x' :: w, i, k, j :: p, hp => by
    show (GradRd.cutLsI br (x' :: w) j k p).length + 1 = _
    rw [length_cutLsI br (x' :: w) j k p (by simpa using hp)]
    simp

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d) (τ : d.toComplexDagger.RowState (𝟙_ C))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (hfix : ∀ a, org (org a) = org a)

/-- **The nonzero cut letters along a word have the chosen unit of its left end** at their left ends. -/
theorem org_clEnds_of_nz (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b) :
    ∀ (w : List (Bool ⊕ Empty)) (i k : Fin Us.m) (p : List (Fin Us.m)),
      (∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p, NZc L Us τ org horg hfix t) →
      ∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p, org (clEnds L Us τ org horg hfix t).1 = org i
  | [], i, k, _, _, t, ht => by
    obtain rfl : t = .inr (i, k) := List.mem_singleton.1 ht
    rfl
  | [x], i, k, _, _, t, ht => by
    obtain rfl : t = .inl (x, i, k) := List.mem_singleton.1 ht
    rfl
  | x :: _ :: _, i, k, [], _, t, ht => by
    obtain rfl : t = .inl (x, i, k) := List.mem_singleton.1 ht
    rfl
  | x :: x' :: w, i, k, l :: p, h, t, ht => by
    have hx : NZc L Us τ org horg hfix (.inl (x, i, l)) := h _ List.mem_cons_self
    obtain ⟨-, -, hl⟩ := toksOf_fits L Us τ org horg hfix hcomp (.inl (x, i, l)) hx
    have hl' : org l = org i := hl
    rcases List.mem_cons.1 ht with rfl | ht
    · rfl
    · rw [org_clEnds_of_nz hcomp (x' :: w) l k p (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) t ht, hl']

end Along

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)

/-! ### Maps of identity ranges -/

/-- **The arrow of a map of identity ranges** of the natural category. -/
def natUnitArrow {Y Y' : TargetRanges (naturalDagger Od.Xs)} (g : natUnit Od Y ⟶ natUnit Od Y') : Y ⟶ Y' :=
  g.hom.f.hom

/-- The natural map of the arrow of a map between natural units is that map. -/
theorem natUnitMap_natUnitArrow {Y Y' : TargetRanges (naturalDagger Od.Xs)} (g : natUnit Od Y ⟶ natUnit Od Y') :
    natUnitMap Od (natUnitArrow Od g) = g :=
  natRanges_hom_ext Od rfl

/-- **A nonzero map of identity ranges has a nonzero arrow.** -/
theorem natUnitArrow_ne_zero {Y Y' : TargetRanges (naturalDagger Od.Xs)} {g : natUnit Od Y ⟶ natUnit Od Y'}
    (hg : g ≠ 0) : natUnitArrow Od g ≠ 0 := by
  intro h
  apply hg
  have e := natUnitMap_natUnitArrow Od g
  rw [h] at e
  exact e.symm.trans (natUnitMap_zero Od)

/-! ### The products of the cut letters -/

section Prod

variable {hL hR : ℕ} (L : LetterData (naturalDagger Od.Xs) hL hR) (Us : UnitSplit (naturalDagger Od.Xs))
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (hfix : ∀ a, org (org a) = org a)
  (Lam : Cut.CL (cutBr L Us τ org horg hfix) → natRanges Od)
  (ψ : ∀ t, Lam t ≅ natUnit Od (Cut.Lc (cutBr L Us τ org horg hfix) t))
  (μ : ∀ Y Y' : TargetRanges (naturalDagger Od.Xs), natUnit Od Y ⊗ natUnit Od Y' ≅ natUnit Od (Y ⊗ Y'))

/-- **The product of the cut letters along a word, read in the ranges of the natural category, is the identity range of
the product of their objects.** -/
def prodNatIso : ∀ (w : List (Bool ⊕ Empty)) (i k : Fin Us.m) (p : List (Fin Us.m)),
    real Lam (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p) ≅
      natUnit Od (real (Cut.Lc (cutBr L Us τ org horg hfix)) (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p))
  | [], i, k, _ => ψ (.inr (i, k))
  | [x], i, k, _ => ψ (.inl (x, i, k))
  | x :: _ :: _, i, k, [] => ψ (.inl (x, i, k))
  | x :: x' :: w, i, k, j :: p => tensorIso (ψ (.inl (x, i, j))) (prodNatIso (x' :: w) j k p) ≪≫ μ _ _

include ψ μ in
/-- **A nonzero map between the products of the cut letters along two words is a nonzero map between the products of
their objects.** -/
theorem exists_prodMap {w w' : List (Bool ⊕ Empty)} {i k : Fin Us.m} {p q : List (Fin Us.m)}
    {f : real Lam (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p) ⟶
      real Lam (GradRd.PwI (cutBr L Us τ org horg hfix) w' i k q)} (hf : f ≠ 0) :
    ∃ g : real (Cut.Lc (cutBr L Us τ org horg hfix)) (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p) ⟶
      real (Cut.Lc (cutBr L Us τ org horg hfix)) (GradRd.PwI (cutBr L Us τ org horg hfix) w' i k q), g ≠ 0 := by
  refine ⟨natUnitArrow Od ((prodNatIso Od L Us τ org horg hfix Lam ψ μ w i k p).inv ≫ f ≫
    (prodNatIso Od L Us τ org horg hfix Lam ψ μ w' i k q).hom), natUnitArrow_ne_zero Od fun h => hf ?_⟩
  have e : f = (prodNatIso Od L Us τ org horg hfix Lam ψ μ w i k p).hom ≫
      ((prodNatIso Od L Us τ org horg hfix Lam ψ μ w i k p).inv ≫ f ≫
        (prodNatIso Od L Us τ org horg hfix Lam ψ μ w' i k q).hom) ≫
      (prodNatIso Od L Us τ org horg hfix Lam ψ μ w' i k q).inv := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [e, h, Limits.zero_comp, Limits.comp_zero]

/-- **A nonzero map between the products of the objects of the cut letters is a nonzero map between the concatenated
cut paths** (`prodIsom`). -/
theorem exists_pathMap {w w' : List (Bool ⊕ Empty)} {i k : Fin Us.m} {p q : List (Fin Us.m)}
    {g : real (Cut.Lc (cutBr L Us τ org horg hfix)) (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p) ⟶
      real (Cut.Lc (cutBr L Us τ org horg hfix)) (GradRd.PwI (cutBr L Us τ org horg hfix) w' i k q)} (hg : g ≠ 0) :
    ∃ g' : (L.joinSetting Us).path (toksAlong L Us τ org horg hfix w i k p) ⟶
      (L.joinSetting Us).path (toksAlong L Us τ org horg hfix w' i k q), g' ≠ 0 := by
  obtain ⟨j₁, h₁⟩ := prodIsom L Us τ org horg hfix w i k p
  obtain ⟨j₂, h₂⟩ := prodIsom L Us τ org horg hfix w' i k q
  refine ⟨(DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint j₁ ≫ g ≫ j₂, fun h => hg ?_⟩
  have e : g = j₁ ≫ ((DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint j₁ ≫ g ≫ j₂) ≫
      (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint j₂ := by
    have h₁' : j₁ ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint j₁ = 𝟙 _ := h₁
    have h₂' : j₂ ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint j₂ = 𝟙 _ := h₂
    simp only [Category.assoc, h₂', Category.comp_id, reassoc_of% h₁']
  rw [e, h, Limits.zero_comp, Limits.comp_zero]

include ψ μ in
/-- **A nonzero map between the products of nonzero cut letters along two words forces the count of the label of
`Y Xᵛ` into the lattice of the relator rows** (Section 44 and Theorem 44.3): the two concatenated cut paths `X`, `Y`
fit from the chosen unit `a` of the left end to itself, and bending a nonzero map `X → Y` gives a realized loop at
`a` of length at most `ℓ`. -/
theorem inL_of_natMap (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b)
    {w w' : List (Bool ⊕ Empty)} {i k : Fin Us.m} {p q : List (Fin Us.m)}
    {f : real Lam (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p) ⟶
      real Lam (GradRd.PwI (cutBr L Us τ org horg hfix) w' i k q)} (hf : f ≠ 0)
    (hX : ∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p, NZc L Us τ org horg hfix t)
    (hY : ∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w' i k q, NZc L Us τ org horg hfix t)
    (ℓ : ℕ) {a : Fin Us.m} (ha : a = org i) (T : LoopGraph.SpanTree (L.graph Us ℓ) (L.cls Us a))
    (hl : (toksAlong L Us τ org horg hfix w i k p).length + (toksAlong L Us τ org horg hfix w' i k q).length ≤ ℓ) :
    T.InL (T.cnt (edgeStr (L.setting Us ℓ).lab
      (toksAlong L Us τ org horg hfix w' i k q ++ dualW Tok.dual (toksAlong L Us τ org horg hfix w i k p)))) := by
  obtain ⟨g, hg⟩ := exists_prodMap Od L Us τ org horg hfix Lam ψ μ hf
  obtain ⟨g', hg'⟩ := exists_pathMap Od L Us τ org horg hfix hg
  obtain ⟨fX, nX, -⟩ := toksAlong_fits L Us τ org horg hfix hcomp hX
  obtain ⟨fY, nY, -⟩ := toksAlong_fits L Us τ org horg hfix hcomp hY
  have sX := L.fits_of_join Us τ (L.rels Us ℓ) _ fX nX
  have sY := L.fits_of_join Us τ (L.rels Us ℓ) _ fY nY
  subst ha
  refine L.inL_cnt_of_ne_zero Us ℓ T sX sY hl
    (f := eqToHom (L.path_settingR Us (L.rels Us ℓ) _) ≫ g' ≫ eqToHom (L.path_settingR Us (L.rels Us ℓ) _).symm)
    fun h => hg' ?_
  exact eq_zero_of_eqToHom_conj _ _ h

include ψ μ in
/-- **Along two words with a nonzero map between the products of their nonzero cut letters, the grades of the cut
letters have equal sums** modulo the orders (Section 44 and Theorem 44.3): the grades are read from the counts of
the cut paths at a spanning tree of the class of the chosen unit of the left end, by a map vanishing on the row lattice
and additive modulo the orders, at a cutoff `ℓ` bounding the lengths of the two concatenated cut paths. -/
theorem sum_gr_modEq_of_natMap (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b)
    {w w' : List (Bool ⊕ Empty)} {i k : Fin Us.m} {p q : List (Fin Us.m)}
    {f : real Lam (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p) ⟶
      real Lam (GradRd.PwI (cutBr L Us τ org horg hfix) w' i k q)} (hf : f ≠ 0)
    (hX : ∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p, NZc L Us τ org horg hfix t)
    (hY : ∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w' i k q, NZc L Us τ org horg hfix t)
    (hp : p.length = w.length - 1) (hq : q.length = w'.length - 1)
    (ℓ : ℕ) (hl : (max 1 w.length + max 1 w'.length) * (2 * Us.m - 1) ≤ ℓ)
    {a : Fin Us.m} (ha : a = org i) (T : LoopGraph.SpanTree (L.graph Us ℓ) (L.cls Us a))
    {n : ℕ} (ord : Fin n → ℕ) (Gr : (Fin (L.graph Us ℓ).nv × (L.graph Us ℓ).Pos → ℤ) → Fin n → ℤ)
    (hGr0 : ∀ v, T.InL v → ∀ i, Gr v i % (ord i : ℤ) = 0)
    (hGradd : ∀ v v' i, (Gr (fun x => v x + v' x) i - (Gr v i + Gr v' i)) % (ord i : ℤ) = 0) (j : Fin n) :
    ((GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p).map fun t =>
        Gr (T.cnt (edgeStr (L.setting Us ℓ).lab (toksOf L Us τ org horg hfix t))) j).sum ≡
      ((GradRd.cutLsI (cutBr L Us τ org horg hfix) w' i k q).map fun t =>
        Gr (T.cnt (edgeStr (L.setting Us ℓ).lab (toksOf L Us τ org horg hfix t))) j).sum [ZMOD (ord j : ℤ)] := by
  have hl' : (toksAlong L Us τ org horg hfix w i k p).length +
      (toksAlong L Us τ org horg hfix w' i k q).length ≤ ℓ := by
    obtain ⟨-, -, l1⟩ := toksAlong_fits L Us τ org horg hfix hcomp hX
    obtain ⟨-, -, l2⟩ := toksAlong_fits L Us τ org horg hfix hcomp hY
    rw [length_cutLsI (cutBr L Us τ org horg hfix) w i k p hp] at l1
    rw [length_cutLsI (cutBr L Us τ org horg hfix) w' i k q hq] at l2
    exact (Nat.add_le_add l1 l2).trans ((Nat.add_mul _ _ _).symm.le.trans hl)
  have hI := inL_of_natMap Od L Us τ org horg hfix Lam ψ μ hcomp hf hX hY ℓ ha T hl'
  have e2 : edgeStr (L.setting Us ℓ).lab
      (toksAlong L Us τ org horg hfix w' i k q ++ dualW Tok.dual (toksAlong L Us τ org horg hfix w i k p)) =
      (GradRd.cutLsI (cutBr L Us τ org horg hfix) w' i k q).flatMap
          (fun t => edgeStr (L.setting Us ℓ).lab (toksOf L Us τ org horg hfix t)) ++
        (L.graph Us ℓ).inv ((GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p).flatMap
          (fun t => edgeStr (L.setting Us ℓ).lab (toksOf L Us τ org horg hfix t))) := by
    rw [ChainLengths.edgeStr_append, CutSetting.edgeStr_dualW]
    simp only [toksAlong, edgeStr_flatMap]
  rw [e2] at hI
  exact sum_gr_modEq T ord Gr hGr0 hGradd _ hI j

end Prod

end SymPlGH.Decision.Compile.Bal.OddCol

module

public import SymPlGH.Paper.OddMomentStableGives
public import SymPlGH.Paper.OddMomentSharp.C.StableIndex

/-!
# Lemma 43.7 at an arbitrary stable interval, with the listed maps of the text

Lemma 43.7 takes a stable interval `[l, l']`, `l' = 2 (G(l) + l)`, for a length function `G` with (43.Gmin), and on
it the further tensors and the listed maps described before the lemma:

* the further tensors are a basis of the vectors on each string of exchangeable wires of length at most `l`; the
  symmetry they generate with the cups is `stSpaces l`;
* the listed maps `b_α : R_i B_α → R_i'` have strings `B_α` of length at most `l`, and the maps
  `v_α : B_α → R̄_i R_i'` to which they are bent by the cup of `R_i` satisfy `∑ v_α v_α^* = Π_(i,i')`, the
  projection onto the span of the ranges of the maps from strings of length at most `l` into `R̄_i R_i'`
  (`IsRangeProjection`).

Stability is `Q_l = Q_l'` and `E_l = E_l'`. Here `Q_l` is the sum over the pairs of remainders of the dimensions of
the spans of the ranges of the maps from strings of length at most `l` into `R̄_i R_i'`, read through faithful
matrix representations `Rp` of the endomorphisms of `R̄_i R_i'` (`rangeQ`); `E_l` is the symmetry `stSpaces l`.

`stable_gives` proves the lemma from these hypotheses alone: the factorization of the maps through the listed maps,
which `passing_of_stable_of_Gmin` takes as its hypothesis `hfac`, is proved here from `Q_l = Q_l'` and
`∑ v_α v_α^* = Π` (`hfac_of_rangeProjection`). `stable_gives_of_spans` is the same lemma with `Q_l = Q_l'` read as
the equality of the spans of the maps through strings of length at most `l` and `l'`, the form in which
Lemma 43.8 (`exists_stable_interval_paper`) gives the stable interval.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile SymPlGH.Decision.Bounded
open SymPlGH.Paper.OddMomentSharp

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

/-- **The projection onto the span of the ranges** of the maps from strings of length at most `l` into `X`: a
self-adjoint idempotent of `X` among the maps through such strings that fixes every such map. -/
structure IsRangeProjection (d : MonoidalDagger C) (D : Bool → C) (X : C) (l : ℕ) (Pr : X ⟶ X) : Prop where
  adjoint_eq : d.adjoint Pr = Pr
  idem : Pr ≫ Pr = Pr
  mem : Pr ∈ throughSpan (real D) (fun w => wlen w ≤ l) X
  fix : ∀ (w : Word Bool), wlen w ≤ l → ∀ g : real D w ⟶ X, g ≫ Pr = g

/-- The maps through strings of length at most `l` are fixed by the projection onto the span of the ranges. -/
theorem comp_rangeProjection {X : C} {l : ℕ} {Pr : X ⟶ X} (hPr : IsRangeProjection d D X l Pr) {k : X ⟶ X}
    (hk : k ∈ throughSpan (real D) (fun w => wlen w ≤ l) X) : k ≫ Pr = k := by
  change k ∈ Submodule.span ℂ (throughSet (fun w : {w : Word Bool // wlen w ≤ l} => real D w.1) X) at hk
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨w, h, g, rfl⟩ := hk
    rw [Category.assoc, hPr.fix w.1 w.2 g]
  | zero => simp
  | add x y _ _ hx hy => rw [Preadditive.add_comp, hx, hy]
  | smul c x _ hx => rw [Linear.smul_comp, hx]

/-- **A map whose square lies in the span through short strings is fixed by the projection** (the range of a map
lies in the span of the ranges when its square does). -/
theorem comp_rangeProjection_of_sq (rows : ∀ X : C, d.toComplexDagger.RowState X) {X : C} {l : ℕ} {Pr : X ⟶ X}
    (hPr : IsRangeProjection d D X l Pr) {W : C} (x : W ⟶ X)
    (hx : d.adjoint x ≫ x ∈ throughSpan (real D) (fun w => wlen w ≤ l) X) : x ≫ Pr = x := by
  set k := d.adjoint x ≫ x
  have hk : k ≫ Pr = k := comp_rangeProjection hPr hx
  have hk' : Pr ≫ k = k := by
    have h1 : d.adjoint k = k := by simp only [k, d.adjoint_comp, d.adjoint_adjoint]
    have := congrArg d.adjoint hk
    rwa [d.adjoint_comp, hPr.adjoint_eq, h1] at this
  set y := x - x ≫ Pr
  have hy : d.adjoint y = d.adjoint x - Pr ≫ d.adjoint x := by
    simp only [y, map_sub, d.adjoint_comp, hPr.adjoint_eq]
  have h0 : d.adjoint y ≫ x = 0 := by
    rw [hy, Preadditive.sub_comp, Category.assoc]
    change k - Pr ≫ k = 0
    rw [hk', sub_self]
  have hyy : d.adjoint y ≫ y = 0 := by
    change d.adjoint y ≫ (x - x ≫ Pr) = 0
    rw [Preadditive.comp_sub, ← Category.assoc, h0, Limits.zero_comp, sub_zero]
  have hz : d.adjoint y = 0 := by
    refine (rows X).faithful W (d.adjoint y) ?_
    rw [d.adjoint_adjoint, hyy, map_zero]
  have : y = 0 := by
    have := congrArg d.adjoint hz
    rwa [d.adjoint_adjoint, map_zero] at this
  exact (sub_eq_zero.1 this).symm

/-- **The listed maps of a stable interval factor every map between standard strings of bounded length**
(the step `Q_l = Q_l'` of the proof of Lemma 43.7): if the spans through strings of length at most `L` and `l`
agree, the bends `v_α` of the listed maps satisfy `∑ v_α v_α^* = Π`, and a symmetry contains all maps between
strings of exchangeable wires of total length at most `L + l`, then its space `H` contains every map
`R_i U → R_j V` with `|U| + |V| ≤ L`. -/
theorem hfac_of_rangeProjection [Fintype κ] (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Bool → Word Bool)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (hdw : ∀ V, wlen (dw V) = wlen V)
    {l L : ℕ}
    (hJ : ∀ i j : Option κ, throughSpan (real D) (fun w => wlen w ≤ L) (dR i ⊗ rem R j) ≤
      throughSpan (real D) (fun w => wlen w ≤ l) (dR i ⊗ rem R j))
    (bs : RemainderMaps κ Bool R D) [∀ i j, Fintype (bs.idx i j)]
    (hbw : ∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ l)
    (v : ∀ {i j : Option κ} (x : bs.idx i j), real D (bs.word x) ⟶ dR i ⊗ rem R j)
    (hv : ∀ {i j : Option κ} (x : bs.idx i j), bs.map x =
      letI := pairR i
      (tensorLeftHomEquiv (real D (bs.word x)) (dR i) (rem R i) (rem R j)).symm (v x))
    (Pr : ∀ i j : Option κ, dR i ⊗ rem R j ⟶ dR i ⊗ rem R j)
    (hPr : ∀ i j, IsRangeProjection d D (dR i ⊗ rem R j) l (Pr i j))
    (hsum : ∀ i j, ∑ x : bs.idx i j, d.adjoint (v x) ≫ v x = Pr i j) :
    ∀ 𝒮 : SymmetricSpaces D d, (∀ U' V' : Word Bool, wlen U' + wlen V' ≤ L + l → 𝒮.S U' V' = ⊤) →
      ∀ i U j V, wlen U + wlen V ≤ L → H 𝒮 bs i U j V = ⊤ := by
  classical
  intro 𝒮 h𝒮 i U j V hUV
  refine eq_top_iff.mpr fun f _ => ?_
  let _ := pairR i
  let _ := pairW V
  set f₁ := (tensorRightHomEquiv (rem R i ⊗ real D U) (real D (dw V)) (real D V) (rem R j)).symm f
  set f₂ : rem R i ⊗ real D (.tensor U (dw V)) ⟶ rem R j := (α_ _ _ _).inv ≫ f₁
  set f₃ := tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i) (rem R j) f₂
  have hw : wlen (Word.tensor U (dw V)) ≤ L := by simp only [wlen, hdw]; exact hUV
  have hsq : d.adjoint f₃ ≫ f₃ ∈ throughSpan (real D) (fun w => wlen w ≤ l) (dR i ⊗ rem R j) :=
    hJ i j (Submodule.subset_span ⟨⟨_, hw⟩, d.adjoint f₃, f₃, rfl⟩)
  have hfix : f₃ = ∑ x : bs.idx i j, (f₃ ≫ d.adjoint (v x)) ≫ v x := by
    conv_lhs => rw [← comp_rangeProjection_of_sq rows (hPr i j) f₃ hsq, ← hsum i j]
    rw [Preadditive.comp_sum]
    simp only [Category.assoc]
  have e1 : f = tensorRightHomEquiv _ _ _ _ f₁ := (Equiv.apply_symm_apply _ f).symm
  have e2 : f₁ = (α_ _ _ _).hom ≫ f₂ := by simp [f₂]
  have e3 : f₂ = ∑ x : bs.idx i j, rem R i ◁ (f₃ ≫ d.adjoint (v x)) ≫ bs.map x := by
    have e3a : f₂ = (tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i)
        (rem R j)).symm (∑ x : bs.idx i j, (f₃ ≫ d.adjoint (v x)) ≫ v x) := by
      rw [← hfix]; exact (Equiv.symm_apply_apply _ _).symm
    rw [e3a, tensorLeftHomEquiv_symm_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tensorLeftHomEquiv_symm_naturality, hv]
  rw [e1, e2, e3, Preadditive.comp_sum, tensorRightHomEquiv_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [unbend_term]
  refine term_mem (𝒮 := 𝒮) (bs := bs) x ?_
  have hlen : wlen U + wlen (Word.tensor (bs.word x) V) ≤ L + l := by
    have h1 : wlen (bs.word x) ≤ l := hbw i j x
    show wlen U + (wlen (bs.word x) + wlen V) ≤ L + l
    omega
  rw [h𝒮 _ _ hlen]
  exact Submodule.mem_top

/-- **Lemma 43.7, what a stable interval gives**, with `Q_l = Q_l'` read as the equality of the spans of the maps
into `R̄_i R_i'` through strings of length at most `l` and `l' = 2 (G(l) + l)`. -/
theorem stable_gives_of_spans [Fintype κ] (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false)
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i))
    (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    (Z : CentralLetters D d) (E : Decompositions κ Bool R D) (hE : E.Isometric d) {nCmp : ℕ}
    (hEl : ∀ i k, ∀ x ∈ E.blocks i k, wlen x.2.1 ≤ nCmp)
    (G : ℕ → ℕ) (hGmin : ∀ l, 4 * (l + nCmp + 1) + 2 * l ≤ G l) {l : ℕ}
    (hQ : ∀ i j : Option κ,
      throughSpan (real D) (fun w => wlen w ≤ 2 * (G l + l)) (dR i ⊗ rem R j) =
        throughSpan (real D) (fun w => wlen w ≤ l) (dR i ⊗ rem R j))
    (hS : ∀ U V, (stSpaces (d := d) fin r s (2 * (G l + l))).S U V = (stSpaces (d := d) fin r s l).S U V)
    (bs : RemainderMaps κ Bool R D) [∀ i j, Fintype (bs.idx i j)]
    (hbw : ∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ l)
    (v : ∀ {i j : Option κ} (x : bs.idx i j), real D (bs.word x) ⟶ dR i ⊗ rem R j)
    (hv : ∀ {i j : Option κ} (x : bs.idx i j), bs.map x =
      letI := pairR i
      (tensorLeftHomEquiv (real D (bs.word x)) (dR i) (rem R i) (rem R j)).symm (v x))
    (Pr : ∀ i j : Option κ, dR i ⊗ rem R j ⟶ dR i ⊗ rem R j)
    (hPr : ∀ i j, IsRangeProjection d D (dR i ⊗ rem R j) l (Pr i j))
    (hsum : ∀ i j, ∑ x : bs.idx i j, d.adjoint (v x) ≫ v x = Pr i j) :
    AppendChecks (stSpaces (d := d) fin r s l) bs (centralPassages R Z) E (listGens (stGens fin r s l)) ∧
      (∀ g ∈ stGens fin r s l, g.2.2 ∈ (stSpaces (d := d) fin r s l).S g.1 g.2.1) ∧
      ∀ i U j V, wlen U + wlen V ≤ G l → H (stSpaces (d := d) fin r s l) bs i U j V = ⊤ := by
  have hJ : ∀ i j : Option κ, throughSpan (real D) (fun w => wlen w ≤ G l) (dR i ⊗ rem R j) ≤
      throughSpan (real D) (fun w => wlen w ≤ l) (dR i ⊗ rem R j) := fun i j =>
    (throughSpan_mono (real D) (fun w (hw : wlen w ≤ G l) => hw.trans (by omega)) _).trans (hQ i j).le
  exact passing_of_stable_of_Gmin fin r s dw pairW hdw Z E hE hEl G hGmin bs hbw
    (hfac_of_rangeProjection rows dR pairR dw pairW hdw hJ bs hbw v hv Pr hPr hsum)
    (fun U V => (hS U V).le)

/-- `Q_l`: the sum over the pairs of remainders of the dimensions of the spans of the ranges of the maps from
strings of length at most `l` into `R̄_i R_i'`, read through the faithful matrix representations `Rp`. -/
def rangeQ [Fintype κ] (dR : Option κ → C)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) (l : ℕ) : ℕ :=
  ∑ t : Option κ × Option κ, (Rp t).rangeDim (throughSpan (real D) (fun w => wlen w ≤ l) (dR t.1 ⊗ rem R t.2))

/-- `Q_l = Q_l'` gives the equality of the spans through strings of length at most `l` and `l' ≥ l`. -/
theorem throughSpan_eq_of_rangeQ [Fintype κ] (dR : Option κ → C)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) {l l' : ℕ} (hll : l ≤ l')
    (hQ : rangeQ (D := D) dR Rp l' = rangeQ (D := D) dR Rp l) (i j : Option κ) :
    throughSpan (real D) (fun w => wlen w ≤ l') (dR i ⊗ rem R j) =
      throughSpan (real D) (fun w => wlen w ≤ l) (dR i ⊗ rem R j) := by
  classical
  have hle : ∀ t : Option κ × Option κ,
      throughSpan (real D) (fun w => wlen w ≤ l) (dR t.1 ⊗ rem R t.2) ≤
        throughSpan (real D) (fun w => wlen w ≤ l') (dR t.1 ⊗ rem R t.2) := fun t =>
    throughSpan_mono (real D) (fun w (hw : wlen w ≤ l) => hw.trans hll) _
  have heach := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun t _ => (Rp t).rangeDim_mono (hle t))).1 hQ.symm (i, j) (Finset.mem_univ _)
  exact le_antisymm ((Rp (i, j)).le_of_rangeDim_le
    (isStarIdeal_throughSpan d.toComplexDagger (real D) _ _) (hle (i, j)) heach.ge) (hle (i, j))

/-- **Lemma 43.7, what a stable interval gives.** Let a family be as in Lemma 43.7 (the central letters `Z`, the
remainders `R` with their duals, the isometric comparisons `E` with at most `n_cmp` exchangeable wires in their
standard strings, in a category with faithful positive functionals and finite-dimensional spaces of maps), let `G`
be a function with (43.Gmin), and let `[l, l']`, `l' = 2 (G(l) + l)`, be a stable interval: `Q_l = Q_l'` and
`E_l = E_l'`. Take as further tensors a basis of the vectors on each string of exchangeable wires of length at most
`l` (the symmetry `stSpaces l`), and as listed maps maps `b_α : R_i B_α → R_i'` with strings of length at most `l`
whose bends `v_α : B_α → R̄_i R_i'` satisfy `∑ v_α v_α^* = Π_(i,i')`, the projection onto the span of the ranges.
Then the memberships (H1) to (H3) hold (the first two conclusions), and every map between two standard strings
`R_i U` and `R_i' U'` with at most `G(l)` exchangeable wires together lies in the space `H` of the data (the last
conclusion). -/
theorem stable_gives [Fintype κ] (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false)
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i))
    (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    (Z : CentralLetters D d) (E : Decompositions κ Bool R D) (hE : E.Isometric d) {nCmp : ℕ}
    (hEl : ∀ i k, ∀ x ∈ E.blocks i k, wlen x.2.1 ≤ nCmp)
    (G : ℕ → ℕ) (hGmin : ∀ l, 4 * (l + nCmp + 1) + 2 * l ≤ G l)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) {l : ℕ}
    (hQ : rangeQ (D := D) dR Rp (2 * (G l + l)) = rangeQ (D := D) dR Rp l)
    (hS : ∀ U V, (stSpaces (d := d) fin r s (2 * (G l + l))).S U V = (stSpaces (d := d) fin r s l).S U V)
    (bs : RemainderMaps κ Bool R D) [∀ i j, Fintype (bs.idx i j)]
    (hbw : ∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ l)
    (v : ∀ {i j : Option κ} (x : bs.idx i j), real D (bs.word x) ⟶ dR i ⊗ rem R j)
    (hv : ∀ {i j : Option κ} (x : bs.idx i j), bs.map x =
      letI := pairR i
      (tensorLeftHomEquiv (real D (bs.word x)) (dR i) (rem R i) (rem R j)).symm (v x))
    (Pr : ∀ i j : Option κ, dR i ⊗ rem R j ⟶ dR i ⊗ rem R j)
    (hPr : ∀ i j, IsRangeProjection d D (dR i ⊗ rem R j) l (Pr i j))
    (hsum : ∀ i j, ∑ x : bs.idx i j, d.adjoint (v x) ≫ v x = Pr i j) :
    AppendChecks (stSpaces (d := d) fin r s l) bs (centralPassages R Z) E (listGens (stGens fin r s l)) ∧
      (∀ g ∈ stGens fin r s l, g.2.2 ∈ (stSpaces (d := d) fin r s l).S g.1 g.2.1) ∧
      ∀ i U j V, wlen U + wlen V ≤ G l → H (stSpaces (d := d) fin r s l) bs i U j V = ⊤ :=
  stable_gives_of_spans rows fin r s dR pairR dw pairW hdw Z E hE hEl G hGmin
    (throughSpan_eq_of_rangeQ dR Rp (by omega) hQ) hS bs hbw v hv Pr hPr hsum

end SymPlGH.Paper.OddMoment

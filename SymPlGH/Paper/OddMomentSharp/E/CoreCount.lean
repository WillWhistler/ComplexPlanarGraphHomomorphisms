module

public import SymPlGH.Paper.OddMomentSharp.C.PairDims
public import SymPlGH.Paper.OddMomentSharp.E.RangeFactor
public import SymPlGH.Paper.OddMomentSharp.E.DeclCount

/-!
# The bounded pair theorem with the listed maps chosen by range (Theorem 43.9)

`pair_shapeData_coreCount` is the construction of `pair_shapeData_coreDimsAt` for remainders indexed by any finite
type `κ` with `|κ| + 2 ≤ pNl n`, with the maps `b` of each pair of remainders chosen by range
(`exists_boundedSharpData_of_stable_range`). Its skeleton lists at most `∑ rangeDim (J_(ij)(m))` maps, the sum
over the pairs of remainders, the unit included, of their contributions to `Q_m` at the stable length `m`; this
is at most the sum of the dimensions of the products `R̄_i R_j`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)
open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

section Stable

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ : Type} {D : Bool → C}
variable {R : κ → C} {d : MonoidalDagger C}

/-- **Bounded sharp data at a stable index** (Lemma 43.8): the construction of `exists_boundedSharpData_card`
from the stability at a given index `a`, with at most `rangeDim (J_(ij))` maps `b` for the pair `(i, j)`,
the dimension of the span of the ranges of the maps into `R̄_i R_j` through words of length at most the stable length. -/
theorem exists_boundedSharpData_of_stable_range [Fintype κ]
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Z : CentralLetters D d) {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i))
    (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    (Rp : ∀ i j, EndMatRep d.toComplexDagger (dR i ⊗ rem R j)) (hid : ∀ i j, (Rp i j).ρ (𝟙 _) = 1)
    (E : Decompositions κ Bool R D) (hE : E.Isometric d) {e : ℕ}
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ e) (Gl : ℕ → ℕ) (hGl : ∀ m, 2 * m + 2 * e + 4 ≤ Gl m)
    {a : ℕ} (hst : StableIndexAt d fin dR R r s Gl a) :
    ∃ bs : RemainderMaps κ Bool R D, (∀ i j, Finite (bs.idx i j)) ∧
      (∀ i j, Nat.card (bs.idx i j) ≤
        (Rp i j).rangeDim (throughSpan (real D) (fun w => wlen w ≤ sharpSeq Gl a) (dR i ⊗ rem R j))) ∧
      (∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ sharpSeq Gl a) ∧
      (∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ sharpSeq Gl a) ∧
      AppendChecks (stSpaces (d := d) fin r s (sharpSeq Gl a)) bs (centralPassages R Z) E
        (listGens (stGens fin r s (sharpSeq Gl a))) ∧
      (∀ g ∈ stGens fin r s (sharpSeq Gl a), g.2.2 ∈ (stSpaces (d := d) fin r s (sharpSeq Gl a)).S g.1 g.2.1) ∧
      ∀ i U j V, wlen U + wlen V ≤ Gl (sharpSeq Gl a) →
        H (stSpaces (d := d) fin r s (sharpSeq Gl a)) bs i U j V = ⊤ := by
  obtain ⟨hQ, hS⟩ := hst
  set m := sharpSeq Gl a
  have hQ' : ∀ i j, throughSpan (real D) (fun w => wlen w ≤ Gl m) (dR i ⊗ rem R j) ≤
      throughSpan (real D) (fun w => wlen w ≤ m) (dR i ⊗ rem R j) := fun i j => by
    refine le_trans (throughSpan_mono (real D) (fun w hw => ?_) _) (hQ (i, j)).le
    omega
  obtain ⟨bs, hbs, hcard, hcan, hbw, hfac⟩ := exists_remainderMaps_at_range rows dR pairR dw pairW hdw Rp hid hQ'
  have hS' : ∀ U V, (stSpaces (d := d) fin r s (2 * (Gl m + m))).S U V ≤ (stSpaces (d := d) fin r s m).S U V :=
    hS
  obtain ⟨hA, hsg, hH⟩ := passing_of_stable_core fin r s dw pairW hdw Z E hE hEl bs hbw hfac hS' (hGl m)
  exact ⟨bs, hbs, hcard, hcan, hbw, hA, hsg, hH⟩


end Stable


universe u v

/-- **The bounded pair theorem with the listed maps chosen by range** (Theorem 43.9, Lemmas 43.1, 43.2, 43.6,
43.7 and 43.8): the skeleton of `pair_shapeData_coreDimsAt` for remainders indexed by a finite type `κ` with
`|κ| + 2 ≤ pNl n`, letters of dimension at most `dDl n z`, remainders and their duals of dimension at most
`dRm n a z k`, a reference with at most `k` coordinates, comparison words of at most `n + 2` letters and an index
`≤ A` stable for `dGl n d_G`. Its skeleton lists at most `∑ rangeDim (J_(ij)(m))` maps `b`, the contributions of
the pairs of remainders to `Q_m` at a stable length `m ≤ len_A`, hence at most `∑ dim (R̄_i R_j)`; its index bound
is `pairBndDimsAt A x` and every extension within the budget has size at most `pairNormDimsAt A x`. -/
theorem pair_shapeData_coreCount {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {κ : Type} [Fintype κ] {n a z k : ℕ} (hκ : Fintype.card κ + 2 ≤ pNl n) (hk : F.k ≤ k)
    (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
    {r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true} {s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false}
    (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s)
    (hx : s ≫ Z.hb true (D false) = r)
    (R : κ → TargetRanges d) (dR : Option (κ) → TargetRanges d)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (pairW : ∀ V, ExactPairing (real D (dualD V)) (real D V))
    (E : Decompositions (κ) Bool R D) (hE : E.Isometric (DaggerKaroubi.monoidalDagger d))
    (hEw0 : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ cmpLen n)
    (hEn0 : ∀ i l, (E.blocks i l).length ≤ blockBound n)
    (rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X)
    (fin : ∀ X Y : TargetRanges d, FiniteDimensional ℂ (X ⟶ Y))
    (hD : ∀ b, Fintype.card (G.ranges.obj (D b)).bim.ι ≤ dDl n z)
    (hR : ∀ i, Fintype.card (G.ranges.obj (rem R i)).bim.ι ≤ dRm n a z k)
    (hdR : ∀ i, Fintype.card (G.ranges.obj (dR i)).bim.ι ≤ dRm n a z k)
    (hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k)
    (dG cnt litN extraN : ℕ) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ (κ)), real (gl R D) X ⟶ real (gl R D) Y))
    (hcw : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hcnt : hs.length + Gs.length ≤ cnt)
    (hhs : ∀ h ∈ hs, h.Within dG litN) (A : ℕ)
    (hst : ∃ ia ≤ A, StableIndexAt (DaggerKaroubi.monoidalDagger d) fin dR R r s (dGl n dG) ia) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges R D id_zeroRangeOf (DimsInts.pair (n, a, z, k, dG, cnt, litN, extraN))
        (fun _ => pairBndDimsAt A (n, a, z, k, dG, cnt, litN, extraN)) hs Gs s₀ A₀ ∧
      (∃ m ≤ dM n dG A, s₀.bmaps.length ≤ ∑ t : Option κ × Option κ,
        (EndMatRep.ofBimFunctor G.ranges (dR t.1 ⊗ rem R t.2)).rangeDim
          (throughSpan (real D) (fun w => wlen w ≤ m) (dR t.1 ⊗ rem R t.2))) ∧
      s₀.bmaps.length ≤ ∑ t : Option κ × Option κ, Fintype.card (G.ranges.obj (dR t.1 ⊗ rem R t.2)).bim.ι ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNormDimsAt A (n, a, z, k, dG, cnt, litN, extraN) ∧
        SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  classical
  have hsize := finrank_states_le_units G.ranges D hD hunitk
  -- the decomposition blocks
  have hEl : ∀ i l, ∀ x ∈ E.normal.blocks i l, wlen x.2.1 ≤ cmpLen n := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; exact hEw0 i l y hy
  have hEw : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ cmpLen n + 2 := fun i l x hx => by
    obtain ⟨y, hy, e, -⟩ := Decompositions.wlen_normal hx
    rw [e]; have := nlv_canonL (wlistL y.2.1); rw [length_wlistL] at this
    have := hEw0 i l y hy; omega
  have hEn : ∀ i l, (E.normal.blocks i l).length ≤ blockBound n := fun i l => by
    rw [Decompositions.length_normal]; exact hEn0 i l
  -- the bounded sharp data at the stable index (Lemma 43.8)
  obtain ⟨ia, ha, hsti⟩ := hst
  obtain ⟨bs, hbs, hbn, hcan, hbw, hA, hsg, hH⟩ :=
    exists_boundedSharpData_of_stable_range rows fin Z dR pairR dualD pairW wlen_dualD
      (fun i j => EndMatRep.ofBimFunctor G.ranges (dR i ⊗ rem R j))
      (fun i j => EndMatRep.ofBimFunctor_id G.ranges (dR i ⊗ rem R j)) E.normal
      (Decompositions.normal_isometric hE) hEl (dGl n dG) (fun m' => by unfold dGl; omega) hsti
  have hcardT : ∀ i j, Fintype.card (G.ranges.obj (dR i ⊗ rem R j)).bim.ι ≤ dRm n a z k * dRm n a z k :=
    fun i j => (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (hdR i) (hR j))
  have hm : sharpSeq (dGl n dG) ia ≤ dM n dG A := sharpSeq_mono _ ha
  -- the numbers of the skeleton
  have hzc : Fintype.card (G.ranges.obj (zeroRangeOf d)).bim.ι ≤ k :=
    (card_ranges_le G (zeroRangeOf d)).trans ((card_unit_obj G).le.trans (by
      change Fintype.card (Fin F.k) ≤ k; rw [Fintype.card_fin]; exact hk))
  have hDmD : dDl n z ≤ dDm n a z k := by unfold dDm; omega
  have hDmR : dRm n a z k ≤ dDm n a z k := by unfold dDm; omega
  have hDmk : k ≤ dDm n a z k := by unfold dDm; omega
  have hdimsB : ∀ x ∈ bimDims G.ranges (R) (D) (zeroRangeOf d), x ≤ dDm n a z k :=
    bimDims_le G.ranges (R) (D) (zeroRangeOf d) (fun b => (hD b).trans hDmD)
      (fun l => (hR (some l)).trans hDmR) (hzc.trans hDmk)
  have hDm := dimU_le (bimA G.ranges (R) (D) (zeroRangeOf d))
    (bim_hcard G.ranges id_zeroRangeOf) (hk.trans hDmk) hdimsB
  have hcardκ : Fintype.card κ + 2 ≤ pNl n := hκ
  have hdl : (bimDims G.ranges (R) (D) (zeroRangeOf d)).length ≤ pNl n := by
    simp only [bimDims, List.length_map, List.length_range]; omega
  have hp01 : 1 ≤ dP0 n z k := le_max_left _ _
  have hsgl : (stGens fin r s (sharpSeq (dGl n dG) ia)).length ≤ dNs n z k dG A := by
    have h1 := length_statesList_le fin hp01 hsize (sharpSeq (dGl n dG) ia)
    have h2 : (k * k + 1) * (2 ^ ((sharpSeq (dGl n dG) ia) + 1) * dP0 n z k ^ (sharpSeq (dGl n dG) ia)) ≤
        (k * k + 1) * (2 ^ (dM n dG A + 1) * dP0 n z k ^ dM n dG A) :=
      Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hp01 hm))
    simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
    unfold dNs; omega
  have hNb : ∀ i j, Nat.card (bs.idx i j) ≤ dNb n a z k := fun i j =>
    (hbn i j).trans (((EndMatRep.ofBimFunctor G.ranges _).rangeDim_le_card _).trans
      ((hcardT i j).trans (by unfold dNb; exact Nat.le_self_pow (by norm_num) _)))
  have hLw : dM n dG A + cmpLen n + dG + 4 = dLw n dG A := rfl
  have hbsw : ∀ i j (x : bs.idx i j), nlv (bs.word x) + 1 ≤ dLw n dG A := fun i j x => by
    obtain ⟨l, e, hl⟩ := hcan i j x
    rw [e]; have := nlv_canonL l; omega
  have hEw' : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ dLw n dG A := fun i l x hx => by
    have := hEw i l x hx; omega
  have hsgw : ∀ g ∈ stGens fin r s (sharpSeq (dGl n dG) ia),
      nlv g.1 ≤ dLw n dG A ∧ nlv g.2.1 ≤ dLw n dG A := fun g hg => by
    have := nlv_stGens fin hg; omega
  have hcw' : ∀ g ∈ declConsts (R) (D) hs ++ Gs,
      nlv g.1 + 1 ≤ dLw n dG A ∧ nlv g.2.1 + 1 ≤ dLw n dG A := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨h1, h2⟩ := nlv_declConsts (R) (D) hs g hg
      omega
    · have := hcw g hg
      rw [← nlv_eq_length_leaves, ← nlv_eq_length_leaves] at this; omega
  have hcl : (declConsts (R) (D) hs).length + Gs.length ≤ cnt := by
    rw [length_declConsts]; exact hcnt
  have hs1 : ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) *
      (((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) * dNb n a z k) ≤
      (pNl n + 1) * ((pNl n + 1) * dNb n a z k) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hs2 : (bimDims G.ranges (R) (D) (zeroRangeOf d)).length *
      ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length * blockBound n) ≤
      pNl n * (pNl n * blockBound n) := Nat.mul_le_mul hdl (Nat.mul_le_mul_right _ hdl)
  have hs3 : ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) * F.k ≤
      (pNl n + 1) * k := Nat.mul_le_mul (by omega) hk
  have hW := balSkel_withinB (bimDims G.ranges (R) (D) (zeroRangeOf d))
    (bimE G.ranges (R) (D) (zeroRangeOf d))
    (bimA G.ranges (R) (D) (zeroRangeOf d)) (bim_hcard G.ranges id_zeroRangeOf)
    (bimΦ G.ranges (R) (D) (zeroRangeOf d)) (Z) bs hbs
    E.normal (stGens fin r s (sharpSeq (dGl n dG) ia))
    (declConsts (R) (D) hs) Gs (fun _ => none) []
    (Dm := dDm n a z k) (Lw := dLw n dG A) (Nb := dNb n a z k) (Ne := blockBound n)
    (B := dB0 n a z k dG cnt A)
    hDm (by unfold dDm; omega) (by omega) hNb hbsw hEn hEw' hsgw hcw'
    (by unfold dB0; omega) (by unfold dB0 dSlots; omega) (by unfold dB0; omega) (by unfold dB0; omega)
    (by unfold dB0; omega) (by unfold dB0; omega) (fun x hx => (hdimsB x hx).trans (by unfold dB0; omega))
  have hG : ∀ g ∈ Gs, cmpLen n * (wlen g.1 + wlen g.2.1) ≤ dGl n dG (sharpSeq (dGl n dG) ia) := fun g hg => by
    have h1 := hcw g hg
    have w1 : wlen g.1 ≤ (leaves g.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have w2 : wlen g.2.1 ≤ (leaves g.2.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have := Nat.mul_le_mul_left (cmpLen n) (show wlen g.1 + wlen g.2.1 ≤ dG by omega)
    unfold dGl; omega
  have hdB : dG ≤ dB0 n a z k dG cnt A := by unfold dB0 dLw; omega
  obtain ⟨s₀, A₀, hF, hcount, hM⟩ := bim_declFacts_count G.ranges (R) (D) id_zeroRangeOf
    (Z) bs hbs E.normal
    (stGens fin r s (sharpSeq (dGl n dG) ia)) hs Gs rfl hc hx
    (stSpaces (d := DaggerKaroubi.monoidalDagger d) fin r s
      (sharpSeq (dGl n dG) ia)) hA hsg (cmpLen n) (dGl n dG (sharpSeq (dGl n dG) ia))
    (by unfold cmpLen; omega) hEl hH hG
    (DimsInts.pair (n, a, z, k, dG, cnt, litN, extraN))
    (fun _ => pairBndDimsAt A (n, a, z, k, dG, cnt, litN, extraN)) hW hhs hdB le_rfl
  have hle : s₀.bmaps.length ≤ ∑ t : Option κ × Option κ,
      (EndMatRep.ofBimFunctor G.ranges (dR t.1 ⊗ rem R t.2)).rangeDim
        (throughSpan (real D) (fun w => wlen w ≤ sharpSeq (dGl n dG) ia) (dR t.1 ⊗ rem R t.2)) := by
    rw [hcount]; exact Finset.sum_le_sum fun t _ => hbn t.1 t.2
  refine ⟨s₀, A₀, hF, ⟨_, hm, hle⟩, hle.trans (Finset.sum_le_sum fun t _ =>
    (EndMatRep.ofBimFunctor G.ranges _).rangeDim_le_card _), fun tl extra htl hb => hM tl extra htl hb⟩

end SymPlGH.Paper.OddMomentSharp

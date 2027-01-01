module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordPins
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedRecords

/-!
# The records of a resolution step are pin evaluations

Theorem 15.22 (`b^* a = ∑_z f(z)`, `f(z) = b^* r_z a`,
`f(z) conj f(z') = Tr(b b^* r_z a a^* r_{z'})`, the right side using actual density vectors, and a nonzero
column gives the ray of `f` by pins), in the pin convention, with the table lemma (Lemma 12.1) on the
product code.

**Theorem** (`Resolved.record_mul_conj_eq_eval`). For a fixed `z₀`, the function
`z ↦ f(z) conj f(z₀)` of the records is a pin evaluation: `c · g(⊗_i r_{z_i})` with
`g(X) = Tr(D · X)`, `D = (ρ_a · r_{z₀}) · ρ_b`, `ρ_a`, `ρ_b` the graded densities of the two product
states on the word and `·`, `Tr` the product and trace of the word algebra. The plane construction of
`g`: the block densities of each state carried to the order of the word by graded exchanges
(`WordDensity.exists_productDensity`), the pins at `z₀` side by side, three products of the word
algebra (graded shuffle of two copies of the word, then the site products, `WordAlgebra.mulW`) and the
site traces (`WordAlgebra.trW`); the slots of the variable pins enter the last product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open Moves GradedDensity Doubling WordDensity WordAlgebra RecordPins
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

namespace RecordEval

variable (K : ResCorners.Corners C m r)

/-- The points of the resolutions read over the corner field. -/
abbrev pts (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (K : ResCorners.Corners C m r) :
    (t : Fin S.types) → Fin (m t) → SiteTensor K.E S [] [t] :=
  fun t d => (r t d).map K.ι

/-- The mapped resolution points are actual in the mapped collection. -/
theorem pts_mem (hpin : ∀ t d, r t d ∈ C.actual [] [t]) (t : Fin S.types) (d : Fin (m t)) :
    pts r K t d ∈ (C.map K.ι K.conjE K.hι K.hconjE).actual [] [t] :=
  ⟨1, one_ne_zero, r t d, hpin t d, by rw [one_smul]⟩

/-- The nonzero pin values of a resolution are even. -/
theorem pinVal_even (hres : ∀ t, IsResolution C t (m t) (r t)) (t : Fin S.types)
    (l : Fin (labelCount m)) (E : SiteIdx S t) (h : pinVal (pts r K) t l (E, ()) () ≠ 0) :
    siteParity S E = 0 := by
  unfold pinVal at h
  split_ifs at h with ht
  · refine Pins.entry_even (hres t) (pointOf m l t ht) E fun h0 => h ?_
    simp [pts, h0]
  · simp only [siteUnit, Matrix.of_apply] at h
    split_ifs at h with he
    · unfold siteParity; rw [he]
      have two : ∀ x : ZMod 2, x + x = 0 := by decide
      exact two _
    · exact absurd rfl h

/-- The pin values of a resolution are self-adjoint. -/
theorem pinVal_selfAdj (hres : ∀ t, IsResolution C t (m t) (r t)) (t : Fin S.types)
    (l : Fin (labelCount m)) (s s' : Fin (S.spin t)) :
    pinVal (pts r K) t l ((s, s'), ()) () = K.conjE (pinVal (pts r K) t l ((s', s), ()) ()) := by
  unfold pinVal
  split_ifs with ht
  · simp only [pts, Matrix.map_apply]
    rw [(hres t).selfAdj, K.hι]
  · simp only [siteUnit, Matrix.of_apply]
    by_cases h : s = s'
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The matrix of the pins at the labels `z`, on index tuples of the word. -/
def pinMat {w : List (Fin S.types)} (z : Fin w.length → Fin (labelCount m))
    (a b : SpinIdx S w) : K.E.K :=
  ∏ j : Fin w.length, pinVal (pts r K) w[j] (z j) ((asg a j, asg b j), ()) ()

/-- The slots of the word: one per position, in order. -/
abbrev slots (n : ℕ) : List (Fin n) := List.ofFn fun i : Fin n => i

/-- The entries of the pin tensor at a pair of spin indices form the pin matrix. -/
theorem pinsOf_unitOf {w : List (Fin S.types)} (z : Fin w.length → Fin (labelCount m))
    (a b : SpinIdx S w) :
    (pinsOf (pts r K) z w (slots w.length) : SiteTensor K.E S [] w) (unitOf a b) () =
      pinMat K z a b := by
  rw [pinsOf_ofFn]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [getIdx_unitOf]

/-- The pin matrix of a resolution is self-adjoint. -/
theorem pinMat_selfAdj (hres : ∀ t, IsResolution C t (m t) (r t)) {w : List (Fin S.types)}
    (z : Fin w.length → Fin (labelCount m)) (a b : SpinIdx S w) :
    pinMat K z a b = K.conjE (pinMat K z b a) := by
  unfold pinMat
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => pinVal_selfAdj K hres _ _ _ _

/-- The pin tensor is the vector of the pin matrix. -/
theorem pins_vecOf (hres : ∀ t, IsResolution C t (m t) (r t)) {w : List (Fin S.types)}
    (z : Fin w.length → Fin (labelCount m)) :
    (fun y => (pinsOf (pts r K) z w (slots w.length) : SiteTensor K.E S [] w) y ()) =
      vecOf (pinMat K z) := by
  funext y
  rw [← unitOf_rowsOf_colsOf y, pinsOf_unitOf, vecOf_unitOf]
  by_cases h : pinMat K z (rowsOf y) (colsOf y) = 0
  · rw [h, mul_zero]
  · rw [tauI_eq_zero_of_even]
    · simp [sgn]
    · intro j
      rw [getIdx_unitOf]
      refine pinVal_even K hres _ (z j) _ fun h0 => h ?_
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0

/-! ### The record as a matrix element -/

/-- At a live label, the corner at a site is the corner of the chosen point. -/
theorem cornerAt_live {w : List (Fin S.types)} (c0 : Fin K.S'.types) (z : Fin w.length → Fin (labelCount m))
    (hall : ∀ i : Fin w.length, 0 < m w[i]) (i : Fin w.length) :
    cornerAt K w c0 z i = K.corner w[i] (pointOf m (z i) w[i] (hall i)) := by
  unfold cornerAt
  split_ifs with h1 h2
  · rfl
  · exact absurd (hall i) h2
  · exact absurd i.isLt h1

/-- The projected entry at the assignments of two spin indices is the pin matrix entry. -/
theorem projEntry_asg {w : List (Fin S.types)} (c0 : Fin K.S'.types) (z : Fin w.length → Fin (labelCount m))
    (hall : ∀ i : Fin w.length, 0 < m w[i]) (a b : SpinIdx S w) :
    Compress.projEntry (D := K.data) (conj := K.conjE) (cornerAt K w c0 z) (asg a) (asg b) =
      pinMat K z a b := by
  unfold Compress.projEntry pinMat
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cornerAt_live K c0 z hall i, K.vv]
  have hl : ∀ c : SpinIdx S w, letterAt (asg c) i = (asg c i).val := by
    intro c; simp [letterAt, i.isLt]
  rw [hl a, hl b, ResCorners.siteEntry_of_lt _ _ _ (asg a i).isLt (asg b i).isLt]
  unfold pinVal
  split_ifs with h
  · rfl
  · exact absurd (hall i) h

/-- **The record at labels on a live word** is `b^* r_z a` in coordinates. -/
theorem record_eq (spinors : SpinorList L S)
    (c0 : Fin K.S'.types) (x : OverlapInstance (spinors.map K.ι))
    (hall : ∀ i : Fin x.val.1.length, 0 < m x.val.1[i]) (z : Fin x.val.1.length → Fin (labelCount m)) :
    record K spinors c0 x z = ∑ a : SpinIdx S x.val.1, ∑ b : SpinIdx S x.val.1,
      K.conjE (productValue (spinors.map K.ι) x.val.2.2 (asg a)) * pinMat K z a b *
        productValue (spinors.map K.ι) x.val.2.1 (asg b) := by
  unfold record
  have hbase : ∀ (p : ℕ) (hp : p < x.val.1.length), K.data.base (cornerAt K x.val.1 c0 z p) = x.val.1[p] := by
    intro p hp
    have := cornerAt_live K c0 z hall ⟨p, hp⟩
    simp only at this
    rw [this, K.base_corner]
    rfl
  rw [Compress.overlapValue_compressedRaw K.laws (cornerAt K x.val.1 c0 z) x.val x.2 hbase]
  let e := Equiv.ofBijective _ (asg_bijective (S := S) x.val.1)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [e, Equiv.ofBijective_apply]
  rw [projEntry_asg K c0 z hall]

/-! ### The densities as vectors of the graded identification -/

/-- The density of a product state is a nonzero multiple of the vector of the outer product of its
    product values, by an actual tensor. -/
theorem density_vecOf {E : ExactFieldPresentation} {conjE : E.K →+* E.K} (P : ActualCollection E S conjE)
    (sp : SpinorList E S) (hsp : P.SpinorsActual sp) (w : List (Fin S.types))
    (bl : List (Block sp.size)) (cover : BlocksCover sp w bl) :
    ∃ V ∈ P.actual [] w, ∃ c : E.K, c ≠ 0 ∧ (fun y => V y ()) =
      vecOf (fun a b => c * (productValue sp bl (asg a) * conjE (productValue sp bl (asg b)))) := by
  obtain ⟨V, hV, c, hc, hVv⟩ := exists_productDensity P sp hsp w bl cover
  refine ⟨V, hV, c, hc, ?_⟩
  funext y
  rw [← unitOf_rowsOf_colsOf y, hVv, vecOf_unitOf, TR_range_eq_tauI, signOf_eq_sgn]
  ring

/-! ### The closed diagram -/

/-- `Tr(((A · R) · B) · X)` in coordinates. -/
theorem trace_four {w : List (Fin S.types)} (A R B X : SpinIdx S w → SpinIdx S w → K.E.K) :
    ∑ s, matMul (matMul (matMul A R) B) X s s =
      ∑ s, ∑ b₃, ∑ b₂, ∑ b₁, A s b₁ * R b₁ b₂ * B b₂ b₃ * X b₃ s := by
  unfold matMul
  simp only [Finset.sum_mul]

/-! ### A word with a site of dimension zero -/

/-- A compressed spinor coefficient vanishes when one of its sites has spin zero. -/
theorem coeff_compressed_zero {E : ExactFieldPresentation} {S' : SiteAlphabet} (D : Corner.CornerData E S S')
    (conjE : E.K →+* E.K) (sp : SpinorList E S) (k : Fin sp.size)
    (ζ : Fin (sp.sites k).length → Fin S'.types) (ℓ' : List ℕ)
    (j : Fin (sp.sites k).length) (hj : S.spin (sp.sites k)[j] = 0) :
    (Compress.compressedSpinors D conjE sp).coeff (Compress.cEnum sp ⟨k, ζ⟩) ℓ' = 0 := by
  have hchi : Compress.chi D conjE sp k ζ ℓ' = 0 := by
    unfold Compress.chi
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    exfalso
    obtain ⟨hlen, hlt⟩ := (Factor.mem_validLists _ ℓ).mp hℓ
    have := hlt j (by rw [hlen]; exact j.isLt) j.isLt
    have hj' : S.spin (sp.sites k)[j.val] = 0 := hj
    rw [hj'] at this
    exact Nat.not_lt_zero _ this
  unfold Compress.compressedSpinors
  dsimp only
  rw [Equiv.symm_apply_apply]
  split_ifs
  · exact hchi
  · rfl

/-- **On a word with a site of dimension zero every record vanishes.** -/
theorem record_eq_zero_of_dead (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (i : Fin x.val.1.length) (hspin : S.spin x.val.1[i] = 0)
    (z : Fin x.val.1.length → Fin (labelCount m)) : record K spinors c0 x z = 0 := by
  unfold record overlapValue
  refine Finset.sum_eq_zero fun y _ => ?_
  obtain ⟨β, hβ, hiβ⟩ : ∃ β ∈ x.val.2.1, i.val ∈ β.2 :=
    List.mem_flatMap.mp ((x.2.1.2 i).mpr i.isLt)
  obtain ⟨jj, hjj, hji⟩ := List.getElem_of_mem hiβ
  have hfit := congrArg (fun l => l[jj]?) (x.2.1.1.2 β hβ)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hjj, hji, Option.map_some] at hfit
  have hlen := congrArg List.length (x.2.1.1.2 β hβ)
  simp only [List.length_map] at hlen
  have hjs : jj < ((spinors.map K.ι).sites β.1).length := hlen ▸ hjj
  rw [List.getElem?_eq_getElem hjs] at hfit
  simp only [List.getElem?_eq_getElem i.isLt, Option.map_some, Option.some.injEq] at hfit
  have hzero := coeff_compressed_zero K.data K.conjE (spinors.map K.ι) β.1
    (fun j => cornerAt K x.val.1 c0 z (β.2.getD j 0))
    ((β.2).map (letterAt y)) ⟨jj, hjs⟩ (by simp only [Fin.getElem_fin]; rw [← hfit]; exact hspin)
  have hprod : productValue (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι))
      (Compress.compressedRaw K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) x.val).2.1 y = 0 := by
    unfold productValue
    refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨β, hβ, rfl⟩, ?_⟩))
    exact hzero
  rw [hprod, mul_zero]

end RecordEval

open RecordEval in
/-- **The records times a fixed conjugate record are pin evaluations** (Theorem 15.22,
`f(z) conj f(z₀) = Tr(b b^* r_z a a^* r_{z₀})`): the case `j = n`, `z′ = z₀` of the Gram-kernel
diagram, `g(X) = Tr((ρ_a r_{z₀} ρ_b) X)` with the graded densities `ρ_a, ρ_b` of the two product
states, the pins `r_{z₀}` inside `g` and the pins `r_z` at the slots. -/
theorem record_mul_conj_eq_eval
    (K : ResCorners.Corners C m r) (hres : ∀ t, IsResolution C t (m t) (r t))
    (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (z₀ : Fin x.val.1.length → Fin (Resolved.labelCount m)) :
    (fun z => Resolved.record K spinors c0 x z * K.conjE (Resolved.record K spinors c0 x z₀)) ∈
      Resolved.pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι)
        x.val.1.length := by
  classical
  have hsp' : (C.map K.ι K.conjE K.hι K.hconjE).SpinorsActual (spinors.map K.ι) := ActualCollection.spinorsActual_map C spinors hsp K.ι K.conjE K.hι K.hconjE
  by_cases hall : ∀ i : Fin x.val.1.length, 0 < m x.val.1[i]
  · obtain ⟨Va, hVa, ca, hca, hVav⟩ := density_vecOf (C.map K.ι K.conjE K.hι K.hconjE) (spinors.map K.ι) hsp' x.val.1 x.val.2.1 x.2.1
    obtain ⟨Vb, hVb, cb, hcb, hVbv⟩ := density_vecOf (C.map K.ι K.conjE K.hι K.hconjE) (spinors.map K.ι) hsp' x.val.1 x.val.2.2 x.2.2
    set R0 : SiteTensor K.E S [] x.val.1 := pinsOf (pts r K) z₀ x.val.1 (slots x.val.1.length)
    have hR0 : R0 ∈ (C.map K.ι K.conjE K.hι K.hconjE).actual [] x.val.1 := pinsOf_mem (C.map K.ι K.conjE K.hι K.hconjE) (pts r K) (pts_mem K hpin) z₀ x.val.1 _
    set D : SiteTensor K.E S [] x.val.1 := mulM (B := WordSiteIdx S (x.val.1 ++ x.val.1)) (mulW x.val.1)
      (siteKron (mulM (B := WordSiteIdx S (x.val.1 ++ x.val.1)) (mulW x.val.1) (siteKron Va R0)) Vb)
    have hD : D ∈ (C.map K.ι K.conjE K.hι K.hconjE).actual [] x.val.1 :=
      (C.map K.ι K.conjE K.hι K.hconjE).comp_mem _ _ ((C.map K.ι K.conjE K.hι K.hconjE).tensor_mem _ _ ((C.map K.ι K.conjE K.hι K.hconjE).comp_mem _ _ ((C.map K.ι K.conjE K.hι K.hconjE).tensor_mem _ _ hVa hR0) (mulW_mem (C.map K.ι K.conjE K.hι K.hconjE) x.val.1)) hVb)
        (mulW_mem (C.map K.ι K.conjE K.hι K.hconjE) x.val.1)
    set g : SiteTensor K.E S x.val.1 [] := mulM (B := WordSiteIdx S x.val.1) (trW x.val.1)
      (mulM (B := WordSiteIdx S (x.val.1 ++ x.val.1)) (mulW x.val.1) (siteKron D (1 : SiteTensor K.E S x.val.1 x.val.1)))
    have hg : g ∈ (C.map K.ι K.conjE K.hι K.hconjE).actual x.val.1 [] :=
      (C.map K.ι K.conjE K.hι K.hconjE).comp_mem _ _ ((C.map K.ι K.conjE K.hι K.hconjE).comp_mem _ _ ((C.map K.ι K.conjE K.hι K.hconjE).tensor_mem _ _ hD ((C.map K.ι K.conjE K.hι K.hconjE).id_mem x.val.1)) (mulW_mem (C.map K.ι K.conjE K.hι K.hconjE) x.val.1)) (trW_mem (C.map K.ι K.conjE K.hι K.hconjE) x.val.1)
    set A : SpinIdx S x.val.1 → K.E.K := fun a => productValue (spinors.map K.ι) x.val.2.1 (asg a)
    set B : SpinIdx S x.val.1 → K.E.K := fun a => productValue (spinors.map K.ι) x.val.2.2 (asg a)
    refine ⟨x.val.1, slots x.val.1.length, by simp, g, hg, (ca * cb)⁻¹, fun z => ?_⟩
    -- the value of the closed diagram
    have hkron : mulM (B := WordSiteIdx S x.val.1) (siteKron D (1 : SiteTensor K.E S x.val.1 x.val.1))
        (pinsOf (pts r K) z x.val.1 (slots x.val.1.length)) =
        siteKron D (pinsOf (pts r K) z x.val.1 (slots x.val.1.length) : SiteTensor K.E S [] x.val.1) := by
      unfold mulM
      have e := KronLaws.siteKron_mul_siteKron (1 : SiteTensor K.E S [] [])
        (pinsOf (pts r K) z x.val.1 (slots x.val.1.length) : SiteTensor K.E S [] x.val.1) D (1 : SiteTensor K.E S x.val.1 x.val.1)
      rw [KronLaws.siteKron_nil_left] at e
      rw [e, Matrix.mul_one, Matrix.one_mul]
    have hval : (g * pinsOf (pts r K) z x.val.1 (slots x.val.1.length)) () () =
        ∑ s : SpinIdx S x.val.1, gradedMul (sgn K.E.K) (fun y => D y ())
          (fun y => (pinsOf (pts r K) z x.val.1 (slots x.val.1.length) : SiteTensor K.E S [] x.val.1) y ())
            (unitOf s s) := by
      change (mulM (B := WordSiteIdx S x.val.1) g (pinsOf (pts r K) z x.val.1 (slots x.val.1.length))) () () = _
      have : mulM (B := WordSiteIdx S x.val.1) g (pinsOf (pts r K) z x.val.1 (slots x.val.1.length)) =
          mulM (B := WordSiteIdx S x.val.1) (trW x.val.1) (mulM (B := WordSiteIdx S (x.val.1 ++ x.val.1)) (mulW x.val.1)
            (mulM (B := WordSiteIdx S x.val.1) (siteKron D (1 : SiteTensor K.E S x.val.1 x.val.1))
              (pinsOf (pts r K) z x.val.1 (slots x.val.1.length)))) := by
        unfold g mulM
        rw [Matrix.mul_assoc, Matrix.mul_assoc]
      rw [this, trW_mul_apply, hkron]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mulW_apply]
    have hDv : (fun y => D y ()) = gradedMul (sgn K.E.K)
        (gradedMul (sgn K.E.K) (fun y => Va y ()) (fun y => R0 y ())) (fun y => Vb y ()) := by
      funext y
      unfold D
      rw [mulW_apply]
      congr 1
      funext y'
      rw [mulW_apply]
    rw [hval, hDv, hVav, hVbv, pins_vecOf K hres z, pins_vecOf K hres z₀, gradedMul_vecOf,
      gradedMul_vecOf, gradedMul_vecOf, sum_vecOf_diag, trace_four]
    change record K spinors c0 x z * K.conjE (record K spinors c0 x z₀) = _
    rw [record_eq K spinors c0 x hall z, record_eq K spinors c0 x hall z₀]
    have hinv : ∀ u : K.E.K, K.conjE (K.conjE u) = u := K.laws.involutive
    -- conj f(z₀) = ∑ B(b₂) r_{z₀}(b₁, b₂) conj A(b₁)
    have hc0 : K.conjE (∑ a : SpinIdx S x.val.1, ∑ b : SpinIdx S x.val.1,
        K.conjE (B a) * pinMat K z₀ a b * A b) =
        ∑ b₂ : SpinIdx S x.val.1, ∑ b₁ : SpinIdx S x.val.1, B b₂ * pinMat K z₀ b₁ b₂ * K.conjE (A b₁) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [map_mul, map_mul, hinv, pinMat_selfAdj K hres z₀ b₂ b₁, hinv]
    change (∑ a, ∑ b, K.conjE (B a) * pinMat K z a b * A b) *
      K.conjE (∑ a, ∑ b, K.conjE (B a) * pinMat K z₀ a b * A b) = _
    rw [hc0]
    have hca' : ca * cb ≠ 0 := mul_ne_zero hca hcb
    -- expand the closed diagram
    have rhs : ∀ s : SpinIdx S x.val.1, (∑ b₃, ∑ b₂, ∑ b₁,
        ca * (A s * K.conjE (A b₁)) * pinMat K z₀ b₁ b₂ * (cb * (B b₂ * K.conjE (B b₃))) *
          pinMat K z b₃ s) =
        ca * cb * ((∑ b₂, ∑ b₁, B b₂ * pinMat K z₀ b₁ b₂ * K.conjE (A b₁)) *
          ∑ b₃, K.conjE (B b₃) * pinMat K z b₃ s * A s) := by
      intro s
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₃ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      ring
    rw [Finset.sum_congr rfl fun s _ => rhs s, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hca',
      one_mul, ← Finset.mul_sum, mul_comm]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    exact Finset.sum_comm
  · -- a position of dimension zero: every record vanishes
    obtain ⟨i, hi⟩ := not_forall.mp hall
    have hm : m x.val.1[i] = 0 := Nat.eq_zero_of_not_pos hi
    have hspin : S.spin x.val.1[i] = 0 := spin_zero_of_resolution (hres x.val.1[i]) hm
    have hzero : ∀ z, record K spinors c0 x z = 0 := fun z =>
      record_eq_zero_of_dead K spinors c0 x i hspin z
    refine ⟨[], [], rfl, 1, (C.map K.ι K.conjE K.hι K.hconjE).id_mem [], 0, fun z => ?_⟩
    simp [hzero]

end Resolved

end SymPlGH.Evaluation.Odd.Overlap

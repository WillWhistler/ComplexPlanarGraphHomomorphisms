module

public import SymPlGH.Evaluation.Frames.FrameRestrict
public import SymPlGH.Core.SymmetricExchangeRepresentation

/-!
# The codes of some of the sorts of a family (Section 13)

See Lemmas 13.19 and 15.17 (the lifted codes form one family with the old codes, and
the old codes alone are the old family).

For a family `F` of codes on the sorts `σ'` and a map `e : σ → σ'`, `F.restrictSorts e` is the family
of the codes `e s`, with the same bases and crossings. A carrier of `F` is a carrier of it
(`Carrier.restrictSorts`). On slots of sorts `w`, its frame is the frame of `F` on the slots of
sorts `e ∘ w`: the same tuples, product, unit and passages (`frameMul_restrictSorts`).

When `e` is injective the regular projections agree as well (`regularProjectionOn_restrictSorts`).
The proof compares the fused codes: the points of the smaller family are points of the bigger one
(`ptEmb`), and the inclusion of fused cables (`embMat`) intertwines the fused crossings
(`fR_embMat`). A placed operator intertwined by a pointwise inclusion stays intertwined
(`localizeMatrix_intertwine`), so the coherent exchanges (by the generation of the permutations by
adjacent transpositions), the pair tests and the distinct-tuple projections are intertwined. Finally
the sector of `e ∘ w` is the inclusion of the sector of `w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Finset Equiv
open scoped Kronecker

section Pointwise

variable {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- **The pointwise inclusion of tuples** along a map of points. -/
def tupMat {K : Type} [Fintype K] [DecidableEq K] (φ : C → C') : Matrix (K → C') (K → C) ℂ :=
  Matrix.of fun (z : K → C') (x : K → C) => if z = φ ∘ x then (1 : ℂ) else 0

/-- The tuple matrix of an injective map of colours is an isometry. -/
theorem tupMat_iso {K : Type} [Fintype K] [DecidableEq K] {φ : C → C'} (hφ : Function.Injective φ) :
    (tupMat (K := K) φ)ᴴ * tupMat (K := K) φ = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, tupMat, of_apply, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, Matrix.one_apply]
  by_cases h : x = x'
  · subst h; simp
  · have : φ ∘ x ≠ φ ∘ x' := fun e => h (funext fun k => hφ (congrFun e k))
    simp [h, this]

/-- Right multiplication by the tuple matrix of `φ`, entrywise. -/
theorem mul_tupMat_apply {K : Type} [Fintype K] [DecidableEq K] (φ : C → C') (A' : Matrix (K → C') (K → C') ℂ)
    (z : K → C') (x : K → C) : (A' * tupMat (K := K) φ) z x = A' z (φ ∘ x) := by
  simp [Matrix.mul_apply, tupMat]

/-- Left multiplication by the tuple matrix of an injective `φ`, entrywise on its image. -/
theorem tupMat_mul_apply {K : Type} [Fintype K] [DecidableEq K] {φ : C → C'} (hφ : Function.Injective φ)
    (A : Matrix (K → C) (K → C) ℂ) (w x : K → C) : (tupMat (K := K) φ * A) (φ ∘ w) x = A w x := by
  simp only [Matrix.mul_apply, tupMat, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single w]
  · simp
  · intro y _ hy
    have : φ ∘ w ≠ φ ∘ y := fun e => hy (funext fun k => (hφ (congrFun e k)).symm)
    simp [this]
  · simp

/-- Left multiplication by the tuple matrix vanishes off its image. -/
theorem tupMat_mul_apply_of_notMem {K : Type} [Fintype K] [DecidableEq K] (φ : C → C')
    (A : Matrix (K → C) (K → C) ℂ) (z : K → C') (hz : ∀ w, z ≠ φ ∘ w) (x : K → C) :
    (tupMat (K := K) φ * A) z x = 0 := by
  simp [Matrix.mul_apply, tupMat, hz]

/-- **A placed operator intertwined by a pointwise inclusion stays intertwined.** -/
theorem localizeMatrix_intertwine {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {φ : C → C'} (hφ : Function.Injective φ) (A : Matrix (I → C) (I → C) ℂ) (A' : Matrix (I → C') (I → C') ℂ)
    (h : A' * tupMat (K := I) φ = tupMat (K := I) φ * A) (f : I ↪ J) :
    localizeMatrix f A' * tupMat (K := J) φ = tupMat (K := J) φ * localizeMatrix f A := by
  have key : ∀ (u : I → C') (v : I → C), A' u (φ ∘ v) = ∑ w : I → C, if u = φ ∘ w then A w v else 0 := by
    intro u v
    have := congrFun (congrFun h u) v
    simpa [Matrix.mul_apply, tupMat] using this
  have inj : ∀ {K : Type} (w y : K → C), φ ∘ w = φ ∘ y → w = y :=
    fun w y e => funext fun k => hφ (congrFun e k)
  ext z x
  have hL : (localizeMatrix f A' * tupMat (K := J) φ) z x = localizeMatrix f A' z (φ ∘ x) := by
    simp [Matrix.mul_apply, tupMat]
  have hR : (tupMat (K := J) φ * localizeMatrix f A) z x =
      ∑ w : J → C, if z = φ ∘ w then localizeMatrix f A w x else 0 := by
    simp [Matrix.mul_apply, tupMat]
  rw [hL]
  refine Eq.trans ?_ hR.symm
  rw [localizeMatrix_apply]
  by_cases hz : ∃ w, z = φ ∘ w
  · obtain ⟨w, rfl⟩ := hz
    rw [Finset.sum_eq_single w (fun y _ hy => by simp [show φ ∘ w ≠ φ ∘ y from fun e => hy (inj w y e).symm])
      (by simp)]
    simp only [↓reduceIte, localizeMatrix_apply]
    have hoff : EqualOffPorts f (φ ∘ w) (φ ∘ x) ↔ EqualOffPorts f w x := by
      constructor
      · intro h j hj; exact hφ (h j hj)
      · intro h j hj; simp [h j hj]
    by_cases ho : EqualOffPorts f w x
    · simp only [hoff.mpr ho, ho, ↓reduceIte]
      rw [show (φ ∘ w) ∘ ⇑f = φ ∘ (w ∘ ⇑f) from rfl, show (φ ∘ x) ∘ ⇑f = φ ∘ (x ∘ ⇑f) from rfl, key,
        Finset.sum_eq_single (w ∘ ⇑f) (fun y _ hy => by
          simp [show φ ∘ (w ∘ ⇑f) ≠ φ ∘ y from fun e => hy (inj _ _ e).symm]) (by simp)]
      simp
    · simp only [show ¬ EqualOffPorts f (φ ∘ w) (φ ∘ x) from fun h => ho (hoff.mp h), ho, ↓reduceIte]
  · have hz' : ∀ w, z ≠ φ ∘ w := fun w e => hz ⟨w, e⟩
    simp only [hz', ↓reduceIte, Finset.sum_const_zero]
    by_cases ho : EqualOffPorts f z (φ ∘ x)
    · simp only [ho, ↓reduceIte]
      rw [show (φ ∘ x) ∘ ⇑f = φ ∘ (x ∘ ⇑f) from rfl, key]
      refine Finset.sum_eq_zero fun w' _ => ?_
      have : z ∘ ⇑f ≠ φ ∘ w' := by
        intro hw'
        classical
        apply hz ⟨fun j => if hj : ∃ i, f i = j then w' hj.choose else x j, ?_⟩
        funext j
        by_cases hj : ∃ i, f i = j
        · simp only [Function.comp_apply, hj, dite_true]
          have hc := hj.choose_spec
          have := congrFun hw' hj.choose
          simp only [Function.comp_apply] at this
          rw [← this, hc]
        · simp only [Function.comp_apply, hj, dite_false]
          exact ho j (by rintro ⟨i, hi⟩; exact hj ⟨i, hi⟩)
      simp [this]
    · simp only [ho, ↓reduceIte]

end Pointwise

namespace CodeFamily

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (F : CodeFamily σ')
  (e : σ → σ')

/-- **The codes of the sorts `e s`**, with the same bases and crossings. -/
abbrev restrictSorts : CodeFamily σ where
  X s := F.X (e s)
  cross s t := F.cross (e s) (e t)
  unitary s t := F.unitary (e s) (e t)
  magic s t := F.magic (e s) (e t)
  unitFlip s t := F.unitFlip (e s) (e t)
  opposite s t := F.opposite (e s) (e t)
  braid s t u := F.braid (e s) (e t) (e u)
  fixesCopy s := F.fixesCopy (e s)

/-- **A carrier of the family is a carrier of the codes of some of its sorts.** -/
abbrev Carrier.restrictSorts {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    (F.restrictSorts e).Carrier Y where
  pass s := P.pass (e s)
  unitary s := P.unitary (e s)
  magic s := P.magic (e s)
  braid s t := P.braid (e s) (e t)

/-- **The frame of the codes of some sorts is the frame of the family on those sorts.** -/
theorem frameMul_restrictSorts : ∀ {N : ℕ} (w : Fin N → σ),
    (F.restrictSorts e).frameMul w = F.frameMul (e ∘ w)
  | 0, _ => rfl
  | N + 1, w => by
    funext z xy
    obtain ⟨x, y⟩ := xy
    rw [frameMul_succ]
    refine Eq.trans ?_ (frameMul_succ F (e ∘ w) z x y).symm
    simp only [frameMul_restrictSorts (fun i : Fin N => w i.succ)]
    rfl

/-- The composite multiplication of a family restricted along a map of sorts `e` equals that of the
    original family on the composed sort word `e ∘ w`. -/
theorem compMulOf_restrictSorts {N : ℕ} (w : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup (e ∘ w)) (Fin k) ℂ) :
    (F.restrictSorts e).compMulOf w ι = F.compMulOf (e ∘ w) ι := by
  unfold compMulOf
  rw [frameMul_restrictSorts]
  rfl

/-- The points of the codes of some sorts among the points of the family. -/
abbrev ptEmb : (F.restrictSorts e).Pt → F.Pt := fun p => ⟨e p.1, p.2⟩

variable {e}

/-- The embedding of points along an injective map of sorts is injective. -/
theorem ptEmb_injective (he : Function.Injective e) : Function.Injective (F.ptEmb e) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h
  have hst : s = t := he (congrArg Sigma.fst h)
  subst hst
  have : a = b := by
    have h2 := (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq h2
  rw [this]

/-- A point whose sort is in the image of `e` is an embedded point. -/
theorem exists_ptEmb (p : F.Pt) (s : σ) (h : p.1 = e s) : ∃ q, F.ptEmb e q = p :=
  ⟨⟨s, cast (congrArg F.X h) p.2⟩, Sigma.ext h.symm (cast_heq _ _)⟩

/-- The fused crossing of a restricted family is the fused crossing on embedded points. -/
theorem fusedCross_ptEmb (he : Function.Injective e) (a b c d : (F.restrictSorts e).Pt) :
    F.fusedCross (F.ptEmb e a, F.ptEmb e b) (F.ptEmb e c, F.ptEmb e d) =
      (F.restrictSorts e).fusedCross (a, b) (c, d) := by
  obtain ⟨t', y⟩ := a
  obtain ⟨s, a⟩ := b
  obtain ⟨s', b⟩ := c
  obtain ⟨t, z⟩ := d
  change F.fusedBlock ⟨e s, a⟩ ⟨e s', b⟩ ⟨e t', y⟩ ⟨e t, z⟩ =
    (F.restrictSorts e).fusedBlock ⟨s, a⟩ ⟨s', b⟩ ⟨t', y⟩ ⟨t, z⟩
  by_cases hs : s' = s
  · subst hs
    rw [F.fusedBlock_mk (e s') a b, (F.restrictSorts e).fusedBlock_mk s' a b]
    by_cases ht : t' = t
    · subst ht
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ (fun h => ht (he h)), blockDiagonal'_apply_ne _ _ _ ht]
  · rw [fusedBlock_ne F (show e s' ≠ e s from fun h => hs (he h)),
      fusedBlock_ne (F.restrictSorts e) (show s' ≠ s from hs)]
    rfl

/-- **The fused crossings are intertwined by the inclusion of the points.** -/
theorem fR_embMat (he : Function.Injective e) :
    F.fR * tupMat (K := Fin 2) (F.ptEmb e) = tupMat (K := Fin 2) (F.ptEmb e) * (F.restrictSorts e).fR := by
  ext u v
  rw [mul_tupMat_apply, fR_apply]
  by_cases hu : ∃ w, u = F.ptEmb e ∘ w
  · obtain ⟨w, rfl⟩ := hu
    refine Eq.trans ?_ (tupMat_mul_apply (F.ptEmb_injective he) _ w v).symm
    rw [fR_apply]
    exact F.fusedCross_ptEmb he _ _ _ _
  · have hu' : ∀ w, u ≠ F.ptEmb e ∘ w := fun w h => hu ⟨w, h⟩
    refine Eq.trans ?_ (tupMat_mul_apply_of_notMem _ _ u hu' v).symm
    by_contra hne
    have h1 : (F.ptEmb e (v 0)).1 = (u 1).1 := by
      by_contra h
      exact hne (F.fusedCross_eq_zero _ _ (Or.inl h))
    have h0 : (F.ptEmb e (v 1)).1 = (u 0).1 := by
      by_contra h
      exact hne (F.fusedCross_eq_zero _ _ (Or.inr h))
    obtain ⟨q0, hq0⟩ := F.exists_ptEmb (u 0) (v 1).1 h0.symm
    obtain ⟨q1, hq1⟩ := F.exists_ptEmb (u 1) (v 0).1 h1.symm
    apply hu' ![q0, q1]
    funext k
    fin_cases k
    · exact hq0.symm
    · exact hq1.symm

section Compare

variable (he : Function.Injective e)
include he

/-- **The coherent exchanges are intertwined by the inclusion of the points.** -/
theorem fρ_embMat (m : ℕ) (π : Perm (Fin (m + 2))) :
    F.fρ m π * tupMat (K := Fin (m + 2)) (F.ptEmb e) =
      tupMat (K := Fin (m + 2)) (F.ptEmb e) * (F.restrictSorts e).fρ m π := by
  let S : Submonoid (Perm (Fin (m + 2))) :=
    { carrier := {τ | F.fρ m τ * tupMat (K := Fin (m + 2)) (F.ptEmb e) =
        tupMat (K := Fin (m + 2)) (F.ptEmb e) * (F.restrictSorts e).fρ m τ}
      one_mem' := by
        change F.fρ m 1 * _ = _ * (F.restrictSorts e).fρ m 1
        rw [map_one, map_one, Matrix.one_mul, Matrix.mul_one]
      mul_mem' := by
        intro a b ha hb
        change F.fρ m a * _ = _ * (F.restrictSorts e).fρ m a at ha
        change F.fρ m b * _ = _ * (F.restrictSorts e).fρ m b at hb
        change F.fρ m (a * b) * _ = _ * (F.restrictSorts e).fρ m (a * b)
        rw [map_mul, map_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc] }
  have gen : Set.range (adjacentSwap (n := m + 1)) ⊆ S := by
    rintro _ ⟨i, rfl⟩
    change F.fρ m (adjacentSwap i) * _ = _ * (F.restrictSorts e).fρ m (adjacentSwap i)
    rw [fρ, fρ, physicalExchangeRepresentation_swap, physicalExchangeRepresentation_swap, placedExchange,
      placedExchange]
    exact localizeMatrix_intertwine (F.ptEmb_injective he) _ _ (F.fR_embMat he) _
  have closure := Submonoid.closure_le.mpr gen
  rw [adjacentSwap_closure] at closure
  exact closure (Submonoid.mem_top π)

/-- The coordinate-equality projections commute with the embedding matrix. -/
theorem coordinateEquality_embMat {K : Type} [Fintype K] [DecidableEq K] (a b : K) :
    coordinateEqualityProjection (C := F.Pt) (K := ℂ) a b * tupMat (K := K) (F.ptEmb e) =
      tupMat (K := K) (F.ptEmb e) * coordinateEqualityProjection (C := (F.restrictSorts e).Pt) (K := ℂ) a b := by
  ext z x
  simp only [coordinateEqualityProjection, diagonal_mul, mul_diagonal, tupMat, of_apply]
  by_cases hz : z = F.ptEmb e ∘ x
  · subst hz
    have : (F.ptEmb e (x a) = F.ptEmb e (x b)) ↔ x a = x b := (F.ptEmb_injective he).eq_iff
    simp [this]
  · simp [hz]

/-- Conjugating a coordinate-equality projection by a slot permutation commutes with the embedding. -/
theorem conj_embMat (m : ℕ) (π : Perm (Fin (m + 2))) :
    conjugateByPermutation (F.fρ m) π
        (coordinateEqualityProjection (C := F.Pt) (K := ℂ) (firstOfPair m) (secondOfPair m)) *
      tupMat (K := Fin (m + 2)) (F.ptEmb e) =
    tupMat (K := Fin (m + 2)) (F.ptEmb e) * conjugateByPermutation ((F.restrictSorts e).fρ m) π
        (coordinateEqualityProjection (C := (F.restrictSorts e).Pt) (K := ℂ) (firstOfPair m) (secondOfPair m)) := by
  rw [conjugateByPermutation, conjugateByPermutation, Matrix.mul_assoc, F.fρ_embMat he m π⁻¹,
    ← Matrix.mul_assoc, Matrix.mul_assoc (F.fρ m π), F.coordinateEquality_embMat he, ← Matrix.mul_assoc,
    F.fρ_embMat he m π]
  simp only [Matrix.mul_assoc]

/-- **The pair tests are intertwined by the inclusion of the points.** -/
theorem fTest_embMat (m : ℕ) (i j : Fin (m + 2)) :
    F.fTest m i j * tupMat (K := Fin (m + 2)) (F.ptEmb e) =
      tupMat (K := Fin (m + 2)) (F.ptEmb e) * (F.restrictSorts e).fTest m i j := by
  change physicalCopyPairTest F.fR F.fR_square F.fR_braid i j * _ =
    _ * physicalCopyPairTest (F.restrictSorts e).fR (F.restrictSorts e).fR_square (F.restrictSorts e).fR_braid i j
  unfold physicalCopyPairTest transportedPairTest
  split_ifs with h
  · rw [Matrix.one_mul, Matrix.mul_one]
  · exact F.conj_embMat he m _

/-- **The distinct-tuple projections are intertwined by the inclusion of the points.** -/
theorem fQ_embMat (m : ℕ) :
    F.fQ m * tupMat (K := Fin (m + 2)) (F.ptEmb e) = tupMat (K := Fin (m + 2)) (F.ptEmb e) * (F.restrictSorts e).fQ m := by
  let _ := F.eqRing m
  let _ := (F.restrictSorts e).eqRing m
  rw [F.fQ_eq_prod m, (F.restrictSorts e).fQ_eq_prod m]
  generalize (univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    change (1 : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) * _ = _ * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp, F.coe_mul_eqAlg, (F.restrictSorts e).coe_mul_eqAlg, Matrix.mul_assoc,
      ih, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    change (1 - F.fTest m p.1 p.2) * _ = _ * (1 - (F.restrictSorts e).fTest m p.1 p.2)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, F.fTest_embMat he]

/-- **The sector of the sorts `e ∘ w` is the inclusion of the sector of `w`.** -/
theorem sectorMat_restrictSorts {N : ℕ} (w : Fin N → σ) :
    F.sectorMat (e ∘ w) = tupMat (K := Fin N) (F.ptEmb e) * (F.restrictSorts e).sectorMat w := by
  ext z x
  simp only [sectorMat, tupMat, Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((F.restrictSorts e).sectorEmb w x) (fun j _ hj => by simp [hj]) (by simp)]
  simp only [ite_true]
  rfl

/-- **The regular projection of the codes of some sorts is the regular projection of the family on
those sorts** (`e` injective). -/
theorem regularProjectionOn_restrictSorts {m : ℕ} (w : Fin (m + 2) → σ) :
    (F.restrictSorts e).regularProjectionOn w = F.regularProjectionOn (e ∘ w) := by
  change ((F.restrictSorts e).sectorMat w)ᴴ * (F.restrictSorts e).fQ m * (F.restrictSorts e).sectorMat w =
    (F.sectorMat (e ∘ w))ᴴ * F.fQ m * F.sectorMat (e ∘ w)
  rw [F.sectorMat_restrictSorts he w, conjTranspose_mul, Matrix.mul_assoc _ (F.fQ m), ← Matrix.mul_assoc (F.fQ m),
    F.fQ_embMat he m]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tupMat (K := Fin (m + 2)) (F.ptEmb e))ᴴ, tupMat_iso (F.ptEmb_injective he),
    Matrix.one_mul]

end Compare

end CodeFamily

end SymPlGH.Evaluation.Frames

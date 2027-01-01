module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotCount
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TailExpect
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordFactor

/-!
# Site operators carried to the reordered factor word

See Section 15.

For a word `w` of sites and an order `π` of the positions of its factor word `u`, the unitary
`T = R V` (`blockT`) carries the vectors of `w` to the reordered factor word. Conjugation by `T`
carries:

* the grading of `w` to the grading of the reordered word (`blockT_grading`);
* the graded embedding at the site `p` of `W M W^*`, for an operator `M` of the slots of `p`, to an
  algebra map `Φ_p` of the operators of the slots (`siteΦ`), which sends the graded embedding at the
  slot `j` to the graded embedding at the new position of `p · width + j` (`siteΦ_embedH`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open Algebra.Super (IsHom evenPart oddPart gradingOp)

variable {S : SiteAlphabet}

/-! ### Gradings -/

/-- The total parity of a spin index is the sum of its list parities. -/
theorem tot_eq_sum : ∀ {u : List (Fin S.types)} (a : SpinIdx S u),
    tot a = ((List.range u.length).map (parL u (idxList a))).sum
  | [], _ => rfl
  | f :: u, a => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      idxList_cons, parL_cons_zero]
    change S.parity f a.1.val + tot a.2 = _
    rw [tot_eq_sum a.2]
    congr 2
    exact List.map_congr_left fun k _ => (parL_cons_succ f u _ _ k).symm

/-- Relabelling by a permutation preserves the total parity. -/
theorem tot_relabel {u : List (Fin S.types)} {π : List ℕ} (hπ : π.Perm (List.range u.length))
    (z : SpinIdx S (relabelWord π u)) : tot z = tot (unrelI hπ z) := by
  have hlen : π.length = u.length := by rw [hπ.length_eq, List.length_range]
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  rw [tot_eq_sum, tot_eq_sum, ← rel_unrelI hπ z, length_relabelWord hπ]
  set Y := idxList (unrelI hπ z)
  have h1 : (List.range u.length).map (parL (relabelWord π u) (relabelLetters π Y)) =
      π.map (parL u Y) := by
    conv_rhs => rw [← Koszul.map_getD_range π]
    rw [List.map_map, hlen]
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < π.length := by rw [hlen]; exact List.mem_range.mp hk
    have hp : π[k] < u.length := (mem_order hπ).mp (List.getElem_mem hk')
    have := parL_relabel hπ Y hp
    rw [hnd.idxOf_getElem] at this
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ hk', this]
  rw [h1, (hπ.map _).sum_eq]

/-- The reordering matrix carries the grading of a word to the grading of the relabelled word. -/
theorem reorder_grading {u : List (Fin S.types)} {π : List ℕ} (hπ : π.Perm (List.range u.length)) :
    reorderMat π u * wordGrading u * (reorderMat π u)ᴴ = wordGrading (relabelWord π u) := by
  ext z z'
  rw [reorderMat_conj_apply hπ]
  simp only [wordGrading, diagonal_apply]
  by_cases h : z = z'
  · subst h
    rw [ite_of rfl, ite_of rfl, tot_relabel hπ z]
    rw [show kzSign π u (unrelI hπ z) * Algebra.Super.sgn (tot (unrelI hπ z)) * kzSign π u (unrelI hπ z) =
      (kzSign π u (unrelI hπ z) * kzSign π u (unrelI hπ z)) * Algebra.Super.sgn (tot (unrelI hπ z)) by ring,
      kzSign_mul_self, one_mul]
  · rw [ite_of_not (fun e => h (unrelI_injective hπ e)), ite_of_not h]
    ring

/-- The grading of a concatenated word. -/
theorem wordGrading_append (u₁ u₂ : List (Fin S.types)) :
    wordGrading (u₁ ++ u₂) = (gradW u₁ 1 ⊗ₖ wordGrading u₂).submatrix (appEquiv u₁ u₂) (appEquiv u₁ u₂) := by
  ext y y'
  simp only [wordGrading, gradW, submatrix_apply, kroneckerMap_apply, diagonal_apply, one_mul]
  have hiff : y = y' ↔ (appEquiv u₁ u₂ y).1 = (appEquiv u₁ u₂ y').1 ∧
      (appEquiv u₁ u₂ y).2 = (appEquiv u₁ u₂ y').2 := by
    rw [← Prod.ext_iff, (appEquiv u₁ u₂).injective.eq_iff]
  by_cases h : y = y'
  · subst h
    simp only [ite_true]
    rw [show tot y = tot (appEquiv u₁ u₂ y).1 + tot (appEquiv u₁ u₂ y).2 from tot_splitIdx u₁ u₂ y,
      Algebra.Super.sgn_add]
  · have := hiff.not.mp h
    rw [ite_of_not h]
    by_cases h1 : (appEquiv u₁ u₂ y).1 = (appEquiv u₁ u₂ y').1
    · rw [ite_of_not (fun h2 => this ⟨h1, h2⟩), mul_zero]
    · rw [ite_of_not h1, zero_mul]

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
  {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F)

/-- The transport matrix carries the grading of a word to the grading of its factor word. -/
theorem transport_grading : ∀ w : List (Fin S.types),
    transportMat Z w * wordGrading w * (transportMat Z w)ᴴ = wordGrading (fw Z w)
  | [] => by
    have h1 : ∀ a : SpinIdx S [], tot a = 0 := fun _ => rfl
    have h2 : ∀ a : SpinIdx Z.S' (fw Z []), tot a = 0 := fun _ => rfl
    have g1 : wordGrading ([] : List (Fin S.types)) = 1 := by
      ext a b; rw [wordGrading, diagonal_apply, h1, Algebra.Super.sgn_zero, Matrix.one_apply]
    have g2 : wordGrading (fw Z []) = 1 := by
      ext a b; rw [wordGrading, diagonal_apply, h2, Algebra.Super.sgn_zero, Matrix.one_apply]
    rw [g1, Matrix.mul_one, (transportMat_unitary Z []).2, g2]
  | t :: w => by
    rw [wordGrading_cons]
    refine (conj_submatrix (consEquiv Z t w) _ _).trans ?_
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_conjTranspose,
      W_conj_gradPow, transport_grading w]
    exact (wordGrading_append (fac Z t) (fw Z w)).symm

/-- The factor word of `w` has length `|w| · width`. -/
theorem length_fw : ∀ w : List (Fin S.types), (fw Z w).length = w.length * Z.width
  | [] => by simp [fw]
  | t :: w => by
    rw [fw, List.length_append, length_fac, length_fw w, List.length_cons]; ring

/-- The factor word at `p · width + j` is factor `j` of site `p`. -/
theorem fw_getElem? : ∀ (w : List (Fin S.types)) (p : ℕ) (hp : p < w.length) (j : ℕ), j < Z.width →
    (fw Z w)[p * Z.width + j]? = (fac Z w[p])[j]?
  | [], _, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | t :: w, 0, _, j, hj => by
    simp only [zero_mul, zero_add]
    change (fac Z t ++ fw Z w)[j]? = (fac Z t)[j]?
    rw [List.getElem?_append_left (by rw [length_fac]; exact hj)]
  | t :: w, p + 1, hp, j, hj => by
    have hp' : p < w.length := by simpa using hp
    change (fac Z t ++ fw Z w)[(p + 1) * Z.width + j]? = (fac Z (w[p]'hp'))[j]?
    rw [List.getElem?_append_right (by rw [length_fac]; nlinarith), length_fac,
      show (p + 1) * Z.width + j - Z.width = p * Z.width + j by rw [add_mul, one_mul]; omega]
    exact fw_getElem? w p hp' j hj

/-- The factor word at `p · width + j` is the `j`-th factor of the `p`-th letter. -/
theorem fw_getElem (w : List (Fin S.types)) (p : ℕ) (hp : p < w.length) (j : ℕ) (hj : j < Z.width)
    (h : p * Z.width + j < (fw Z w).length) :
    (fw Z w)[p * Z.width + j] = (fac Z w[p])[j]'(by rw [length_fac]; exact hj) := by
  have := fw_getElem? Z w p hp j hj
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by rw [length_fac]; exact hj)] at this
  exact Option.some.inj this

/-- Conjugating the compression by `W` back by `W` recovers the site operator. -/
theorem W_cnjBy (t : Fin S.types) (x : SiteMat S t) : Z.W t * cnjBy (Z.W t) x * (Z.W t)ᴴ = x := by
  unfold cnjBy
  rw [show Z.W t * ((Z.W t)ᴴ * x * Z.W t) * (Z.W t)ᴴ =
      (Z.W t * (Z.W t)ᴴ) * x * (Z.W t * (Z.W t)ᴴ) by simp only [Matrix.mul_assoc],
    (Z.unitary t).2, Matrix.one_mul, Matrix.mul_one]

/-- Compressing by `W` the conjugate of `M` by `W` recovers `M`. -/
theorem cnjBy_W (t : Fin S.types)
    (M : Matrix (SpinIdx Z.S' (fac Z t)) (SpinIdx Z.S' (fac Z t)) ℂ) :
    cnjBy (Z.W t) (Z.W t * M * (Z.W t)ᴴ) = M := by
  unfold cnjBy
  rw [show (Z.W t)ᴴ * (Z.W t * M * (Z.W t)ᴴ) * Z.W t = ((Z.W t)ᴴ * Z.W t) * M * ((Z.W t)ᴴ * Z.W t) by
    simp only [Matrix.mul_assoc], (Z.unitary t).1, Matrix.one_mul, Matrix.mul_one]

/-! ### Conjugations as algebra maps -/

/-- Conjugation by a unitary rectangular matrix as an algebra map. -/
def conjMatAlg {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (T : Matrix m n ℂ)
    (h1 : Tᴴ * T = 1) (h2 : T * Tᴴ = 1) : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ where
  toFun x := T * x * Tᴴ
  map_one' := by rw [Matrix.mul_one, h2]
  map_mul' x y := by
    rw [show T * x * Tᴴ * (T * y * Tᴴ) = T * x * (Tᴴ * T) * y * Tᴴ by simp only [Matrix.mul_assoc],
      h1, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h2]

/-- The conjugation algebra map of a unitary `T` sends `x` to `T x Tᴴ`. -/
theorem conjMatAlg_apply {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (T : Matrix m n ℂ) (h1 : Tᴴ * T = 1) (h2 : T * Tᴴ = 1) (x : Matrix n n ℂ) :
    conjMatAlg T h1 h2 x = T * x * Tᴴ := rfl

variable {w : List (Fin S.types)} {π : List ℕ} (hπ : π.Perm (List.range (fw Z w).length))

/-- The transport of a block to the reordered factor word. -/
def blockT (π : List ℕ) (w : List (Fin S.types)) :
    Matrix (SpinIdx Z.S' (relabelWord π (fw Z w))) (SpinIdx S w) ℂ :=
  reorderMat π (fw Z w) * transportMat Z w

include hπ in
/-- The block transport is unitary. -/
theorem blockT_unitary : (blockT Z π w)ᴴ * blockT Z π w = 1 ∧ blockT Z π w * (blockT Z π w)ᴴ = 1 := by
  obtain ⟨r1, r2⟩ := reorderMat_unitary (u := fw Z w) hπ
  obtain ⟨v1, v2⟩ := transportMat_unitary Z w
  unfold blockT
  constructor
  · rw [conjTranspose_mul, show (transportMat Z w)ᴴ * (reorderMat π (fw Z w))ᴴ *
        (reorderMat π (fw Z w) * transportMat Z w) =
        (transportMat Z w)ᴴ * ((reorderMat π (fw Z w))ᴴ * reorderMat π (fw Z w)) * transportMat Z w by
      simp only [Matrix.mul_assoc], r1, Matrix.mul_one, v1]
  · rw [conjTranspose_mul, show reorderMat π (fw Z w) * transportMat Z w *
        ((transportMat Z w)ᴴ * (reorderMat π (fw Z w))ᴴ) =
        reorderMat π (fw Z w) * (transportMat Z w * (transportMat Z w)ᴴ) * (reorderMat π (fw Z w))ᴴ by
      simp only [Matrix.mul_assoc], v2, Matrix.mul_one, r2]

include hπ in
/-- The block transport carries the grading to the grading of the reordered factor word. -/
theorem blockT_grading :
    blockT Z π w * wordGrading w * (blockT Z π w)ᴴ = wordGrading (relabelWord π (fw Z w)) := by
  unfold blockT
  rw [conjTranspose_mul, show reorderMat π (fw Z w) * transportMat Z w * wordGrading w *
      ((transportMat Z w)ᴴ * (reorderMat π (fw Z w))ᴴ) =
      reorderMat π (fw Z w) * (transportMat Z w * wordGrading w * (transportMat Z w)ᴴ) *
        (reorderMat π (fw Z w))ᴴ by simp only [Matrix.mul_assoc],
    transport_grading, reorder_grading hπ]

/-- **A site operator on the reordered factor word**: `M ↦ T · embedAt_p (W M W^*) · T^*`. -/
def siteΦ (p : Fin w.length) :
    Matrix (SpinIdx Z.S' (fac Z w[p])) (SpinIdx Z.S' (fac Z w[p])) ℂ →ₐ[ℂ]
      Matrix (SpinIdx Z.S' (relabelWord π (fw Z w))) (SpinIdx Z.S' (relabelWord π (fw Z w))) ℂ :=
  (conjMatAlg (blockT Z π w) (blockT_unitary Z hπ).1 (blockT_unitary Z hπ).2).comp
    ((PairWord.embedAlg w p).comp (conjMatAlg (Z.W w[p]) (Z.unitary w[p]).1 (Z.unitary w[p]).2))

/-- The site map of a conjugated operator is the block transport of its embedding. -/
theorem siteΦ_cnj (p : Fin w.length) (x : SiteMat S w[p]) :
    siteΦ Z hπ p (cnjBy (Z.W w[p]) x) = blockT Z π w * embedAt w p x * (blockT Z π w)ᴴ := by
  simp only [siteΦ, AlgHom.comp_apply, conjMatAlg_apply, W_cnjBy]
  rfl

/-- **A graded embedding at a slot of the site `p`, carried to the reordered factor word.** -/
theorem siteΦ_embedH (p : Fin w.length) {j : ℕ} (hj : j < Z.width) {e : ZMod 2} {y : ℕ → ℕ → ℂ}
    (hy : SlotHomAt (fac Z w[p]) j e y) :
    siteΦ Z hπ p (embedH (fac Z w[p]) j e y) =
      embedH (relabelWord π (fw Z w)) (π.idxOf (p * Z.width + j)) e y := by
  set x := Z.W w[p] * embedH (fac Z w[p]) j e y * (Z.W w[p])ᴴ with hxdef
  have hcx : cnjBy (Z.W w[p]) x = embedH (fac Z w[p]) j e y := cnjBy_W Z w[p] _
  have hMhom : IsHom (PairWord.wpar (fac Z w[p])) e (embedH (fac Z w[p]) j e y) :=
    isHom_embedH hy.1 hy.2
  have hx : IsHom (sitePar S w[p]) e x := by
    apply isHom_of_conj
    apply cnjBy_injective Z w[p]
    rw [← cnjBy_grading, hcx, cnjBy_smul, hcx]
    exact hMhom.conj
  have h1 : siteΦ Z hπ p (embedH (fac Z w[p]) j e y) = blockT Z π w * embedAt w p x * (blockT Z π w)ᴴ := by
    simp only [siteΦ, AlgHom.comp_apply, conjMatAlg_apply]
    rfl
  have hlt : p * Z.width + j < (fw Z w).length := by
    rw [length_fw]; nlinarith [p.isLt]
  have hty := fw_getElem Z w p p.isLt j hj hlt
  have hslot : SlotHom (fw Z w)[p * Z.width + j] e y := by rw [hty]; exact hy.2
  rw [h1, ShiftClock.embedAt_homog w p x e hx, blockT, conjTranspose_mul,
    show reorderMat π (fw Z w) * transportMat Z w * embedH w p e (natMat x) *
        ((transportMat Z w)ᴴ * (reorderMat π (fw Z w))ᴴ) =
      reorderMat π (fw Z w) * (transportMat Z w * embedH w p e (natMat x) * (transportMat Z w)ᴴ) *
        (reorderMat π (fw Z w))ᴴ by simp only [Matrix.mul_assoc],
    transportMat_conj Z e y j hj w p p.isLt x hcx, reorder_embedH hπ e y _ hlt hslot]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap

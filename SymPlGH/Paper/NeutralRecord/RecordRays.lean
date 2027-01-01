module

public import SymPlGH.Hardness.Ordinary.RecordEntries
public import SymPlGH.Hardness.Ordinary.RecordReduction
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables
public import SymPlGH.Paper.NeutralRecord.CouponTorsion
public import SymPlGH.Paper.NeutralRecord.RecordValue
public import SymPlGH.Paper.NeutralRecord.RecordGen
public import SymPlGH.Paper.NeutralRecord.RecordWords
public import SymPlGH.Paper.NeutralRecord.RecordTable
public import SymPlGH.Paper.NeutralRecord.RecordEntries

/-!
# Rays of the records (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

See Section 38. On the outer labels of two
live words `w, w'` placed in the tag slots, the first word read in each block
and the second reversed (`pairList_neutral`), the record table has the entry of the
pair (`recTab_place_neutral`): the table is the placement of its values along this
injective encoding. On the diagonal the entry is `m^{-2k}` times the record of
the reversed word (`recTab_diag_record_neutral`). Hence the pointwise powers of the
records have finitely many rays (`record_rays_neutral`): the encoded table is a member
of the calculus on outer wires, which has a literal crossing and finitely many
rays, and the records are obtained from it by restriction to the diagonal,
a nonzero factor and extension by zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual Moments Chart
open scoped BigOperators ComplexConjugate Classical

section Lists

/-- Flattening blocks of a fixed length is injective. -/
theorem flatten_ofFn_inj_neutral {α : Type} {n : ℕ} : ∀ (k : ℕ) (b b' : Fin k → List α),
    (∀ i, (b i).length = n) → (∀ i, (b' i).length = n) →
      (List.ofFn b).flatten = (List.ofFn b').flatten → b = b'
  | 0, b, b', _, _, _ => funext fun i => i.elim0
  | k + 1, b, b', hb, hb', h => by
    rw [Residual.flatten_ofFn_succ, Residual.flatten_ofFn_succ] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by
      rw [Residual.length_flatten_ofFn _ fun i => hb _, Residual.length_flatten_ofFn _ fun i => hb' _])
    have ih := flatten_ofFn_inj_neutral k _ _ (fun i => hb _) (fun i => hb' _) h1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h2
    · exact congrFun ih j

/-- Cutting the flattening of `k` blocks of length `n` into blocks recovers the blocks. -/
theorem oBlocks_flatten_neutral {α : Type} {n k : ℕ} (b : Fin k → List α) (hb : ∀ i, (b i).length = n) :
    oBlocks_neutral k n (List.ofFn b).flatten = b :=
  flatten_ofFn_inj_neutral k _ _ (length_oBlocks_neutral (Residual.length_flatten_ofFn b hb)) hb
    (flatten_oBlocks_neutral k _ (Residual.length_flatten_ofFn b hb))

/-- Projective rays of the image of a set under a linear map. -/
theorem finite_rays_image_neutral {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ : V →ₗ[ℂ] W) {S : Set V} (fin : (projectiveRay ℂ '' S).Finite) :
    (projectiveRay ℂ '' (φ '' S)).Finite := by
  refine (fin.image fun U => U.map φ).subset ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨projectiveRay ℂ v, ⟨v, hv, rfl⟩, by simp [projectiveRay, Submodule.map_span, Set.image_singleton]⟩

end Lists

section Words

variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

/-- A word containing a zero matrix has zero word product. -/
theorem wordProd_eq_zero_neutral (T : ι → Matrix n n R) : ∀ (k : ℕ) (w : Fin k → ι), (∃ i, T (w i) = 0) →
    wordProd T k w = 0
  | 0, _, ⟨i, _⟩ => i.elim0
  | k + 1, w, ⟨i, hi⟩ => by
    simp only [wordProd]
    by_cases hl : i = Fin.last k
    · rw [← hl, hi, Matrix.mul_zero]
    · rw [wordProd_eq_zero_neutral T k _ ⟨i.castPred hl, by simpa using hi⟩, Matrix.zero_mul]

end Words

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The chart record of a word containing a dead tag is zero. -/
theorem chartRecord_dead_neutral {k : ℕ} {w : Fin k → D.F.Tag} (h : ∃ i, D.F.G (w i) = 0) :
    chartRecord_neutral D k w = 0 := by
  obtain ⟨i, hi⟩ := h
  unfold chartRecord_neutral
  split_ifs
  · rw [wordProd_eq_zero_neutral D.F.R k w ⟨i, r_dead_neutral D hi⟩]
    simp
  · rfl

/-- The outer labels of two words of tags in the tag slots of the cyclic word. -/
def pairList_neutral (k : ℕ) (w w' : Fin k → D.F.Tag) : List (Fin C.h) :=
  (List.ofFn fun j => List.ofFn (enc (w j)) ++ (List.ofFn (enc (w' j))).reverse).flatten

/-- The pair list of two words of length `k` has length `2 k t₀`. -/
theorem length_pairList_neutral (k : ℕ) (w w' : Fin k → D.F.Tag) : (pairList_neutral D enc k w w').length = k * (2 * t₀) :=
  Residual.length_flatten_ofFn _ fun j => by simp; omega

/-- The blocks of the pair list are the encodings of the tags of the first word followed by the
    reversed encodings of the second. -/
theorem oBlocks_pairList_neutral (k : ℕ) (w w' : Fin k → D.F.Tag) :
    oBlocks_neutral k (2 * t₀) (pairList_neutral D enc k w w') =
      fun j => List.ofFn (enc (w j)) ++ (List.ofFn (enc (w' j))).reverse :=
  oBlocks_flatten_neutral _ fun j => by simp; omega

/-- The encoding of a pair of live words. -/
def enc2_neutral (k : ℕ) (p : LiveWord_neutral D k × LiveWord_neutral D k) : Fin (k * (2 * t₀)) → Fin C.h :=
  fun i => (pairList_neutral D enc k p.1.1 p.2.1).get (Fin.cast (length_pairList_neutral D enc k _ _).symm i)

/-- The list of the paired encoding is the pair list of the two words. -/
theorem ofFn_enc2_neutral (k : ℕ) (p : LiveWord_neutral D k × LiveWord_neutral D k) :
    List.ofFn (enc2_neutral D enc k p) = pairList_neutral D enc k p.1.1 p.2.1 := by
  apply List.ext_get (by simp [length_pairList_neutral])
  intro n h1 h2
  simp [enc2_neutral]

variable (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
include enc_inj

/-- The paired encoding of live words is injective. -/
theorem enc2_injective_neutral (k : ℕ) : Function.Injective (enc2_neutral D enc k) := by
  intro p p' h
  have h1 := congrArg List.ofFn h
  rw [ofFn_enc2_neutral, ofFn_enc2_neutral] at h1
  have h2 := congrArg (oBlocks_neutral k (2 * t₀)) h1
  rw [oBlocks_pairList_neutral, oBlocks_pairList_neutral] at h2
  have hj : ∀ j, p.1.1 j = p'.1.1 j ∧ p.2.1 j = p'.2.1 j := by
    intro j
    obtain ⟨e1, e2⟩ := List.append_inj (congrFun h2 j) (by simp)
    exact ⟨enc_inj _ _ (p.1.2 j) (p'.1.2 j) (List.ofFn_injective e1),
      enc_inj _ _ (p.2.2 j) (p'.2.2 j) (List.ofFn_injective (List.reverse_injective e2))⟩
  exact Prod.ext (Subtype.ext (funext fun j => (hj j).1)) (Subtype.ext (funext fun j => (hj j).2))

omit enc_inj in
/-- A nonzero pair coefficient forces the tag tuples to be the encodings of two live tags. -/
theorem pairCoef_ne_zero_neutral {p : D.F.Tag × D.F.Tag} {za zr : List (Fin C.h)} (h : pairCoef_neutral D enc p za zr ≠ 0) :
    List.ofFn (enc p.1) = za ∧ List.ofFn (enc p.2) = zr.reverse ∧ D.F.G p.1 ≠ 0 ∧ D.F.G p.2 ≠ 0 := by
  unfold pairCoef_neutral encInd_neutral at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h'; simp [h'] at h
  · by_contra h'; simp [h'] at h
  · intro h'; rw [gPair_dead_neutral D (Or.inl h')] at h; simp at h
  · intro h'; rw [gPair_dead_neutral D (Or.inr h')] at h; simp at h

omit enc_inj in
/-- **The record table is placed along the encoding of pairs of live words.** -/
theorem recTab_place_neutral (k : ℕ) (a : Fin (k * (2 * t₀)) → Fin C.h) :
    recTab_neutral D enc k (List.ofFn a) =
      placeAlong (enc2_neutral D enc k) (fun p => recTab_neutral D enc k (pairList_neutral D enc k p.1.1 p.2.1)) a := by
  simp only [placeAlong, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hex
  · have hc := Classical.choose_spec hex
    rw [show recTab_neutral D enc k (List.ofFn a) =
      recTab_neutral D enc k (List.ofFn (enc2_neutral D enc k (Classical.choose hex))) by rw [hc], ofFn_enc2_neutral]
  · rw [recTab_eq_neutral]
    refine Finset.sum_eq_zero fun pw _ => ?_
    by_contra hne
    have hcoef : ∀ j, pairCoef_neutral D enc (pw j) ((oBlocks_neutral k (2 * t₀) (List.ofFn a) j).take t₀)
        ((oBlocks_neutral k (2 * t₀) (List.ofFn a) j).drop t₀) ≠ 0 := fun j h0 =>
      hne (by rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul])
    have hlen : (List.ofFn a).length = k * (2 * t₀) := List.length_ofFn
    have hb := length_oBlocks_neutral hlen
    let p : LiveWord_neutral D k × LiveWord_neutral D k :=
      (⟨fun j => (pw j).1, fun j => (pairCoef_ne_zero_neutral D enc (hcoef j)).2.2.1⟩,
        ⟨fun j => (pw j).2, fun j => (pairCoef_ne_zero_neutral D enc (hcoef j)).2.2.2⟩)
    apply hex
    refine ⟨p, List.ofFn_injective ?_⟩
    rw [ofFn_enc2_neutral, ← flatten_oBlocks_neutral k _ hlen]
    unfold pairList_neutral
    congr 2
    funext j
    obtain ⟨e1, e2, -, -⟩ := pairCoef_ne_zero_neutral D enc (hcoef j)
    rw [e1, e2, List.reverse_reverse, List.take_append_drop]

/-- The entry of the record table on the diagonal. -/
theorem recTab_diag_neutral (k : ℕ) (w : LiveWord_neutral D k) :
    recTab_neutral D enc k (pairList_neutral D enc k w.1 w.1) =
      (((2 : ℂ) ^ C.e)⁻¹ ^ 2) ^ k * (∏ j, gPair_neutral D (w.1 j) (w.1 j)) *
        (Matrix.trace (wordProd (rHat_neutral D) k w.1) * conj (Matrix.trace (wordProd (rHat_neutral D) k w.1))) := by
  rw [recTab_eq_neutral, oBlocks_pairList_neutral]
  have hb : ∀ j, (List.ofFn (enc (w.1 j)) ++ (List.ofFn (enc (w.1 j))).reverse).take t₀ =
      List.ofFn (enc (w.1 j)) ∧
      (List.ofFn (enc (w.1 j)) ++ (List.ofFn (enc (w.1 j))).reverse).drop t₀ =
        (List.ofFn (enc (w.1 j))).reverse := fun j =>
    ⟨List.take_left' (by simp), List.drop_left' (by simp)⟩
  simp only [fun j => (hb j).1, fun j => (hb j).2]
  rw [Finset.sum_eq_single (fun j => (w.1 j, w.1 j))]
  · simp only [pairCoef_neutral, encInd_neutral, List.reverse_reverse, and_self, ↓reduceIte, one_mul, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro pw _ hpw
    by_contra hne
    apply hpw
    funext j
    have hc : pairCoef_neutral D enc (pw j) (List.ofFn (enc (w.1 j))) (List.ofFn (enc (w.1 j))).reverse ≠ 0 :=
      fun h0 => hne (by rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul])
    obtain ⟨e1, e2, g1, g2⟩ := pairCoef_ne_zero_neutral D enc hc
    rw [List.reverse_reverse] at e2
    exact Prod.ext (enc_inj _ _ g1 (w.2 j) (List.ofFn_injective e1))
      (enc_inj _ _ g2 (w.2 j) (List.ofFn_injective e2))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The diagonal entry is the record of the reversed word.** -/
theorem recTab_diag_record_neutral (k : ℕ) (w : LiveWord_neutral D (k + 1)) :
    recTab_neutral D enc (k + 1) (pairList_neutral D enc (k + 1) w.1 w.1) =
      (((2 : ℂ) ^ C.e)⁻¹ ^ 2) ^ (k + 1) * D.F.φ (chartRecord_neutral D (k + 1) (fun i => w.1 (Fin.rev i))) := by
  rw [recTab_diag_neutral D enc enc_inj, trace_wordProd_rHat_neutral]
  have hw : ∏ j, gPair_neutral D (w.1 j) (w.1 j) = D.F.φ (∏ i, recordWeight_neutral D (w.1 (Fin.rev i))) := by
    rw [map_prod, ← Equiv.prod_comp Fin.revPerm (fun j => gPair_neutral D (w.1 j) (w.1 j))]
    exact Finset.prod_congr rfl fun i _ => gPair_self_neutral D _ (w.2 _)
  rw [hw]
  unfold chartRecord_neutral
  split_ifs with hm
  · simp only [← D.σ_conj, map_mul]
    ring
  · simp

omit enc_inj in
/-- Extension by zero from live words, reading the reversed word. -/
def extRev_neutral (k : ℕ) : (LiveWord_neutral D k → ℂ) →ₗ[ℂ] ((Fin k → D.F.Tag) → ℂ) where
  toFun f w := if h : ∀ i, D.F.G (w i) ≠ 0 then f ⟨fun i => w (Fin.rev i), fun i => h _⟩ else 0
  map_add' f g := by
    funext w
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

omit enc_inj in
/-- The powers of the empty-word record lie on finitely many rays. -/
theorem rays_zero_words_neutral :
    (projectiveRay ℂ '' Set.range (fun j : ℕ => fun w : Fin 0 → D.F.Tag =>
      D.F.φ (chartRecord_neutral D 0 w) ^ (j + 1))).Finite := by
  set f := fun j : ℕ => fun w : Fin 0 → D.F.Tag => D.F.φ (chartRecord_neutral D 0 w) ^ (j + 1) with hf
  refine ((Set.finite_singleton (projectiveRay ℂ (f 0))).insert ⊥).subset ?_
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  set w₀ : Fin 0 → D.F.Tag := fun i => i.elim0
  have hw : ∀ w : Fin 0 → D.F.Tag, w = w₀ := fun w => funext fun i => i.elim0
  by_cases h0 : D.F.φ (chartRecord_neutral D 0 w₀) = 0
  · left
    rw [projectiveRay_eq_bot_iff]
    funext w
    simp [hf, hw w, h0]
  · right
    have e : f j = (D.F.φ (chartRecord_neutral D 0 w₀) ^ j) • f 0 := by
      funext w
      simp only [hf, hw w, Pi.smul_apply, smul_eq_mul, zero_add, pow_one]
      ring
    rw [e]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (pow_ne_zero _ h0)) _

/-- **The pointwise powers of the records have finitely many rays.** -/
theorem record_rays_neutral (conjι : ∀ z : D.F.K', ∃ z', D.F.φ z' = conj (D.F.φ z))
    (noPump : ResidualNoPump C D.F.φ) (torsion : ResidualTorsion C D.F.φ)
    {Kg : List (Fin C.h × Fin C.s) → ℂ} (hKg : Kg ∈ (residualCalculus C D.F.φ).mem (2 * t₀ + 4))
    (hKv : ∀ l, l.length = 2 * t₀ + 4 → Kg l = (kCount_neutral C t₀ : ℂ) * kF_neutral D enc l)
    {κ : ℂ} (hκ : κ ≠ 0) {χ : List (Fin C.h × Fin C.s) → ℂ} (hχ : χ ∈ (residualCalculus C D.F.φ).mem 4)
    (cross : ∀ a b c d : Fin C.h × Fin C.s, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0)
    {κP : ℂ} (hκP : κP ≠ 0) {proj : List (Fin C.h × Fin C.s) → ℂ}
    (hproj : proj ∈ (residualCalculus C D.F.φ).mem 2)
    (eproj : ∀ a b : Fin C.h × Fin C.s, proj [a, b] = κP * if a.1 = b.1 then 1 else 0)
    {κO : ℂ} (hκO : κO ≠ 0) {cr : List (Fin C.h × Fin C.s) → ℂ} (hcr : cr ∈ (residualCalculus C D.F.φ).mem 4)
    (ecr : ∀ a b c d : Fin C.h × Fin C.s, cr [a, b, c, d] = κO * if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0)
    (k : ℕ) :
    (projectiveRay ℂ '' Set.range (fun j : ℕ => fun w : Fin k → D.F.Tag =>
      D.F.φ (chartRecord_neutral D k w) ^ (j + 1))).Finite := by
  rcases k with _ | k
  · exact rays_zero_words_neutral D
  have : Nonempty (Fin C.s) := ⟨⟨0, C.s_pos⟩⟩
  set Q := residualCalculus C D.F.φ
  obtain ⟨c, hc, hcv⟩ := exists_recordCycle_neutral D enc Q hKg hKv hχ cross hproj eproj (k + 1)
  have hS : (Fintype.card (Fin C.s) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp; exact C.s_pos.ne')
  have hcf : copyFactor_neutral C t₀ κP κ ≠ 0 := by
    unfold copyFactor_neutral
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hκP (pow_ne_zero _ hκ))
      (pow_ne_zero _ hS))) (pow_ne_zero _ hS)) (Nat.cast_ne_zero.mpr kCount_ne_zero_neutral)
  have hg : recTab_neutral D enc (k + 1) ∈ (outerCalculus Q hκP hproj eproj).mem ((k + 1) * (2 * t₀)) :=
    ⟨_, pow_ne_zero (k + 1) hcf, Q.congr hc fun l hl => by rw [hcv l hl]; rfl⟩
  have hcrossB := crossB_mem Q hκP hproj eproj hκO hcr ecr
  have finO := outerCalculus_rays Q hκP hproj eproj _
    (residualCalculus_finiteRays C D.F.φ conjι noPump torsion ((k + 1) * (2 * t₀)))
  have hSch := schurRays_of_encoded (outerCalculus Q hκP hproj eproj) hcrossB crossB_isCrossing finO
    (enc2_injective_neutral D enc enc_inj (k + 1))
    (fun p => recTab_neutral D enc (k + 1) (pairList_neutral D enc (k + 1) p.1.1 p.2.1)) hg one_ne_zero
    (fun a => by rw [one_mul]; exact recTab_place_neutral D enc _ a)
  let Rd : ((LiveWord_neutral D (k + 1) × LiveWord_neutral D (k + 1)) → ℂ) →ₗ[ℂ] (LiveWord_neutral D (k + 1) → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun w => (w, w))
  have h1 := finite_rays_image_neutral (extRev_neutral D (k + 1)) (finite_rays_image_neutral Rd hSch)
  set cc : ℂ := (((2 : ℂ) ^ C.e)⁻¹ ^ 2) ^ (k + 1) with hcc
  have hcc0 : cc ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ two_ne_zero)))
  refine h1.subset ?_
  rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
  refine ⟨extRev_neutral D (k + 1) (Rd (fun p => recTab_neutral D enc (k + 1) (pairList_neutral D enc (k + 1) p.1.1 p.2.1) ^ (N + 1))),
    ⟨_, ⟨_, ⟨N, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have e : extRev_neutral D (k + 1) (Rd (fun p => recTab_neutral D enc (k + 1) (pairList_neutral D enc (k + 1) p.1.1 p.2.1) ^ (N + 1))) =
      (cc ^ (N + 1)) • (fun w : Fin (k + 1) → D.F.Tag => D.F.φ (chartRecord_neutral D (k + 1) w) ^ (N + 1)) := by
    funext w
    simp only [extRev_neutral, LinearMap.coe_mk, AddHom.coe_mk, Rd, LinearMap.funLeft_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs with hw
    · have hd := recTab_diag_record_neutral D enc enc_inj k ⟨fun i => w (Fin.rev i), fun i => hw _⟩
      dsimp only at hd
      rw [hd, ← hcc, mul_pow]
      simp only [Fin.rev_rev]
    · rw [chartRecord_dead_neutral D (by push Not at hw; exact hw), map_zero, zero_pow (Nat.succ_ne_zero _),
        mul_zero]
  rw [e]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (pow_ne_zero _ hcc0)) _

end SymPlGH.Hardness.Ordinary

module

public import SymPlGH.Paper.Section15GradeZeroNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.41 (Step 8): the map rule (15.maprule)

For a nonzero realisable map `f : 𝒯₁ → 𝒯₂` between two wires that the fine classes pass, each with a nonzero
vector transparent for the passages of both sides and the passages of the two sides satisfying the Yang–Baxter
relation with the passage of Lemma 15.25, the passages of the part of grade zero `X` of every string of fine
classes satisfy `c_X^{(2)} (1 ⊗ f) = (f ⊗ 1) c_X^{(1)} (U_f ⊗ 1)` on `X ⊗ 𝒯₁` for a unitary `U_f` of `X`, and
`U_f = 1` as soon as `f` carries one vector that `X` passes unchanged to a nonzero vector that `X` passes
unchanged.

* `mapRule_statement`: the statement.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **A wire that the fine classes pass in the sense of (7h)**: the passages of the two sides satisfy the
Yang–Baxter relation with the passage of Lemma 15.25, and a nonzero vector is transparent for both. -/
def FinePassedWire.BothSides (W : FinePassedWire d) : Prop :=
  (∀ i j : Bool, i ≠ j → ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j)) ∧
    ∃ t : W.Tw → ℂ, t ≠ 0 ∧ Transparent (W.pass false) t ∧ Transparent (W.pass true) t

/-- **Lemma 15.41 (Step 8), the map rule (15.maprule)**: let `f : 𝒯₁ → 𝒯₂` be a nonzero realisable map between
two wires that the fine classes pass, with nonzero transparent vectors, and `X` the part of grade zero of a
string of fine classes. Then `c_X^{(2)} (1 ⊗ f) = (f ⊗ 1) c_X^{(1)} (U_f ⊗ 1)` on `X ⊗ 𝒯₁` for a unitary `U_f` of
`X`; and `U_f = 1` as soon as `f` carries one vector that is transparent for `X` to a nonzero vector that is
transparent for `X`. -/
def mapRule_statement : Prop :=
  ∀ (W₁ W₂ : FinePassedWire d) (f : Matrix W₂.Tw W₁.Tw ℂ), W₁.BothSides d → W₂.BothSides d → f ≠ 0 →
    f ∈ X.palette.currentCodeMapBank W₁.word W₂.word 0 0 W₁.chart W₂.chart →
    ∀ (L : List FineLetter) (Pz : GradeZeroString d L), ∃ U : Matrix (stringWire d L) (stringWire d L) ℂ,
      U * Pz.P = Pz.P * U ∧ Uᴴ * U * Pz.P = Pz.P ∧
      stringPass d W₂.pass L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ f) *
          (Pz.P ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) =
        (f ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d W₁.pass L *
          ((U * Pz.P) ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) ∧
      ∀ v : W₁.Tw → ℂ, PassesVectorOn Pz.P (stringPass d W₁.pass L) v Pz.P →
        PassesVectorOn Pz.P (stringPass d W₂.pass L) (f *ᵥ v) Pz.P → f *ᵥ v ≠ 0 → U * Pz.P = Pz.P

/-! ### The mate of a successive passage -/

section General

variable {T₁ T₂ D : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂] [Fintype D] [DecidableEq D]

/-- **The mate of the passage through `𝒯₂ ⊗ 𝒯̄₁`** is the passage through `𝒯₁ ⊗ 𝒯̄₂`, the two factors exchanged. -/
theorem mate_successive_pair {c₂ : Matrix (T₂ × D) (D × T₂) ℂ} {c₁ : Matrix (T₁ × D) (D × T₁) ℂ}
    (h₂ : CheckerboardBlockProjections c₂) (h₁ : CheckerboardBlockProjections c₁) :
    SymPlGH.Paper.StepsDualYB.mate (successiveCarrierPassage c₂ (SymPlGH.Paper.StepsDualYB.mate c₁)) =
      (successiveCarrierPassage c₁ (SymPlGH.Paper.StepsDualYB.mate c₂)).submatrix
        (Equiv.prodCongr (Equiv.prodComm T₂ T₁) (Equiv.refl D))
        (Equiv.prodCongr (Equiv.refl D) (Equiv.prodComm T₂ T₁)) := by
  have hm₁ := SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c₁ h₁.hermitian
  have hm₂ := SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c₂ h₂.hermitian
  ext ⟨⟨x, y⟩, a'⟩ ⟨a, ⟨x', y'⟩⟩
  have e1 := congrFun (congrFun (passageBlock_successiveCarrierPassage c₂
    (SymPlGH.Paper.StepsDualYB.mate c₁) a a') (x, y)) (x', y')
  have e2 := congrFun (congrFun (passageBlock_successiveCarrierPassage c₁
    (SymPlGH.Paper.StepsDualYB.mate c₂) a' a) (y, x)) (y', x')
  simp only [passageBlock, Matrix.of_apply] at e1 e2
  show star (successiveCarrierPassage c₂ (SymPlGH.Paper.StepsDualYB.mate c₁) ((x, y), a) (a', (x', y'))) =
    successiveCarrierPassage c₁ (SymPlGH.Paper.StepsDualYB.mate c₂) ((y, x), a') (a, (y', x'))
  rw [e1, e2]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun h _ => ?_
  have k1 := congrFun (congrFun (hm₁ a h) y) y'
  have k2 := congrFun (congrFun (hm₂ a' h) x) x'
  have k3 := congrFun (congrFun (h₂.hermitian h a').eq x') x
  have k4 := congrFun (congrFun (h₁.hermitian h a).eq y) y'
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply] at k1 k2 k3 k4
  rw [k1, k2, k3, k4, mul_comm]

/-- **The conjugate of a transparent vector is transparent for the mate.** -/
theorem transparent_mate {c : Matrix (T₁ × D) (D × T₁) ℂ} (hc : CheckerboardBlockProjections c) {t : T₁ → ℂ}
    (ht : Transparent c t) : Transparent (SymPlGH.Paper.StepsDualYB.mate c) (star t) := by
  intro a b
  have hm := SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c hc.hermitian a b
  rw [hm]
  have e := congrArg star (ht b a)
  funext x
  have ex := congrFun e x
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul'] at ex
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.star_apply]
  rw [show (∑ y, passageBlock c b a y x * star (t y)) = ∑ y, star (passageBlock c b a x y) * star (t y) from
    Finset.sum_congr rfl fun y _ => by
      have hh := congrFun (congrFun (hc.hermitian b a).eq y) x
      simp only [Matrix.conjTranspose_apply] at hh
      rw [← hh]]
  rw [ex]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Transparency for two passages one after the other.** -/
theorem transparent_successive_pair {c₂ : Matrix (T₂ × D) (D × T₂) ℂ} {c₁ : Matrix (T₁ × D) (D × T₁) ℂ}
    {t₂ : T₂ → ℂ} {t₁ : T₁ → ℂ} (h₂ : Transparent c₂ t₂) (h₁ : Transparent c₁ t₁) :
    Transparent (successiveCarrierPassage c₂ c₁) (fun p => t₂ p.1 * t₁ p.2) := by
  have h₂' : ∀ a b, passageBlock c₂ a b *ᵥ t₂ = if a = b then t₂ else 0 := h₂
  have h₁' : ∀ a b, passageBlock c₁ a b *ᵥ t₁ = if a = b then t₁ else 0 := h₁
  intro a b
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  simp only [kron_mulVec_prod, h₂', h₁']
  funext ⟨x, y⟩
  rw [Finset.sum_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a (fun h _ hh => by simp [Ne.symm hh]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun h _ => by by_cases e : a = h <;> by_cases e' : h = b <;> simp_all)]
    simp [hab]

end General

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

namespace FinePassedWire

variable (W₂ W₁ : FinePassedWire d)

/-- The passage of the fine classes of the side `b` through `𝒯₂ ⊗ 𝒯̄₁`: through `𝒯₂`, then through `𝒯̄₁`. -/
def pairPass (b : Bool) : Matrix ((W₂.Tw × W₁.Tw) × fineWire d b) (fineWire d b × (W₂.Tw × W₁.Tw)) ℂ :=
  successiveCarrierPassage (W₂.pass b) (W₁.mate b)

theorem pairPass_magic (b : Bool) : CheckerboardBlockProjections (pairPass W₂ W₁ b) :=
  (W₂.pass_blocks b).successiveCarrier (W₁.mate_magic b)

theorem pairPass_isPassage (b : Bool) : SymPlGH.Paper.StepsDualYB.IsPassage (pairPass W₂ W₁ b) :=
  (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2
    ⟨(pairPass_magic W₂ W₁ b).hermitian, (pairPass_magic W₂ W₁ b).idempotent, (pairPass_magic W₂ W₁ b).rowSum,
      (pairPass_magic W₂ W₁ b).columnSum⟩

theorem pairPass_actual (b : Bool) : pairPass W₂ W₁ b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (Fin.append W₂.word (W₁.word ∘ Fin.rev)))
    (Fin.append (Fin.append W₂.word (W₁.word ∘ Fin.rev)) (fun _ : Fin 1 => d.F.shore b)) 0 0
    (orderedProductChart (d.F.chart b) (orderedProductChart W₂.chart (reverseDualProbeChart W₁.chart)))
    (orderedProductChart (orderedProductChart W₂.chart (reverseDualProbeChart W₁.chart)) (d.F.chart b)) := by
  have first := W₂.pass_actual b
  have second := W₁.mate_actual b
  have dualWire := X.palette.currentCodeMapBank_dualWire W₁.wire
  rw [neg_rev_zero] at dualWire
  rw [← append_zero_zero (a := 1) (b := W₂.len), ← append_zero_zero (a := W₂.len) (b := 1)] at first
  rw [← append_zero_zero (a := 1) (b := W₁.len), ← append_zero_zero (a := W₁.len) (b := 1)] at second
  have h := X.palette.currentCodeMapBank_successiveCarrierPassage (d.F.isometry b) W₂.iso
    (reverseDualProbeChart_isometry W₁.chart W₁.iso) first second W₂.wire dualWire
  simp only [append_zero_zero] at h
  exact h

theorem pairPass_unitary (b : Bool) :
    (pairPass W₂ W₁ b)ᴴ * pairPass W₂ W₁ b = 1 ∧ pairPass W₂ W₁ b * (pairPass W₂ W₁ b)ᴴ = 1 :=
  successiveCarrierPassage_unitary (W₂.pass b) (W₁.mate b) (W₂.pass_unitary b).1 (W₂.pass_unitary b).2
    (W₁.mate_passage b).1 (W₁.mate_passage b).2.1

theorem pairPass_unit (b : Bool) (c : W₂.Tw × W₁.Tw → ℂ) :
    pairPass W₂ W₁ b *ᵥ (fun r => c r.2) = fun p => c p.1 := by
  have hc := SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (pairPass_isPassage W₂ W₁ b)
  funext ⟨t, x⟩
  have hr : ∀ t', ∑ x', pairPass W₂ W₁ b (t, x) (x', t') = if t = t' then 1 else 0 := by
    intro t'
    have := congrFun (congrFun (hc.rowSum x) t) t'
    simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using this
  show ∑ p, pairPass W₂ W₁ b (t, x) p * c p.2 = c t
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc _ = ∑ t', (∑ x', pairPass W₂ W₁ b (t, x) (x', t')) * c t' :=
        Finset.sum_congr rfl fun t' _ => (Finset.sum_mul _ _ _).symm
    _ = c t := by simp only [hr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The mate of a passage with Hermitian blocks is its opposite passage. -/
theorem mate_eq_opposite {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    {c : Matrix (T × D) (D × T) ℂ} (hc : CheckerboardBlockProjections c) :
    SymPlGH.Paper.StepsDualYB.mate c = oppositeProbePassage c := by
  ext ⟨x, a'⟩ ⟨a, x'⟩
  have h := congrFun (congrFun (hc.hermitian a a').eq x') x
  simp only [Matrix.conjTranspose_apply, passageBlock, Matrix.of_apply] at h
  simp only [SymPlGH.Paper.StepsDualYB.mate, Matrix.of_apply, Matrix.conjTranspose_apply, oppositeProbePassage,
    Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact h

theorem pairMate_actual (b : Bool) : SymPlGH.Paper.StepsDualYB.mate (pairPass W₂ W₁ b) ∈
    X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (Fin.append W₂.word (W₁.word ∘ Fin.rev) ∘ Fin.rev))
      (Fin.append (Fin.append W₂.word (W₁.word ∘ Fin.rev) ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b)) 0 0
      (orderedProductChart (d.F.chart b) (reverseDualProbeChart (orderedProductChart W₂.chart
        (reverseDualProbeChart W₁.chart))))
      (orderedProductChart (reverseDualProbeChart (orderedProductChart W₂.chart (reverseDualProbeChart W₁.chart)))
        (d.F.chart b)) := by
  have h := pairPass_actual W₂ W₁ b
  rw [← append_zero_zero (a := 1) (b := W₂.len + W₁.len), ← append_zero_zero (a := W₂.len + W₁.len) (b := 1)] at h
  have real : (d.F.chart b).map star = d.F.chart b := by
    ext x j; exact d.real b x j
  have k := X.palette.currentCodeMapBank_oppositeProbe real h
  rw [neg_rev_zero, append_zero_zero, append_zero_zero] at k
  rw [mate_eq_opposite (pairPass_magic W₂ W₁ b)]
  exact k

/-- **The wire `𝒯₂ ⊗ 𝒯̄₁` is a wire that the fine classes pass** (Lemma 15.41, *A map between two wires*): the
fine classes pass `𝒯₂` and then `𝒯̄₁` (by the mates of their passages through `𝒯₁`), and the dual wire by the
mate. -/
def pair : FinePassedWire d where
  len := W₂.len + W₁.len
  word := Fin.append W₂.word (W₁.word ∘ Fin.rev)
  Tw := W₂.Tw × W₁.Tw
  chart := orderedProductChart W₂.chart (reverseDualProbeChart W₁.chart)
  iso := orderedProductChart_isometry _ _ W₂.iso (reverseDualProbeChart_isometry W₁.chart W₁.iso)
  wire := by
    have dualWire := X.palette.currentCodeMapBank_dualWire W₁.wire
    rw [neg_rev_zero] at dualWire
    have h := X.palette.currentCodeMapBank_parallel W₂.wire dualWire
    rw [one_kronecker_one, append_zero_zero] at h
    exact h
  pass b := pairPass W₂ W₁ b
  pass_actual b := pairPass_actual W₂ W₁ b
  pass_unitary b := pairPass_unitary W₂ W₁ b
  pass_unit b t := pairPass_unit W₂ W₁ b t
  pass_mul b := (pairPass_isPassage W₂ W₁ b).2.2.1
  mate b := SymPlGH.Paper.StepsDualYB.mate (pairPass W₂ W₁ b)
  mate_actual b := pairMate_actual W₂ W₁ b
  mate_cup b x := by
    have h := cup_transparent_mate_right (pairPass_magic W₂ W₁ b)
    funext ⟨w, a⟩
    have hc : ∀ b', ∑ s : (W₂.Tw × W₁.Tw) × (W₂.Tw × W₁.Tw),
        successiveCarrierPassage (pairPass W₂ W₁ b) (SymPlGH.Paper.StepsDualYB.mate (pairPass W₂ W₁ b)) (w, a) (b', s) *
          (if s.1 = s.2 then 1 else 0) = if a = b' then (if w.1 = w.2 then 1 else 0) else 0 := by
      intro b'
      have := congrFun (h a b') w
      simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.of_apply,
        SymPlGH.Paper.StepsDualYB.mateCup] at this
      rw [this]
      split_ifs <;> simp [SymPlGH.Paper.StepsDualYB.mateCup, *]
    show ∑ r, successiveCarrierPassage (pairPass W₂ W₁ b) (SymPlGH.Paper.StepsDualYB.mate (pairPass W₂ W₁ b)) (w, a) r *
        (x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) = (if w.1 = w.2 then 1 else 0) * x a
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun b' _ => ?_).trans (show ∑ b', x b' * (if a = b' then
      (if w.1 = w.2 then (1 : ℂ) else 0) else 0) = _ from ?_)
    · rw [← hc b', Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      split_ifs <;> simp

/-- **A string passes `𝒯₂ ⊗ 𝒯̄₁` by `R_X`**: through `𝒯₂`, then through `𝒯̄₁`. -/
theorem pair_stringPass : (L : List FineLetter) →
    stringPass d (pair W₂ W₁).pass L =
      successiveCarrierPassage (stringPass d W₂.pass L) (stringPass d W₁.mate L)
  | [] => by
      refine passage_ext (T := W₂.Tw × W₁.Tw) (D := stringWire d []) fun a a' => ?_
      have h1 := stringPass_nil_block (Tw := W₂.Tw × W₁.Tw) (fun b => pairPass W₂ W₁ b) a a'
      have h2 := passageBlock_successiveCarrierPassage (stringPass d W₂.pass []) (stringPass d W₁.mate []) a a'
      rw [Fintype.sum_unique, stringPass_nil_block, stringPass_nil_block, one_kronecker_one] at h2
      exact h1.trans h2.symm
  | l :: L => by
      show successiveCablePassage (letterPass d (pair W₂ W₁).pass l) (stringPass d (pair W₂ W₁).pass L) =
        successiveCarrierPassage (successiveCablePassage (letterPass d W₂.pass l) (stringPass d W₂.pass L))
          (successiveCablePassage (letterPass d W₁.mate l) (stringPass d W₁.mate L))
      rw [(pair W₂ W₁).letterPass_pass, W₂.letterPass_pass, W₁.letterPass_mate, pair_stringPass L]
      exact cable_successive_interchange _ _ _ _

/-- **`𝒯₂ ⊗ 𝒯̄₁` is a wire that the fine classes pass in the sense of (7h)** when `𝒯₁` and `𝒯₂` are: the
Yang–Baxter relation for `𝒯₂` and for the mates of `𝒯₁` (Lemma 13.10), one factor after the other, and the
transparent vector `t₂ ⊗ t̄₁`. -/
theorem pair_bothSides (h₁ : W₁.BothSides d) (h₂ : W₂.BothSides d) : (pair W₂ W₁).BothSides d := by
  obtain ⟨yb₁, t₁, ht₁, ht₁L, ht₁R⟩ := h₁
  obtain ⟨yb₂, t₂, ht₂, ht₂L, ht₂R⟩ := h₂
  refine ⟨fun i j hij => ?_, fun p => t₂ p.1 * star (t₁ p.2), ?_, ?_, ?_⟩
  · obtain ⟨-, iso, coiso, cA, cB, un⟩ := (fine_passages d).1 i j
    have hC : SymPlGH.Paper.CarriedPassage.IsLabelPassage (finePass d i j) := ⟨iso, coiso, cA, cB, un⟩
    have dual := SymPlGH.Paper.StepsDualYB.dual_yb hC (W₁.pass_isPassage i) (W₁.pass_isPassage j) (yb₁ i j hij)
    rw [← W₁.mate_eq i, ← W₁.mate_eq j] at dual
    exact (yb₂ i j hij).successiveCarrier dual
  · obtain ⟨x₂, hx₂⟩ : ∃ x, t₂ x ≠ 0 := by
      by_contra h; push_neg at h; exact ht₂ (funext h)
    obtain ⟨x₁, hx₁⟩ : ∃ x, t₁ x ≠ 0 := by
      by_contra h; push_neg at h; exact ht₁ (funext h)
    intro h
    have := congrFun h (x₂, x₁)
    exact mul_ne_zero hx₂ (star_ne_zero.mpr hx₁) this
  · have m := transparent_mate (W₁.pass_blocks false) ht₁L
    rw [← W₁.mate_eq false] at m
    exact transparent_successive_pair ht₂L m
  · have m := transparent_mate (W₁.pass_blocks true) ht₁R
    rw [← W₁.mate_eq true] at m
    exact transparent_successive_pair ht₂R m

/-- **The bent vector `t_f = ∑ᵢ f tᵢ ⊗ t̄ᵢ` of a realisable map `f : 𝒯₁ → 𝒯₂` is realisable** on `𝒯₂ ⊗ 𝒯̄₁`. -/
theorem pair_bentVec_mem {f : Matrix W₂.Tw W₁.Tw ℂ} (hf0 : f ≠ 0)
    (real : f ∈ X.palette.currentCodeMapBank W₁.word W₂.word 0 0 W₁.chart W₂.chart) :
    (Matrix.of fun t (_ : Unit) => bentVec f t) ∈
      X.palette.currentCodeMapBank Fin.elim0 (pair W₂ W₁).word 0 0 emptyPacketChart (pair W₂ W₁).chart := by
  have : Nonempty W₁.Tw := by
    by_contra hh
    rw [not_nonempty_iff] at hh
    exact hf0 (Matrix.ext fun _ b => (IsEmpty.false b).elim)
  have dualWire := X.palette.currentCodeMapBank_dualWire W₁.wire
  rw [neg_rev_zero] at dualWire
  have cup := X.palette.currentCodeMapBank_dualCup dualWire
  have e1 : (W₁.word ∘ Fin.rev) ∘ Fin.rev = W₁.word := by funext i; simp
  rw [e1, reverseDualProbeChart_reverseDualProbeChart, neg_rev_zero, append_zero_zero] at cup
  have par := X.palette.currentCodeMapBank_parallel real dualWire
  rw [append_zero_zero, append_zero_zero] at par
  have ser := X.palette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ W₁.iso (reverseDualProbeChart_isometry W₁.chart W₁.iso)) cup par
  have hz : (Fin.elim0 : Fin 0 → X.palette.PortCurrent) = 0 := funext fun i => i.elim0
  rw [hz] at ser
  have heq : (Matrix.of fun t (_ : Unit) => bentVec f t) =
      (f ⊗ₖ (1 : Matrix W₁.Tw W₁.Tw ℂ)) * coordinateCupColumn := by
    ext ⟨t₁, t₂⟩ u
    simp [bentVec, Matrix.mul_apply, coordinateCupColumn, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
  rw [heq]
  exact ser

end FinePassedWire

/-- **Lemma 15.41 (Step 8), the map rule (15.maprule)**, from Lemma 15.31 at the wires `𝒯₂ ⊗ 𝒯̄₁`: the object
passes the bent vector `t_f` up to a unitary `U_f` (15.neutral); the pair `(c_X^{(1)}, c̄_X^{(1)})` passes the cup
of `𝒯₁`; so `c_X^{(2)} (1 ⊗ f) = (f ⊗ 1) c_X^{(1)} (U_f ⊗ 1)`, and `U_f = 1` when `f` carries a vector transparent
for `X` to a nonzero one. -/
theorem mapRule_of_neutral (step6 : ∀ (W : FinePassedWire d) (v : W.Tw → ℂ), FineNeutralPrinted d W v) :
    mapRule_statement d := by
  intro W₁ W₂ f h₁ h₂ hf0 real L Pz
  have hboth := FinePassedWire.pair_bothSides W₂ W₁ h₁ h₂
  have hv : bentVec f ≠ 0 := by
    intro h
    apply hf0
    ext i j
    exact congrFun h (i, j)
  obtain ⟨yb, t, ht, htL, htR⟩ := hboth
  have neutral := ((step6 (FinePassedWire.pair W₂ W₁) (bentVec f)) (FinePassedWire.pair_bentVec_mem W₂ W₁ hf0 real)
    hv).2 yb ⟨t, ht, htL, htR⟩ L Pz
  obtain ⟨-, U, hUP, hUU, hU⟩ := neutral
  rw [FinePassedWire.pair_stringPass, ← objectPassPair_eq] at hU
  have hcup := passesVector_wireCup_of_cupRel (W₁.string_cupRel L)
  have hPV := passesVectorOn_of_neutral Pz.idem hU
  have rule := map_rule (stringPass d W₁.pass L) (stringPass d W₁.mate L) (stringPass d W₂.pass L) hcup f Pz.P hPV
  refine ⟨U, hUP, hUU, rule, fun v hv1 hv2 hne => ?_⟩
  have hPU : Pz.P * (U * Pz.P) = U * Pz.P := by
    rw [← Matrix.mul_assoc, ← hUP, Matrix.mul_assoc, Pz.idem]
  have hUPP : U * Pz.P * Pz.P = U * Pz.P := by rw [Matrix.mul_assoc, Pz.idem]
  exact map_rule_unit (stringPass d W₁.pass L) (stringPass d W₂.pass L) f Pz.idem hPU hUPP rule hv1 hv2 hne

end SymPlGH.Paper.Section15Steps

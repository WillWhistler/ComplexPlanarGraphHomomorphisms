module

public import SymPlGH.Structure.Characters.Walsh
public import SymPlGH.Structure.Cross.Defs

/-!
# One common sign character on a shore

Section 23, the deduction of the sign law (Theorem 23.3) from the three
conclusions that the physical probes supply. Fix a shore of a cross grid,
with core labels `a`, words `s` and phases `θ`, and a degree `n`. Write

  `f_a(s) = ∑_{x ∈ (a,s)} θ_x^n`.

The three inputs, at this degree, are:

* `first` (Section 23, first palette, with Lemma 21.5): for every active `a` the rank-one
  word binary `f_a f_a^*` is of tensor form `⊗(α_j I + β_j J)`;
* `second` (Section 23, second palette, with Lemma 21.5): the binary `∑_a f_a f_a^*` is a
  scalar times a tensor (the positive factor `t_L²` is absorbed in the scalar);
* `cap` (for Theorem 23.3, with Lemma 19.3 at the cap of `K ∘ P`): there are `0 < r_j < 1` such
  that the cap value `∏_j (1 + (-1)^{h_j} r_j)` is the same for the characters
  of any two active labels.

`shoreLaw_of_frames` concludes: one character `h(n)` with
`f_a(s) = f_a(0) χ_{h(n)}(s)` for every `a` and `s`, zero allowed.
`momentLaw_of_frames` assembles both shores of a `CrossGrid` at all degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Characters

open SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators ComplexConjugate

/-- Walsh character values are real. -/
theorem conj_chi {e : ℕ} (h : Fin e → Bool) (s : Word e) :
    conj (chi h s : ℂ) = chi h s := by
  simp only [chi, signCharacter, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  unfold spin
  split_ifs <;> simp

open Classical in
/-- The moment profile `f_a(s) = ∑_{x ∈ (a,s)} θ_x^n` of a shore. -/
def shoreProfile {l m e : ℕ} (label : Fin l → Fin m) (word : Fin l → Word e)
    (phase : Fin l → ℂ) (n : ℕ) (a : Fin m) (s : Word e) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = s), phase x ^ n

/-- The three conclusions of the probes at one degree, as hypotheses. -/
structure FrameInputs {m e : ℕ} (f : Fin m → Word e → ℂ) : Prop where
  first : ∀ a, f a ≠ 0 → ∃ (c : ℂ) (α β : Fin e → ℂ), ∀ s u,
    c * spanTable α β s u = f a s * conj (f a u)
  second : ∃ (c : ℂ) (α β : Fin e → ℂ), ∀ s u, ∑ a, f a s * conj (f a u) = c * spanTable α β s u
  cap : ∃ r : Fin e → ℝ, (∀ j, 0 < r j) ∧ (∀ j, r j < 1) ∧
    ∀ a a' (h h' : Fin e → Bool), f a ≠ 0 → f a' ≠ 0 →
      (∀ s, f a s = f a 0 * chi h s) → (∀ s, f a' s = f a' 0 * chi h' s) →
      capProduct r h = capProduct r h'

/-- **The character law at one degree.** -/
theorem profileLaw_of_frames {m e : ℕ} (f : Fin m → Word e → ℂ) (H : FrameInputs f) :
    ∃ h : Fin e → Bool, ∀ a s, f a s = f a 0 * chi h s := by
  classical
  -- each active profile is a multiple of one character
  have rank : ∀ a, f a ≠ 0 → ∃ h : Fin e → Bool, ∀ s, f a s = f a 0 * chi h s := by
    intro a ha
    obtain ⟨c₀, α, β, hZ⟩ := H.first a ha
    have hg : (fun u => conj (f a u)) ≠ 0 := by
      intro h0
      apply ha
      funext u
      have := congrFun h0 u
      simpa using this
    obtain ⟨h, c, hc⟩ := rankOne_character c₀ α β (f a) (fun u => conj (f a u)) hZ hg
    have c0 : f a 0 = c := by rw [hc 0, chi_zero, mul_one]
    exact ⟨h, fun s => by rw [hc s, c0]⟩
  let act : Finset (Fin m) := Finset.univ.filter (fun a => f a ≠ 0)
  let hA : Fin m → Fin e → Bool := fun a =>
    if ha : f a ≠ 0 then Classical.choose (rank a ha) else fun _ => false
  have hAspec : ∀ a ∈ act, ∀ s, f a s = f a 0 * chi (hA a) s := by
    intro a ha s
    have ha' : f a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [hA]
    rw [dite_eq_left_of_eq_true (eq_true ha')]
    exact Classical.choose_spec (rank a ha') s
  have inact : ∀ a ∉ act, f a = 0 := by
    intro a ha
    by_contra hne
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
  let w : Fin m → ℂ := fun a => f a 0 * conj (f a 0)
  obtain ⟨c₀, α, β, hsecond⟩ := H.second
  have hZ : ∀ s u, ∑ a ∈ act, w a * chi (hA a) s * chi (hA a) u = c₀ * spanTable α β s u := by
    intro s u
    rw [← hsecond s u]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => f a ≠ 0)]
    have zero : ∑ a ∈ Finset.univ.filter (fun a => ¬ f a ≠ 0), f a s * conj (f a u) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have : f a = 0 := not_not.mp (Finset.mem_filter.mp ha).2
      simp [this]
    rw [zero, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hAspec a ha s, hAspec a ha u, map_mul, conj_chi]
    simp only [w]
    ring
  have hw : ∀ h, (∃ a ∈ act, hA a = h) →
      ∑ a ∈ act.filter (fun a => hA a = h), w a ≠ 0 := by
    intro h ⟨a, ha, hah⟩
    have real : ∀ a, w a = ((Complex.normSq (f a 0) : ℝ) : ℂ) := fun a => Complex.mul_conj _
    simp_rw [real]
    rw [← Complex.ofReal_sum]
    refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
    refine Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _) ⟨a, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨ha, hah⟩
    · refine Complex.normSq_pos.mpr fun h0 => ?_
      have hfa : f a ≠ 0 := (Finset.mem_filter.mp ha).2
      apply hfa
      funext s
      rw [hAspec a ha s, h0, zero_mul]
      rfl
  obtain ⟨r, rpos, rlt, hcap⟩ := H.cap
  have common := common_of_tensor_of_cap act hA w c₀ α β hZ hw (capProduct r)
    (capProduct_separates r rpos rlt)
    (fun a ha a' ha' => hcap a a' (hA a) (hA a') (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp ha').2 (hAspec a ha) (hAspec a' ha'))
  by_cases hne : act.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    refine ⟨hA a₀, fun a s => ?_⟩
    by_cases ha : a ∈ act
    · rw [hAspec a ha s, common a ha a₀ ha₀]
    · rw [inact a ha]
      simp
  · refine ⟨fun _ => false, fun a s => ?_⟩
    have ha : a ∉ act := fun ha => hne ⟨a, ha⟩
    rw [inact a ha]
    simp

/-- **The character law** on one shore at every degree. -/
theorem shoreLaw_of_frames {l m e : ℕ} (label : Fin l → Fin m) (word : Fin l → Word e)
    (phase : Fin l → ℂ) (H : ∀ n, FrameInputs (shoreProfile label word phase n)) :
    ∃ character : ℕ → Fin e → Bool, ∀ n a s,
      shoreProfile label word phase n a s =
        shoreProfile label word phase n a 0 * chi (character n) s := by
  choose character hc using fun n => profileLaw_of_frames _ (H n)
  exact ⟨character, hc⟩

/-- **Characters, both moment laws** of a cross grid from the probe
conclusions on each shore. -/
theorem momentLaw_of_frames {l r : ℕ} {D : Fin l → Fin r → ℂ} (G : CrossGrid D)
    (hL : ∀ n, FrameInputs (shoreProfile G.leftLabel G.leftWord G.leftPhase n))
    (hR : ∀ n, FrameInputs (shoreProfile G.rightLabel G.rightWord G.rightPhase n)) :
    ∃ left right : ℕ → Fin G.bits → Bool, G.MomentLaw left right := by
  obtain ⟨left, hl⟩ := shoreLaw_of_frames _ _ _ hL
  obtain ⟨right, hr⟩ := shoreLaw_of_frames _ _ _ hR
  exact ⟨left, right, fun n a s => hl n a s, fun n b u => hr n b u⟩

end SymPlGH.Structure.Characters

module

public import SymPlGH.Paper.NormalForm.Defs
public import SymPlGH.Structure.Sheet.Presentation
public import SymPlGH.Paper.Bits

/-!
# The two laws on the colours

The profile law and the sign law of a normal form, restated on the colours: a
colour `x` carries a word `w(x)` (a bit vector, as a Boolean word), an index
`ι(x)`, a magnitude `μ(x)` and a phase `θ(x)`, and the profile of the class
`(s, a)` at degree `d` has the component `∑ θ(x)^d` over the colours of the
class with `μ(x) = v` at each `v` (`colourProfile`). For the colour data of a
normal form this is the profile of the form (`phaseProfile_eq_colourProfile`),
so the laws of the form are the laws on the colours (`profileLaw_iff`,
`signLaw_iff`).

The laws survive the moves that relate the choices of the procedure:
* a relabelling of the words by a permutation of the bits followed by a
  translation, and of the indices by a bijection (`colourLaws_relabel`);
* multiplying each phase by a root of unity depending on the index, a sign
  character of the word, and a factor depending on the magnitude, while the
  magnitudes are renamed injectively (`colourLaws_rescale`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators

variable {X : Type} [Fintype X] {e m : ℕ}

/-- **The profile on the colours**: the component at `v` of the profile of the
class `(s, a)` at degree `d` is `∑ θ(x)^d` over the colours `x` with word `s`,
index `a` and magnitude `v`. -/
def colourProfile (word : X → Fin e → Bool) (index : X → Fin m) (mag θ : X → ℂ)
    (s : Fin e → Bool) (a : Fin m) (d : ℕ) (v : ℂ) : ℂ := by
  classical
  exact ∑ x, if word x = s ∧ index x = a ∧ mag x = v then θ x ^ d else 0

/-- **The profile law on the colours**: at every degree the profiles of the
classes of word `0` are multiples of one vector, by roots of unity or zero. -/
def ColourProfileLaw (word : X → Fin e → Bool) (index : X → Fin m) (mag θ : X → ℂ) : Prop :=
  ∀ d : ℕ, ∃ π : ℂ → ℂ, ∀ a : Fin m, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
    colourProfile word index mag θ (fun _ => false) a d = ε • π

/-- **The sign law on the colours**: at every degree one sign character of the
words, the same for all indices, relates every profile to the profile of word
`0` with the same index. -/
def ColourSignLaw (word : X → Fin e → Bool) (index : X → Fin m) (mag θ : X → ℂ) : Prop :=
  ∀ d : ℕ, ∃ b : Fin e → Bool, ∀ (s : Fin e → Bool) (a : Fin m),
    colourProfile word index mag θ s a d = wordSign b s • colourProfile word index mag θ
      (fun _ => false) a d

/-! ### Bits and Boolean words -/

section Bits

theorem wordSign_eq_signChar {e : ℕ} (b : Fin e → Bool) (u : Fin e → Bool) :
    wordSign b u = signCharacter b (fun j => boolBit (u j)) := by
  unfold wordSign signCharacter
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hb : b j <;> cases hu : u j <;> simp [spin, boolBit, hu]

end Bits

/-! ### The link with the profiles of a form -/

section Link

variable {t : ℕ} (colour : X ≃ (Fin e → Fin 2) × Fin m × Fin t)
  (phase : (Fin e → Fin 2) → Fin m → Fin t → ℂ) (magnitude : Fin t → ℂ)

/-- The Boolean word of a colour. -/
def colourWord (x : X) : Fin e → Bool := fun j => decide ((colour x).1 j = 1)

/-- The index of a colour. -/
def colourIndex (x : X) : Fin m := (colour x).2.1

/-- The magnitude of a colour. -/
def colourMag (x : X) : ℂ := magnitude (colour x).2.2

/-- The phase of a colour. -/
def colourPhase (x : X) : ℂ := phase (colour x).1 (colour x).2.1 (colour x).2.2

omit [Fintype X] in
theorem colourWord_eq_iff (x : X) (s : Fin e → Bool) :
    colourWord colour x = s ↔ (colour x).1 = fun j => boolBit (s j) := by
  constructor
  · rintro rfl
    funext j
    exact (boolBit_decide _).symm
  · intro h
    funext j
    simp only [colourWord, h, decide_boolBit]

theorem phaseProfile_eq_colourProfile (s : Fin e → Bool) (a : Fin m) (d : ℕ) :
    phaseProfile phase magnitude (fun j => boolBit (s j)) a d =
      colourProfile (colourWord colour) (colourIndex colour) (colourMag colour magnitude)
        (colourPhase colour phase) s a d := by
  classical
  funext v
  unfold phaseProfile colourProfile
  rw [← Equiv.sum_comp colour.symm]
  simp only [colourWord_eq_iff, colourIndex, colourMag, colourPhase, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (fun j => boolBit (s j))]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single a]
    · exact Finset.sum_congr rfl fun k _ => by simp
    · intro a' ha'
      exact Finset.sum_eq_zero fun k _ => by simp [ha']
  · intro s' hs'
    exact Finset.sum_eq_zero fun p _ => by simp [hs']

theorem boolBit_decide_fun (s : Fin e → Fin 2) : (fun j => boolBit (decide (s j = 1))) = s :=
  funext fun _ => boolBit_decide _

theorem profileLaw_iff :
    ProfileLaw phase magnitude ↔ ColourProfileLaw (colourWord colour) (colourIndex colour)
      (colourMag colour magnitude) (colourPhase colour phase) := by
  have h0 : (fun j => boolBit ((fun _ : Fin e => false) j)) = (0 : Fin e → Fin 2) := by
    funext j; rfl
  unfold ProfileLaw ColourProfileLaw
  simp only [← phaseProfile_eq_colourProfile, h0]

theorem signLaw_iff :
    SignLaw phase magnitude ↔ ColourSignLaw (colourWord colour) (colourIndex colour)
      (colourMag colour magnitude) (colourPhase colour phase) := by
  have h0 : (fun j => boolBit ((fun _ : Fin e => false) j)) = (0 : Fin e → Fin 2) := by
    funext j; rfl
  unfold SignLaw ColourSignLaw
  simp only [← phaseProfile_eq_colourProfile, h0]
  refine forall_congr' fun d => exists_congr fun b => ?_
  constructor
  · intro h s a
    rw [h, wordSign_eq_signChar]
  · intro h s a
    have := h (fun j => decide (s j = 1)) a
    rwa [boolBit_decide_fun, wordSign_eq_signChar, boolBit_decide_fun] at this

end Link

/-! ### Sign characters -/

section Signs

theorem wordSign_xor (b u v : Fin e → Bool) :
    wordSign b (fun j => xor (u j) (v j)) = wordSign b u * wordSign b v := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hb : b j <;> cases hu : u j <;> cases hv : v j <;> simp [hu, hv]

theorem wordSign_sq (b u : Fin e → Bool) : wordSign b u * wordSign b u = 1 := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num

theorem wordSign_mul (b b' u : Fin e → Bool) :
    wordSign b u * wordSign b' u = wordSign (fun j => xor (b j) (b' j)) u := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hb : b j <;> cases hb' : b' j <;> cases u j <;> simp [hb, hb']

theorem wordSign_pow (b u : Fin e → Bool) (d : ℕ) :
    wordSign b u ^ d = wordSign (fun j => b j && decide (d % 2 = 1)) u := by
  unfold wordSign
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd d with hd | hd
  · have h2 : d % 2 = 0 := Nat.even_iff.mp hd
    cases hb : b j <;> cases u j <;> simp [h2, hd.neg_one_pow, hb]
  · have h2 : d % 2 = 1 := Nat.odd_iff.mp hd
    cases hb : b j <;> cases u j <;> simp [h2, hd.neg_one_pow, hb]

theorem wordSign_zero (b : Fin e → Bool) : wordSign b (fun _ => false) = (1 : ℂ) := by
  simp [wordSign]

theorem isOfFinOrder_wordSign (b u : Fin e → Bool) : IsOfFinOrder (wordSign b u : ℂ) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by rw [pow_two, wordSign_sq]⟩

end Signs

/-! ### Relabelling the words and the indices -/

section Relabel

variable (word : X → Fin e → Bool) (index : X → Fin m) (mag θ : X → ℂ) {e' m' : ℕ}

/-- The words relabelled by a bijection of the bits and a translation. -/
def relabelWord (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (s : Fin e → Bool) : Fin e' → Bool :=
  fun j => xor (s (π.symm j)) (t j)

/-- The inverse relabelling. -/
def unrelabelWord (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (s : Fin e' → Bool) : Fin e → Bool :=
  fun i => xor (s (π i)) (t (π i))

theorem relabelWord_eq_iff (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (s : Fin e → Bool)
    (s' : Fin e' → Bool) : relabelWord π t s = s' ↔ s = unrelabelWord π t s' := by
  constructor
  · rintro rfl
    funext i
    simp [relabelWord, unrelabelWord]
  · rintro rfl
    funext j
    simp [relabelWord, unrelabelWord]

theorem wordSign_perm' (π : Fin e ≃ Fin e') (b : Fin e → Bool) (u : Fin e' → Bool) :
    wordSign b (fun i => u (π i)) = wordSign (fun j => b (π.symm j)) u := by
  unfold wordSign
  exact Fintype.prod_equiv π _ _ fun i => by simp

theorem colourProfile_relabel (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (α : Fin m ≃ Fin m')
    (s : Fin e' → Bool) (a : Fin m') (d : ℕ) :
    colourProfile (fun x => relabelWord π t (word x)) (fun x => α (index x)) mag θ s a d =
      colourProfile word index mag θ (unrelabelWord π t s) (α.symm a) d := by
  classical
  funext v
  unfold colourProfile
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : relabelWord π t (word x) = s ↔ word x = unrelabelWord π t s :=
    relabelWord_eq_iff π t _ _
  have e2 : α (index x) = a ↔ index x = α.symm a := (Equiv.eq_symm_apply α).symm
  simp only [e1, e2]

/-- **The laws survive a relabelling** of the words by a bijection of the bits
and a translation, and of the indices by a bijection. -/
theorem colourLaws_relabel (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (α : Fin m ≃ Fin m')
    (hP : ColourProfileLaw word index mag θ) (hS : ColourSignLaw word index mag θ) :
    ColourProfileLaw (fun x => relabelWord π t (word x)) (fun x => α (index x)) mag θ ∧
      ColourSignLaw (fun x => relabelWord π t (word x)) (fun x => α (index x)) mag θ := by
  have base : ∀ d (b : Fin e → Bool), (∀ s a, colourProfile word index mag θ s a d =
      wordSign b s • colourProfile word index mag θ (fun _ => false) a d) → ∀ s a,
      colourProfile (fun x => relabelWord π t (word x)) (fun x => α (index x)) mag θ s a d =
        (wordSign b (fun i => t (π i)) * wordSign (fun j => b (π.symm j)) s) •
          colourProfile word index mag θ (fun _ => false) (α.symm a) d := by
    intro d b hb s a
    rw [colourProfile_relabel, hb]
    congr 1
    unfold unrelabelWord
    rw [wordSign_xor, wordSign_perm', mul_comm]
  constructor
  · intro d
    obtain ⟨b, hb⟩ := hS d
    obtain ⟨p, hp⟩ := hP d
    refine ⟨p, fun a => ?_⟩
    obtain ⟨ε, hε, he⟩ := hp (α.symm a)
    refine ⟨wordSign b (fun i => t (π i)) * ε, ?_, ?_⟩
    · rcases hε with h | h
      · exact Or.inl ((isOfFinOrder_wordSign _ _).mul h)
      · exact Or.inr (by rw [h, mul_zero])
    · rw [base d b hb, he, smul_smul, wordSign_zero, mul_one]
  · intro d
    obtain ⟨b, hb⟩ := hS d
    refine ⟨fun j => b (π.symm j), fun s a => ?_⟩
    rw [base d b hb s a, base d b hb (fun _ => false) a, wordSign_zero, mul_one, smul_smul,
      mul_comm]

end Relabel

/-! ### Rescaling the phases and renaming the magnitudes -/

section Rescale

variable (word : X → Fin e → Bool) (index : X → Fin m) (mag θ : X → ℂ)

open Classical in
/-- The profile with the magnitudes renamed by `φ` and the component of each
magnitude multiplied by `h^d`. -/
def renameProfile (φ h : ℂ → ℂ) (d : ℕ) (P : ℂ → ℂ) : ℂ → ℂ := fun v' =>
  if hv : ∃ x, φ (mag x) = v' then h (mag hv.choose) ^ d * P (mag hv.choose) else 0

theorem renameProfile_smul (φ h : ℂ → ℂ) (d : ℕ) (c : ℂ) (P : ℂ → ℂ) :
    renameProfile mag φ h d (c • P) = c • renameProfile mag φ h d P := by
  classical
  funext v
  by_cases hv : ∃ x, φ (mag x) = v
  · simp only [renameProfile, dite_eq_left hv, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [renameProfile, dite_eq_right hv, Pi.smul_apply, smul_eq_mul, mul_zero]

theorem colourProfile_rescale (φ h : ℂ → ℂ) (hφ : ∀ x y, φ (mag x) = φ (mag y) → mag x = mag y)
    (f : Fin m → ℂ) (β : Fin e → Bool) (s : Fin e → Bool) (a : Fin m) (d : ℕ) :
    colourProfile word index (fun x => φ (mag x))
        (fun x => f (index x) * wordSign β (word x) * h (mag x) * θ x) s a d =
      (f a * wordSign β s) ^ d • renameProfile mag φ h d
        (colourProfile word index mag θ s a d) := by
  classical
  funext v'
  simp only [renameProfile, colourProfile, Pi.smul_apply, smul_eq_mul]
  by_cases hv : ∃ x, φ (mag x) = v'
  · rw [dite_eq_left hv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : φ (mag x) = v' ↔ mag x = mag hv.choose := by
      constructor
      · intro hx; exact hφ _ _ (hx.trans hv.choose_spec.symm)
      · intro hx; rw [hx]; exact hv.choose_spec
    by_cases hc : word x = s ∧ index x = a ∧ φ (mag x) = v'
    · obtain ⟨h1, h2, h3⟩ := hc
      rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left ⟨h1, h2, e.mp h3⟩, h1, h2, e.mp h3]
      ring
    · rw [ite_eq_right hc, ite_eq_right (fun hc' => hc ⟨hc'.1, hc'.2.1, e.mpr hc'.2.2⟩),
        mul_zero, mul_zero]
  · rw [dite_eq_right hv, mul_zero]
    push Not at hv
    exact Finset.sum_eq_zero fun x _ => by rw [ite_eq_right (fun hc => hv x hc.2.2)]

/-- **The laws survive a rescaling** of the phases by a root of unity depending
on the index, a sign character of the word and a factor depending on the
magnitude, with the magnitudes renamed injectively. -/
theorem colourLaws_rescale (φ h : ℂ → ℂ) (hφ : ∀ x y, φ (mag x) = φ (mag y) → mag x = mag y)
    (f : Fin m → ℂ) (hf : ∀ a, IsOfFinOrder (f a)) (β : Fin e → Bool)
    (hP : ColourProfileLaw word index mag θ) (hS : ColourSignLaw word index mag θ) :
    ColourProfileLaw word index (fun x => φ (mag x))
        (fun x => f (index x) * wordSign β (word x) * h (mag x) * θ x) ∧
      ColourSignLaw word index (fun x => φ (mag x))
        (fun x => f (index x) * wordSign β (word x) * h (mag x) * θ x) := by
  constructor
  · intro d
    obtain ⟨p, hp⟩ := hP d
    refine ⟨renameProfile mag φ h d p, fun a => ?_⟩
    obtain ⟨ε, hε, he⟩ := hp a
    refine ⟨(f a * wordSign β (fun _ => false)) ^ d * ε, ?_, ?_⟩
    · rcases hε with h' | h'
      · exact Or.inl (((hf a).mul (isOfFinOrder_wordSign _ _)).pow.mul h')
      · exact Or.inr (by rw [h', mul_zero])
    · rw [colourProfile_rescale word index mag θ φ h hφ, he, renameProfile_smul, smul_smul]
  · intro d
    obtain ⟨b, hb⟩ := hS d
    refine ⟨fun j => xor (b j) (β j && decide (d % 2 = 1)), fun s a => ?_⟩
    have key : wordSign β s ^ d * wordSign b s =
        wordSign (fun j => xor (b j) (β j && decide (d % 2 = 1))) s := by
      rw [wordSign_pow, wordSign_mul]
      congr 1
      funext j
      exact Bool.xor_comm _ _
    rw [colourProfile_rescale word index mag θ φ h hφ,
      colourProfile_rescale word index mag θ φ h hφ,
      hb, renameProfile_smul, smul_smul, smul_smul]
    congr 1
    rw [wordSign_zero, mul_one, mul_pow, mul_assoc, key]
    ring

end Rescale

end SymPlGH.Paper.Procedure

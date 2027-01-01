module

public import SymPlGH.Paper.NormalForm.HardnessRun
public import SymPlGH.Paper.NormalForm.HardnessMap

/-!
# A passing ordinary run gives a normal form

Theorem 4.1 in ordinary mode. Let `A` be a zero-free symmetric table
of algebraic numbers, read in `ℂ` through an embedding `ι`, and `R` a run of the
structural reduction on its complex image whose purification passes the class
tests and whose lift has a reduced ordinary presentation `G`. Applying the map
`J` back from the purification to the entry formula of the presentation
(`transport_entry`) gives

  `A(x, y) = J(λ) · ρ_x θ_x · ρ_y θ_y · H(a_x, a_y) · ∏_j J(κ_j)^{[s_j(x) ≠ s_j(y)]}`

with the bit vectors, indices, magnitudes and phases of `ShoreRun`. The rows
form one side of a normal form, the core of `G` is the Hadamard factor, and
`J(κ_j)` is not `0, ±1, ±i` because `κ_j` is not and `J` fixes roots of
unity. This is a normal form over `ℂ` (`ordinaryComplexForm`); pulled back to
the algebraic numbers it is a normal form of `A` (`ordinaryRunForm`), and the
zero sheet of `G` is a twinned expansion of its Hadamard factor with the
power sums of its Hadamard part for the lift multiplicities, so the run is a
run witness of that form (`ordinaryRunWitness`).

The construction uses of the run only a purification `B` satisfying the profile laws and a
lift of it by admissible multiplicities (`OrdinaryCopyLift`): `ordinaryShoreRunWith` and
`ordinaryComplexFormWith` are the constructions for every admissible copy map, and
`ordinaryShoreRun`, `ordinaryComplexForm` their instances for the lift of a run.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

/-! ### Words, signs and roots of unity -/

theorem gridFactor_wordBits {Ax : Type} [Fintype Ax] (eA : Ax ≃ Fin (Fintype.card Ax))
    (κ : Ax → ℂ) (u u' : Ax → Bool) :
    gridFactor (fun j => κ (eA.symm j)) (fun j => boolBit (u (eA.symm j)))
        (fun j => boolBit (u' (eA.symm j))) = wordFactor κ u u' := by
  unfold gridFactor wordFactor
  refine (Fintype.prod_equiv eA _ _ fun j => ?_).symm
  simp only [Equiv.symm_apply_apply]
  by_cases h : u j = u' j
  · rw [ite_eq_left h, ite_eq_left (congrArg boolBit h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (boolBit_injective h'))]

theorem star_eq_inv_of_isOfFinOrder {z : ℂ} (h : IsOfFinOrder z) : star z = z⁻¹ := by
  have hn := IsOfFinOrder.norm_eq_one h
  have hz : z ≠ 0 := ne_zero_of_finOrder h
  rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

theorem eq_or_of_pow_four {z : ℂ} (h : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have e : (z - 1) * (z + 1) * ((z - Complex.I) * (z + Complex.I)) = 0 := by
    linear_combination h + (1 - z ^ 2) * Complex.I_sq
  rcases mul_eq_zero.mp e with e | e
  · rcases mul_eq_zero.mp e with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left e))
  · rcases mul_eq_zero.mp e with e | e
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp e)))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left e)))

/-! ### The ordinary run as one side -/

/-- The reference colour. -/
def refColour {q : ℕ} (hq : 0 < q) : Fin q := ⟨0, hq⟩

theorem normFactor_eq_iff' {n : ℕ} {t : Fin n → ℝ} (pos : ∀ x, 0 < t x) (x₀ x x' : Fin n) :
    normFactor t x₀ x = normFactor t x₀ x' ↔ t x = t x' := by
  unfold normFactor
  rw [Complex.ofReal_inj, (pos x₀).ne'.isUnit.div_left_inj]

theorem level_eq_of_t_eq' {n s : ℕ} {B : Fin n → Fin s → ℂ} (t : Fin n → ℝ) (pos : ∀ x, 0 < t x)
    (norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x')
    (live : ∀ x y, B x y ≠ 0) (hs : 0 < s) (x x' : Fin n) :
    t x = t x' ↔ rowLevel B x = rowLevel B x' := by
  have hn := norm x x'
  have lx' := rowLevel_pos live hs x'
  have tx := pos x
  have tx' := pos x'
  constructor
  · intro h
    rw [h] at hn
    exact mul_left_cancel₀ (pow_ne_zero 2 tx'.ne') hn
  · intro h
    rw [h] at hn
    have h2 : t x ^ 2 = t x' ^ 2 := mul_right_cancel₀ lx'.ne' hn
    exact (pow_left_inj₀ tx.le tx'.le two_ne_zero).mp h2

theorem normFactor_eq_iff {q : ℕ} {t : Fin q → ℝ} (pos : ∀ x, 0 < t x) (x₀ x x' : Fin q) :
    normFactor t x₀ x = normFactor t x₀ x' ↔ t x = t x' :=
  normFactor_eq_iff' pos x₀ x x'

theorem level_eq_of_t_eq {q : ℕ} {B : Fin q → Fin q → ℂ} (L : OrdinaryLiftData B)
    (live : ∀ x y, B x y ≠ 0) (hq : 0 < q) (x x' : Fin q) :
    L.t x = L.t x' ↔ rowLevel B x = rowLevel B x' :=
  level_eq_of_t_eq' L.t L.t_pos L.t_norm live hq x x'

section OrdinaryWith

variable {q : ℕ} {A B : Fin q → Fin q → ℂ} (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B)
  (pass : ProfileLaws B) (L : OrdinaryCopyLift B) (hq : 0 < q) (G : GridPresentation L.table)

/-- The presentation of a lift by admissible multiplicities with endpoint factors normalized
at the reference colour. -/
def normPresentationWith :
    GridPresentation (copyTable B L.E L.E (normFactor L.t (refColour hq))
      (normFactor L.t (refColour hq))) :=
  G.rescale ((((L.t (refColour hq) * L.t (refColour hq) : ℝ) : ℂ))⁻¹)
    (inv_ne_zero (by exact_mod_cast (mul_pos (L.t_pos _) (L.t_pos _)).ne')) (by
      intro i j
      have h := copyTable_normFactor B L.E L.E L.t L.t L.t_pos L.t_pos (refColour hq)
        (refColour hq) i j
      have hc : (((L.t (refColour hq) * L.t (refColour hq) : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (mul_pos (L.t_pos _) (L.t_pos _)).ne'
      change _ = _ * copyTable B L.E L.E (fun x => (L.t x : ℂ)) (fun x => (L.t x : ℂ)) i j
      rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul])

/-- **The rows of a lift by admissible multiplicities of a purification**, with the
presentation normalized: one side of a normal form for every admissible copy map. -/
def ordinaryShoreRunWith : ShoreRun B A where
  T := hP.backTransport hA
  m := L.m
  n := L.m
  E := L.E
  E' := L.E
  onto := L.onto
  onto' := L.onto
  w := normFactor L.t (refColour hq)
  w' := normFactor L.t (refColour hq)
  G := normPresentationWith L hq G
  hl := hq
  hr := hq
  live := hP.1
  t := fun x => L.t x / L.t (refColour hq)
  t_pos := fun x => div_pos (L.t_pos x) (L.t_pos _)
  w_eq := fun _ => rfl
  w'_ne_zero := normFactor_ne_zero L.t_pos _
  w_purified := isPurified_normFactor (hP.backTransport hA).positive
    (hP.backTransport hA).purified hP.1 hq pass.1 L.t_pos L.t_norm (refColour hq)
  w_level := fun x x' h => (level_eq_of_t_eq' L.t L.t_pos L.t_norm hP.1 hq x x').mp
    ((normFactor_eq_iff' L.t_pos _ x x').mp h)
  level_w := fun x x' h => (normFactor_eq_iff' L.t_pos _ x x').mpr
    ((level_eq_of_t_eq' L.t L.t_pos L.t_norm hP.1 hq x x').mpr h)
  law := pass.1
  M := L.M
  mult := L.mult
  admissible := L.admissible

theorem ordinaryShoreRunWith_norm (x x' : Fin q) :
    (ordinaryShoreRunWith hA hP pass L hq G).t x ^ 2 * rowLevel B x =
      (ordinaryShoreRunWith hA hP pass L hq G).t x' ^ 2 * rowLevel B x' :=
  norm_div_ref L.t_norm (refColour hq) x x'

end OrdinaryWith

section Ordinary

variable {q : ℕ} {A : Fin q → Fin q → ℂ} (hA : ∀ x y, A x y ≠ 0) (R : OrdinaryRun A)
  (pass : ProfileLaws R.B) (hq : 0 < q) (G : GridPresentation R.lift.table)

/-- The presentation of the lift with endpoint factors normalized at the
reference colour. -/
def normPresentation :
    GridPresentation (copyTable R.B R.lift.E R.lift.E (normFactor R.lift.t (refColour hq))
      (normFactor R.lift.t (refColour hq))) :=
  normPresentationWith R.lift.toCopyLift hq G

/-- The rows of a passing ordinary run, with the presentation normalized. -/
def ordinaryShoreRun : ShoreRun R.B A :=
  ordinaryShoreRunWith hA R.purification pass R.lift.toCopyLift hq G

end Ordinary

/-- The core of a presentation, numbered, is a complex Hadamard matrix with
root-of-unity entries. -/
theorem isRootHadamard_core {m n : ℕ} {D : Fin m → Fin n → ℂ} (P : GridPresentation D)
    (eC : P.Core ≃ Fin (Fintype.card P.Core)) :
    IsRootHadamard (fun a b => P.core (eC.symm a) (eC.symm b)) := by
  refine ⟨fun a b => P.core_torsion _ _, fun a b => ?_⟩
  have h := congrFun (congrFun P.hadamard (eC.symm a)) (eC.symm b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  have hs : (∑ k, P.core (eC.symm a) (eC.symm k) * (P.core (eC.symm b) (eC.symm k))⁻¹) =
      ∑ c, P.core (eC.symm a) c * star (P.core (eC.symm b) c) := by
    rw [← Equiv.sum_comp eC.symm (fun c => P.core (eC.symm a) c * star (P.core (eC.symm b) c))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_eq_inv_of_isOfFinOrder (P.core_torsion _ _)]
  rw [hs, h]
  by_cases hab : a = b
  · subst hab
    simp
  · have : eC.symm a ≠ eC.symm b := fun h' => hab (eC.symm.injective h')
    simp [hab, this]

section Form

namespace ShoreRun

variable {q : ℕ} {B A : Fin q → Fin q → ℂ} (S : ShoreRun B A)
  (hsym : ∀ y, S.G.rightCore (Function.surjInv S.onto' y) = S.G.leftCore (S.ι y) ∧
    S.G.rightWord (Function.surjInv S.onto' y) = S.G.leftWord (S.ι y) ∧
    S.G.rightPhase (Function.surjInv S.onto' y) = S.G.leftPhase (S.ι y))
  (hw : ∀ y, S.w' y = S.w y)

include hw in
theorem w'_purified (y : Fin q) : IsPurified S.T.π (S.w' y) := by
  rw [hw]
  exact S.w_purified y

end ShoreRun

namespace ShoreRun

variable {l r : ℕ} {B A : Fin l → Fin r → ℂ} (S : ShoreRun B A)
  (hP : ∀ y, IsPurified S.T.π (S.w' y))

include hP in
theorem isPurified_lift : ∀ i j, IsPurified S.T.π (copyTable B S.E S.E' S.w S.w' i j) :=
  isPurified_copyTable B _ _ _ _ S.T.purified S.w_purified hP

theorem m_pos : 0 < S.m := Fin.pos (S.ι ⟨0, S.hl⟩)

include hP in
theorem isPurified_axis' (ν : S.G.Axis) : IsPurified S.T.π (S.G.axis ν) :=
  isPurified_axis B _ _ _ _ S.G S.T.positive S.m_pos (S.isPurified_lift hP) ν

include hP in
theorem isPurified_scale' : IsPurified S.T.π S.G.scale :=
  isPurified_scale B _ _ _ _ S.G S.T.positive S.m_pos (S.isPurified_lift hP)

include hP in
/-- **The original entries in presentation form** (Theorem 4.1), on the rows
through `S` and on the columns through one copy of each. -/
theorem entry_gen (x : Fin l) (y : Fin r) :
    A x y = transport S.T.π S.T.γ S.G.scale * (S.μ x * S.θ x) *
      ((transport S.T.π S.T.γ (S.w' y))⁻¹ * S.G.rightPhase (Function.surjInv S.onto' y)) *
      S.G.core (S.G.leftCore (S.ι x)) (S.G.rightCore (Function.surjInv S.onto' y)) *
      wordFactor (fun ν => transport S.T.π S.T.γ (S.G.axis ν)) (S.G.leftWord (S.ι x))
        (S.G.rightWord (Function.surjInv S.onto' y)) := by
  have e0 := transport_entry (γ := S.T.γ) B S.E S.E' S.w S.w' S.G S.T.injective S.T.positive
    S.onto S.onto' S.T.purified S.w_purified hP x y
  rw [S.T.entry] at e0
  rw [e0]
  simp only [ShoreRun.μ, ShoreRun.θ, ShoreRun.ι, div_eq_mul_inv]
  ring

variable (red : S.G.Reduced)

include red hP in
theorem coupling_pow_four (ν : S.G.Axis) : transport S.T.π S.T.γ (S.G.axis ν) ^ 4 ≠ 1 := by
  have hκ := S.isPurified_axis' hP ν
  intro h
  rw [← transport_pow S.T.injective S.T.positive hκ] at h
  obtain ⟨-, h'⟩ := S.T.eq_of_isOfFinOrder (isPurified_pow _ hκ 4) (by
      rw [h]; exact IsOfFinOrder.one)
  rw [h] at h'
  rcases eq_or_of_pow_four h'.symm with h1 | h1 | h1 | h1
  · exact S.G.axis_ne_one ν h1
  · exact S.G.axis_ne_neg_one ν h1
  · exact (red ν).1 h1
  · exact (red ν).2 h1

end ShoreRun

namespace ShoreRun

variable {q : ℕ} {B A : Fin q → Fin q → ℂ} (S : ShoreRun B A)
  (hsym : ∀ y, S.G.rightCore (Function.surjInv S.onto' y) = S.G.leftCore (S.ι y) ∧
    S.G.rightWord (Function.surjInv S.onto' y) = S.G.leftWord (S.ι y) ∧
    S.G.rightPhase (Function.surjInv S.onto' y) = S.G.leftPhase (S.ι y))
  (hw : ∀ y, S.w' y = S.w y)

include hsym hw in
/-- **The original entries in presentation form** (Theorem 4.1), for a side
whose presentation has the same labels and phases on both ends:
`A(x, y) = J(λ) ρ_x θ_x ρ_y θ_y H(a_x, a_y) ∏ J(κ)^{s(x) ⊕ s(y)}`. -/
theorem entry_sym (x y : Fin q) :
    A x y = transport S.T.π S.T.γ S.G.scale * (S.μ x * S.θ x) * (S.μ y * S.θ y) *
      S.G.core (S.G.leftCore (S.ι x)) (S.G.leftCore (S.ι y)) *
      wordFactor (fun ν => transport S.T.π S.T.γ (S.G.axis ν)) (S.G.leftWord (S.ι x))
        (S.G.leftWord (S.ι y)) := by
  obtain ⟨h1, h2, h3⟩ := hsym y
  rw [S.entry_gen (S.w'_purified hw) x y, h1, h2, h3, hw]
  simp only [ShoreRun.μ, ShoreRun.θ]

variable (red : S.G.Reduced)

variable (hcore : ∀ a b, S.G.core b a = S.G.core a b)

/-- **The normal form over `ℂ` of a side with the same labels on both ends.** -/
def symForm (SF : ShoreForm S.word S.index S.μ S.θ) : NormalForm A where
  bits := S.e
  order := S.mC
  twins := SF.twins
  order_pos := Fintype.card_pos_iff.mpr ⟨S.G.leftCore (S.ι ⟨0, S.hl⟩)⟩
  twins_pos := SF.twins_pos
  colour := SF.colour
  scale := transport S.T.π S.T.γ S.G.scale
  scale_ne_zero := transport_ne_zero S.T.injective S.T.positive
    (S.isPurified_scale' (S.w'_purified hw))
  coupling j := transport S.T.π S.T.γ (S.G.axis (S.eA.symm j))
  coupling_ne_zero j := transport_ne_zero S.T.injective S.T.positive
    (S.isPurified_axis' (S.w'_purified hw) _)
  coupling_pow_four_ne_one j := S.coupling_pow_four (S.w'_purified hw) red _
  hadamard a b := S.G.core (S.eC.symm a) (S.eC.symm b)
  hadamard_isRootHadamard := isRootHadamard_core _ _
  hadamard_symm a b := (hcore _ _).symm
  magnitude := SF.magnitude
  magnitude_reduced := SF.magnitude_reduced
  phase := SF.phase
  phase_root := SF.phase_root
  entry := by
    have key : ∀ x y, A x y = transport S.T.π S.T.γ S.G.scale *
        gridFactor (fun j => transport S.T.π S.T.γ (S.G.axis (S.eA.symm j)))
          (SF.colour x).1 (SF.colour y).1 *
        S.G.core (S.eC.symm (SF.colour x).2.1) (S.eC.symm (SF.colour y).2.1) *
        SF.magnitude (SF.colour x).2.2 * SF.magnitude (SF.colour y).2.2 *
        SF.phase (SF.colour x).1 (SF.colour x).2.1 (SF.colour x).2.2 *
        SF.phase (SF.colour y).1 (SF.colour y).2.1 (SF.colour y).2.2 := by
      intro x y
      rw [SF.magnitude_colour, SF.magnitude_colour, SF.phase_colour, SF.phase_colour,
        SF.colour_word, SF.colour_word, SF.colour_index, SF.colour_index, S.entry_sym hsym hw x y]
      have hg := gridFactor_wordBits S.eA (fun ν => transport S.T.π S.T.γ (S.G.axis ν))
        (S.G.leftWord (S.ι x)) (S.G.leftWord (S.ι y))
      have hw1 : S.word x = fun j => boolBit (S.G.leftWord (S.ι x) (S.eA.symm j)) := rfl
      have hw2 : S.word y = fun j => boolBit (S.G.leftWord (S.ι y) (S.eA.symm j)) := rfl
      rw [hw1, hw2, hg]
      simp only [ShoreRun.index, Equiv.symm_apply_apply]
      ring
    intro s a k s' a' k'
    have := key (SF.colour.symm (s, a, k)) (SF.colour.symm (s', a', k'))
    simpa only [Equiv.apply_symm_apply] using this
  profileLaw := SF.profileLaw
  signLaw := SF.signLaw

end ShoreRun

theorem presentationOfEq_isOrdinary {m : ℕ} {D D' : Fin m → Fin m → ℂ} (h : D = D')
    {G : GridPresentation D} (ord : G.IsOrdinary) : (presentationOfEq h G).IsOrdinary := by
  subst h
  exact ord

section FormWith

variable {q : ℕ} {A B : Fin q → Fin q → ℂ} (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B)
  (pass : ProfileLaws B) (L : OrdinaryCopyLift B) (hq : 0 < q) (G : GridPresentation L.table)
  (ord : G.IsOrdinary) (red : G.Reduced)

include ord in
theorem ordinary_symWith (y : Fin q) :
    (ordinaryShoreRunWith hA hP pass L hq G).G.rightCore
        (Function.surjInv (ordinaryShoreRunWith hA hP pass L hq G).onto' y) =
      (ordinaryShoreRunWith hA hP pass L hq G).G.leftCore
        ((ordinaryShoreRunWith hA hP pass L hq G).ι y) ∧
    (ordinaryShoreRunWith hA hP pass L hq G).G.rightWord
        (Function.surjInv (ordinaryShoreRunWith hA hP pass L hq G).onto' y) =
      (ordinaryShoreRunWith hA hP pass L hq G).G.leftWord
        ((ordinaryShoreRunWith hA hP pass L hq G).ι y) ∧
    (ordinaryShoreRunWith hA hP pass L hq G).G.rightPhase
        (Function.surjInv (ordinaryShoreRunWith hA hP pass L hq G).onto' y) =
      (ordinaryShoreRunWith hA hP pass L hq G).G.leftPhase
        ((ordinaryShoreRunWith hA hP pass L hq G).ι y) := by
  obtain ⟨hc, hw, hp, -⟩ := ord
  exact ⟨congrFun hc _, congrFun hw _, congrFun hp _⟩

include ord in
theorem ordinary_core_symmWith (a b) :
    (ordinaryShoreRunWith hA hP pass L hq G).G.core b a =
      (ordinaryShoreRunWith hA hP pass L hq G).G.core a b := by
  exact congrFun (congrFun ord.2.2.2 a) b

/-- **The normal form over `ℂ` of a reduced ordinary presentation of a lift by admissible
multiplicities** (Lemma 25.6(i)), for every admissible copy map. -/
def ordinaryComplexFormWith
    (SF : ShoreForm (ordinaryShoreRunWith hA hP pass L hq G).word
      (ordinaryShoreRunWith hA hP pass L hq G).index
      (ordinaryShoreRunWith hA hP pass L hq G).μ (ordinaryShoreRunWith hA hP pass L hq G).θ) :
    NormalForm A :=
  (ordinaryShoreRunWith hA hP pass L hq G).symForm (ordinary_symWith hA hP pass L hq G ord)
    (fun _ => rfl) red (ordinary_core_symmWith hA hP pass L hq G ord) SF

end FormWith

variable {q : ℕ} {A : Fin q → Fin q → ℂ} (hA : ∀ x y, A x y ≠ 0) (R : OrdinaryRun A)
  (pass : ProfileLaws R.B) (hq : 0 < q) (G : GridPresentation R.lift.table) (ord : G.IsOrdinary)
  (red : G.Reduced)

include ord in
theorem ordinary_sym (y : Fin q) :
    (ordinaryShoreRun hA R pass hq G).G.rightCore
        (Function.surjInv (ordinaryShoreRun hA R pass hq G).onto' y) =
      (ordinaryShoreRun hA R pass hq G).G.leftCore ((ordinaryShoreRun hA R pass hq G).ι y) ∧
    (ordinaryShoreRun hA R pass hq G).G.rightWord
        (Function.surjInv (ordinaryShoreRun hA R pass hq G).onto' y) =
      (ordinaryShoreRun hA R pass hq G).G.leftWord ((ordinaryShoreRun hA R pass hq G).ι y) ∧
    (ordinaryShoreRun hA R pass hq G).G.rightPhase
        (Function.surjInv (ordinaryShoreRun hA R pass hq G).onto' y) =
      (ordinaryShoreRun hA R pass hq G).G.leftPhase ((ordinaryShoreRun hA R pass hq G).ι y) :=
  ordinary_symWith hA R.purification pass R.lift.toCopyLift hq G ord y

include ord in
theorem ordinary_core_symm (a b) :
    (ordinaryShoreRun hA R pass hq G).G.core b a =
      (ordinaryShoreRun hA R pass hq G).G.core a b :=
  ordinary_core_symmWith hA R.purification pass R.lift.toCopyLift hq G ord a b

/-- **The normal form over `ℂ` of a passing ordinary run.** -/
def ordinaryComplexForm
    (SF : ShoreForm (ordinaryShoreRun hA R pass hq G).word (ordinaryShoreRun hA R pass hq G).index
      (ordinaryShoreRun hA R pass hq G).μ (ordinaryShoreRun hA R pass hq G).θ) : NormalForm A :=
  ordinaryComplexFormWith hA R.purification pass R.lift.toCopyLift hq G ord red SF

end Form

end SymPlGH.Paper

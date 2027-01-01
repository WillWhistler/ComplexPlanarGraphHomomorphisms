module

public import SymPlGH.Evaluation.Ordinary.FermionicTensor

/-!
# The labelled fermionic fibre of the palette

Lemma 17.16, assembled
for the record theorem (Theorem 17.23). The fibre data of the palette
over the regular weak fibre with its fermion move (`FermionPalette`):

* at the level of the regular fibre, as Lemma 17.16 gives them: a field line has
  a one-dimensional fibre over every right label, at one left label; a
  grade reader at a right label has left labels in one fermion pair; a
  neutral letter has fibres only between labels of one fermion pair
  (`N⁺ = 1^{⊕m}`, `N⁻ = f^{⊕m'}`);
* at the level of the fermionic fibre, as Lemmas 17.16 and 17.8 prove
  them there: the commutant of a graded even strand is spanned by the
  multiplications by central neutral vectors, the
  passage of two neutral letters is the super flip, the passage of the
  fermion is the grading operator on `1_f = i (ε* ⊗ I_b)`.

The passages of the neutral letters are generated maps, natural for every
generated map Lemmas 17.7 and 17.9. `FermionPalette.toLabelled` is the
labelled super fibre consumed by the record theorem: line, reader and
neutral properties pass from the regular fibre to the fermionic fibre since
the move of the fermion carries the labels `(a, s)` to `(a, 1 - s)`
unitarily (`card_flip`, `map_flip_ne_zero`). Without a fermion,
`PlainPalette.toLabelled` reads the regular fibre over `J₀` with trivial
grading.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)

/-- A unitary between two coordinate spaces forces equal dimensions. -/
theorem card_eq_of_unitary {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℂ) (h1 : Mᴴ * M = 1) (h2 : M * Mᴴ = 1) : Fintype.card α = Fintype.card β := by
  have t1 := congrArg trace h1
  have t2 := congrArg trace h2
  rw [trace_one] at t1 t2
  rw [trace_mul_comm] at t1
  exact_mod_cast (t2.symm.trans t1)

/-- The move preserves dimensions. -/
theorem card_flip (W : Word L) (a c : J₀ × Bool) :
    Fintype.card (R.Idx W (flipLabel a) (flipLabel c)) = Fintype.card (R.Idx W a c) :=
  card_eq_of_unitary _ (R.move_unitary W a c).1 (R.move_unitary W a c).2

/-- The move preserves nonvanishing blocks. -/
theorem map_flip_ne_zero {X Y : Word L} (f : F.homSpan X Y) (a c : J₀ × Bool)
    (h : R.map f a c ≠ 0) : R.map f (flipLabel a) (flipLabel c) ≠ 0 := by
  intro zero
  apply h
  have e := R.map_flip f a c
  rw [zero] at e
  have := congrArg (fun T => (R.move Y a c)ᴴ * T * R.move X a c) e
  simp only [Matrix.mul_zero, Matrix.zero_mul] at this
  rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (R.move_unitary Y a c).1, Matrix.one_mul,
    Matrix.mul_assoc, (R.move_unitary X a c).1, Matrix.mul_one]

/-- The fermionic index type has as many elements as the even and odd index types together. -/
theorem card_fermionIdx (W : Word L) (a b : J₀) :
    Fintype.card (R.fermionIdx W a b) =
      Fintype.card (R.Idx W (a, false) (b, false)) + Fintype.card (R.Idx W (a, false) (b, true)) := by
  rw [show Fintype.card (R.fermionIdx W a b) =
      ∑ s : Bool, Fintype.card (R.Idx W (a, false) (b, s)) from Fintype.card_sigma, Fintype.sum_bool]
  ring

/-- **A field line** of the regular fibre gives a field line of the
fermionic fibre (Lemma 17.16). -/
theorem fermion_line_dim (W : Word L)
    (line : ∀ b : J₀ × Bool, ∃! a : J₀ × Bool, Fintype.card (R.Idx W a b) = 1 ∧
      ∀ a', a' ≠ a → Fintype.card (R.Idx W a' b) = 0)
    (b : J₀) : ∃! a : J₀, Fintype.card (R.fermionIdx W a b) = 1 ∧
      ∀ a', a' ≠ a → Fintype.card (R.fermionIdx W a' b) = 0 := by
  obtain ⟨⟨a₀, s₀⟩, ⟨h1, h0⟩, -⟩ := line (b, false)
  -- the left label over `(b, 1)` is the flip
  have g1 : Fintype.card (R.Idx W (a₀, !s₀) (b, true)) = 1 := by
    rw [← h1]; exact R.card_flip W (a₀, s₀) (b, false)
  have g0 : ∀ a', a' ≠ (a₀, !s₀) → Fintype.card (R.Idx W a' (b, true)) = 0 := by
    intro a' ha'
    have hne : flipLabel a' ≠ (a₀, s₀) := by
      intro e
      apply ha'
      obtain ⟨a'1, a'2⟩ := a'
      simp only [flipLabel, Prod.mk.injEq] at e
      obtain ⟨rfl, e2⟩ := e
      simp [← e2]
    rw [← R.card_flip W a' (b, true)]
    exact h0 _ hne
  have total : ∀ a, Fintype.card (R.fermionIdx W a b) = if a = a₀ then 1 else 0 := by
    intro a
    rw [card_fermionIdx]
    by_cases ha : a = a₀
    · subst ha
      cases s₀ with
      | false =>
        simp only [Bool.not_false] at g1 g0
        rw [h1, g0 _ (by simp)]
        simp
      | true =>
        simp only [Bool.not_true] at g1 g0
        rw [h0 _ (by simp), g1]
        simp
    · cases s₀ <;> simp only [Bool.not_true, Bool.not_false] at g1 g0 <;>
        rw [h0 _ (by simp [ha]), g0 _ (by simp [ha])] <;> simp [ha]
  refine ⟨a₀, ⟨by rw [total]; simp, fun a' ha' => by rw [total]; simp [ha']⟩, ?_⟩
  rintro a ⟨ha, -⟩
  rw [total] at ha
  by_contra hne
  simp [hne] at ha

/-- **A grade reader** of the regular fibre whose left labels at a right
label lie in one fermion pair has one left label in the fermionic fibre
(Lemma 17.16). -/
theorem fermion_grade_label {W : Word L} (p : F.homSpan W W)
    (pair : ∀ b a a' : J₀ × Bool, R.map p a b ≠ 0 → R.map p a' b ≠ 0 → a.1 = a'.1)
    (b a a' : J₀) (ha : R.fermionMap p a b ≠ 0) (ha' : R.fermionMap p a' b ≠ 0) : a = a' := by
  have block : ∀ c : J₀, R.fermionMap p c b ≠ 0 → ∃ s, R.map p (c, false) (b, s) ≠ 0 := by
    intro c hc
    by_contra none
    simp only [not_exists, ne_eq, not_not] at none
    apply hc
    unfold fermionMap
    rw [show (fun s : Bool => R.map p (c, false) (b, s)) = fun _ => 0 from funext none]
    exact blockDiagonal'_zero
  obtain ⟨s, hs⟩ := block a ha
  obtain ⟨s', hs'⟩ := block a' ha'
  by_cases e : s = s'
  · subst e
    exact pair (b, s) (a, false) (a', false) hs hs'
  · have hf := R.map_flip_ne_zero p (a', false) (b, s') hs'
    cases s <;> cases s'
    · exact absurd rfl e
    · exact pair (b, false) (a, false) (a', true) hs hf
    · exact pair (b, true) (a, false) (a', true) hs hf
    · exact absurd rfl e

/-- **Neutral fibres are diagonal** in the fermionic fibre (Lemma 17.16). -/
theorem fermion_neutral_diagonal (W : Word L)
    (pair : ∀ a b : J₀ × Bool, a.1 ≠ b.1 → Fintype.card (R.Idx W a b) = 0)
    (a b : J₀) (hab : a ≠ b) : Fintype.card (R.fermionIdx W a b) = 0 := by
  rw [card_fermionIdx, pair _ _ hab, pair _ _ hab]

end RegularFermionFibre

open RegularFermionFibre in
/-- **The palette data over the regular fibre with the fermion move**:
lines, readers and neutral letters as Lemma 17.16 gives them on the regular
fibre; the actions of the neutral letters, the simplicity of even corners,
the passages and the fermion as Lemmas 17.16 and 17.19 give them on
the fermionic fibre. -/
structure FermionPalette {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (R : RegularFermionFibre F J₀) (line neutral evenSort : L → Prop)
    (reader : ∀ W : Word L, Set (Mat F.dim W W)) where
  lineDim : ∀ ℓ, line ℓ → ∀ b : J₀ × Bool, ∃! a : J₀ × Bool,
    Fintype.card (R.Idx (.letter ℓ) a b) = 1 ∧ ∀ a', a' ≠ a → Fintype.card (R.Idx (.letter ℓ) a' b) = 0
  gradePair : ∀ (W : Word L) (p : F.homSpan W W), p.1 ∈ reader W → ∀ b a a' : J₀ × Bool,
    R.map p a b ≠ 0 → R.map p a' b ≠ 0 → a.1 = a'.1
  neutralPair : ∀ ν, neutral ν → ∀ a b : J₀ × Bool, a.1 ≠ b.1 →
    Fintype.card (R.Idx (.letter ν) a b) = 0
  leftAct : ∀ ν, neutral ν → ∀ ℓ, evenSort ℓ →
    F.homSpan (.tensor (.letter ν) (.letter ℓ)) (.letter ℓ)
  rightAct : ∀ ν, neutral ν → ∀ ℓ, evenSort ℓ →
    F.homSpan (.tensor (.letter ℓ) (.letter ν)) (.letter ℓ)
  /-- The product of a neutral letter (the restricted COPY product of Lemma 17.16). -/
  neutralMul : ∀ ν, neutral ν → F.homSpan (.tensor (.letter ν) (.letter ν)) (.letter ν)
  /-- **An even strand at fixed labels and grade is a simple bimodule up to the
  centres** (Lemma 17.16 and Theorem 17.23): an operator commuting with a
  grade reader and with all neutral actions is, on the range of the reader, a
  sum of products of left and right multiplications by central vectors of the
  neutral fibres. -/
  evenCommutant : ∀ ℓ (hℓ : evenSort ℓ) (p : F.homSpan (.letter ℓ) (.letter ℓ)),
    p.1 ∈ reader (.letter ℓ) → ∀ a b (T : Matrix (R.fermionIdx (.letter ℓ) a b) (R.fermionIdx (.letter ℓ) a b) ℂ),
    T * R.fermionMap p a b = R.fermionMap p a b * T →
    (∀ ν (hν : neutral ν) (x : R.fermionIdx (.letter ν) a a → ℂ) (v : R.fermionIdx (.letter ℓ) a b → ℂ),
      T *ᵥ (R.fermionMap (leftAct ν hν ℓ hℓ) a b *ᵥ (R.fermionJ (.letter ν) (.letter ℓ) a b *ᵥ relTensorVec a x v)) =
        R.fermionMap (leftAct ν hν ℓ hℓ) a b *ᵥ (R.fermionJ (.letter ν) (.letter ℓ) a b *ᵥ relTensorVec a x (T *ᵥ v))) →
    (∀ ν (hν : neutral ν) (x : R.fermionIdx (.letter ν) b b → ℂ) (v : R.fermionIdx (.letter ℓ) a b → ℂ),
      T *ᵥ (R.fermionMap (rightAct ν hν ℓ hℓ) a b *ᵥ (R.fermionJ (.letter ℓ) (.letter ν) a b *ᵥ relTensorVec b v x)) =
        R.fermionMap (rightAct ν hν ℓ hℓ) a b *ᵥ (R.fermionJ (.letter ℓ) (.letter ν) a b *ᵥ relTensorVec b (T *ᵥ v) x)) →
    ∃ (ν : L) (hν : neutral ν) (ν' : L) (hν' : neutral ν') (m : ℕ)
      (zl : Fin m → R.fermionIdx (.letter ν) a a → ℂ) (zr : Fin m → R.fermionIdx (.letter ν') b b → ℂ),
      (∀ k (x : R.fermionIdx (.letter ν) a a → ℂ),
        R.fermionMap (neutralMul ν hν) a a *ᵥ (R.fermionJ (.letter ν) (.letter ν) a a *ᵥ relTensorVec a (zl k) x) =
          R.fermionMap (neutralMul ν hν) a a *ᵥ (R.fermionJ (.letter ν) (.letter ν) a a *ᵥ relTensorVec a x (zl k))) ∧
      (∀ k (x : R.fermionIdx (.letter ν') b b → ℂ),
        R.fermionMap (neutralMul ν' hν') b b *ᵥ (R.fermionJ (.letter ν') (.letter ν') b b *ᵥ relTensorVec b (zr k) x) =
          R.fermionMap (neutralMul ν' hν') b b *ᵥ (R.fermionJ (.letter ν') (.letter ν') b b *ᵥ relTensorVec b x (zr k))) ∧
      ∀ v : R.fermionIdx (.letter ℓ) a b → ℂ, T *ᵥ (R.fermionMap p a b *ᵥ v) =
        ∑ k, R.fermionMap (leftAct ν hν ℓ hℓ) a b *ᵥ (R.fermionJ (.letter ν) (.letter ℓ) a b *ᵥ
          relTensorVec a (zl k) (R.fermionMap (rightAct ν' hν' ℓ hℓ) a b *ᵥ
            (R.fermionJ (.letter ℓ) (.letter ν') a b *ᵥ relTensorVec b (R.fermionMap p a b *ᵥ v) (zr k))))
  passage : ∀ ν, neutral ν → ∀ W : Word L, F.homSpan (.tensor (.letter ν) W) (.tensor W (.letter ν))
  passageNatural : ∀ ν (hν : neutral ν) {W W' : Word L} (g : F.homSpan W W'),
    (g.1 ⊗ₖ (1 : Mat F.dim (.letter ν) (.letter ν))) * (passage ν hν W).1 =
      (passage ν hν W').1 * ((1 : Mat F.dim (.letter ν) (.letter ν)) ⊗ₖ g.1)
  passageFlip : ∀ ν (hν : neutral ν) ν' (_ : neutral ν') b (x : R.fermionIdx (.letter ν) b b → ℂ)
    (y : R.fermionIdx (.letter ν') b b → ℂ) (s t : ℂ),
      R.fermionParity (.letter ν) b b *ᵥ x = s • x → R.fermionParity (.letter ν') b b *ᵥ y = t • y →
      (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      R.fermionMap (passage ν hν (.letter ν')) b b *ᵥ
          (R.fermionJ (.letter ν) (.letter ν') b b *ᵥ relTensorVec b x y) =
        (if s = -1 ∧ t = -1 then (-1 : ℂ) else 1) •
          (R.fermionJ (.letter ν') (.letter ν) b b *ᵥ relTensorVec b y x)
  fermion : Option {φ : L // neutral φ}
  oneF : ∀ φ : {φ : L // neutral φ}, fermion = some φ → ∀ b, R.fermionIdx (.letter φ.1) b b → ℂ
  fermionOdd : ∀ φ (h : fermion = some φ) b,
    R.fermionParity (.letter φ.1) b b *ᵥ oneF φ h b = -oneF φ h b
  fermionUnit : ∀ φ (h : fermion = some φ) b, ∑ i, star (oneF φ h b i) * oneF φ h b i = 1
  fermionDim : ∀ φ (_ : fermion = some φ) b, Fintype.card (R.fermionIdx (.letter φ.1) b b) = 1
  fermionGrading : ∀ φ (h : fermion = some φ) (W : Word L) a c (y : R.fermionIdx W a c → ℂ) (t : ℂ),
    R.fermionParity W a c *ᵥ y = t • y → (t = 1 ∨ t = -1) →
      R.fermionMap (passage φ.1 φ.2 W) a c *ᵥ
          (R.fermionJ (.letter φ.1) W a c *ᵥ relTensorVec a (oneF φ h a) y) =
        t • (R.fermionJ W (.letter φ.1) a c *ᵥ relTensorVec c y (oneF φ h c))

namespace FermionPalette

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {R : RegularFermionFibre F J₀} {line neutral evenSort : L → Prop}
  {reader : ∀ W : Word L, Set (Mat F.dim W W)}

open RegularFermionFibre in
/-- **The labelled fermionic fibre** (Lemma 17.16) consumed by the record
theorem. -/
def toLabelled (P : FermionPalette R line neutral evenSort reader) :
    LabelledSuperFibre F J₀ line neutral evenSort reader where
  Idx := R.fermionIdx
  idxFintype _ _ _ := inferInstance
  idxDecEq _ _ _ := inferInstance
  parity := R.fermionParity
  map f := R.fermionMap f
  J := R.fermionJ
  parity_involution := R.fermionParity_involution
  parity_selfAdjoint := R.fermionParity_selfAdjoint
  map_add := R.fermionMap_add
  map_smul := R.fermionMap_smul
  faithful f h := R.fermionMap_faithful f h
  map_one := R.fermionMap_one
  map_comp := R.fermionMap_comp
  map_adjoint := R.fermionMap_adjoint
  even := R.fermionMap_even
  j_unitary X Y a c := ⟨R.fermionJ_isometry X Y a c, R.fermionJ_coisometry X Y a c⟩
  J_even X Y a c b x y s t hx hy := R.fermionJ_even X Y a c b x y s t hx hy
  j_natural f g a c b x y := R.fermionJ_natural f g a c b x y
  J_assoc X Y Z a b c d x y z := R.fermionJ_assoc X Y Z a b c d x y z
  unitPt := R.fermionUnitPt
  J_unitL := R.fermionJ_unitL
  J_unitR := R.fermionJ_unitR
  unit_dim := R.fermion_unit_dim
  closed := R.fermion_closed
  line_dim ℓ hℓ b := R.fermion_line_dim (.letter ℓ) (P.lineDim ℓ hℓ) b
  grade_label W p hp b a a' ha ha' := R.fermion_grade_label p (P.gradePair W p hp) b a a' ha ha'
  neutral_diagonal ν hν a b hab := R.fermion_neutral_diagonal (.letter ν) (P.neutralPair ν hν) a b hab
  passage := P.passage
  passage_natural := P.passageNatural
  passage_flip := P.passageFlip
  leftAct := P.leftAct
  rightAct := P.rightAct
  neutralMul := P.neutralMul
  even_commutant := P.evenCommutant
  fermion := P.fermion
  oneF := P.oneF
  fermion_odd := P.fermionOdd
  fermion_unit := P.fermionUnit
  fermion_dim := P.fermionDim
  fermion_grading := P.fermionGrading

end FermionPalette

/-- **The palette data without a fermion** (Lemma 17.16: without a fermion `J₀ := J` and `F' := F`): the
regular fibre with trivial grading. -/
structure PlainPalette {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (R : RegularFibre F J₀) (line neutral evenSort : L → Prop)
    (reader : ∀ W : Word L, Set (Mat F.dim W W)) where
  lineDim : ∀ ℓ, line ℓ → ∀ b, ∃! a, Fintype.card (R.Idx (.letter ℓ) a b) = 1 ∧
    ∀ a', a' ≠ a → Fintype.card (R.Idx (.letter ℓ) a' b) = 0
  gradeLabel : ∀ (W : Word L) (p : F.homSpan W W), p.1 ∈ reader W → ∀ b a a',
    R.map p a b ≠ 0 → R.map p a' b ≠ 0 → a = a'
  neutralDiagonal : ∀ ν, neutral ν → ∀ a b, a ≠ b → Fintype.card (R.Idx (.letter ν) a b) = 0
  leftAct : ∀ ν, neutral ν → ∀ ℓ, evenSort ℓ →
    F.homSpan (.tensor (.letter ν) (.letter ℓ)) (.letter ℓ)
  rightAct : ∀ ν, neutral ν → ∀ ℓ, evenSort ℓ →
    F.homSpan (.tensor (.letter ℓ) (.letter ν)) (.letter ℓ)
  /-- The product of a neutral letter (the restricted COPY product of Lemma 17.16). -/
  neutralMul : ∀ ν, neutral ν → F.homSpan (.tensor (.letter ν) (.letter ν)) (.letter ν)
  /-- **An even strand at fixed labels and grade is a simple bimodule up to the
  centres** (for Lemma 17.27): an operator commuting with a
  grade reader and with all neutral actions is, on the range of the reader, a
  sum of products of left and right multiplications by central vectors of the
  neutral fibres. -/
  evenCommutant : ∀ ℓ (hℓ : evenSort ℓ) (p : F.homSpan (.letter ℓ) (.letter ℓ)),
    p.1 ∈ reader (.letter ℓ) → ∀ a b (T : Matrix (R.Idx (.letter ℓ) a b) (R.Idx (.letter ℓ) a b) ℂ),
    T * R.map p a b = R.map p a b * T →
    (∀ ν (hν : neutral ν) (x : R.Idx (.letter ν) a a → ℂ) (v : R.Idx (.letter ℓ) a b → ℂ),
      T *ᵥ (R.map (leftAct ν hν ℓ hℓ) a b *ᵥ (R.J (.letter ν) (.letter ℓ) a b *ᵥ relTensorVec a x v)) =
        R.map (leftAct ν hν ℓ hℓ) a b *ᵥ (R.J (.letter ν) (.letter ℓ) a b *ᵥ relTensorVec a x (T *ᵥ v))) →
    (∀ ν (hν : neutral ν) (x : R.Idx (.letter ν) b b → ℂ) (v : R.Idx (.letter ℓ) a b → ℂ),
      T *ᵥ (R.map (rightAct ν hν ℓ hℓ) a b *ᵥ (R.J (.letter ℓ) (.letter ν) a b *ᵥ relTensorVec b v x)) =
        R.map (rightAct ν hν ℓ hℓ) a b *ᵥ (R.J (.letter ℓ) (.letter ν) a b *ᵥ relTensorVec b (T *ᵥ v) x)) →
    ∃ (ν : L) (hν : neutral ν) (ν' : L) (hν' : neutral ν') (m : ℕ)
      (zl : Fin m → R.Idx (.letter ν) a a → ℂ) (zr : Fin m → R.Idx (.letter ν') b b → ℂ),
      (∀ k (x : R.Idx (.letter ν) a a → ℂ),
        R.map (neutralMul ν hν) a a *ᵥ (R.J (.letter ν) (.letter ν) a a *ᵥ relTensorVec a (zl k) x) =
          R.map (neutralMul ν hν) a a *ᵥ (R.J (.letter ν) (.letter ν) a a *ᵥ relTensorVec a x (zl k))) ∧
      (∀ k (x : R.Idx (.letter ν') b b → ℂ),
        R.map (neutralMul ν' hν') b b *ᵥ (R.J (.letter ν') (.letter ν') b b *ᵥ relTensorVec b (zr k) x) =
          R.map (neutralMul ν' hν') b b *ᵥ (R.J (.letter ν') (.letter ν') b b *ᵥ relTensorVec b x (zr k))) ∧
      ∀ v : R.Idx (.letter ℓ) a b → ℂ, T *ᵥ (R.map p a b *ᵥ v) =
        ∑ k, R.map (leftAct ν hν ℓ hℓ) a b *ᵥ (R.J (.letter ν) (.letter ℓ) a b *ᵥ
          relTensorVec a (zl k) (R.map (rightAct ν' hν' ℓ hℓ) a b *ᵥ
            (R.J (.letter ℓ) (.letter ν') a b *ᵥ relTensorVec b (R.map p a b *ᵥ v) (zr k))))
  passage : ∀ ν, neutral ν → ∀ W : Word L, F.homSpan (.tensor (.letter ν) W) (.tensor W (.letter ν))
  passageNatural : ∀ ν (hν : neutral ν) {W W' : Word L} (g : F.homSpan W W'),
    (g.1 ⊗ₖ (1 : Mat F.dim (.letter ν) (.letter ν))) * (passage ν hν W).1 =
      (passage ν hν W').1 * ((1 : Mat F.dim (.letter ν) (.letter ν)) ⊗ₖ g.1)
  /-- On two neutral letters the passage is the flip. -/
  passageFlip : ∀ ν (hν : neutral ν) ν' (_ : neutral ν') b (x : R.Idx (.letter ν) b b → ℂ)
    (y : R.Idx (.letter ν') b b → ℂ),
      R.map (passage ν hν (.letter ν')) b b *ᵥ (R.J (.letter ν) (.letter ν') b b *ᵥ relTensorVec b x y) =
        R.J (.letter ν') (.letter ν) b b *ᵥ relTensorVec b y x

namespace PlainPalette

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {R : RegularFibre F J₀} {line neutral evenSort : L → Prop}
  {reader : ∀ W : Word L, Set (Mat F.dim W W)}

/-- A vector is an eigenvector of the identity only with eigenvalue `1`, unless it is zero. -/
theorem eigen_one {α : Type} [Fintype α] [DecidableEq α] {x : α → ℂ} {s : ℂ}
    (h : (1 : Matrix α α ℂ) *ᵥ x = s • x) : x = 0 ∨ s = 1 := by
  rw [one_mulVec] at h
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have e : (s - 1) * x i = 0 := by rw [sub_mul, ← this]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hi)

/-- **The fibre without a fermion**, with trivial grading. -/
def toLabelled (P : PlainPalette R line neutral evenSort reader) :
    LabelledSuperFibre F J₀ line neutral evenSort reader where
  Idx := R.Idx
  idxFintype := R.idxFintype
  idxDecEq := R.idxDecEq
  parity _ _ _ := 1
  map f := R.map f
  J := R.J
  parity_involution _ _ _ := Matrix.one_mul 1
  parity_selfAdjoint _ _ _ := conjTranspose_one
  map_add := R.map_add
  map_smul := R.map_smul
  faithful := R.faithful
  map_one := R.map_one
  map_comp := R.map_comp
  map_adjoint := R.map_adjoint
  even _ _ _ := by rw [Matrix.mul_one, Matrix.one_mul]
  j_unitary := R.j_unitary
  J_even X Y a c b x y s t hx hy := by
    rw [one_mulVec]
    rcases eigen_one hx with h | h
    · subst h
      have : relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b 0 y = 0 := by
        funext p; simp [relTensorVec]
      rw [this, mulVec_zero, smul_zero]
    · rcases eigen_one hy with h' | h'
      · subst h'
        have : relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x 0 = 0 := by
          funext p; simp [relTensorVec]
        rw [this, mulVec_zero, smul_zero]
      · rw [h, h', one_mul, one_smul]
  j_natural := R.j_natural
  J_assoc := R.J_assoc
  unitPt := R.unitPt
  J_unitL := R.J_unitL
  J_unitR := R.J_unitR
  unit_dim := R.unit_dim
  closed := R.closed
  line_dim := P.lineDim
  grade_label := P.gradeLabel
  neutral_diagonal := P.neutralDiagonal
  passage := P.passage
  passage_natural := P.passageNatural
  passage_flip ν hν ν' hν' b x y s t hx hy _ _ := by
    rcases eigen_one hx with h | h
    · subst h
      have z1 : relTensorVec (I₁ := fun m => R.Idx (.letter ν) b m)
          (I₂ := fun m => R.Idx (.letter ν') m b) b 0 y = 0 := by funext p; simp [relTensorVec]
      have z2 : relTensorVec (I₁ := fun m => R.Idx (.letter ν') b m)
          (I₂ := fun m => R.Idx (.letter ν) m b) b y 0 = 0 := by funext p; simp [relTensorVec]
      rw [z1, z2, mulVec_zero, mulVec_zero, mulVec_zero, smul_zero]
    · rw [P.passageFlip ν hν ν' hν' b x y, h]
      have : ¬ ((1 : ℂ) = -1 ∧ t = -1) := fun e => by norm_num at e
      simp only [this, ite_false, one_smul]
  leftAct := P.leftAct
  rightAct := P.rightAct
  neutralMul := P.neutralMul
  even_commutant := P.evenCommutant
  fermion := none
  oneF _ h := absurd h (by simp)
  fermion_odd _ h := absurd h (by simp)
  fermion_unit _ h := absurd h (by simp)
  fermion_dim _ h := absurd h (by simp)
  fermion_grading _ h := absurd h (by simp)

end PlainPalette

end SymPlGH.Evaluation.Ordinary

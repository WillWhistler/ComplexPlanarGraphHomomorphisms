module

public import SymPlGH.Decision.Compile.Bal.Graded.SumLen

/-!
# The numbers of summands of the flat presentations

Section 44 (words of at most `C(b)` letters of the alphabet) with Theorem 45.2: the flat presentations of the
right-nested wraps along strings (`flatW`), of
the presented objects of words of input letters (`GradRd.flatNobj`), of the objects of the complete reductions
(`GradRd.flatPath`) and of `V V̄` (`GradRd.flatPv`) have a bounded number of summands when the wraps of the grading
letters, the objects of the rules and the presented objects of the input letters have at most `N` summands of at most
`M` leaves:

* `CardLe n A`: `A` has at most `n` summands; tensor products multiply (`cardLe_tensor`), the wrap of a word of `ℓ`
  leaves has at most `N^ℓ` summands (`cardLe_wp`), the wrap of a presented object of `c` summands of at most `n`
  leaves at most `c N^n` (`cardLe_wrapP`);
* `cardLe_flatW`: a wrap along a string of `s` letters of an object of `c` summands of at most `n` leaves, at most
  `c N^(n s M^s)`;
* `cardLe_flatPv`: at a string of length `L`, at most `N^(L M^L)`;
* `cardLe_flatPath`: at a reduction of a string of length `L`, at most `(N N^(M L M^L))^pathSteps`;
* `cardLe_flatNobj`: at a word of at most `E` input letters with strings of at most `S` letters, at most `nobjK^e`,
  `nobjK = N N^((E + 1) M^(S E + 1) S M^S)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut PObj

universe u v

section Pres

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section General

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- **A presented object with at most `n` summands.** -/
def CardLe (n : ℕ) (A : PObj T) : Prop := Fintype.card A.ι ≤ n

/-- The summand bound `CardLe n` is monotone in `n`. -/
theorem CardLe.mono {n n' : ℕ} (h : n ≤ n') {A : PObj T} (hA : CardLe n A) : CardLe n' A := hA.trans h

/-- The tensor of presented objects with at most `a` and `b` summands has at most `a * b` summands. -/
theorem cardLe_tensor {A B : PObj T} {a b : ℕ} (hA : CardLe a A) (hB : CardLe b B) : CardLe (a * b) (A.tensor B) := by
  show Fintype.card (A.ι × B.ι) ≤ a * b
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul hA hB

/-- The presented object of a word has one summand. -/
theorem cardLe_ofWord (w : Word τ) : CardLe 1 (PObj.ofWord T w) := by
  show Fintype.card Unit ≤ 1
  simp

/-- **The wraps of a wrap datum**: a word of `ℓ` leaves has at most `N^ℓ` summands when the wraps of the unit and of
the letters have at most `N`. -/
theorem cardLe_wp {g : Grading d} (W : WrapData T g) (hW : W.Checks) {N : ℕ} (hU : CardLe N W.unit.obj)
    (hL : ∀ l, CardLe N (W.letter l).obj) : ∀ w : Word τ, CardLe (N ^ wleaves w) (W.wp hW w).1.obj
  | .empty => by
    show Fintype.card W.unit.ι ≤ N ^ 1
    rw [pow_one]
    exact hU
  | .letter l => by
    show Fintype.card (W.letter l).ι ≤ N ^ 1
    rw [pow_one]
    exact hL l
  | .tensor w₁ w₂ => by
    have h1 := cardLe_wp W hW hU hL w₁
    have h2 := cardLe_wp W hW hU hL w₂
    show Fintype.card ((W.wp hW w₁).1.ι × (W.wp hW w₂).1.ι) ≤ N ^ (wleaves w₁ + wleaves w₂)
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul h1 h2

end General

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The wrap of a presented object by a grading letter**: at most `c N^n` summands for an object of `c` summands of
at most `n` leaves. -/
theorem cardLe_wrapP (a : GLet (d := d) G) {N c n : ℕ} (hN : 1 ≤ N) (hU : CardLe N a.W.unit.obj)
    (hL : ∀ l, CardLe N (a.W.letter l).obj) {A : PObj (genWordCat d G)} (hA : CardLe c A) (hl : LeavesLe n A) :
    CardLe (c * N ^ n) (a.wrapP A) := by
  show Fintype.card (Σ i : A.ι, (a.wpo (A.P i)).ι) ≤ c * N ^ n
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (a.wpo (A.P i)).ι ≤ ∑ _i : A.ι, N ^ n :=
        Finset.sum_le_sum fun i _ => (cardLe_wp a.W a.hW hU hL (A.P i)).trans (Nat.pow_le_pow_right hN (hl i))
    _ = Fintype.card A.ι * N ^ n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ c * N ^ n := Nat.mul_le_mul_right _ hA

/-- Nesting a presentation keeps the bound on the number of summands. -/
theorem cardLe_nestP {c : ℕ} {Y : C} (p : Pres (genWordCat d G) Y) (hp : CardLe c p.obj) : CardLe c (nestP p).obj :=
  hp

section Strings

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **A wrap along a string of `s` letters**: at most `c N^(n s M^s)` summands for an object of `c` summands of at
most `n` leaves. -/
theorem cardLe_flatW {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hU : ∀ a, CardLe N (ltr a).W.unit.obj)
    (hL : ∀ a l, CardLe N ((ltr a).W.letter l).obj) (hUl : ∀ a, LeavesLe M (ltr a).W.unit.obj)
    (hLl : ∀ a l, LeavesLe M ((ltr a).W.letter l).obj) :
    ∀ (u : List (GLetter Φ.n)) {A : PObj (genWordCat d G)} {c n : ℕ}, CardLe c A → LeavesLe n A →
      CardLe (c * N ^ (n * (u.length * M ^ u.length))) (flatW ltr u A).obj
  | [], A, c, n, hc, _ => by
    have hc' : Fintype.card A.ι ≤ c := hc
    show Fintype.card A.ι ≤ c * N ^ (n * (0 * M ^ 0))
    simpa using hc'
  | a :: u, A, c, n, hc, hn => by
    have ih := cardLe_flatW hN hM hU hL hUl hLl u hc hn
    have hl := leavesLe_flatW ltr hUl hLl u hn
    have h := cardLe_wrapP (ltr a).toGLet hN (hU a) (hL a) (cardLe_nestP _ ih) (leavesLe_nestP _ hl)
    show Fintype.card ((ltr a).wrapP (nestP (flatW ltr u A)).obj).ι ≤
      c * N ^ (n * ((a :: u).length * M ^ (a :: u).length))
    refine h.trans ?_
    rw [Nat.mul_assoc, ← pow_add]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN ?_)
    have hp : M ^ u.length ≤ M ^ (u.length + 1) := Nat.pow_le_pow_right hM (Nat.le_succ _)
    simp only [List.length_cons]
    have e1 : n * ((u.length + 1) * M ^ (u.length + 1)) =
        n * (u.length * M ^ (u.length + 1)) + n * M ^ (u.length + 1) := by
      ring
    have e2 : n * (u.length * M ^ u.length) ≤ n * (u.length * M ^ (u.length + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    have e3 : M ^ u.length * n ≤ n * M ^ (u.length + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp
    omega

/-- **The presentation of `V V̄` of a string of `L` letters**: at most `N^(L M^L)` summands. -/
theorem cardLe_flatPv {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hU : ∀ a, CardLe N (ltr a).W.unit.obj)
    (hL : ∀ a l, CardLe N ((ltr a).W.letter l).obj) (hUl : ∀ a, LeavesLe M (ltr a).W.unit.obj)
    (hLl : ∀ a l, LeavesLe M ((ltr a).W.letter l).obj) (x : List (GLetter Φ.n)) :
    CardLe (N ^ (x.length * M ^ x.length)) (GradRd.flatPv ltr x).obj := by
  have h := cardLe_flatW ltr hN hM hU hL hUl hLl x (cardLe_ofWord (T := genWordCat d G) .empty)
    (leavesLe_ofWord (T := genWordCat d G) .empty)
  rw [show wleaves (Word.empty : Word (Λ ⊕ κ)) = 1 from rfl, Nat.one_mul, Nat.one_mul] at h
  exact h

/-- **The object of a reduction of a string of length `L`**: at most `(N N^(M L M^L))^pathSteps` summands when the
objects of the rules have at most `N` summands of at most `M` leaves. -/
theorem cardLe_flatPath (Rs : GRules ltr) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hU : ∀ a, CardLe N (ltr a).W.unit.obj) (hL : ∀ a l, CardLe N ((ltr a).W.letter l).obj)
    (hUl : ∀ a, LeavesLe M (ltr a).W.unit.obj) (hLl : ∀ a l, LeavesLe M ((ltr a).W.letter l).obj)
    (hB : ∀ r h, CardLe N (Rs.B r h)) (hBl : ∀ r h, LeavesLe M (Rs.B r h)) :
    ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w),
      CardLe ((N * N ^ (M * (w.length * M ^ w.length))) ^ pathSteps P) (GradRd.flatPath Rs P).obj
  | _, .done _ => by
    show Fintype.card Unit ≤ _
    simp [pathSteps]
  | w, .step sd rest => by
    have h1 := cardLe_flatW ltr hN hM hU hL hUl hLl sd.p (hB sd.r sd.h) (hBl sd.r sd.h)
    have h2 := cardLe_flatPath Rs hN hM hU hL hUl hLl hB hBl rest
    have hp := length_p_le sd
    have ho := length_out_le sd
    show Fintype.card ((flatW ltr sd.p (Rs.B sd.r sd.h)).obj.ι × (GradRd.flatPath Rs rest).obj.ι) ≤ _
    rw [Fintype.card_prod]
    simp only [pathSteps, pow_succ]
    have m1 : N * N ^ (M * (sd.p.length * M ^ sd.p.length)) ≤ N * N ^ (M * (w.length * M ^ w.length)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp
        (Nat.pow_le_pow_right hM hp))))
    have m2 : (N * N ^ (M * (sd.out.length * M ^ sd.out.length))) ^ pathSteps rest ≤
        (N * N ^ (M * (w.length * M ^ w.length))) ^ pathSteps rest :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.mul_le_mul_left _ (Nat.mul_le_mul ho
        (Nat.pow_le_pow_right hM ho))))) _
    have m3 : Fintype.card (flatW ltr sd.p (Rs.B sd.r sd.h)).obj.ι ≤ N * N ^ (M * (sd.p.length * M ^ sd.p.length)) :=
      h1
    calc Fintype.card (flatW ltr sd.p (Rs.B sd.r sd.h)).obj.ι * Fintype.card (GradRd.flatPath Rs rest).obj.ι
        ≤ (N * N ^ (M * (w.length * M ^ w.length))) * (N * N ^ (M * (w.length * M ^ w.length))) ^ pathSteps rest :=
          Nat.mul_le_mul (m3.trans m1) (h2.trans m2)
      _ = _ := by ring

end Strings

section Inputs

variable (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc)

/-- The bound on the summands per input letter of the flat presentation of a word of at most `E` input letters. -/
def nobjK (N M S E : ℕ) : ℕ := N * N ^ ((E + 1) * M ^ (S * E + 1) * (S * M ^ S))

/-- **The flat presentation of the presented object of a word of at most `E` input letters**: at most `nobjK^e`
summands at a word of `e` letters, when the presented objects of the input letters and the wraps of the grading
letters have at most `N` summands of at most `M` leaves and the strings of the input letters at most `S` letters. -/
theorem cardLe_flatNobj {N M S E : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hU : ∀ a, CardLe N (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, CardLe N ((gc.ltr a).W.letter l).obj) (hUl : ∀ a, LeavesLe M (gc.ltr a).W.unit.obj)
    (hLl : ∀ a l, LeavesLe M ((gc.ltr a).W.letter l).obj) (hA : ∀ z, CardLe N (gi.A z))
    (hAl : ∀ z, LeavesLe M (gi.A z)) (hv : ∀ z, (gi.v z).length ≤ S) :
    ∀ es : List gi.ι, es.length ≤ E → CardLe (nobjK N M S E ^ es.length) (GradRd.flatNobj gc gi es).obj
  | [], _ => by
    show Fintype.card Unit ≤ _
    simp
  | [z], _ => by
    have h := hA z
    show Fintype.card (gi.A z).ι ≤ nobjK N M S E ^ 1
    rw [pow_one]
    exact h.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hN))
  | z :: z' :: zs, hE => by
    have hE' : (z' :: zs).length ≤ E := by simp only [List.length_cons] at hE ⊢; omega
    have ih := cardLe_flatNobj hN hM hU hL hUl hLl hA hAl hv (z' :: zs) hE'
    have hl := leavesLe_flatNobj gc gi hM hUl hLl hAl hv (z' :: zs)
    have hW := cardLe_flatW gc.ltr hN hM hU hL hUl hLl (gi.v z) ih hl
    show Fintype.card ((gi.A z).ι × (flatW gc.ltr (gi.v z) (GradRd.flatNobj gc gi (z' :: zs)).obj).obj.ι) ≤ _
    rw [Fintype.card_prod]
    set e := (z' :: zs).length with he
    have hz := hv z
    have he1 : (z :: z' :: zs).length = e + 1 := by simp [he]
    rw [he1, pow_succ]
    -- the exponent of the wrap of the rest
    have hx : (e + 1) * M ^ (S * e + 1) * ((gi.v z).length * M ^ (gi.v z).length) ≤
        (E + 1) * M ^ (S * E + 1) * (S * M ^ S) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hM (by nlinarith)))
        (Nat.mul_le_mul hz (Nat.pow_le_pow_right hM hz))
    have hW' : Fintype.card (flatW gc.ltr (gi.v z) (GradRd.flatNobj gc gi (z' :: zs)).obj).obj.ι ≤
        nobjK N M S E ^ e * N ^ ((E + 1) * M ^ (S * E + 1) * (S * M ^ S)) :=
      hW.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN hx))
    calc Fintype.card (gi.A z).ι * Fintype.card (flatW gc.ltr (gi.v z) (GradRd.flatNobj gc gi (z' :: zs)).obj).obj.ι
        ≤ N * (nobjK N M S E ^ e * N ^ ((E + 1) * M ^ (S * E + 1) * (S * M ^ S))) := Nat.mul_le_mul (hA z) hW'
      _ = nobjK N M S E ^ e * nobjK N M S E := by unfold nobjK; ring

end Inputs

end Pres

end SymPlGH.Decision.Compile.Bal.Graded

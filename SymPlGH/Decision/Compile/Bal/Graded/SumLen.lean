module

public import SymPlGH.Decision.Compile.Bal.Graded.GradReadsIn
public import SymPlGH.Decision.Spaces.Graded.GenNBend
public import SymPlGH.Decision.Loops.Cut.GradedRules

/-!
# The leaves of the summands of the flat presentations

Section 44: the summands
of the flat presentations of the right-nested wraps along strings (`flatW`), of the presented objects of words of
input letters (`GradRd.flatNobj`), of the objects of the complete reductions (`GradRd.flatPath`) and of `V V̄`
(`GradRd.flatPv`) have a bounded number of leaves when the wraps of the grading letters, the objects of the rules and
the presented objects of the input letters have summands of at most `M` leaves:

* `LeavesLe n A`: every summand of `A` has at most `n` leaves; tensor products add (`leavesLe_tensor`), the wraps of a
  grading letter multiply by `M` (`leavesLe_wp`, `leavesLe_wrapP`), right-nesting keeps the leaves (`wleaves_nest`);
* `leavesLe_flatW`: a wrap along a string of `s` letters, at most `M^s` times the leaves of the wrapped summand;
* `leavesLe_flatNobj`: at a word of `e` input letters with strings of at most `S` letters, at most
  `(e + 1) M^(S e + 1)`;
* `leavesLe_flatPath`: at a reduction of a string of length `L`, at most `pathSteps · M^L M + 1`;
* `leavesLe_flatPv`: at a string of length `L`, at most `M^L`;
* `length_nstr_inWord`: the string of a word of `e` input letters has at most `S e` letters.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut PObj

universe u v

/-! ### Leaves of words -/

/-- The leaf count `wleaves` of a word is the length of its list of leaves. -/
theorem wleaves_eq_length {α : Type} : ∀ W : Word α, wleaves W = (leaves W).length
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp [wleaves, leaves, wleaves_eq_length U, wleaves_eq_length V]

/-- The right-nested word of a nonempty list has as many leaves as the list has entries. -/
theorem wleaves_rnest {α : Type} : ∀ l : List (Option α), l ≠ [] → wleaves (rnest l) = l.length
  | [], h => absurd rfl h
  | [x], _ => by cases x <;> rfl
  | x :: y :: l, _ => by
    rw [rnest, wleaves, wleaves_rnest (y :: l) (List.cons_ne_nil _ _)]
    cases x <;> simp [leafO, wleaves, Nat.add_comm]

/-- Nesting a word keeps its leaf count. -/
theorem wleaves_nest {α : Type} (W : Word α) : wleaves (nest W) = wleaves W := by
  rw [nest, wleaves_rnest _ (leaves_ne W), wleaves_eq_length]

section Pres

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section General

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- **Every summand of a presented object has at most `n` leaves.** -/
def LeavesLe (n : ℕ) (A : PObj T) : Prop := ∀ i, wleaves (A.P i) ≤ n

/-- The leaf bound `LeavesLe n` is monotone in `n`. -/
theorem LeavesLe.mono {n n' : ℕ} (h : n ≤ n') {A : PObj T} (hA : LeavesLe n A) : LeavesLe n' A :=
  fun i => (hA i).trans h

/-- The tensor of presented objects with leaf bounds `a` and `b` has leaf bound `a + b`. -/
theorem leavesLe_tensor {A B : PObj T} {a b : ℕ} (hA : LeavesLe a A) (hB : LeavesLe b B) :
    LeavesLe (a + b) (A.tensor B) :=
  fun p => Nat.add_le_add (hA p.1) (hB p.2)

/-- The presented object of a word has the leaf count of the word as leaf bound. -/
theorem leavesLe_ofWord (w : Word τ) : LeavesLe (wleaves w) (PObj.ofWord T w) := fun _ => le_rfl

/-- **The wraps of a wrap datum multiply the leaves by `M`** when its wraps of the unit and of the letters have
summands of at most `M` leaves. -/
theorem leavesLe_wp {g : Grading d} (W : WrapData T g) (hW : W.Checks) {M : ℕ} (hU : LeavesLe M W.unit.obj)
    (hL : ∀ l, LeavesLe M (W.letter l).obj) : ∀ w : Word τ, LeavesLe (M * wleaves w) (W.wp hW w).1.obj
  | .empty => fun i => by
    show wleaves (W.unit.P i) ≤ M * wleaves (Word.empty : Word τ)
    rw [show wleaves (Word.empty : Word τ) = 1 from rfl, Nat.mul_one]
    exact hU i
  | .letter l => fun i => by
    show wleaves ((W.letter l).P i) ≤ M * wleaves (Word.letter l : Word τ)
    rw [show wleaves (Word.letter l : Word τ) = 1 from rfl, Nat.mul_one]
    exact hL l i
  | .tensor w₁ w₂ => fun p => by
    have h1 := leavesLe_wp W hW hU hL w₁ p.1
    have h2 := leavesLe_wp W hW hU hL w₂ p.2
    show wleaves ((W.wp hW w₁).1.P p.1) + wleaves ((W.wp hW w₂).1.P p.2) ≤ M * (wleaves w₁ + wleaves w₂)
    rw [Nat.mul_add]
    exact Nat.add_le_add h1 h2

end General

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The wrap of a presented object by a grading letter multiplies the leaves by `M`.** -/
theorem leavesLe_wrapP (a : GLet (d := d) G) {M n : ℕ} (hU : LeavesLe M a.W.unit.obj)
    (hL : ∀ l, LeavesLe M (a.W.letter l).obj) {A : PObj (genWordCat d G)} (hA : LeavesLe n A) :
    LeavesLe (M * n) (a.wrapP A) := fun q =>
  (leavesLe_wp a.W a.hW hU hL (A.P q.1) q.2).trans (Nat.mul_le_mul_left M (hA q.1))

/-- Nesting a presentation keeps its leaf bound. -/
theorem leavesLe_nestP {n : ℕ} {Y : C} (p : Pres (genWordCat d G) Y) (hp : LeavesLe n p.obj) :
    LeavesLe n (nestP p).obj := fun i => by
  show wleaves (nest (p.P i)) ≤ n
  rw [wleaves_nest]
  exact hp i

section Strings

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **A wrap along a string of `s` letters** multiplies the leaves by at most `M^s`. -/
theorem leavesLe_flatW {M : ℕ} (hU : ∀ a, LeavesLe M (ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe M ((ltr a).W.letter l).obj) :
    ∀ (u : List (GLetter Φ.n)) {A : PObj (genWordCat d G)} {n : ℕ}, LeavesLe n A →
      LeavesLe (M ^ u.length * n) (flatW ltr u A).obj
  | [], A, n, hA => fun i => by
    show wleaves (A.P i) ≤ M ^ 0 * n
    rw [pow_zero, one_mul]
    exact hA i
  | a :: u, A, n, hA => fun q => by
    have h := leavesLe_wrapP (ltr a).toGLet (hU a) (hL a) (leavesLe_nestP _ (leavesLe_flatW hU hL u hA)) q
    show wleaves (((ltr a).wrapP (nestP (flatW ltr u A)).obj).P q) ≤ M ^ (a :: u).length * n
    rw [List.length_cons, pow_succ, Nat.mul_comm (M ^ u.length) M, Nat.mul_assoc]
    exact h

/-- **The presentation of `V V̄` of a string of `L` letters** has summands of at most `M^L` leaves. -/
theorem leavesLe_flatPv {M : ℕ} (hU : ∀ a, LeavesLe M (ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe M ((ltr a).W.letter l).obj) (x : List (GLetter Φ.n)) :
    LeavesLe (M ^ x.length) (GradRd.flatPv ltr x).obj := fun i => by
  have h := leavesLe_flatW ltr hU hL x (leavesLe_ofWord (T := genWordCat d G) .empty) i
  rw [show wleaves (Word.empty : Word (Λ ⊕ κ)) = 1 from rfl, Nat.mul_one] at h
  exact h

/-- **The object of a reduction of a string of length `L`** has summands of at most `pathSteps · M^L M + 1` leaves
when the objects of the rules have summands of at most `M` leaves (`1 ≤ M`). -/
theorem leavesLe_flatPath (Rs : GRules ltr) {M : ℕ} (hM : 1 ≤ M) (hU : ∀ a, LeavesLe M (ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe M ((ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe M (Rs.B r h)) :
    ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w),
      LeavesLe (pathSteps P * (M ^ w.length * M) + 1) (GradRd.flatPath Rs P).obj
  | _, .done _ => fun _ => by simp [GradRd.flatPath, pathSteps, wleaves]
  | w, .step sd rest => fun p => by
    have h1 := leavesLe_flatW ltr hU hL sd.p (hB sd.r sd.h) p.1
    have h2 := leavesLe_flatPath Rs hM hU hL hB rest p.2
    have hp : M ^ sd.p.length ≤ M ^ w.length := Nat.pow_le_pow_right hM (length_p_le sd)
    have ho : M ^ sd.out.length ≤ M ^ w.length := Nat.pow_le_pow_right hM (length_out_le sd)
    show wleaves ((flatW ltr sd.p (Rs.B sd.r sd.h)).P p.1) + wleaves ((GradRd.flatPath Rs rest).P p.2) ≤
      pathSteps (SPath.step sd rest) * (M ^ w.length * M) + 1
    have h3 := Nat.mul_le_mul_right M hp
    have h4 := Nat.mul_le_mul_left (pathSteps rest) (Nat.mul_le_mul_right M ho)
    simp only [pathSteps]
    nlinarith

end Strings

section Inputs

variable (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc)

/-- **The string of a word of `e` input letters** whose strings have at most `S` letters has at most `S e`
letters. -/
theorem length_nstr_inWord {S : ℕ} (hv : ∀ z, (gi.v z).length ≤ S) :
    ∀ es : List gi.ι, (nstr gc gi (inWord gc gi es)).length ≤ S * es.length
  | [] => by simp [inWord, nstr]
  | [z] => by simpa [inWord, nstr] using hv z
  | z :: z' :: zs => by
    have ih := length_nstr_inWord hv (z' :: zs)
    have h := hv z
    show (gi.v z ++ nstr gc gi (inWord gc gi (z' :: zs))).length ≤ S * (z :: z' :: zs).length
    rw [List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- **The flat presentation of the presented object of a word of `e` input letters** has summands of at most
`(e + 1) M^(S e + 1)` leaves when the presented objects of the input letters and the wraps of the grading letters have
summands of at most `M` leaves (`1 ≤ M`) and the strings of the input letters at most `S` letters. -/
theorem leavesLe_flatNobj {M S : ℕ} (hM : 1 ≤ M) (hU : ∀ a, LeavesLe M (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe M ((gc.ltr a).W.letter l).obj) (hA : ∀ z, LeavesLe M (gi.A z))
    (hv : ∀ z, (gi.v z).length ≤ S) :
    ∀ es : List gi.ι, LeavesLe ((es.length + 1) * M ^ (S * es.length + 1)) (GradRd.flatNobj gc gi es).obj
  | [] => fun _ => by
    show 1 ≤ ([] : List gi.ι).length.succ * M ^ (S * 0 + 1)
    simpa using hM
  | [z] => fun i => by
    have h := hA z i
    show wleaves ((gi.A z).P i) ≤ ([z].length + 1) * M ^ (S * [z].length + 1)
    have h1 : M ≤ M ^ (S * 1 + 1) := Nat.le_self_pow (by omega) M
    simp only [List.length_singleton]
    nlinarith
  | z :: z' :: zs => fun p => by
    have ih := leavesLe_flatNobj hM hU hL hA hv (z' :: zs)
    have hW := leavesLe_flatW gc.ltr hU hL (gi.v z) ih p.2
    have h1 := hA z p.1
    show wleaves ((gi.A z).P p.1) +
        wleaves ((flatW gc.ltr (gi.v z) (GradRd.flatNobj gc gi (z' :: zs)).obj).P p.2) ≤
      ((z :: z' :: zs).length + 1) * M ^ (S * (z :: z' :: zs).length + 1)
    set e := (z' :: zs).length with he
    have hpow1 : M ^ (gi.v z).length ≤ M ^ S := Nat.pow_le_pow_right hM (hv z)
    have hpow2 : M ^ S * M ^ (S * e + 1) = M ^ (S * (e + 1) + 1) := by
      rw [← pow_add]; congr 1; ring
    have hpow3 : M ≤ M ^ (S * (e + 1) + 1) := Nat.le_self_pow (by omega) M
    have hW' : wleaves ((flatW gc.ltr (gi.v z) (GradRd.flatNobj gc gi (z' :: zs)).obj).P p.2) ≤
        (e + 1) * M ^ (S * (e + 1) + 1) := by
      calc _ ≤ M ^ (gi.v z).length * ((e + 1) * M ^ (S * e + 1)) := hW
        _ ≤ M ^ S * ((e + 1) * M ^ (S * e + 1)) := Nat.mul_le_mul_right _ hpow1
        _ = (e + 1) * (M ^ S * M ^ (S * e + 1)) := by ring
        _ = (e + 1) * M ^ (S * (e + 1) + 1) := by rw [hpow2]
    have hl : (z :: z' :: zs).length = e + 1 := by simp [he]
    rw [hl]
    nlinarith

end Inputs

end Pres

end SymPlGH.Decision.Compile.Bal.Graded

module

public import SymPlGH.Decision.Loops.Cut.RulePaths
public import SymPlGH.Decision.Loops.Cut.OddArith
public import SymPlGH.Decision.Spaces.Graded.GInputs

/-!
# The rules of the nested cups and the bounded memberships of the graded checks (Section 44)

Section 44: for a string `v`, `v̄` denotes its reversed dual path, `d_v` the nested cup into `v̄ v` and
`λ_v > 0` its squared length; the isometries of the rules are, for a rule `u → v`, `u → B_r v` with
`B_r = u v̄`, `1_u d_v/√λ_v`, and for an input `Z` with normal string `v` of its label, `Z → A_Z v` with
`A_Z = Z v̄`, `1_Z d_v/√λ_v`. These are finite calculations on shapes (Theorem 44.4): for each complete
reduction the string decreases in length or inversions, and `d₀ ≥ 2` is the largest total word length over the
listed pairs.

* `cupMap`: the nested cup `1_X d_v : X → (X v̄) v`, an isometry up to `λ_v`; `cupRules`: the rules of Section 44
  with `B_r` presented as `u v̄`; `cupInputs`: the input letters of Section 44 with `A_Z` presented as `Z v̄`.
* Word lengths: the wraps by the strand of a string multiply the leaves by at most `w` per letter
  (`strS_F_leaves`, `pv_leaves`); a reduction from a string of length at most `n` has at most `redB n` steps
  (`pathSteps_le`), since `|w| (n² + 1) + inv w` decreases; its accumulated object has words of at most
  `1 + redB n · w^n · L_B` leaves (`obj_leaves`).
* Memberships with bounded expressions from `GenAll` at `d₀`: the checks of the rules (`nmem_of_genAll`), the
  comparisons of two reductions of a string of bounded length (`ovl_of_genAll`), and the overlap tests of
  Lemma 44.1 (`overlapTests_of_genAll`): two steps covering an overlap act on a string of at most `|lhs₁| + |lhs₂|`
  letters, and their complete reductions end at the same irreducible string (`eq_of_irreducible`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded

universe u v

/-! ### Strings and reductions -/

section Reductions

variable {Φ : Factors}

/-- The right side of a rule is not longer than its left side. -/
theorem length_rhs_le (r : Rule Φ.n) : r.rhs.length ≤ (r.lhs Φ).length := by
  cases r <;> simp [Rule.lhs, Rule.rhs]

/-- The output of a step is not longer than its input. -/
theorem length_out_le {w : List (GLetter Φ.n)} (s : StepD Φ w) : s.out.length ≤ w.length := by
  have h := congrArg List.length s.hw
  have h2 := length_rhs_le s.r
  simp only [List.length_append] at h
  simp only [StepD.out, List.length_append]
  omega

/-- The prefix of a step is not longer than its input. -/
theorem length_p_le {w : List (GLetter Φ.n)} (s : StepD Φ w) : s.p.length ≤ w.length := by
  have h := congrArg List.length s.hw
  simp only [List.length_append] at h
  omega

/-- The number of steps of a reduction. -/
def pathSteps : {w : List (GLetter Φ.n)} → SPath Φ w → ℕ
  | _, .done _ => 0
  | _, .step _ rest => pathSteps rest + 1

/-- The final string of a reduction path is not longer than its start. -/
theorem length_last_le : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), P.last.length ≤ w.length
  | _, .done _ => le_rfl
  | _, .step s rest => (length_last_le rest).trans (length_out_le s)

/-- The inversion count of a word is at most the square of its length. -/
theorem inv_le_sq : ∀ w : List (GLetter Φ.n), Φ.inv w ≤ w.length * w.length
  | [] => le_rfl
  | a :: w => by
    have h1 := inv_le_sq w
    have h2 : w.countP (fun b => decide (b.1 < a.1)) ≤ w.length := List.countP_le_length
    simp only [Factors.inv, List.length_cons]
    nlinarith

/-- A step decreases the potential `|w| (n² + 1) + inv w` of strings of length at most `n`. -/
theorem step_potential {n : ℕ} {w : List (GLetter Φ.n)} (s : StepD Φ w) (hw : w.length ≤ n) :
    s.out.length * (n * n + 1) + Φ.inv s.out + 1 ≤ w.length * (n * n + 1) + Φ.inv w := by
  obtain ⟨p, q, r, h, rfl⟩ := s
  simp only [StepD.out]
  -- a shortening step: the length drops by at least two
  have short : ∀ (L : List (GLetter Φ.n)), 2 ≤ L.length → Φ.inv (p ++ q) ≤ n * n →
      (p ++ ([] ++ q)).length * (n * n + 1) + Φ.inv (p ++ ([] ++ q)) + 1 ≤
        (p ++ (L ++ q)).length * (n * n + 1) + Φ.inv (p ++ (L ++ q)) := by
    intro L hL hinv
    simp only [List.nil_append, List.length_append] at hinv ⊢
    have : (p.length + q.length + 1) * (n * n + 1) ≤ (p.length + (L.length + q.length)) * (n * n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hpq : Φ.inv (p ++ q) ≤ n * n := by
    have h1 := inv_le_sq (p ++ q)
    have h2 : (p ++ q).length ≤ n := by
      cases r with
      | exch a b => simp only [Rule.lhs, List.length_append, List.length_cons] at hw ⊢; omega
      | cancel i s' => simp only [Rule.lhs, List.length_append, List.length_cons] at hw ⊢; omega
      | del i => simp only [Rule.lhs, List.length_append, List.length_replicate] at hw ⊢; omega
    exact h1.trans (Nat.mul_le_mul h2 h2)
  cases r with
  | exch a b =>
    have e := Φ.inv_append_swap p q a b h
    simp only [Rule.lhs, Rule.rhs, List.cons_append, List.nil_append, List.length_append,
      List.length_cons] at e ⊢
    omega
  | cancel i s' => exact short _ (by simp [Rule.lhs]) hpq
  | del i =>
    have h2 : 2 ≤ Φ.ord i := h
    exact short _ (by simpa [Rule.lhs] using h2) hpq

/-- A reduction path of a word of length at most `n` has at most `|w| * (n * n + 1) + inv w` steps. -/
theorem pathSteps_le_aux {n : ℕ} : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), w.length ≤ n →
    pathSteps P ≤ w.length * (n * n + 1) + Φ.inv w
  | _, .done _, _ => Nat.zero_le _
  | _, .step s rest, hw => by
    have ih := pathSteps_le_aux rest ((length_out_le s).trans hw)
    have key := step_potential s hw
    simp only [pathSteps]
    omega

/-- **A reduction from a string of length at most `n` has at most `redB n` steps** (Section 44: in each complete
reduction the string decreases in length or inversions). -/
theorem pathSteps_le {w : List (GLetter Φ.n)} (P : SPath Φ w) : pathSteps P ≤ redB w.length := by
  have h := pathSteps_le_aux P le_rfl
  have h2 := inv_le_sq (Φ := Φ) w
  unfold redB
  omega

/-- Reduction keeps words valid. -/
theorem valid_last {w : List (GLetter Φ.n)} (hw : Φ.Valid w) :
    ∀ {w' : List (GLetter Φ.n)}, Relation.ReflTransGen Φ.Step w w' → Φ.Valid w' := by
  intro w' h
  induction h with
  | refl => exact hw
  | tail _ hs ih => exact Φ.step_valid hs ih

/-- **The normal string of an exponent vector** (Section 44: the normal string of every based word uses inverse
representatives for the negative letters of infinite factors): for each factor in order, `c_i mod ord_i` positive
letters at a finite factor, and `|c_i|` letters of the sign of `c_i` at an infinite factor. -/
def normStr (Φ : Factors) (c : Fin Φ.n → ℤ) : List (GLetter Φ.n) :=
  (List.finRange Φ.n).flatMap fun i =>
    if Φ.ord i = 0 then
      (if 0 ≤ c i then List.replicate (c i).toNat (i, true) else List.replicate (-c i).toNat (i, false))
    else List.replicate (c i % (Φ.ord i : ℤ)).toNat (i, true)

/-- The exponent of a flat map is the sum of the exponents. -/
theorem expo_flatMap {ι : Type} (L : List ι) (f : ι → List (GLetter Φ.n)) (j : Fin Φ.n) :
    Φ.expo (L.flatMap f) j = (L.map fun i => Φ.expo (f i) j).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp [List.flatMap_cons, Φ.expo_append, ih]

/-- The exponent of the normal string at a factor: its coordinate, reduced at a finite factor. -/
theorem expo_normStr (c : Fin Φ.n → ℤ) (j : Fin Φ.n) :
    Φ.expo (normStr Φ c) j = if Φ.ord j = 0 then c j else c j % (Φ.ord j : ℤ) := by
  unfold normStr
  rw [expo_flatMap, ← Fin.sum_univ_def]
  rw [Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)]
  · split_ifs with h0 hc
    · rw [Φ.expo_replicate]; simp [Factors.sgn, Int.toNat_of_nonneg hc]
    · rw [Φ.expo_replicate]; simp only [Factors.sgn, ite_true, Bool.false_eq_true, ite_false]
      rw [Int.toNat_of_nonneg (by omega)]; ring
    · rw [Φ.expo_replicate]
      have hpos : (0 : ℤ) < Φ.ord j := by exact_mod_cast Nat.pos_of_ne_zero h0
      simp [Factors.sgn, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  · split_ifs <;> rw [Φ.expo_replicate] <;> simp [hij]

/-- The exponent of the normal string of `c` at `j` is congruent to `c j` modulo the order of `j`. -/
theorem expo_normStr_modEq (c : Fin Φ.n → ℤ) (j : Fin Φ.n) :
    Φ.expo (normStr Φ c) j ≡ c j [ZMOD (Φ.ord j : ℤ)] := by
  rw [expo_normStr]
  split_ifs with h0
  · rfl
  · exact Int.mod_modEq _ _

/-- The normal string is valid: negative letters only at infinite factors. -/
theorem valid_normStr (c : Fin Φ.n → ℤ) : Φ.Valid (normStr Φ c) := by
  intro a ha hneg
  unfold normStr at ha
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ha
  by_cases h0 : Φ.ord i = 0
  · simp only [h0, ↓reduceIte] at hi
    have hai : a.1 = i := by
      split_ifs at hi <;> rw [List.eq_of_mem_replicate hi]
    rw [hai]
    exact h0
  · simp only [h0, ↓reduceIte] at hi
    rw [List.eq_of_mem_replicate hi] at hneg
    simp at hneg
/-- The length of the normal string: at most `|c_i| + ord_i` letters per factor. -/
theorem length_normStr_le (c : Fin Φ.n → ℤ) {B fb : ℕ} (hc : ∀ i, |c i| ≤ (B : ℤ)) (hfb : ∀ i, Φ.ord i ≤ fb) :
    (normStr Φ c).length ≤ Φ.n * (B + fb) := by
  unfold normStr
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  calc ∑ i, (if Φ.ord i = 0 then
          (if 0 ≤ c i then List.replicate (c i).toNat (i, true) else List.replicate (-c i).toNat (i, false))
        else List.replicate (c i % (Φ.ord i : ℤ)).toNat (i, true)).length
      ≤ ∑ _i : Fin Φ.n, (B + fb) := Finset.sum_le_sum fun i _ => by
        have h1 := hc i
        have h2 := hfb i
        split_ifs with h0 hci
        · simp only [List.length_replicate]
          have : (c i).toNat ≤ B := by
            have := abs_of_nonneg hci; omega
          omega
        · simp only [List.length_replicate]
          have : (-c i).toNat ≤ B := by
            have := abs_of_neg (lt_of_not_ge hci); omega
          omega
        · simp only [List.length_replicate]
          have hpos : (0 : ℤ) < Φ.ord i := by exact_mod_cast Nat.pos_of_ne_zero h0
          have h3 := Int.emod_lt_of_pos (c i) hpos
          have h4 := Int.emod_nonneg (c i) hpos.ne'
          have : (c i % (Φ.ord i : ℤ)).toNat ≤ fb := by omega
          omega
    _ = Φ.n * (B + fb) := by simp


/-- **Two steps covering an overlap act on a short string** (Lemma 44.1: the shortest bare string exhibiting
it). -/
theorem length_le_of_covers {w : List (GLetter Φ.n)} {s₁ s₂ : StepD Φ w} (ho : s₁.Overlap s₂) (hc : s₁.Covers s₂) :
    w.length ≤ (s₁.r.lhs Φ).length + (s₂.r.lhs Φ).length := by
  have h1 := congrArg List.length s₁.hw
  have h2 := congrArg List.length s₂.hw
  simp only [List.length_append] at h1 h2
  obtain ⟨o1, o2⟩ := ho
  obtain ⟨c1, c2⟩ := hc
  omega

end Reductions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-! ### The nested cups -/

section Cups

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **The nested cup at a string** (Section 44, `1_X d_v`): `X → (X v̄) v`, an isometry up to `λ_v`. -/
def cupMap (X : C) (v : List (GLetter Φ.n)) : X ⟶ (X ⊗ (strS ltr v).Vb) ⊗ (strS ltr v).V :=
  (ρ_ X).inv ≫ X ◁ d.adjoint (strS ltr v).ev ≫ (α_ X _ _).inv

/-- The nested cup map times its adjoint is its scalar times the identity. -/
theorem cupMap_iso (X : C) (v : List (GLetter Φ.n)) :
    cupMap ltr X v ≫ d.adjoint (cupMap ltr X v) = ((strS ltr v).lam : ℂ) • 𝟙 X := by
  unfold cupMap
  simp only [d.adjoint_comp, adjoint_assoc_inv, d.adjoint_whiskerLeft, d.adjoint_adjoint,
    adjoint_rightUnitor_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, (strS ltr v).ev_iso, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- **The rules of the nested cups** (Section 44, for a rule `u → v`: `B_r = u v̄`, `u → B_r v`,
`1_u d_v/√λ_v`), for presentations of the objects `u v̄` of the legal rules. -/
def cupRules (p : ∀ r : Rule Φ.n, r.Legal Φ →
    Pres (genWordCat d G) ((strS ltr (r.lhs Φ)).V ⊗ (strS ltr r.rhs).Vb)) : GRules ltr where
  B r h := (p r h).obj
  R r _ := cupMap ltr (strS ltr (r.lhs Φ)).V r.rhs
  κ r _ := (strS ltr r.rhs).lam
  κ_pos r _ := (strS ltr r.rhs).lam_pos
  R_iso _ _ := cupMap_iso ltr _ _

/-- **The input letters of the nested cups** (Section 44: for an input `Z` with normal string `v` of its label,
`Z → A_Z v` with `A_Z = Z v̄`, `1_Z d_v/√λ_v`), for presentations of the objects `Z v̄` with admissible range
projections. -/
def cupInputs (gc : GradedChecks (d := d) G) {ι : Type} (Z : ι → C) (v : ι → List (GLetter gc.Φ.n))
    (hv : ∀ z, gc.Φ.Valid (v z)) (pA : ∀ z, Pres (genWordCat d G) (Z z ⊗ (strS gc.ltr (v z)).Vb))
    (hproj : ∀ z, (strS gc.ltr (v z)).Adm (A := (pA z).obj) (B := (pA z).obj)
      (d.adjoint (cupMap gc.ltr (Z z) (v z)) ≫ cupMap gc.ltr (Z z) (v z))) : GradedInputs G gc where
  ι := ι
  Z := Z
  A z := (pA z).obj
  v := v
  v_valid := hv
  e z := cupMap gc.ltr (Z z) (v z)
  c z := (strS gc.ltr (v z)).lam
  c_pos z := (strS gc.ltr (v z)).lam_pos
  e_iso z := cupMap_iso gc.ltr (Z z) (v z)
  proj := hproj

end Cups

/-! ### Word lengths -/

section Lengths

variable {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G}

/-- The words of a wrap by the strand of one grading letter. -/
theorem letter_F_leaves (a : GLetS (d := d) G) {w : ℕ} (hU : ∀ i, wleaves (a.W.unit.P i) ≤ w)
    (hL : ∀ l i, wleaves ((a.W.letter l).P i) ≤ w) (B : PObj (genWordCat d G)) {L : ℕ}
    (hB : ∀ i, wleaves (B.P i) ≤ L) : ∀ i, wleaves (((GStrand.letter a).F B).P i) ≤ w * L := by
  rintro ⟨q, q'⟩
  exact (wp_leaves a.W a.hW hU hL (B.P q) q').trans (Nat.mul_le_mul_left w (hB q))

variable {w : ℕ} (hU : ∀ x i, wleaves ((ltr x).W.unit.P i) ≤ w)
  (hL : ∀ x l i, wleaves (((ltr x).W.letter l).P i) ≤ w)

include hU hL in
/-- **The words of a wrap by the strand of a string** have at most `w^{|u|}` times as many leaves. -/
theorem strS_F_leaves : ∀ (u : List (GLetter Φ.n)) (A : PObj (genWordCat d G)) {L : ℕ},
    (∀ i, wleaves (A.P i) ≤ L) → ∀ i, wleaves (((strS ltr u).F A).P i) ≤ w ^ u.length * L
  | [], A, L, hA, i => by
    show wleaves (A.P i) ≤ _
    simpa using hA i
  | x :: u, A, L, hA, i => by
    have ih := strS_F_leaves u A hA
    have h := letter_F_leaves (ltr x) (hU x) (hL x) ((strS ltr u).F A) ih i
    calc wleaves (((strS ltr (x :: u)).F A).P i)
        = wleaves (((GStrand.letter (ltr x)).F ((strS ltr u).F A)).P i) := rfl
      _ ≤ w * (w ^ u.length * L) := h
      _ = w ^ (x :: u).length * L := by rw [List.length_cons, pow_succ]; ring

include hU hL in
/-- The words of the strand of a string followed by its conjugate. -/
theorem pv_leaves (u : List (GLetter Φ.n)) : ∀ i, wleaves ((strS ltr u).pv.P i) ≤ w ^ u.length := by
  intro i
  have := strS_F_leaves hU hL u (PObj.ofWord (genWordCat d G) .empty) (L := 1)
    (fun _ => by simp [wleaves]) i
  rw [Nat.mul_one] at this
  exact this

variable (Rs : GRules ltr) {LB : ℕ} (hB : ∀ r h i, wleaves ((Rs.B r h).P i) ≤ LB)

include hU hL hB in
/-- **The words of the accumulated object of a reduction** (Theorem 44.4: a slide replaces the crossed factor
by its wrap, and a rule contributes its `B_r`). -/
theorem obj_leaves (hw1 : 1 ≤ w) {n : ℕ} : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x), x.length ≤ n →
    ∀ i, wleaves ((P.obj Rs).P i) ≤ 1 + pathSteps P * (w ^ n * LB)
  | _, .done _, _, i => by
    show wleaves Word.empty ≤ _
    simp [wleaves]
  | _, .step s rest, hx, i => by
    obtain ⟨i1, i2⟩ := i
    have h1 : wleaves ((s.obj Rs).P i1) ≤ w ^ n * LB :=
      (strS_F_leaves hU hL s.p (Rs.B s.r s.h) (hB _ _) i1).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw1 ((length_p_le s).trans hx)))
    have h2 := obj_leaves hw1 rest ((length_out_le s).trans hx) i2
    show wleaves ((s.obj Rs).P i1) + wleaves ((rest.obj Rs).P i2) ≤ 1 + (pathSteps rest + 1) * (w ^ n * LB)
    calc wleaves ((s.obj Rs).P i1) + wleaves ((rest.obj Rs).P i2)
        ≤ w ^ n * LB + (1 + pathSteps rest * (w ^ n * LB)) := Nat.add_le_add h1 h2
      _ = 1 + (pathSteps rest + 1) * (w ^ n * LB) := by ring

end Lengths

/-! ### Memberships with bounded expressions -/

section Memberships

variable {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} {E₀ d₀ : ℕ}
  (hall : GenAll d R D G E₀ d₀) {w : ℕ} (hw1 : 1 ≤ w) (hU : ∀ x i, wleaves ((ltr x).W.unit.P i) ≤ w)
  (hL : ∀ x l i, wleaves (((ltr x).W.letter l).P i) ≤ w)
  (Rs : GRules ltr) {LB : ℕ} (hB : ∀ r h i, wleaves ((Rs.B r h).P i) ≤ LB)

include hall hw1 hU hL hB in
/-- **The checks of a rule at the unit and at the letters** (Theorem 44.4: the two ends of
the check of a rule are included at the unit and at each such letter), with bounded expressions. -/
theorem nmem_of_genAll {nr : ℕ} (hd : 2 * LB + 2 * w ^ nr ≤ d₀) (r : Rule Φ.n) (h : r.Legal Φ)
    (hl : (r.lhs Φ).length ≤ nr) (hr : r.rhs.length ≤ nr) :
    MemN d R D G E₀ (A := ((Rs.rd r h).U.F (PObj.ofWord _ .empty)).tensor (Rs.B r h))
      (B := (Rs.B r h).tensor ((Rs.rd r h).U'.F (PObj.ofWord _ .empty))) ((Rs.rd r h).N (𝟙_ C)) ∧
    ∀ l, MemN d R D G E₀ (A := ((Rs.rd r h).U.F (PObj.ofWord _ (.letter l))).tensor (Rs.B r h))
      (B := (Rs.B r h).tensor ((Rs.rd r h).U'.F (PObj.ofWord _ (.letter l)))) ((Rs.rd r h).N (gl R D l)) := by
  have hF : ∀ (u : List (GLetter Φ.n)) (P : Word (Λ ⊕ κ)), wleaves P = 1 → u.length ≤ nr →
      ∀ i, wleaves (((strS ltr u).F (PObj.ofWord (genWordCat d G) P)).P i) ≤ w ^ nr := by
    intro u P hP hu i
    have := strS_F_leaves hU hL u (PObj.ofWord (genWordCat d G) P) (L := 1) (fun _ => hP.le) i
    rw [Nat.mul_one] at this
    exact this.trans (Nat.pow_le_pow_right hw1 hu)
  refine ⟨memN_of_genAll hall (tensor_leaves (hF _ .empty rfl hl) (hB r h))
    (tensor_leaves (hB r h) (hF _ .empty rfl hr)) (by omega) _, fun l => ?_⟩
  exact memN_of_genAll hall (tensor_leaves (hF _ (.letter l) rfl hl) (hB r h))
    (tensor_leaves (hB r h) (hF _ (.letter l) rfl hr)) (by omega) _

include hall hw1 hU hL hB in
/-- **The checks of all legal rules**, when both sides of every legal rule have at most `nr` letters. -/
theorem nchecks_of_genAll {nr : ℕ} (hd : 2 * LB + 2 * w ^ nr ≤ d₀)
    (hnr : ∀ r : Rule Φ.n, r.Legal Φ → (r.lhs Φ).length ≤ nr ∧ r.rhs.length ≤ nr) : Rs.NChecks := fun r h =>
  have H := nmem_of_genAll hall hw1 hU hL Rs hB hd r h (hnr r h).1 (hnr r h).2
  ⟨H.1.mem, fun l => (H.2 l).mem⟩

include hall hw1 hU hL hB in
/-- **The comparison of two reductions of a string of bounded length** (Lemma 44.1 and Theorem 44.4: at every
overlap both complete reductions are constructed symbolically, and the state test is listed on the two final
words), with bounded expressions: every map from the object of one reduction to the object of the other
followed by the strand of the common final string. -/
theorem ovl_of_genAll {n : ℕ} (hd : 2 * (1 + redB n * (w ^ n * LB)) + w ^ n ≤ d₀)
    {x : List (GLetter Φ.n)} (hx : x.length ≤ n) (s₁ s₂ : StepD Φ x) (y : List (GLetter Φ.n))
    (H : SPath Φ s₁.out) (J : SPath Φ s₂.out) (hJ : (SPath.step s₂ J).last = y)
    (f : ((SPath.step s₂ J).obj Rs).X ⟶ (((SPath.step s₁ H).obj Rs).tensor (strS ltr y).pv).X) :
    MemN d R D G E₀ f := by
  have hst : ∀ (P : SPath Φ x), ∀ i, wleaves ((P.obj Rs).P i) ≤ 1 + redB n * (w ^ n * LB) := by
    intro P i
    refine (obj_leaves hU hL Rs hB hw1 P hx i).trans ?_
    have := (pathSteps_le P).trans (redB_mono hx)
    have := Nat.mul_le_mul_right (w ^ n * LB) this
    omega
  have hy : y.length ≤ n := by rw [← hJ]; exact (length_last_le _).trans hx
  have hpv : ∀ i, wleaves ((strS ltr y).pv.P i) ≤ w ^ n := fun i =>
    (pv_leaves hU hL y i).trans (Nat.pow_le_pow_right hw1 hy)
  exact memN_of_genAll hall (hst _) (tensor_leaves (hst _) hpv) (by omega) f

include hall hw1 hU hL hB in
/-- **The overlap tests** (Lemma 44.1) from bounded expressions: for two distinct steps covering an overlap, the
complete reductions of their outputs end at the same irreducible string, and the comparison is admissible. -/
theorem overlapTests_of_genAll {nr : ℕ}
    (hnr : ∀ r : Rule Φ.n, r.Legal Φ → (r.lhs Φ).length ≤ nr)
    (hd : 2 * (1 + redB (2 * nr) * (w ^ (2 * nr) * LB)) + w ^ (2 * nr) ≤ d₀) : OverlapTests Rs := by
  intro x hv s₁ s₂ _ ho hc
  have hx : x.length ≤ 2 * nr := by
    have := length_le_of_covers ho hc
    have h1 := hnr s₁.r s₁.h
    have h2 := hnr s₂.r s₂.h
    omega
  obtain ⟨H, hH⟩ := SPath.exists_complete s₁.out
  obtain ⟨J, hJ⟩ := SPath.exists_complete s₂.out
  have hv1 : Φ.Valid H.last := valid_last (Φ.step_valid s₁.step hv) H.rtg
  have hv2 : Φ.Valid J.last := valid_last (Φ.step_valid s₂.step hv) J.rtg
  have hg : Φ.grade H.last = Φ.grade J.last :=
    ((Φ.reduce_grade H.rtg).symm.trans (Φ.step_grade s₁.step).symm).trans
      ((Φ.step_grade s₂.step).trans (Φ.reduce_grade J.rtg))
  have heq : J.last = H.last := (Factors.eq_of_irreducible hv1 hH hv2 hJ hg).symm
  refine ⟨H.last, H, J, rfl, heq, ?_⟩
  exact (ovl_of_genAll hall hw1 hU hL Rs hB hd hx s₁ s₂ H.last H J heq _).mem

end Memberships

end SymPlGH.Decision.Loops.Cut

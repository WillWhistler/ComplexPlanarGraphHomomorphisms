module

public import SymPlGH.Decision.Compile.Bal.Univ.Conv

/-!
# The families of values of one diagram satisfy the compatibility condition

Lemma 43.1, the joint calculation: necessity follows by composition. The family of
ordinary values of one diagram expression at readings of the given maps is the family of values of
its typed diagram (`ov_otab`, with the ordinary cups and flips read as flat matrices, `matFM_coev`,
`matFM_flip`); by the joint criterion it satisfies the compatibility condition (`fcompat_ov`). The
compatibility condition is
linear (`FCompat.add`, ...), and the ordinary values are flat matrices of the sizes of their words
(`ov_boxed`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile OrderedCoordinateMatrix Finset
open scoped Matrix Kronecker

variable {n : ℕ} {gs : GenL}

/-! ### Changing the table outside the generators -/

/-- The generator values `ovG` depend only on the values `V k` at the listed generators. -/
theorem ovG_congr {R : Type*} [CommRing R] (cj : R → R) (n : ℕ) (gs : GenL) {V V' : ℕ → ℕ → ℕ → R}
    (h : ∀ k < gs.length, V k = V' k) : ∀ t : UTm, ovG cj n gs V t = ovG cj n gs V' t
  | .id _ => rfl
  | .comp f g => by simp only [ovG, ovG_congr cj n gs h f, ovG_congr cj n gs h g]
  | .tensor f g => by simp only [ovG, ovG_congr cj n gs h f, ovG_congr cj n gs h g]
  | .adj f => by simp only [ovG, ovG_congr cj n gs h f]
  | .assoc _ _ _ => rfl
  | .assocI _ _ _ => rfl
  | .lu _ => rfl
  | .luI _ => rfl
  | .ru _ => rfl
  | .ruI _ => rfl
  | .gen k => by
    simp only [ovG]
    split_ifs with hk
    · rw [h k hk]
    · rfl

/-! ### The ordinary cups and flips -/

/-- The flat index of a pair of letter indices is `y + n x`. -/
theorem flE_two (a b : Bool) (x : Word.Index (fun _ : Bool => n) (.letter a))
    (y : Word.Index (fun _ : Bool => n) (.letter b)) :
    ((flE (fun _ : Bool => n) (.tensor (.letter a) (.letter b))) (x, y) : ℕ) =
      ((y : Fin n) : ℕ) + n * ((x : Fin n) : ℕ) := by
  rw [flE_tensor_val]; rfl

/-- Dividing `y + n x` by `n` gives `x`. -/
theorem div_two (x y : Fin n) : ((y : ℕ) + n * x) / n = x := by
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (fun h => by subst h; exact x.elim0)),
    Nat.div_eq_of_lt y.isLt, zero_add]

/-- The residue of `y + n x` modulo `n` is `y`. -/
theorem mod_two (x y : Fin n) : ((y : ℕ) + n * x) % n = y := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]

/-- The generic cup is boxed to size `n² × 1`. -/
theorem boxed_gcup : Boxed (n * n) 1 (gcup n : FM) := fun i j h => by
  simp only [gcup]
  split_ifs with h'
  · exact absurd ⟨h'.2.1, by rw [h'.1]; exact Nat.zero_lt_one⟩ h
  · rfl

/-- The generic flip is boxed to size `n² × n²`. -/
theorem boxed_gflip : Boxed (n * n) (n * n) (gflip n : FM) := fun i j h => by
  simp only [gflip]
  split_ifs with h'
  · exact absurd ⟨h'.1, h'.2.1⟩ h
  · rfl

/-- The flat matrix of the coevaluation of a letter is its flat cup. -/
theorem matFM_coev (b : Bool) :
    matFM (X := .empty) (Y := .tensor (.letter b) (.letter (!b))) (dim := fun _ : Bool => n)
      (Matrix.of fun (p : Fin n × Fin n) (_ : Unit) => if p.1 = p.2 then (1 : ℂ) else 0) = gcup n := by
  refine (congrArg matFM ?_).trans (matFM_ufl (n := n) (X := .empty)
    (Y := .tensor (.letter b) (.letter (!b))) boxed_gcup)
  ext ⟨x, y⟩ ⟨⟩
  simp only [ufl, Matrix.of_apply, gcup]
  have h0 : ((flE (fun _ : Bool => n) (.empty : Word Bool)) () : ℕ) = 0 := flE_empty ()
  rw [h0, flE_two, div_two (n := n) x y, mod_two (n := n) x y]
  have hlt : (y : ℕ) + n * x < n * n := by
    have := y.isLt; have := x.isLt; nlinarith
  by_cases h : x = y
  · subst h; simp [hlt]
  · rw [ite_of_not h, ite_of_not]
    rintro ⟨-, -, h'⟩; exact h (Fin.ext h')

/-- The flat matrix of the flip of two letters is its flat swap. -/
theorem matFM_flip (a b : Bool) :
    matFM (X := .tensor (.letter a) (.letter b)) (Y := .tensor (.letter b) (.letter a))
      (dim := fun _ : Bool => n) (ofEquiv (Equiv.prodComm (Fin n) (Fin n))) = gflip n := by
  refine (congrArg matFM ?_).trans (matFM_ufl (n := n) (X := .tensor (.letter a) (.letter b))
    (Y := .tensor (.letter b) (.letter a)) boxed_gflip)
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [ufl, ofEquiv_apply, gflip]
  rw [flE_two, flE_two, div_two (n := n) y₁ y₂, mod_two (n := n) y₁ y₂, div_two (n := n) x₁ x₂,
    mod_two (n := n) x₁ x₂]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  have h1 : (y₂ : ℕ) + n * y₁ < n * n := by have := y₂.isLt; have := y₁.isLt; nlinarith
  have h2 : (x₂ : ℕ) + n * x₁ < n * n := by have := x₂.isLt; have := x₁.isLt; nlinarith
  simp only [h1, h2, true_and, Fin.val_inj]

/-- **The ordinary table is the table of the ordinary reading** of the standard generators. -/
theorem otab_eq_vtab (hok : GsOK gs) (t : Reading (GG gs) n) :
    ∀ k < gs.length, otab n gs (flatR t) k = vtab (stdRead n t) k := by
  intro k hk
  obtain ⟨d, hd, h1, h2⟩ := hok k hk
  simp only [otab, vtab, hd]
  unfold stdAt at hd
  rw [dite_of hk] at hd
  by_cases h0 : gkind gs k = 0
  · rw [dite_of h0] at hd
    obtain rfl := Option.some.inj hd
    simp only [gval, h0]
    unfold flatR
    rw [dite_of (⟨hk, h0⟩ : k < gs.length ∧ gkind gs k = 0)]
    rfl
  rw [dite_of_not h0] at hd
  by_cases h1' : gkind gs k = 1
  · rw [ite_of h1'] at hd
    obtain rfl := Option.some.inj hd
    simp only [gval, h1']
    exact (matFM_coev true).symm
  rw [ite_of_not h1'] at hd
  by_cases h2' : gkind gs k = 2
  · rw [ite_of h2'] at hd
    obtain rfl := Option.some.inj hd
    simp only [gval, h2']
    exact (matFM_coev false).symm
  rw [ite_of_not h2'] at hd
  by_cases h5 : 5 ≤ gkind gs k
  · rw [ite_of h5] at hd
    obtain ⟨m, hm⟩ : ∃ m, gkind gs k = m + 5 := ⟨gkind gs k - 5, by omega⟩
    simp only [gval, hm]
    revert hd
    rcases gsrc gs k with _ | _ | ⟨_ | _ | ⟨X₁, X₂⟩, _ | _ | ⟨Y₁, Y₂⟩⟩ <;> simp
    rintro rfl
    exact (matFM_flip _ _).symm
  · rw [ite_of_not h5] at hd
    exact absurd hd (by simp)

/-- **Ordinary values are values of typed diagrams.** -/
theorem ov_otab (hok : GsOK gs) (t : Reading (GG gs) n) (u : UTm) :
    ov n gs (otab n gs (flatR t)) u = (decD gs u).map (dval (stdRead n t)) := by
  exact (ovG_congr _ _ _ (otab_eq_vtab hok t) u).trans (ov_vtab _ hok u)

/-! ### The compatibility condition is linear -/

section Linear

variable {a : ℕ} {ns : Fin a → ℕ} {T : Fin a → ℕ → FM} {X Y : Word Bool}

/-- The zero family is compatible. -/
theorem FCompat.zero : FCompat ns gs T X Y fun _ => 0 := by
  intro i j _ u _ _
  funext r c
  simp only [fmul, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, ite_self]

/-- Compatible families are closed under addition. -/
theorem FCompat.add {w w' : Fin a → FM} (h : FCompat ns gs T X Y w) (h' : FCompat ns gs T X Y w') :
    FCompat ns gs T X Y (w + w') := by
  intro i j hij u hu hc
  have e := h i j hij u hu hc
  have e' := h' i j hij u hu hc
  funext r c
  have e1 := congrFun (congrFun e r) c
  have e2 := congrFun (congrFun e' r) c
  simp only [fmul, Pi.add_apply] at e1 e2 ⊢
  split_ifs at e1 e2 ⊢
  · simp only [mul_add, add_mul, Finset.sum_add_distrib, e1, e2]
  · rfl

/-- Compatible families are closed under scalar multiplication. -/
theorem FCompat.smul (c : ℂ) {w : Fin a → FM} (h : FCompat ns gs T X Y w) :
    FCompat ns gs T X Y (c • w) := by
  intro i j hij u hu hc
  have e := h i j hij u hu hc
  funext r s
  have e1 := congrFun (congrFun e r) s
  simp only [fmul, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  split_ifs at e1 ⊢
  · simp only [mul_left_comm _ c, ← Finset.mul_sum, mul_assoc, e1]
  · rfl

/-- Compatibility depends only on the tables at the generators of kind `0`. -/
theorem FCompat.congr_T {T' : Fin a → ℕ → FM}
    (hT : ∀ i, ∀ k < gs.length, gkind gs k = 0 → T i k = T' i k) {w : Fin a → FM}
    (h : FCompat ns gs T X Y w) : FCompat ns gs T' X Y w := by
  intro i j hij u hu hc
  refine h i j hij u hu fun k hk h0 => ?_
  rw [hT i k hk h0, hT j k hk h0]
  exact hc k hk h0

end Linear

/-- **The family of values of one expression satisfies the compatibility condition.** -/
theorem fcompat_ov (hok : GsOK gs) {a : ℕ} (ns : Fin a → ℕ) (T : Fin a → ℕ → FM)
    (hT : ∀ i, TBoxed (ns i) gs (T i)) {X Y : Word Bool} (u : UTm) (F : Fin a → FM)
    (hF : ∀ i, ov (ns i) gs (otab (ns i) gs (T i)) u = some (X, Y, F i)) :
    FCompat ns gs T X Y F := by
  let t : ∀ i, Reading (GG gs) (ns i) := fun i => tOf (T i)
  have hfl : ∀ i, ∀ k < gs.length, gkind gs k = 0 → flatR (t i) k = T i k :=
    fun i => flatR_tOf (hT i)
  have hot : ∀ i, ov (ns i) gs (otab (ns i) gs (T i)) u = ov (ns i) gs (otab (ns i) gs (flatR (t i))) u :=
    fun i => ovG_congr _ _ _ (fun k hk => by
      simp only [otab, gval]
      split
      · next h0 => exact (hfl i k hk h0).symm
      all_goals rfl) u
  have hval : ∀ i, (decD gs u).map (dval (stdRead (ns i) (t i))) = some (X, Y, F i) :=
    fun i => ((ov_otab hok (t i) u).symm.trans (hot i).symm).trans (hF i)
  intro i j hij uu hu hc
  rcases hd : decD gs u with _ | ⟨X', Y', D⟩
  · have := hval i; rw [hd] at this; exact absurd this (by simp)
  have hvi : ∀ i, X' = X ∧ Y' = Y ∧
      matFM ((reading (Std (GG gs)) (stdRead (ns i) (t i))).read' D) = F i := by
    intro i
    have := hval i
    rw [hd] at this
    simpa [dval] using this
  obtain ⟨rfl, rfl, -⟩ := hvi i
  let w : ∀ i, Word.Mat (fun _ : Bool => ns i) X' Y' :=
    fun i => (reading (Std (GG gs)) (stdRead (ns i) (t i))).read' D
  have hw : FCompat ns gs (fun i => flatR (t i)) X' Y' (fun i => matFM (w i)) :=
    (fcompat_iff_jointCompatible ns t w).2 (jointCompatible_of_mem (diagram_mem_jointSpan D))
  have e := (hw.congr_T (T' := T) (fun i k hk h0 => hfl i k hk h0)) i j hij uu hu hc
  dsimp only [w] at e
  rw [(hvi i).2.2, (hvi j).2.2] at e
  exact e

end SymPlGH.Decision.Compile.Bal.Univ

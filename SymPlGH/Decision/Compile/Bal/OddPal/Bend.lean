module

public import SymPlGH.Decision.Diagram.Realize

/-!
# Literal maps from literal states by coordinate caps (two sorts per cup)

Section 43 (the primitive states `σ_p = (1 ⊗ p) cup`) and Section 44 (the dual of
`V_{s,u}` is `V_{s,-u}`, with the coordinate cup obtained by splitting the unit of `A_s`). The coordinate cup of
a sort `s` lives on `[s, dl s]` with unit coefficients. A state on `zs ++ ys` gives a map from the dual
sorts of `zs`, reversed, to `ys` (`unbend_d`, `litF_of_state`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram

variable {κ Λ Col σ : Type} [Fintype Col] [ColNum Col] [DecidableEq Col] [Nonempty Col]
  {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop} {lt : σ → Λ ⊕ κ}

local notation "q" => Fintype.card Col

/-- The literal form `LitF` is invariant under rewriting its dimensions by equalities. -/
theorem litF_cast {X Y : Word (Λ ⊕ κ)} {n m n' m' : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hn : n = n') (hm : m = m') : LitF nL base X Y n' m' T := by
  subst hn hm; exact h

/-- Composition with an identity on the right. -/
theorem litF_comp_delta {X Y Z : Word (Λ ⊕ κ)} {n m m' : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hd : LitF nL base Y Z m m' fun (y x : List Col) => deltaL y x) (hm : m = m') :
    LitF nL base X Z n m' T := by
  subst hm
  exact (h.comp hd).congr fun y x hy _ => lsum_delta_left y hy (fun z => T z x)

/-- Composition with an identity on the left. -/
theorem litF_delta_comp {X Y Z : Word (Λ ⊕ κ)} {n n' m : ℕ} {T : List Col → List Col → ℂ}
    (hd : LitF nL base X Y n n' fun (y x : List Col) => deltaL y x) (h : LitF nL base Y Z n' m T) (hn : n = n') :
    LitF nL base X Z n m T := by
  subst hn
  exact (hd.comp h).congr fun y x _ hx => lsum_delta_right x hx (fun z => T y z)

/-- The Kronecker delta of two column lists splits as the product of the deltas of their first `k`
    entries and of the rest. -/
alias deltaL_take_drop := SymPlGH.Decision.Diagram.deltaL_split

/-- The conjugate of the delta `deltaL z y` is `deltaL y z`. -/
alias star_deltaL' := SymPlGH.Decision.Diagram.star_deltaL

/-- **Bending the first output letter into the input** with the cap of its sort. -/
theorem bendD (hq : ∀ s, nL (lt s) = q) {s s' : σ}
    (hcup : LitF nL base .empty (wT lt [s', s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    {xs ys : List σ} {F : List Col → List Col → ℂ}
    (hf : LitF nL base (wT lt xs) (wT lt (s :: ys)) xs.length (ys.length + 1) F) :
    LitF nL base (wT lt (s' :: xs)) (wT lt ys) (xs.length + 1) ys.length fun y x =>
      match x with
      | c :: x' => F (c :: y) x'
      | [] => 0 := by
  have hL : wsize nL (Word.letter (lt s)) = q ^ 1 := by simp [wsize, hq]
  have hL' : wsize nL (Word.letter (lt s')) = q ^ 1 := by simp [wsize, hq]
  have hY := wsize_wT hq ys
  have h1 := (LitF.id (base := base) hL').tensor hf
  have h2 := (LitF.assoc (base := base) (Col := Col) hL' hL hY).adjoint
  have h2' : LitF nL base _ _ _ _ fun (y x : List Col) => deltaL y x := h2.congr fun y x _ _ => star_deltaL' x y
  have hA := litF_comp_delta (litF_cast h1 rfl (by omega)) h2' (by omega)
  have h3a := (LitF.id (base := base) hL').tensor (LitF.runitor (base := base) (Col := Col) hL).adjoint
  have h3a' : LitF nL base _ _ (1 + 1) (1 + (1 + 0)) fun (y x : List Col) => deltaL y x :=
    h3a.congr fun y x _ _ => by rw [star_deltaL', deltaL_take_drop]
  have h3 := litF_delta_comp h3a' (litF_cast hcup.adjoint rfl rfl) rfl
  have h4 := h3.tensor (LitF.id (base := base) hY)
  have h5 := LitF.lunitor (base := base) (Col := Col) hY
  have hB := litF_comp_delta (hA.comp h4) (h5.congr fun _ _ _ _ => rfl) (by omega)
  refine (litF_cast hB (by omega) (by omega)).congr fun y x hy hx => ?_
  obtain ⟨c, x', rfl⟩ : ∃ c x', x = c :: x' := by
    cases x with
    | nil => simp at hx
    | cons c x' => exact ⟨c, x', rfl⟩
  have key : ∀ a b : Col, (lsum ys.length fun z => star (pairD (fun _ : Col => (1 : ℂ)) [a, b]) * deltaL y z *
      (deltaL [a] [c] * F (b :: z) x')) =
        star (pairD (fun _ : Col => (1 : ℂ)) [a, b]) * deltaL [a] [c] * F (b :: y) x' := by
    intro a b
    rw [← lsum_delta_left y hy (fun z => star (pairD (fun _ : Col => (1 : ℂ)) [a, b]) * deltaL [a] [c] *
      F (b :: z) x')]
    congr 1; funext z; ring
  rw [show 1 + 1 + ys.length = ys.length + 1 + 1 by omega, lsum_succ]
  simp only [lsum_succ, List.take_succ_cons, List.take_zero, List.drop_zero, List.drop_succ_cons,
    Nat.reduceAdd, key]
  rw [Fintype.sum_eq_single c (fun a ha => by simp [deltaL, ha])]
  rw [Fintype.sum_eq_single c (fun b hb => by simp [pairD, Ne.symm hb])]
  simp [pairD, deltaL]


/-- **Unbending a prefix of the output** with the coordinate caps: a map to `zs ++ ys` gives a map from
the dual sorts of `zs`, reversed, followed by the input, to `ys`. -/
theorem unbend_d (hq : ∀ s, nL (lt s) = q) (dl : σ → σ)
    (hcup : ∀ s, LitF nL base .empty (wT lt [dl s, s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y) :
    ∀ (zs xs ys : List σ) (F : List Col → List Col → ℂ),
      LitF nL base (wT lt xs) (wT lt (zs ++ ys)) xs.length (zs.length + ys.length) F →
      LitF nL base (wT lt ((zs.map dl).reverse ++ xs)) (wT lt ys) (zs.length + xs.length) ys.length
        fun y x => F ((x.take zs.length).reverse ++ y) (x.drop zs.length)
  | [], xs, ys, F, hf => by
    simp only [List.length_nil, Nat.zero_add, List.nil_append, List.map_nil, List.reverse_nil] at hf ⊢
    exact hf.congr fun y x _ _ => by simp
  | z :: zs, xs, ys, F, hf => by
    have hb := bendD (lt := lt) hq (hcup z) (xs := xs) (ys := zs ++ ys)
      (litF_cast hf rfl (by simp; omega))
    have ih := unbend_d hq dl hcup zs (dl z :: xs) ys _ (litF_cast hb (by simp) (by simp))
    have e : ((z :: zs).map dl).reverse ++ xs = (zs.map dl).reverse ++ dl z :: xs := by simp
    rw [e]
    refine (litF_cast ih (by simp; omega) rfl).congr fun y x _ hx => ?_
    simp only [List.length_cons] at hx
    obtain ⟨A, rest, rfl, hA⟩ : ∃ A rest, x = A ++ rest ∧ A.length = zs.length :=
      ⟨x.take zs.length, x.drop zs.length, (List.take_append_drop _ _).symm, by simp; omega⟩
    obtain ⟨c, B, rfl⟩ : ∃ c B, rest = c :: B := by
      cases rest with
      | nil => simp at hx; omega
      | cons c B => exact ⟨c, B, rfl⟩
    have t1 : (A ++ c :: B).take zs.length = A := by simp [hA]
    have t2 : (A ++ c :: B).drop zs.length = c :: B := by simp [hA]
    have t3 : (A ++ c :: B).take (zs.length + 1) = A ++ [c] := by
      rw [← hA]; simp [List.take_append]
    have t4 : (A ++ c :: B).drop (zs.length + 1) = B := by
      rw [← hA]; simp [List.drop_append]
    simp only [List.length_cons, t1, t2, t3, t4, List.reverse_cons, List.reverse_append,
      List.reverse_nil, List.nil_append, List.cons_append]

/-- **A literal state gives a literal map** (Theorem 43.4): a state `S` on `zs ++ ys` gives the map
`x ↦ S (reverse x ++ y)` from the dual sorts of `zs`, reversed, to `ys`. -/
theorem litF_of_state (hq : ∀ s, nL (lt s) = q) (dl : σ → σ)
    (hcup : ∀ s, LitF nL base .empty (wT lt [dl s, s]) 0 2 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y)
    (zs ys : List σ) (S : List Col → ℂ)
    (hS : LitF nL base .empty (wT lt (zs ++ ys)) 0 (zs.length + ys.length) fun y _ => S y) :
    LitF nL base (wT lt (zs.map dl).reverse) (wT lt ys) zs.length ys.length
      fun y x => S (x.reverse ++ y) := by
  have h := unbend_d hq dl hcup zs [] ys _ (litF_cast hS rfl rfl)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h
  refine h.congr fun y x _ hx => ?_
  rw [List.take_of_length_le (le_of_eq hx)]

end SymPlGH.Decision.Compile.Bal.OddPal

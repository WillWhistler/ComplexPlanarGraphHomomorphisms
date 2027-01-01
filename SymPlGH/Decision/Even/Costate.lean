module

public import SymPlGH.Decision.Even.CertEntIds
public import SymPlGH.Decision.Even.Exist.MoreIds2

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rows of the entrance as costates

Theorem 42.1, test 1, the first line of (A): `v_{j,x} h^{W_j}_{xx} = v_{j,x}` on the own shore,
a bilinear contraction without conjugation in which the row `v_{j,x}` is a vector of `W_j^∨` read through the
linear pairing. A string of the entrance stores its rows as the columns of a matrix `V` and their transpose `T`;
the identities `costateIds` multiply the row `e_i^* T` on the right by the block `h^W_{ki}` and compare it with
`[k = i] e_i^* T`. They hold exactly when the row law holds at every assignment of the word (`costate_iff`), in
both directions, so the same identities serve the soundness and the existence of the even certificate.
-/

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Decision.Even.Costate

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Even.Cert SymPlGH.Decision.Even.Exist SymPlGH.Record.Direct

/-- Read the class vector as a costate using the stored transpose. -/
def costateIds (q : ℕ) (u : ℕ → ℕ) (ls : List (ℕ × ℕ)) (T i : ℕ) :
    List (List MTok × List MTok) :=
  (List.range q).map fun k =>
    if k = i then (bin (rowToks (u i) T) (wbT q u ls i i) 2, rowToks (u i) T)
    else zeroId (bin (rowToks (u i) T) (wbT q u ls k i) 2)

/-- Equivalence with the matched law of the output index in EntranceCoupons. -/
theorem costate_iff {mat : ℕ → FM} {rows cols : ℕ → ℕ} {q : ℕ} {u : ℕ → ℕ}
    (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word)
    (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1)
    {V T i : ℕ} (hi : i < q) (hT : rows T = q ∧ cols T = (dimsOf dim W).prod)
    (tr : ∀ a < (dimsOf dim W).prod, mat T i a = mat V a i) :
    (∀ e ∈ costateIds q u (lettersOf dim slotOf W) T i, PairAt mat rows cols e) ↔
    ∀ k < q, ∀ z, Valid dim W z →
      sumOver dim W (fun y => mat V (flatOf (dimsOf dim W) y) i *
        wordBlock q (hbOf (q := q) dim slotOf mat) W k i y z) =
      if k = i then mat V (flatOf (dimsOf dim W) z) i else 0 := by
  have hl' := lettersOf_sizes (rows := rows) (cols := cols) (q := q) dim slotOf hl
  have er := ev_rowToks (mat := mat) (hu i hi) hT
  have key : ∀ k < q, ∀ z, Valid dim W z →
      fmul 1 (dimsOf dim W).prod (dimsOf dim W).prod
        (fmul 1 q (dimsOf dim W).prod (fadj q 1 (unitCol q i)) (mat T))
        (wbF q mat (lettersOf dim slotOf W) k i) 0 (flatOf (dimsOf dim W) z) =
      sumOver dim W (fun y => mat V (flatOf (dimsOf dim W) y) i *
        wordBlock q (hbOf (q := q) dim slotOf mat) W k i y z) := by
    intro k hk z hz
    rw [row_wbF_entry dim slotOf W (mat T) hi hk hi hz]
    exact sumOver_congr dim W fun y hy => by rw [tr _ (flatOf_lt (valid_forall₂ hy))]
  constructor
  · intro ht k hk z hz
    have eb := ev_wbT hq hu (lettersOf dim slotOf W) hl' k i hk hi
    rw [lettersOf_dims] at eb
    have em := Ev.mul er eb rfl
    have hf := flatOf_lt (valid_forall₂ hz)
    rw [← key k hk z hz]
    by_cases he : k = i
    · subst k
      have mem : (bin (rowToks (u i) T) (wbT q u (lettersOf dim slotOf W) i i) 2,
          rowToks (u i) T) ∈ costateIds q u (lettersOf dim slotOf W) T i :=
        List.mem_map.2 ⟨i,List.mem_range.2 hi,by simp⟩
      have e := congrFun (congrFun (pairAt_eq em er (ht _ mem)) 0) (flatOf (dimsOf dim W) z)
      simp only [fbox, hf, zero_lt_one, and_self, ↓reduceIte] at e
      rw [ite_eq_left rfl]
      exact e.trans ((row_entry' hi hf _).trans (tr _ hf))
    · have mem : zeroId (bin (rowToks (u i) T) (wbT q u (lettersOf dim slotOf W) k i) 2) ∈
          costateIds q u (lettersOf dim slotOf W) T i :=
        List.mem_map.2 ⟨k,List.mem_range.2 hk,by simp [he]⟩
      rw [eq_zero_of_pairAt' (boxed_fmul _ _ _ _ _) em (ht _ mem)]
      simp [he]
  · intro hs e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hk
    have eb := ev_wbT hq hu (lettersOf dim slotOf W) hl' k i hk hi
    rw [lettersOf_dims] at eb
    have em := Ev.mul er eb rfl
    by_cases hki : k = i
    · subst k
      rw [ite_eq_left rfl]
      refine pairAt_of_ev em er fun r hr c hc => ?_
      obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
      obtain ⟨z, hz, rfl⟩ := exists_valid_flatOf dim W c hc
      show fmul _ _ _ _ _ 0 _ = _
      rw [key i hi z hz, hs i hi z hz, ite_eq_left rfl, row_entry' hi hc, tr _ hc]
    · rw [ite_eq_right hki]
      refine pairAt_of_ev (Ev.add em em rfl rfl) em fun r hr c hc => ?_
      obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
      obtain ⟨z, hz, rfl⟩ := exists_valid_flatOf dim W c hc
      show fbox _ _ (fmul _ _ _ _ _ + fmul _ _ _ _ _) 0 _ = fmul _ _ _ _ _ 0 _
      simp only [fbox, hr, hc, and_self, ↓reduceIte, Pi.add_apply,
        key k hk z hz, hs k hk z hz, ite_eq_right hki, add_zero]

end SymPlGH.Decision.Even.Costate

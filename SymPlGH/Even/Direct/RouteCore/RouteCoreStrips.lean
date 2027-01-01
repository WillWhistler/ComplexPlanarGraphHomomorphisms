module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreEntries
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead

/-!
# The passages of the rails of an island core through a letter

Lemma 14.37 (at a word subdivision the enlarged disk is the strip in which the child is replaced by its enlarged
disk, with the local crossing `D` composed with the inverse passage `r_L^(-1)` of the rail through `L` and
with the mate of `r_(L')` through `L'^v`; the mate through `L^v` has coefficient `conj(r[x, j; b, z])` at
`x^v (x) b -> j (x) z^v`, namely the entry of `r^(-1)` that goes to `x (x) j` from `b (x) z`; the final move,
an evaluation bend, involves no conjugation), Section 14.

Over any signature with a passage `rot z : [z, Aᵛ] → [Aᵛ, z]` of the dual rail through every letter `z` from the right
(the coupons of the datum with the strand blocks of `zᵛ`) and the genuine cups and caps of the letters, the two rails
of an island core pass a letter `y`:

* the left rail `Aᵛ` from the left, `[Aᵛ, y] → [y, Aᵛ]` (`leftPass`): the passage of `Aᵛ` through `yᵛ` bent along the
  cup and the cap of `y`, with the strand block of `y` (`mapRep_leftPass`);
* the right rail `A` from the right, `[yᵛ, A] → [A, yᵛ]` (`rightPass`): the passage of `Aᵛ` through `y` bent along the
  letter (`rotSnake`) and then along the rail, with the strand block of `yᵛ` (`mapRep_rotSnake`, `mapRep_rightPass`);
* the leg of a strip on `y`, `[Aᵛ] → [y, Aᵛ, yᵛ]` (`legMid`): the cup of `y` and the passage of the dual rail through
  `yᵛ`, with the strand block of `y` (`mapRep_legMid`);
* the gate of `y` on the enlarged leg, `[Aᵛ, Aᵛ, A] → [y, Aᵛ, Aᵛ, A, yᵛ]` (`gateY`): the leg of the strip between the
  passages of the two rails (`mapRep_gateY`).

At the datum of an island core (Lemma 14.37) the enlarged strip of a shore on a word `Y` of line letters is the read
gate of the letters of `Y` on the leg port of the shore (`slEntry`, `mapRep_slEntry`, `forcedR_slEntry`), and the
enlarged leaf on a word `Z` is the passage of the left rail through the letters of `Z` with read cups and caps,
closed by the cap of the rail (`dlEntry`, `mapRep_dlEntry`, `forcedR_dlEntry`). The entries of both shores form the
families `slAtOf` and `dlAtOf` of the core tables, which represent the strip and leaf coupons of the table under the
strip and leaf laws (`slAtOf_mapRep`, `dlAtOf_mapRep`) and are forced up to their read layers (`slAtOf_forcedR`,
`dlAtOf_forcedR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

theorem dualLetter_dualLetter (a : Letter) : dualLetter (dualLetter a) = a := by
  simp [dualLetter]

/-- A sum over the coordinates of a letter against the indicator of one coordinate value of an equally long letter. -/
theorem sum_val_eq_ite {K : Type} [AddCommMonoid K] {m m' : ℕ} (h : m' = m) (c : Fin m) (F : Fin m' → K) :
    (∑ b : Fin m', if (b : ℕ) = c then F b else 0) = F (Fin.cast h.symm c) := by
  rw [Finset.sum_eq_single (Fin.cast h.symm c) (fun b _ hb => by
      have : (b : ℕ) ≠ c := fun e => hb (Fin.ext (by simp [e]))
      simp [this]) (by simp)]
  simp

theorem sum_val_eq_ite' {K : Type} [AddCommMonoid K] {m m' : ℕ} (h : m' = m) (c : Fin m) (F : Fin m' → K) :
    (∑ b : Fin m', if (c : ℕ) = b then F b else 0) = F (Fin.cast h.symm c) := by
  rw [← sum_val_eq_ite h c F]
  exact Finset.sum_congr rfl fun b _ => by simp only [@eq_comm ℕ (c : ℕ) (b : ℕ)]

theorem lsum_nil {n : ℕ} {dim : Fin n → ℕ} {K : Type} [CommRing K] (H : List ℕ → K) : lsum dim [] H = H [] := by
  unfold lsum
  exact Fintype.sum_unique _

section Passes

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  (lo : Letter → Fin n) (A : ℕ)
  (rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z])
  (cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)])
  (cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] [])

/-- **The left rail passing a letter from the left** (Lemma 14.37): `[Aᵛ, y] → [y, Aᵛ]`, the passage of the dual rail
through `yᵛ` from the right, bent along the cup and the cap of `y`. -/
def leftPass (y : Letter) : OExpr S [lo (A, true), lo y] [lo y, lo (A, true)] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (u := [] ++ [lo (A, true), lo y])
    (v := [lo y, lo (dualLetter y)] ++ [lo (A, true), lo y]) (w := [lo y, lo (A, true)] ++ [])
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := []) (v := [lo y, lo (dualLetter y)]) (u' := [lo (A, true), lo y])
      (v' := [lo (A, true), lo y]) (cup y) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, true), lo y]))
    (SymPlGH.Evaluation.Odd.Record.Expr.comp (u := [lo y] ++ ([lo (dualLetter y), lo (A, true)] ++ [lo y]))
      (v := [lo y] ++ ([lo (A, true), lo (dualLetter y)] ++ [lo y])) (w := [lo y, lo (A, true)] ++ [])
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo y]) (v := [lo y])
        (u' := [lo (dualLetter y), lo (A, true)] ++ [lo y]) (v' := [lo (A, true), lo (dualLetter y)] ++ [lo y])
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y])
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (dualLetter y), lo (A, true)])
          (v := [lo (A, true), lo (dualLetter y)]) (u' := [lo y]) (v' := [lo y]) (rot (dualLetter y))
          (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y])))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo y, lo (A, true)]) (v := [lo y, lo (A, true)])
        (u' := [lo (dualLetter y), lo y]) (v' := []) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y, lo (A, true)])
        (cap y)))

/-- The cup of the dual letter, `[] → [yᵛ, y]`. -/
def cupDual (y : Letter) : OExpr S [] [lo (dualLetter y), lo y] :=
  castTarget (by rw [dualLetter_dualLetter]) (cup (dualLetter y))

/-- The cap of the dual letter, `[y, yᵛ] → []`. -/
def capDual (y : Letter) : OExpr S [lo y, lo (dualLetter y)] [] :=
  castSource (by rw [dualLetter_dualLetter]) (cap (dualLetter y))

/-- **The dual rail passing a letter bent along the letter**: `[Aᵛ, yᵛ] → [yᵛ, Aᵛ]`, the passage through `y` with the
letter bent along the cup and the cap of `yᵛ`. -/
def rotSnake (y : Letter) : OExpr S [lo (A, true), lo (dualLetter y)] [lo (dualLetter y), lo (A, true)] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (u := [] ++ [lo (A, true), lo (dualLetter y)])
    (v := [lo (dualLetter y), lo y] ++ [lo (A, true), lo (dualLetter y)]) (w := [lo (dualLetter y), lo (A, true)] ++ [])
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := []) (v := [lo (dualLetter y), lo y])
      (u' := [lo (A, true), lo (dualLetter y)]) (v' := [lo (A, true), lo (dualLetter y)]) (cupDual lo cup y)
      (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, true), lo (dualLetter y)]))
    (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (u := [lo (dualLetter y)] ++ ([lo y, lo (A, true)] ++ [lo (dualLetter y)]))
      (v := [lo (dualLetter y)] ++ ([lo (A, true), lo y] ++ [lo (dualLetter y)]))
      (w := [lo (dualLetter y), lo (A, true)] ++ [])
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (dualLetter y)]) (v := [lo (dualLetter y)])
        (u' := [lo y, lo (A, true)] ++ [lo (dualLetter y)]) (v' := [lo (A, true), lo y] ++ [lo (dualLetter y)])
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y)])
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo y, lo (A, true)]) (v := [lo (A, true), lo y])
          (u' := [lo (dualLetter y)]) (v' := [lo (dualLetter y)]) (rot y)
          (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y)])))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (dualLetter y), lo (A, true)])
        (v := [lo (dualLetter y), lo (A, true)]) (u' := [lo y, lo (dualLetter y)]) (v' := [])
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y), lo (A, true)]) (capDual lo cap y)))

/-- **The right rail passing a dual letter from the right** (Lemma 14.37): `[yᵛ, A] → [A, yᵛ]`, the bent passage
`rotSnake` bent along the cup and the cap of the rail. -/
def rightPass (y : Letter) : OExpr S [lo (dualLetter y), lo (A, false)] [lo (A, false), lo (dualLetter y)] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (u := [] ++ [lo (dualLetter y), lo (A, false)])
    (v := [lo (A, false), lo (A, true)] ++ [lo (dualLetter y), lo (A, false)])
    (w := [lo (A, false), lo (dualLetter y)] ++ [])
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := []) (v := [lo (A, false), lo (A, true)])
      (u' := [lo (dualLetter y), lo (A, false)]) (v' := [lo (dualLetter y), lo (A, false)]) (cup (A, false))
      (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y), lo (A, false)]))
    (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (u := [lo (A, false)] ++ ([lo (A, true), lo (dualLetter y)] ++ [lo (A, false)]))
      (v := [lo (A, false)] ++ ([lo (dualLetter y), lo (A, true)] ++ [lo (A, false)]))
      (w := [lo (A, false), lo (dualLetter y)] ++ [])
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, false)]) (v := [lo (A, false)])
        (u' := [lo (A, true), lo (dualLetter y)] ++ [lo (A, false)])
        (v' := [lo (dualLetter y), lo (A, true)] ++ [lo (A, false)])
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false)])
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, true), lo (dualLetter y)])
          (v := [lo (dualLetter y), lo (A, true)]) (u' := [lo (A, false)]) (v' := [lo (A, false)])
          (rotSnake lo A rot cup cap y) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false)])))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, false), lo (dualLetter y)])
        (v := [lo (A, false), lo (dualLetter y)]) (u' := [lo (A, true), lo (A, false)]) (v' := [])
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false), lo (dualLetter y)]) (cap (A, false))))

/-- **The leg of a strip on a letter** (Lemma 14.37): `[Aᵛ] → [y, Aᵛ, yᵛ]`, the cup of `y` and the passage of
the dual rail through `yᵛ` from the right. -/
def legMid (y : Letter) : OExpr S [lo (A, true)] [lo y, lo (A, true), lo (dualLetter y)] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (u := [] ++ [lo (A, true)])
    (v := [lo y, lo (dualLetter y)] ++ [lo (A, true)]) (w := [lo y] ++ [lo (A, true), lo (dualLetter y)])
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := []) (v := [lo y, lo (dualLetter y)]) (u' := [lo (A, true)])
      (v' := [lo (A, true)]) (cup y) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, true)]))
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo y]) (v := [lo y])
      (u' := [lo (dualLetter y), lo (A, true)]) (v' := [lo (A, true), lo (dualLetter y)])
      (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y]) (rot (dualLetter y)))

/-- **The gate of a letter on the enlarged leg** (Lemma 14.37): `[Aᵛ, Aᵛ, A] → [y, Aᵛ, Aᵛ, A, yᵛ]`, the leg of the strip
on `y` between the left rail passing `y` and the right rail passing `yᵛ`. -/
def gateY (y : Letter) :
    OExpr S [lo (A, true), lo (A, true), lo (A, false)]
      [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (u := [lo (A, true)] ++ ([lo (A, true)] ++ [lo (A, false)]))
    (v := [lo (A, true)] ++ ([lo y, lo (A, true), lo (dualLetter y)] ++ [lo (A, false)]))
    (w := [lo y, lo (A, true)] ++ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]))
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, true)]) (v := [lo (A, true)])
      (u' := [lo (A, true)] ++ [lo (A, false)]) (v' := [lo y, lo (A, true), lo (dualLetter y)] ++ [lo (A, false)])
      (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, true)])
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, true)]) (v := [lo y, lo (A, true), lo (dualLetter y)])
        (u' := [lo (A, false)]) (v' := [lo (A, false)]) (legMid lo A rot cup y)
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false)])))
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, true), lo y]) (v := [lo y, lo (A, true)])
      (u' := [lo (A, true)] ++ [lo (dualLetter y), lo (A, false)])
      (v' := [lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) (leftPass lo A rot cup cap y)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, true)]) (v := [lo (A, true)])
        (u' := [lo (dualLetter y), lo (A, false)]) (v' := [lo (A, false), lo (dualLetter y)])
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, true)]) (rightPass lo A rot cup cap y)))

/-- **The enlarged leaf over the rails** (Lemma 14.37): `[Aᵛ] Z [A] → Z`, the left rail passing the letters of `Z` in
order, then closed against the right rail by the cap `railCap` of the rail. -/
def leafFold (railCap : OExpr S [lo (A, true), lo (A, false)] []) :
    (Z : Word) → OExpr S ([lo (A, true)] ++ (Z.map lo ++ [lo (A, false)])) (Z.map lo)
  | [] => railCap
  | y :: Z => SymPlGH.Evaluation.Odd.Record.Expr.comp (u := [lo (A, true), lo y] ++ (Z.map lo ++ [lo (A, false)]))
      (v := [lo y] ++ ([lo (A, true)] ++ (Z.map lo ++ [lo (A, false)]))) (w := [lo y] ++ Z.map lo)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, true), lo y]) (v := [lo y, lo (A, true)])
        (u' := Z.map lo ++ [lo (A, false)]) (v' := Z.map lo ++ [lo (A, false)]) (leftPass lo A rot cup cap y)
        (SymPlGH.Evaluation.Odd.Record.Expr.id (Z.map lo ++ [lo (A, false)])))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo y]) (v := [lo y])
        (u' := [lo (A, true)] ++ (Z.map lo ++ [lo (A, false)])) (v' := Z.map lo)
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y]) (leafFold railCap Z))

variable {lo A rot cup cap}

section Entries

variable (dim) (ra : Fin n)

/-- The entries of the enlarged leaf on index lists: input `c :: i` (the left rail, the letters, the right rail),
output the letters. -/
def leafFoldEntry (leafE : Letter → List ℕ → List ℕ → K) : Word → List ℕ → List ℕ → K
  | [], o, i => capRep 1 o i
  | x :: W, o, i =>
      match o, i with
      | a' :: o', c :: a :: i' =>
          ∑ k : Fin (dim ra), leafE x [a', k.val] [c, a] * leafFoldEntry leafE W o' (k.val :: i')
      | _, _ => 0

/-- **The enlarged leaf is the block of the word closed against the right rail** (Lemma 14.37). -/
theorem leafFoldEntry_wordBlock (q : ℕ) (h : Blocks K) (railDim : dim ra = q)
    (leafE : Letter → List ℕ → List ℕ → K) (leafRead : ∀ x a' k c a, leafE x [a', k] [c, a] = h x k c a' a) :
    ∀ (W : Word) (j c : ℕ) (y' y : List ℕ), j < q → y'.length = W.length → y.length = W.length →
      leafFoldEntry dim ra leafE W y' (c :: (y ++ [j])) = wordBlock q h W j c y' y
  | [], j, c, y', y, _, h', hy => by
      rw [List.eq_nil_of_length_eq_zero h', List.eq_nil_of_length_eq_zero hy]
      by_cases e : j = c
      · subst e
        simp [leafFoldEntry, capRep, wordBlock]
      · simp [leafFoldEntry, capRep, wordBlock, e, Ne.symm e]
  | x :: W, j, c, y', y, hj, h', hy => by
      obtain ⟨a', y', rfl⟩ : ∃ a' t, y' = a' :: t := by
        cases y' with
        | nil => simp at h'
        | cons a' t => exact ⟨a', t, rfl⟩
      obtain ⟨a, y, rfl⟩ : ∃ a t, y = a :: t := by
        cases y with
        | nil => simp at hy
        | cons a t => exact ⟨a, t, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h' hy
      simp only [List.cons_append, leafFoldEntry, wordBlock]
      rw [← Fintype.sum_equiv (finCongr railDim) _ _ fun k => rfl]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [leafRead, leafFoldEntry_wordBlock q h railDim leafE leafRead W j k.val y' y hj h' hy]
      simp

end Entries

section Reps

theorem mapRep_cupDual (hcup : ∀ b, MapRep dim mat (cup b) (cupRep 1)) (y : Letter) :
    MapRep dim mat (cupDual lo cup y) (cupRep 1) :=
  (mapRep_castTarget _ _ _).mpr (hcup (dualLetter y))

theorem mapRep_capDual (hcap : ∀ b, MapRep dim mat (cap b) (capRep 1)) (y : Letter) :
    MapRep dim mat (capDual lo cap y) (capRep 1) :=
  (mapRep_castSource _ _ _).mpr (hcap (dualLetter y))

variable (h : Letter → ℕ → ℕ → ℕ → ℕ → K) (hdual : ∀ b : Letter, dim (lo (dualLetter b)) = dim (lo b))
  (good : ℕ → Prop) (hrot : ∀ z : Letter, good z.1 → MapRep dim mat (rot z)
    (fun o i => h (dualLetter z) (o.headD 0) (i.getD 1 0) (i.headD 0) (o.getD 1 0)))
  (hcup : ∀ b, MapRep dim mat (cup b) (cupRep 1)) (hcap : ∀ b, MapRep dim mat (cap b) (capRep 1))
include hdual hrot hcup hcap

/-- **The left rail passes a letter with the strand block of the letter**: at the output `[a', k]` and the input
`[i, a]`, the block `h^y_(k i)(a', a)`. -/
theorem mapRep_leftPass (y : Letter) (hy : good y.1) :
    MapRep dim mat (leftPass lo A rot cup cap y)
      (fun o i => h y (o.getD 1 0) (i.headD 0) (o.headD 0) (i.getD 1 0)) := by
  have hid := fun (w : List (Fin n)) => mapRep_id (S := S) (dim := dim) (mat := mat) w
  have h₁ := mapRep_tensor (hcup y) (hid [lo (A, true), lo y])
  have h₂ := mapRep_tensor (hid [lo y]) (mapRep_tensor (hrot (dualLetter y) hy) (hid [lo y]))
  have h₃ := mapRep_tensor (hid [lo y, lo (A, true)]) (hcap y)
  refine (mapRep_comp h₁ (mapRep_comp h₂ h₃)).congr fun o i => ?_
  obtain ⟨o₁, o₂, ⟨⟩⟩ := o
  obtain ⟨i₁, i₂, ⟨⟩⟩ := i
  have eo : idxList dim ([lo y, lo (A, true)] ++ []) (o₁, o₂, PUnit.unit) = [o₁.val, o₂.val] := rfl
  have ei : idxList dim ([] ++ [lo (A, true), lo y]) (i₁, i₂, PUnit.unit) = [i₁.val, i₂.val] := rfl
  rw [eo, ei]
  simp only [List.cons_append, List.nil_append, lsum_cons, lsum_nil, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true, cupRep,
    capRep, List.reverse_cons, List.reverse_nil, true_and, List.take_nil, List.drop_nil, List.headD, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, dualLetter_dualLetter]
  simp only [ite_and, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.val_inj, sum_val_eq_ite (hdual y), sum_val_eq_ite' (hdual y), sum_val_eq_ite (hdual y).symm,
    sum_val_eq_ite' (hdual y).symm, Fin.val_cast]

/-- **The bent passage has the strand block of the dual letter**: at the output `[q, m]` and the input `[a, p]`, the
block `h^(yᵛ)_(m a)(q, p)`. -/
theorem mapRep_rotSnake (y : Letter) (hy : good y.1) :
    MapRep dim mat (rotSnake lo A rot cup cap y)
      (fun o i => h (dualLetter y) (o.getD 1 0) (i.headD 0) (o.headD 0) (i.getD 1 0)) := by
  have hid := fun (w : List (Fin n)) => mapRep_id (S := S) (dim := dim) (mat := mat) w
  have h₁ := mapRep_tensor (mapRep_cupDual hcup y) (hid [lo (A, true), lo (dualLetter y)])
  have h₂ := mapRep_tensor (hid [lo (dualLetter y)]) (mapRep_tensor (hrot y hy) (hid [lo (dualLetter y)]))
  have h₃ := mapRep_tensor (hid [lo (dualLetter y), lo (A, true)]) (mapRep_capDual hcap y)
  refine (mapRep_comp h₁ (mapRep_comp h₂ h₃)).congr fun o i => ?_
  obtain ⟨o₁, o₂, ⟨⟩⟩ := o
  obtain ⟨i₁, i₂, ⟨⟩⟩ := i
  have eo : idxList dim ([lo (dualLetter y), lo (A, true)] ++ []) (o₁, o₂, PUnit.unit) = [o₁.val, o₂.val] := rfl
  have ei : idxList dim ([] ++ [lo (A, true), lo (dualLetter y)]) (i₁, i₂, PUnit.unit) = [i₁.val, i₂.val] := rfl
  rw [eo, ei]
  simp only [List.cons_append, List.nil_append, lsum_cons, lsum_nil, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true, cupRep,
    capRep, List.reverse_cons, List.reverse_nil, true_and, List.take_nil, List.drop_nil, List.headD, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp only [ite_and, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.val_inj, sum_val_eq_ite (hdual y), sum_val_eq_ite' (hdual y), sum_val_eq_ite (hdual y).symm,
    sum_val_eq_ite' (hdual y).symm, Fin.val_cast]

/-- **The right rail passes a dual letter with the strand block of the dual letter**: at the output `[k, q]` and the
input `[p, i]`, the block `h^(yᵛ)_(i k)(q, p)`. -/
theorem mapRep_rightPass (y : Letter) (hy : good y.1) :
    MapRep dim mat (rightPass lo A rot cup cap y)
      (fun o i => h (dualLetter y) (i.getD 1 0) (o.headD 0) (o.getD 1 0) (i.headD 0)) := by
  have hid := fun (w : List (Fin n)) => mapRep_id (S := S) (dim := dim) (mat := mat) w
  have h₁ := mapRep_tensor (hcup (A, false)) (hid [lo (dualLetter y), lo (A, false)])
  have h₂ := mapRep_tensor (hid [lo (A, false)])
    (mapRep_tensor (mapRep_rotSnake h hdual good hrot hcup hcap y hy) (hid [lo (A, false)]))
  have h₃ := mapRep_tensor (hid [lo (A, false), lo (dualLetter y)]) (hcap (A, false))
  refine (mapRep_comp h₁ (mapRep_comp h₂ h₃)).congr fun o i => ?_
  obtain ⟨o₁, o₂, ⟨⟩⟩ := o
  obtain ⟨i₁, i₂, ⟨⟩⟩ := i
  have eo : idxList dim ([lo (A, false), lo (dualLetter y)] ++ []) (o₁, o₂, PUnit.unit) = [o₁.val, o₂.val] := rfl
  have ei : idxList dim ([] ++ [lo (dualLetter y), lo (A, false)]) (i₁, i₂, PUnit.unit) = [i₁.val, i₂.val] := rfl
  rw [eo, ei]
  simp only [List.cons_append, List.nil_append, lsum_cons, lsum_nil, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true, cupRep,
    capRep, List.reverse_cons, List.reverse_nil, true_and, List.take_nil, List.drop_nil, List.headD, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp only [ite_and, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  have hA : dim (lo (A, true)) = dim (lo (A, false)) := hdual (A, false)
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.val_inj, sum_val_eq_ite hA, sum_val_eq_ite' hA, sum_val_eq_ite hA.symm, sum_val_eq_ite' hA.symm,
    sum_val_eq_ite (hdual (A, false)), sum_val_eq_ite' (hdual (A, false)), sum_val_eq_ite (hdual (A, false)).symm,
    sum_val_eq_ite' (hdual (A, false)).symm, Fin.val_cast]

omit hcap in
/-- **The leg of a strip has the strand block of the letter**: at the output `[u, k, w]` and the input `[i]`, the
block `h^y_(k i)(u, w)`. -/
theorem mapRep_legMid (y : Letter) (hy : good y.1) :
    MapRep dim mat (legMid lo A rot cup y)
      (fun o i => h y (o.getD 1 0) (i.headD 0) (o.headD 0) (o.getD 2 0)) := by
  have hid := fun (w : List (Fin n)) => mapRep_id (S := S) (dim := dim) (mat := mat) w
  have h₁ := mapRep_tensor (hcup y) (hid [lo (A, true)])
  have h₂ := mapRep_tensor (hid [lo y]) (hrot (dualLetter y) hy)
  refine (mapRep_comp h₁ h₂).congr fun o i => ?_
  obtain ⟨o₁, o₂, o₃, ⟨⟩⟩ := o
  obtain ⟨i₁, ⟨⟩⟩ := i
  have eo : idxList dim ([lo y] ++ [lo (A, true), lo (dualLetter y)]) (o₁, o₂, o₃, PUnit.unit) =
      [o₁.val, o₂.val, o₃.val] := rfl
  have ei : idxList dim ([] ++ [lo (A, true)]) (i₁, PUnit.unit) = [i₁.val] := rfl
  rw [eo, ei]
  simp only [List.cons_append, List.nil_append, lsum_cons, lsum_nil, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true, cupRep,
    List.reverse_cons, List.reverse_nil, true_and, List.take_nil, List.drop_nil, List.headD, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, dualLetter_dualLetter]
  simp only [ite_and, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.val_inj, sum_val_eq_ite (hdual y), sum_val_eq_ite' (hdual y), sum_val_eq_ite (hdual y).symm,
    sum_val_eq_ite' (hdual y).symm, Fin.val_cast]

/-- **The gate of a letter on the enlarged leg** has, at the output `[yo, z₁, c₁, x₁, yo']` and the input `[z, c, x]`,
the sum over the colours `u` of `y` and `w` of `yᵛ` of the passage of the left rail `h^y_(z₁ z)(yo, u)`, the leg of the
strip `h^y_(c₁ c)(u, w)` and the passage of the right rail `h^(yᵛ)_(x x₁)(yo', w)`. -/
theorem mapRep_gateY (y : Letter) (hy : good y.1) :
    MapRep dim mat (gateY lo A rot cup cap y) (fun o i =>
      ∑ u : Fin (dim (lo y)), ∑ w : Fin (dim (lo (dualLetter y))),
        h y (o.getD 1 0) (i.headD 0) (o.headD 0) u * h y (o.getD 2 0) (i.getD 1 0) u w *
          h (dualLetter y) (i.getD 2 0) (o.getD 3 0) (o.getD 4 0) w) := by
  have hid := fun (w : List (Fin n)) => mapRep_id (S := S) (dim := dim) (mat := mat) w
  have h₁ := mapRep_tensor (hid [lo (A, true)]) (mapRep_tensor (mapRep_legMid h hdual good hrot hcup y hy)
    (hid [lo (A, false)]))
  have h₂ := mapRep_tensor (mapRep_leftPass h hdual good hrot hcup hcap y hy)
    (mapRep_tensor (hid [lo (A, true)]) (mapRep_rightPass h hdual good hrot hcup hcap y hy))
  refine (mapRep_comp h₁ h₂).congr fun o i => ?_
  obtain ⟨o₁, o₂, o₃, o₄, o₅, ⟨⟩⟩ := o
  obtain ⟨i₁, i₂, i₃, ⟨⟩⟩ := i
  have eo : idxList dim ([lo y, lo (A, true)] ++ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]))
      (o₁, o₂, o₃, o₄, o₅, PUnit.unit) = [o₁.val, o₂.val, o₃.val, o₄.val, o₅.val] := rfl
  have ei : idxList dim ([lo (A, true)] ++ ([lo (A, true)] ++ [lo (A, false)])) (i₁, i₂, i₃, PUnit.unit) =
      [i₁.val, i₂.val, i₃.val] := rfl
  rw [eo, ei]
  simp only [List.cons_append, List.nil_append, lsum_cons, lsum_nil, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true,
    List.reverse_cons, List.reverse_nil, true_and, List.take_nil, List.drop_nil, List.headD, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp only [ite_and, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.val_inj, Fin.val_cast]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring

/-- **The enlarged leaf represents its entries** (Lemma 14.37): the left rail passes the letters with their strand
blocks, then closes against the right rail. -/
theorem mapRep_leafFold (railCap : OExpr S [lo (A, true), lo (A, false)] [])
    (hrail : MapRep dim mat railCap (capRep 1)) :
    ∀ Z : Word, (∀ y ∈ Z, good y.1) → MapRep dim mat (leafFold lo A rot cup cap railCap Z)
      (leafFoldEntry dim (lo (A, true)) (fun x o i => h x (o.getD 1 0) (i.headD 0) (o.headD 0) (i.getD 1 0)) Z)
  | [], _ => hrail
  | y :: Z, hZ => by
      have h₁ := mapRep_tensor (mapRep_leftPass h hdual good hrot hcup hcap y (hZ y List.mem_cons_self))
        (mapRep_id (S := S) (dim := dim) (mat := mat) (Z.map lo ++ [lo (A, false)]))
      have h₂ := mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) [lo y])
        (mapRep_leafFold railCap hrail Z fun y' hy' => hZ y' (List.mem_cons_of_mem _ hy'))
      have step := mapRep_comp h₁ h₂
      refine step.congr fun yo yi => ?_
      rcases yo with ⟨a', yo⟩
      rcases yi with ⟨c, a, yi⟩
      have e₁ : idxList dim ([lo y] ++ Z.map lo) (a', yo) = a'.val :: idxList dim (Z.map lo) yo := rfl
      have e₂ : idxList dim ([lo (A, true), lo y] ++ (Z.map lo ++ [lo (A, false)])) (c, a, yi) =
          c.val :: a.val :: idxList dim (Z.map lo ++ [lo (A, false)]) yi := rfl
      have e₃ : [lo y, lo (A, true)] ++ (Z.map lo ++ [lo (A, false)]) =
          lo y :: lo (A, true) :: (Z.map lo ++ [lo (A, false)]) := rfl
      simp only [List.length_cons, List.length_nil, leafFoldEntry, e₁, e₂]
      simp only [zero_add, Nat.reduceAdd, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      rw [e₃, lsum_cons]
      simp only [lsum_cons, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons.injEq, and_true, Fin.val_inj]
      rw [Finset.sum_eq_single a']
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lsum_ite', mul_comm]
      · intro b _ hb
        have : ¬ a' = b := fun e => hb e.symm
        simp only [this, ↓reduceIte]
        unfold lsum
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h

end Reps

end Passes

/-! ## The passages are forced -/

section Forcing

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {lo : Letter → Fin R.letters} {A : ℕ}
  {rot : ∀ z : Letter, OExpr R.signature [lo z, lo (A, true)] [lo (A, true), lo z]}
  {cup : ∀ b : Letter, OExpr R.signature [] [lo b, lo (dualLetter b)]}
  {cap : ∀ b : Letter, OExpr R.signature [lo (dualLetter b), lo b] []}
  (hrot : ∀ z, Forced R laws (rot z)) (hcup : ∀ b, Forced R laws (cup b)) (hcap : ∀ b, Forced R laws (cap b))

include hrot hcup hcap

end Forcing

section ForcingR

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {lo : Letter → Fin R.letters} {A : ℕ}
  {rot : ∀ z : Letter, OExpr R.signature [lo z, lo (A, true)] [lo (A, true), lo z]}
  {cup : ∀ b : Letter, OExpr R.signature [] [lo b, lo (dualLetter b)]}
  {cap : ∀ b : Letter, OExpr R.signature [lo (dualLetter b), lo b] []}
  (hrot : ∀ z, Forced R laws (rot z)) (hcup : ∀ b, ForcedR R laws (cup b)) (hcap : ∀ b, ForcedR R laws (cap b))

include hrot hcup hcap

end ForcingR

/-! ## The gate fold on a fixed port -/

section Fold

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    SymPlGH.Evaluation.Odd.Record.Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (P : List (Fin R.letters)) (G : Fin R.letters → List ℕ → List ℕ → L.K)

/-- **The entries of the gate fold of a word on a port it keeps**: at every letter the gate, followed by the identity
of the far letter, the gate fold of the rest and the identity of the dual letter, summed over the output of the
gate. -/
def gateFoldEntry : List (Fin R.letters) → List ℕ → List ℕ → L.K
  | [], o, i => if o = i then 1 else 0
  | a :: W, o, i => lsum R.letterDim ([far a] ++ (P ++ [dualL a])) fun m =>
      ((if o.take 1 = m.take 1 then 1 else 0) *
        (gateFoldEntry W ((o.drop 1).take (W.length + (P.length + W.length))) ((m.drop 1).take P.length) *
          (if (o.drop 1).drop (W.length + (P.length + W.length)) = (m.drop 1).drop P.length then 1 else 0))) *
        G a m i

theorem length_stripOut_fixed (hfix : ∀ a, nextPort a P = P) :
    ∀ W : List (Fin R.letters),
      (stripOut far dualL nextPort W P (innerPort nextPort W P)).length =
        W.length + (P.length + W.length)
  | [] => by simp [stripOut, innerPort]
  | a :: W => by
      have ih := length_stripOut_fixed hfix W
      simp only [stripOut, innerPort, hfix a, id] at ih ⊢
      simp only [List.length_append, List.length_cons, List.length_nil, ih]
      omega

/-- **The gate fold represents its entries** (Lemma 14.37): if every gate at the port represents `G` and keeps the
port, the gate fold of every word represents `gateFoldEntry`. -/
theorem mapRep_gateFold (hfix : ∀ a, nextPort a P = P) (hG : ∀ a, MapRep R.letterDim R.signatureMat (gate a P) (G a)) :
    ∀ (W : List (Fin R.letters)) (P' : List (Fin R.letters)), P' = P → MapRep R.letterDim R.signatureMat
      (gateFold (portW := id) far dualL nextPort gate W P') (gateFoldEntry far dualL P G W)
  | [], P', hP => by
      subst P'
      exact mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat) P
  | a :: W, P', hP => by
      subst P'
      have ih := mapRep_gateFold hfix hG W (nextPort a P) (hfix a)
      have h₂ := mapRep_tensor (mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat) [far a])
        (mapRep_tensor ih (mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat) [dualL a]))
      refine (mapRep_comp (hG a) h₂).congr fun o i => ?_
      simp only [id, hfix a, length_stripOut_fixed far dualL nextPort P hfix W, List.length_singleton]
      rfl

end Fold

/-! ## The entries of the enlarged strip -/

section StripLaw

variable {K : Type} [CommRing K] (q : ℕ) (h : Blocks K) (D : ℕ → ℕ)

/-- **The entries of the enlarged strip** on the word `Y` (Lemma 14.37): at the input rails and leg `[z, c, x]`
and the output `yo [z', c', x'] yo'`, the passage of the left rail through `Y` from `z` to `z'`, the strip of the leg
from `c` to `c'` and the passage of the right rail through `Yᵛ` from `x'` to `x`, summed over the colours of `Y` and
`Yᵛ` inside. -/
def stripLawF (Y : Word) (z c x : ℕ) (yo yo' : List ℕ) (z' c' x' : ℕ) : K :=
  sumOver D Y fun yi => sumOver D (WordNode.dualWord Y) fun yi' =>
    wordBlock q h Y z' z yo yi * wordBlock q h Y c' c yi yi'.reverse * wordBlock q h (WordNode.dualWord Y) x x' yo' yi'

theorem stripLawF_nil (z c x z' c' x' : ℕ) :
    stripLawF q h D [] z c x [] [] z' c' x' =
      (if z' = z then 1 else 0) * (if c' = c then 1 else 0) * (if x = x' then 1 else 0) := by
  by_cases h1 : z' = z <;> by_cases h2 : c' = c <;> by_cases h3 : x = x' <;>
    simp [stripLawF, sumOver, wordBlock, WordNode.dualWord, h1, h2, h3]

theorem sumOver_cons_letter (a : Letter) (w : Word) (f : List ℕ → K) :
    sumOver D (a :: w) f = ∑ i : Fin (D a.1), sumOver D w (fun l => f (i.val :: l)) := rfl

theorem sumOver_one_letter (a : Letter) (f : List ℕ → K) : sumOver D [a] f = ∑ i : Fin (D a.1), f [i.val] := rfl

omit [CommRing K] in
theorem sum_rev3_fin [AddCommMonoid K] {m : ℕ} (F : Fin m → Fin m → Fin m → K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]

theorem wordBlock_one_letter (x : Letter) (j i a' a : ℕ) (hj : j < q) :
    wordBlock q h [x] j i [a'] [a] = h x j i a' a := by
  simp only [wordBlock]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => by
      have : j ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp [this]) (by simp)]
  simp

/-- **The enlarged strip on a word with one more letter** (Lemma 14.37): the passages of the two rails and the
strip of the leg through the first letter and its dual, around the enlarged strip on the rest. -/
theorem stripLawF_cons (y : Letter) (Y : Word) (z c x : ℕ) (hx : x < q) (yo₁ : ℕ) (yo yo' : List ℕ) (yo'ₗ : ℕ)
    (z' c' x' : ℕ) (hx' : x' < q) (hyo' : yo'.length = Y.length) :
    stripLawF q h D (y :: Y) z c x (yo₁ :: yo) (yo' ++ [yo'ₗ]) z' c' x' =
      ∑ u : Fin (D y.1), ∑ w : Fin (D y.1), ∑ k₁ : Fin q, ∑ k₂ : Fin q, ∑ k₃ : Fin q,
        h y k₁ z yo₁ u * h y k₂ c u w * h (dualLetter y) x k₃ yo'ₗ w *
          stripLawF q h D Y k₁ k₂ k₃ yo yo' z' c' x' := by
  unfold stripLawF
  rw [dualWord_cons, sumOver_cons_letter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sumOver_congr D Y (g := fun yi => (∑ w : Fin (D y.1), ∑ k₁ : Fin q, ∑ k₂ : Fin q, ∑ k₃ : Fin q,
      sumOver D (WordNode.dualWord Y) fun yi' =>
        h y k₁ z yo₁ u * h y k₂ c u w * h (dualLetter y) x k₃ yo'ₗ w *
          (wordBlock q h Y z' k₁ yo yi * wordBlock q h Y c' k₂ yi yi'.reverse *
            wordBlock q h (WordNode.dualWord Y) k₃ x' yo' yi') : K)) ?_]
  · simp only [sumOver_finset_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
      Finset.sum_congr rfl fun k₃ _ => ?_
    rw [← sumOver_mul_left]
    refine sumOver_congr D Y fun yi _ => ?_
    rw [← sumOver_mul_left]
  · intro yi hyi
    rw [sumOver_append_word]
    simp only [sumOver_one_letter]
    simp only [← sumOver_finset_sum]
    refine sumOver_congr D (WordNode.dualWord Y) fun yi' hyi' => ?_
    have l1 : yi'.length = (WordNode.dualWord Y).length := (List.Forall₂.length_eq hyi').symm
    have l2 : yo'.length = (WordNode.dualWord Y).length := by rw [hyo', length_dualWord]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordBlock_append q h [(y.1, !y.2)] x [yo'ₗ] [w.val] (WordNode.dualWord Y) x' yo' yi' hx' l2 l1]
    simp only [wordBlock_one_letter q h _ x _ _ _ hx, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_cons, List.reverse_nil, List.nil_append]
    simp only [wordBlock, Finset.sum_mul, Finset.mul_sum]
    rw [sum_rev3_fin]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₃ _ => ?_
    simp only [dualLetter]
    ring

end StripLaw

theorem valid_one_letter {D : ℕ → ℕ} {a : Letter} {l : List ℕ} (h : Valid D [a] l) : ∃ i, l = [i] ∧ i < D a.1 := by
  cases h with
  | cons h₁ h₂ =>
      cases h₂
      exact ⟨_, rfl, h₁⟩

theorem sum_fin_ite_nat {K : Type} [AddCommMonoid K] {m : ℕ} (c : ℕ) (hc : c < m) (F : Fin m → K) :
    (∑ b : Fin m, if c = (b : ℕ) then F b else 0) = F ⟨c, hc⟩ := by
  rw [Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => by
      have : c ≠ (b : ℕ) := fun e => hb (Fin.ext e.symm)
      simp [this]) (by simp)]
  simp

theorem sum3_fin_cast {M : Type} [AddCommMonoid M] {m₁ m₂ n : ℕ} (e₁ : m₁ = n) (e₂ : m₂ = n)
    (T : ℕ → ℕ → ℕ → M) :
    ∑ a : Fin m₁, ∑ b : Fin m₁, ∑ c : Fin m₂, T a b c = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, T a b c := by
  subst e₁ e₂
  rfl

theorem sum_move2 {M : Type} [AddCommMonoid M] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → M) : ∑ a, ∑ b, ∑ k, F a b k = ∑ k, ∑ a, ∑ b, F a b k := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

/-! ## The gate fold of an enlarged strip -/

section StripFold

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters) (A : ℕ)
  (far dualL : Fin R.letters → Fin R.letters) (q : ℕ) (h : Blocks L.K) (D : ℕ → ℕ)
  (G : Fin R.letters → List ℕ → List ℕ → L.K)

/-- **The gate fold of the letters of a word has the entries of the enlarged strip** (Lemma 14.37): when the gate of
every letter `y` of `Y` passes the left rail through `y`, strips the leg and passes the right rail through `yᵛ` with
the strand blocks, the gate fold on the enlarged leg has the entries `stripLawF`. -/
theorem gateFoldEntry_stripLaw (hra : R.letterDim (lo (A, true)) = q) (hrb : R.letterDim (lo (A, false)) = q) :
    ∀ (Y : Word), (∀ y ∈ Y, far (lo y) = lo y ∧ dualL (lo y) = lo (dualLetter y) ∧
        R.letterDim (lo y) = D y.1 ∧ R.letterDim (lo (dualLetter y)) = D y.1 ∧
        ∀ m i, G (lo y) m i = ∑ u : Fin (D y.1), ∑ w : Fin (D y.1),
          h y (m.getD 1 0) (i.headD 0) (m.headD 0) u * h y (m.getD 2 0) (i.getD 1 0) u w *
            h (dualLetter y) (i.getD 2 0) (m.getD 3 0) (m.getD 4 0) w) →
    ∀ (yo yo' : List ℕ) (z c x z' c' x' : ℕ), Valid D Y yo → Valid D (WordNode.dualWord Y) yo' → x < q → x' < q →
      gateFoldEntry far dualL [lo (A, true), lo (A, true), lo (A, false)] G (Y.map lo) (yo ++ ([z', c', x'] ++ yo'))
        [z, c, x] = stripLawF q h D Y z c x yo yo' z' c' x'
  | [], _, yo, yo', z, c, x, z', c', x', hyo, hyo', _, _ => by
      have e₁ : yo = [] := valid_nil_iff.mp hyo
      have e₂ : yo' = [] := valid_nil_iff.mp hyo'
      subst e₁ e₂
      rw [stripLawF_nil]
      simp only [gateFoldEntry, List.map_nil, List.nil_append, List.append_nil, List.cons.injEq, and_true]
      by_cases h1 : z' = z <;> by_cases h2 : c' = c <;> by_cases h3 : x = x' <;> simp [h1, h2, h3, eq_comm]
  | y :: Y, hY, yo, yo', z, c, x, z', c', x', hyo, hyo', hx, hx' => by
      obtain ⟨hfar, hdl, hdy, hdy', hG⟩ := hY y List.mem_cons_self
      have ih := gateFoldEntry_stripLaw hra hrb Y (fun y' hy' => hY y' (List.mem_cons_of_mem _ hy'))
      obtain ⟨yo₁, yo, rfl, hyo₁, hyo⟩ : ∃ a t, yo = a :: t ∧ a < D y.1 ∧ Valid D Y t := by
        cases hyo with
        | cons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
      rw [dualWord_cons] at hyo'
      obtain ⟨yo', yl, rfl, hvY, hyl⟩ := valid_append_iff.mp hyo'
      obtain ⟨yo'ₗ, rfl, hyl'⟩ := valid_one_letter hyl
      have lyo : yo.length = Y.length := Valid.length hyo
      have lyo' : yo'.length = Y.length := (Valid.length hvY).trans (length_dualWord Y)
      rw [stripLawF_cons q h D y Y z c x hx yo₁ yo yo' yo'ₗ z' c' x' hx' lyo']
      have hT : ((yo₁ :: yo) ++ ([z', c', x'] ++ (yo' ++ [yo'ₗ]))).take 1 = [yo₁] := rfl
      have hD1 : ((yo₁ :: yo) ++ ([z', c', x'] ++ (yo' ++ [yo'ₗ]))).drop 1 =
          (yo ++ ([z', c', x'] ++ yo')) ++ [yo'ₗ] := by
        simp
      have lM : (yo ++ ([z', c', x'] ++ yo')).length = (Y.map lo).length +
          ([lo (A, true), lo (A, true), lo (A, false)].length + (Y.map lo).length) := by
        simp [lyo, lyo']
        omega
      simp only [List.map_cons, gateFoldEntry]
      rw [hfar, hdl, hT, hD1, List.take_left' lM, List.drop_left' lM]
      simp only [List.cons_append, List.nil_append, lsum_cons, lsum_nil, List.length_cons, List.length_nil,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true,
        List.take_nil, List.drop_nil]
      simp only [ite_and, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
        sum_fin_ite_nat yo₁ (hdy ▸ hyo₁), sum_fin_ite_nat yo'ₗ (hdy' ▸ hyl')]
      have step : ∀ (x₁ x₂ : Fin (R.letterDim (lo (A, true)))) (x₃ : Fin (R.letterDim (lo (A, false)))),
          gateFoldEntry far dualL [lo (A, true), lo (A, true), lo (A, false)] G (Y.map lo)
              (yo ++ z' :: c' :: x' :: yo') [↑x₁, ↑x₂, ↑x₃] * G (lo y) [yo₁, ↑x₁, ↑x₂, ↑x₃, yo'ₗ] [z, c, x] =
            ∑ u : Fin (D y.1), ∑ w : Fin (D y.1), h y x₁ z yo₁ u * h y x₂ c u w *
              h (dualLetter y) x x₃ yo'ₗ w * stripLawF q h D Y x₁ x₂ x₃ yo yo' z' c' x' := by
        intro x₁ x₂ x₃
        have e := ih yo yo' x₁ x₂ x₃ z' c' x' hyo hvY (x₃.isLt.trans_eq hrb) hx'
        simp only [List.cons_append, List.nil_append] at e
        rw [e, hG]
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.headD_cons, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        ring
      simp only [step]
      rw [sum3_fin_cast hra hrb (fun k₁ k₂ k₃ => ∑ u : Fin (D y.1), ∑ w : Fin (D y.1), h y k₁ z yo₁ u *
        h y k₂ c u w * h (dualLetter y) x k₃ yo'ₗ w * stripLawF q h D Y k₁ k₂ k₃ yo yo' z' c' x')]
      rw [sum_move2 (α := Fin (D y.1)) (β := Fin (D y.1)) (γ := Fin q)]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [sum_move2 (α := Fin (D y.1)) (β := Fin (D y.1)) (γ := Fin q)]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [sum_move2 (α := Fin (D y.1)) (β := Fin (D y.1)) (γ := Fin q)]

end StripFold

/-! ## Reader layers -/

section Layers

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

/-- **Two maps with the entries of the identity side by side have the entries of the identity.** -/
theorem mapRep_tensor_delta {u u' : List (Fin n)} {e : OExpr S u u} {e' : OExpr S u' u'}
    (h : MapRep dim mat e fun o i => if o = i then 1 else 0)
    (h' : MapRep dim mat e' fun o i => if o = i then 1 else 0) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.tensor e e') fun o i => if o = i then 1 else 0 := by
  refine (mapRep_tensor h h').congr fun y x => ?_
  generalize idxList dim (u ++ u') y = o
  generalize idxList dim (u ++ u') x = i
  by_cases e₁ : o.take u.length = i.take u.length
  · by_cases e₂ : o.drop u.length = i.drop u.length
    · have : o = i := by rw [← List.take_append_drop u.length o, e₁, e₂, List.take_append_drop]
      simp [e₁, e₂, this]
    · have : o ≠ i := fun h => e₂ (by rw [h])
      simp [e₁, e₂, this]
  · have : o ≠ i := fun h => e₁ (by rw [h])
    simp [e₁, this]

/-- **A layer with the entries of the identity after a map keeps the entries of the map.** -/
theorem mapRep_comp_delta {u v : List (Fin n)} {e : OExpr S u v} {E : OExpr S v v} {G : List ℕ → List ℕ → K}
    (h : MapRep dim mat e G) (hE : MapRep dim mat E fun o i => if o = i then 1 else 0) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.comp e E) G :=
  (mapRep_comp h hE).congr fun y x => lsum_delta_left v y (fun m => G m (idxList dim u x))

/-- **A layer with the entries of the identity before a map keeps the entries of the map.** -/
theorem mapRep_delta_comp {u v : List (Fin n)} {E : OExpr S u u} {e : OExpr S u v} {G : List ℕ → List ℕ → K}
    (hE : MapRep dim mat E fun o i => if o = i then 1 else 0) (h : MapRep dim mat e G) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.comp E e) G := by
  refine (mapRep_comp hE h).congr fun y x => ?_
  rw [← lsum_delta_left u x (fun m => G (idxList dim v y) m)]
  unfold lsum
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases e₁ : idxList dim u m = idxList dim u x
  · rw [e₁]
    simp
  · have e₂ : ¬ idxList dim u x = idxList dim u m := fun h => e₁ h.symm
    simp [e₁, e₂]

end Layers

section ReadFold

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    SymPlGH.Evaluation.Odd.Record.Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The read gate of a word has the entries of its gate fold**: the readers of the far and dual words are the
identity. -/
theorem mapRep_readFold (W Q : List (Fin R.letters)) {G : List ℕ → List ℕ → L.K}
    (hG : MapRep R.letterDim R.signatureMat (gateFold far dualL nextPort gate W Q) G) :
    MapRep R.letterDim R.signatureMat (readFold far dualL nextPort gate W Q) G := by
  unfold readFold
  exact mapRep_comp_delta ((mapRep_castTarget _ _ _).mpr hG)
    (mapRep_tensor_delta (mapRep_readsOn _) (mapRep_tensor_delta (mapRep_id _) (mapRep_readsOn _)))

/-- A port kept by every gate is the inner port of every word. -/
theorem innerPort_fixed {P : List (Fin R.letters)} (hfix : ∀ a, nextPort a P = P) :
    ∀ W : List (Fin R.letters), innerPort nextPort W P = P
  | [] => rfl
  | a :: W => by
      simp only [innerPort, hfix a]
      exact innerPort_fixed hfix W

end ReadFold

/-! ## The gate family of the enlarged strips -/

section GateFamily

/-- **The far letter of a gate**: a line letter is its own far letter; any other letter has the fixed letter `ℓ₀`,
so every far letter is a line letter when `ℓ₀` is one. -/
def farOf {n : ℕ} (line : Fin n → Bool) (ℓ₀ : Fin n) (a : Fin n) : Fin n := if line a then a else ℓ₀

theorem farOf_of_line {n : ℕ} {line : Fin n → Bool} {ℓ₀ a : Fin n} (h : line a = true) : farOf line ℓ₀ a = a :=
  ite_eq_left h

theorem line_farOf {n : ℕ} {line : Fin n → Bool} {ℓ₀ : Fin n} (hℓ : line ℓ₀ = true) (a : Fin n) :
    line (farOf line ℓ₀ a) = true := by
  unfold farOf
  split_ifs with h
  · exact h
  · exact hℓ

variable {L : ExactFieldPresentation} (R : RecordDatum L) (line : Fin R.letters → Bool) (ℓ₀ : Fin R.letters)
  (legs : List (List (Fin R.letters)))

/-- The dual letter of a gate: the dual of its far letter. -/
def dualOf (a : Fin R.letters) : Fin R.letters := R.dual (farOf line ℓ₀ a)

/-- **The port after a gate**: a leg port is kept; any other port gains the dual letter on its left and the far letter
on its right, the inner ends of the two cups of the far letter. -/
def portNext (a : Fin R.letters) (Q : List (Fin R.letters)) : List (Fin R.letters) :=
  if Q ∈ legs then Q else dualOf R line ℓ₀ a :: (Q ++ [farOf line ℓ₀ a])

theorem portNext_leg {P : List (Fin R.letters)} (hP : P ∈ legs) (a : Fin R.letters) :
    portNext R line ℓ₀ legs a P = P :=
  ite_eq_left hP

/-- The cup coupon of a datum letter, `[] → [b, bᵛ]`. -/
def datumCupE (b : Fin R.letters) : SymPlGH.Evaluation.Odd.Record.Expr R.signature [] [b, R.dual b] :=
  castTarget (datumCup_output R b) (castSource (datumCup_input R b)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup R b)))

/-- **The cup extension of a gate off the leg port**: at a port `Q` other than the leg port, the far letter and its
dual are created by two cups of the far letter, `Q → [a', a'ᵛ] Q [a', a'ᵛ]`, with the inner port `[a'ᵛ] Q [a']`. It is
built from the cup coupons of the far letter and identities only, so it reads no slot and its value at every
labelling is that of the two cups. -/
def cupGate (a : Fin R.letters) (Q : List (Fin R.letters)) :
    SymPlGH.Evaluation.Odd.Record.Expr R.signature Q
      ([farOf line ℓ₀ a] ++ ((dualOf R line ℓ₀ a :: (Q ++ [farOf line ℓ₀ a])) ++ [dualOf R line ℓ₀ a])) :=
  castSource (by simp) (castTarget (by simp [dualOf])
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (datumCupE R (farOf line ℓ₀ a))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id Q)
        (datumCupE R (farOf line ℓ₀ a)))))

variable {R} in
theorem forced_datumCupE (laws : R.Laws) (b : Fin R.letters) : Forced R laws (datumCupE R b) := by
  rw [datumCupE, forced_castTarget, forced_castSource]
  exact naturalCoupon_datumCup laws b

variable {R line ℓ₀} in
/-- The cup extension is forced: its coupons are cups of the datum. -/
theorem forced_cupGate (laws : R.Laws) (a : Fin R.letters) (Q : List (Fin R.letters)) :
    Forced R laws (cupGate R line ℓ₀ a Q) := by
  rw [cupGate, forced_castSource, forced_castTarget]
  exact ⟨forced_datumCupE laws _, ⟨trivial, forced_datumCupE laws _⟩⟩

end GateFamily

/-! ## The strips and the leaves of the island cores over the datum of the route -/

section Datum

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (nodup : κ.names.Nodup) (T : ReplayTable L.K) (s : Bool) (rotIdx : Letter → Fin C.coupons)
  (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)

/-- The datum letter of a letter, as a letter of the datum. -/
def loD (a : Letter) : Fin (C.datum f conj).letters := C.lo a

omit [StarRing L.K] in
theorem loD_dualLetter (a : Letter) : loD C f conj (dualLetter a) = (C.datum f conj).dual (loD C f conj a) :=
  C.lo_dual_datum a

include rotIn in
theorem rotC_input (z : Letter) :
    (C.datum f conj).signature.input (C.tableCoupon f conj (rotIdx z)) =
      [loD C f conj z, loD C f conj (T.L.strand s, true)] :=
  C.rot_input T s rotIdx rotIn z

include rotOut in
theorem rotC_output (z : Letter) :
    (C.datum f conj).signature.output (C.tableCoupon f conj (rotIdx z)) =
      [loD C f conj (T.L.strand s, true), loD C f conj z] :=
  C.rot_output T s rotIdx rotOut z

/-- The passage of the dual rail through a letter from the right: the rail coupon of the letter. -/
def rotC (z : Letter) :
    OExpr (C.datum f conj).signature [loD C f conj z, loD C f conj (T.L.strand s, true)]
      [loD C f conj (T.L.strand s, true), loD C f conj z] :=
  castTarget (rotC_output C f conj T s rotIdx rotOut z) (castSource (rotC_input C f conj T s rotIdx rotIn z)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj (rotIdx z))))

/-- The genuine cup of a letter over the datum. -/
def cupL (b : Letter) : OExpr (C.datum f conj).signature [] [loD C f conj b, loD C f conj (dualLetter b)] :=
  letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b

/-- The genuine cap of a letter over the datum. -/
def capL (b : Letter) : OExpr (C.datum f conj).signature [loD C f conj (dualLetter b), loD C f conj b] [] :=
  letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b

/-- The read cup of a letter over the datum: the genuine cup followed by the readers of its two legs. -/
def cupLR (b : Letter) : OExpr (C.datum f conj).signature [] [loD C f conj b, loD C f conj (dualLetter b)] :=
  letterCupRead (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b

/-- The read cap of a letter over the datum: the readers of its two legs followed by the genuine cap. -/
def capLR (b : Letter) : OExpr (C.datum f conj).signature [loD C f conj (dualLetter b), loD C f conj b] [] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn [loD C f conj (dualLetter b), loD C f conj b]) (capL C f conj b)

/-- The enlarged leg `[Aᵛ, Aᵛ, A]` of the strand of the shore `s` over the datum, the port of the gates. -/
def legW : List (Fin (C.datum f conj).letters) := (enlargedLegWord (T.L.strand s)).map (loD C f conj)

theorem legW_eq :
    [loD C f conj (T.L.strand s, true), loD C f conj (T.L.strand s, true), loD C f conj (T.L.strand s, false)] =
      legW C f conj T s :=
  rfl

/-- A letter of the datum as a letter of the carriers of the names. -/
def toNames (a : Fin (C.datum f conj).letters) : Fin (2 * κ.names.length) := a

/-- **The letter of the gate of a datum letter**: the letter of the names of its far letter. -/
def gateLetter (a : Fin (C.datum f conj).letters) : Letter :=
  RouteCoupons.nameLetterOf (κ := κ) (toNames C f conj (farOf line ℓ₀ a))

omit [StarRing L.K] in
include nodup in
theorem loD_gateLetter (a : Fin (C.datum f conj).letters) :
    loD C f conj (gateLetter C f conj line ℓ₀ a) = farOf line ℓ₀ a :=
  RouteCoupons.lo_nameLetterOf (C := C) nodup _

include nodup in
/-- **The gate of a datum letter on the enlarged leg** (Lemma 14.37): the gate `gateY` of the letter of its far
letter, `[Aᵛ, Aᵛ, A] → [a', Aᵛ, Aᵛ, A, a'ᵛ]`. -/
def legGate (a : Fin (C.datum f conj).letters) :
    OExpr (C.datum f conj).signature (legW C f conj T s)
      ([farOf line ℓ₀ a] ++ (legW C f conj T s ++ [dualOf (C.datum f conj) line ℓ₀ a])) :=
  castSource (legW_eq C f conj T s) (castTarget (by
      simp only [loD_dualLetter, loD_gateLetter C f conj nodup line ℓ₀ a, dualOf, legW,
        enlargedLegWord, List.map_cons, List.map_nil, List.cons_append, List.nil_append])
    (gateY (loD C f conj) (T.L.strand s) (rotC C f conj T s rotIdx rotIn rotOut) (cupL C f conj) (capL C f conj)
      (gateLetter C f conj line ℓ₀ a)))

/-- **The entry of an enlarged leaf** on the word `Z` (Lemma 14.37): the left rail passes the letters of `Z` and
closes against the right rail. The cups and caps of the letters of `Z` are read, so the strand of
every letter of `Z` runs from
its input to its output through the read slots of its passage; the cap of the rail is not read. -/
def dlEntry (Z : Word) :
    OExpr (C.datum f conj).signature (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map (loD C f conj))
      (Z.map (loD C f conj)) :=
  castSource (by simp)
    (leafFold (loD C f conj) (T.L.strand s) (rotC C f conj T s rotIdx rotIn rotOut) (cupLR C f conj) (capLR C f conj)
      (capL C f conj (T.L.strand s, false)) Z)

/-! ### The entries -/

/-- **The entries of the gate of a letter** (`mapRep_gateY` with the strand blocks of the table). -/
def gateVal (y : Letter) (o i : List ℕ) : L.K :=
  ∑ u : Fin ((C.datum f conj).letterDim (loD C f conj y)),
    ∑ w : Fin ((C.datum f conj).letterDim (loD C f conj (dualLetter y))),
      T.pass s y (o.getD 1 0) (i.headD 0) (o.headD 0) u * T.pass s y (o.getD 2 0) (i.getD 1 0) u w *
        T.pass s (dualLetter y) (i.getD 2 0) (o.getD 3 0) (o.getD 4 0) w

variable {C f conj T s rotIdx rotIn rotOut}

theorem mapRep_rotC (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (rotTable : ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx z) o i = rotRailEntry T s z o i)
    (z : Letter) (hz : z.1 ∈ κ.names) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (rotC C f conj T s rotIdx rotIn rotOut z)
      (fun o i => T.pass s (dualLetter z) (o.headD 0) (i.getD 1 0) (i.headD 0) (o.getD 1 0)) := by
  rw [rotC, mapRep_castTarget, mapRep_castSource]
  exact (C.mapRep_tableCoupon (conj := conj) (RingHom.id L.K) (fun _ => rfl) hf (rotIdx z)).congr fun y x => by
    rw [RingHom.id_apply, rotTable z hz]
    rfl

omit [StarRing L.K] in
theorem mapRep_cupL (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Letter) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (cupL C f conj b) (cupRep 1) := by
  rw [cupL, letterCupOf, mapRep_castTarget, mapRep_castSource]
  exact mapRep_cupCoupon _ (C.cupsGenuine hf) _

omit [StarRing L.K] in
theorem mapRep_capL (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Letter) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (capL C f conj b) (capRep 1) := by
  rw [capL, letterCapOf, mapRep_castTarget, mapRep_castSource]
  exact mapRep_capCoupon _ (C.capsGenuine hf) _

omit [StarRing L.K] in
theorem mapRep_cupLR (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Letter) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (cupLR C f conj b) (cupRep 1) :=
  mapRep_letterCupRead (C.cupsGenuine hf) (loD C f conj) (loD_dualLetter C f conj) b

omit [StarRing L.K] in
theorem mapRep_capLR (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Letter) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (capLR C f conj b) (capRep 1) :=
  mapRep_delta_comp (mapRep_readsOn _) (mapRep_capL hf b)

/-- **The gate of a datum letter on the enlarged leg has the entries of the gate of its letter.** -/
theorem mapRep_legGate (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (rotTable : ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx z) o i = rotRailEntry T s z o i)
    (a : Fin (C.datum f conj).letters) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
      (legGate C f conj nodup T s rotIdx rotIn rotOut line ℓ₀ a)
      (gateVal C f conj T s (gateLetter C f conj line ℓ₀ a)) := by
  rw [legGate, mapRep_castSource, mapRep_castTarget]
  exact mapRep_gateY (lo := loD C f conj) (A := T.L.strand s) (rot := rotC C f conj T s rotIdx rotIn rotOut)
    (cup := cupL C f conj) (cap := capL C f conj) (T.pass s) (C.dim_lo_dualLetter (f := f) (conj := conj))
    (fun m => m ∈ κ.names) (mapRep_rotC hf rotTable) (mapRep_cupL hf) (mapRep_capL hf) _
    (RouteCoupons.nameLetterOf_mem _)

/-- A three-letter assignment. -/
theorem valid_three {D : ℕ → ℕ} {a b c : Letter} {l : List ℕ} (h : Valid D [a, b, c] l) :
    ∃ x y z, l = [x, y, z] ∧ x < D a.1 ∧ y < D b.1 ∧ z < D c.1 := by
  rcases h with _ | ⟨h₁, h⟩
  rcases h with _ | ⟨h₂, h⟩
  rcases h with _ | ⟨h₃, h⟩
  cases h
  exact ⟨_, _, _, rfl, h₁, h₂, h₃⟩

/-- The index lists of a datum word read as a word of letters are assignments of it. -/
theorem valid_idxList_of_eq {n : ℕ} {dim : Fin n → ℕ} {lo : Letter → Fin n} {D : ℕ → ℕ} (W : Word)
    {u : List (Fin n)} (hu : u = W.map lo) (hfit : Fits dim lo D W) (y : WordIdx dim u) :
    Valid D W (idxList dim u y) := by
  subst hu
  exact valid_idxList W hfit y

theorem sum2_fin_cast {M : Type} [AddCommMonoid M] {m₁ m₂ n : ℕ} (e₁ : m₁ = n) (e₂ : m₂ = n)
    (F : ℕ → ℕ → M) : ∑ a : Fin m₁, ∑ b : Fin m₂, F a b = ∑ a : Fin n, ∑ b : Fin n, F a b := by
  subst e₁ e₂
  rfl

omit [StarRing L.K] in
/-- **The strip coupon on its word** (Section 14): the block of the passage through the word, at the leg colours, the
indices on the word and the reversed indices on the dual word. -/
theorem stripEntry_word {K : Type} [CommRing K] (q : ℕ) (h : Blocks K) (A : ℕ) (Y : Word) (c c' : ℕ)
    (yi yi' : List ℕ) (hyi : yi.length = Y.length) :
    ReplayTable.stripEntry q h ([(A, false)] ++ (Y ++ ([(A, true)] ++ WordNode.dualWord Y)))
        ([c] ++ (yi ++ ([c'] ++ yi'))) = wordBlock q h Y c' c yi yi'.reverse := by
  have hm : (([(A, false)] ++ (Y ++ ([(A, true)] ++ WordNode.dualWord Y))).length - 2) / 2 = Y.length := by
    simp only [List.length_append, List.length_singleton, length_dualWord]
    omega
  have e : ∀ (V : Word) (m : ℕ), (V.length - 2) / 2 = m → ∀ (c : ℕ) (rest : List ℕ),
      ReplayTable.stripEntry q h V (c :: rest) =
        wordBlock q h ((V.drop 1).take m) ((rest.drop m).headD 0) c (rest.take m) (rest.drop (m + 1)).reverse := by
    intro V m hm c rest
    subst hm
    rfl
  refine (e _ _ hm c (yi ++ ([c'] ++ yi'))).trans ?_
  have d₁ : List.drop 1 ([(A, false)] ++ (Y ++ ([(A, true)] ++ WordNode.dualWord Y))) =
      Y ++ ([(A, true)] ++ WordNode.dualWord Y) := rfl
  rw [d₁, List.take_left' rfl, List.drop_left' hyi, List.take_left' hyi, ← List.append_assoc yi [c'] yi',
    List.drop_left' (by simp [hyi] : (yi ++ [c']).length = Y.length + 1)]
  rfl

/-- **The enlarged strip of the gate fold is the strip law of the table** (Lemma 14.37): with the strand blocks of
the table, the passages of the rails and the strip of the leg are the strip coupon between the two passages. -/
theorem stripLawF_eq (Y : Word) (z c x z' c' x' : ℕ) (yo yo' : List ℕ) :
    stripLawF T.q (T.pass s) T.alphabet.dim Y z c x yo yo' z' c' x' =
      sumOver T.alphabet.dim Y (fun yi => sumOver T.alphabet.dim (WordNode.dualWord Y) (fun yi' =>
        wordBlock T.q (T.pass s) Y z' z yo yi *
          T.alphabet.coupon (T.strip s) []
            ([(T.L.strand s, false)] ++ (Y ++ ([(T.L.strand s, true)] ++ WordNode.dualWord Y)))
            ([c] ++ (yi ++ ([c'] ++ yi'))) [] *
          wordBlock T.q (T.pass s) (WordNode.dualWord Y) x x' yo' yi')) := by
  unfold stripLawF
  refine sumOver_congr _ Y fun yi hyi => sumOver_congr _ _ fun yi' _ => ?_
  rw [ReplayTable.alphabet_strip, stripEntry_word T.q (T.pass s) _ Y c c' yi yi' (Valid.length hyi)]

/-- **The gate fold of the letters of a word of line letters has the entries of the strip law** (Lemma 14.37): on a
word `Y` of line letters of the names, with the gate of every letter of `Y` at the leg port `legGate`, the rail
coupons of the names carrying the strand blocks of the table and the letters of the names of the dimensions of the
table, the entries of the gate fold are the coupon of the table at the strip shape. -/
theorem gateFoldEntry_slLaw
    (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)
    (hA : T.L.strand s ∈ κ.names) {lab : IslandShape → ℕ} (hsl : T.EnlargedStripLaw lab s)
    (Y : Word) (hY : ∀ y ∈ Y, line (loD C f conj y) = true) (named : ∀ y ∈ Y, y.1 ∈ κ.names)
    (y : WordIdx (C.datum f conj).letterDim ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map
      (loD C f conj)))
    (x : WordIdx (C.datum f conj).letterDim (legW C f conj T s)) :
    gateFoldEntry (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀) (legW C f conj T s)
        (fun a => gateVal C f conj T s (gateLetter C f conj line ℓ₀ a)) (Y.map (loD C f conj))
        (idxList (C.datum f conj).letterDim
          ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map (loD C f conj)) y)
        (idxList (C.datum f conj).letterDim (legW C f conj T s) x) =
      T.alphabet.coupon (lab (.sl (T.L.strand s) Y)) (enlargedLegWord (T.L.strand s))
        (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y))
        (idxList (C.datum f conj).letterDim
          ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map (loD C f conj)) y)
        (idxList (C.datum f conj).letterDim (legW C f conj T s) x) := by
  have hq : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
  have hra : (C.datum f conj).letterDim (loD C f conj (T.L.strand s, true)) = T.q := (hdim _ hA).trans hq
  have hrb : (C.datum f conj).letterDim (loD C f conj (T.L.strand s, false)) = T.q := (hdim _ hA).trans hq
  have hYg : ∀ y ∈ Y, farOf line ℓ₀ (loD C f conj y) = loD C f conj y ∧
      dualOf (C.datum f conj) line ℓ₀ (loD C f conj y) = loD C f conj (dualLetter y) ∧
      (C.datum f conj).letterDim (loD C f conj y) = T.alphabet.dim y.1 ∧
      (C.datum f conj).letterDim (loD C f conj (dualLetter y)) = T.alphabet.dim y.1 ∧
      ∀ m i, gateVal C f conj T s (gateLetter C f conj line ℓ₀ (loD C f conj y)) m i =
        ∑ u : Fin (T.alphabet.dim y.1), ∑ w : Fin (T.alphabet.dim y.1),
          T.pass s y (m.getD 1 0) (i.headD 0) (m.headD 0) u * T.pass s y (m.getD 2 0) (i.getD 1 0) u w *
            T.pass s (dualLetter y) (i.getD 2 0) (m.getD 3 0) (m.getD 4 0) w := by
    intro y hy
    have e₁ : farOf line ℓ₀ (loD C f conj y) = loD C f conj y := farOf_of_line (hY y hy)
    have d₁ := hdim y (named y hy)
    have d₂ : (C.datum f conj).letterDim (loD C f conj (dualLetter y)) = T.alphabet.dim y.1 :=
      hdim (dualLetter y) (named y hy)
    have eg : gateLetter C f conj line ℓ₀ (loD C f conj y) = y := by
      unfold gateLetter
      rw [e₁]
      exact RouteCoupons.nameLetterOf_lo (C := C) (named y hy)
    refine ⟨e₁, ?_, d₁, d₂, fun m i => ?_⟩
    · rw [dualOf, e₁, loD_dualLetter]
    · rw [eg, gateVal]
      exact sum2_fin_cast d₁ d₂ (fun u w => T.pass s y (m.getD 1 0) (i.headD 0) (m.headD 0) u *
        T.pass s y (m.getD 2 0) (i.getD 1 0) u w * T.pass s (dualLetter y) (i.getD 2 0) (m.getD 3 0) (m.getD 4 0) w)
  have fitsY : Fits (C.datum f conj).letterDim (loD C f conj) T.alphabet.dim
      (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)) := by
    intro a ha
    refine hdim a ?_
    simp only [List.mem_append, enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | (rfl | rfl | rfl) | ha
    · exact named a ha
    · exact hA
    · exact hA
    · exact hA
    · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact named b hb
  have vy : Valid T.alphabet.dim (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y))
      (idxList (C.datum f conj).letterDim
        ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map (loD C f conj)) y) :=
    valid_idxList _ fitsY y
  have vx : Valid T.alphabet.dim (enlargedLegWord (T.L.strand s))
      (idxList (C.datum f conj).letterDim (legW C f conj T s) x) :=
    valid_idxList_of_eq _ rfl (fun a ha => hdim a (by
      simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact hA)) x
  generalize idxList (C.datum f conj).letterDim
    ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map (loD C f conj)) y = o at vy ⊢
  generalize idxList (C.datum f conj).letterDim (legW C f conj T s) x = i at vx ⊢
  obtain ⟨yo, rest, rfl, hyo, hrest⟩ := valid_append_iff.mp vy
  obtain ⟨mid, yo', rfl, hmid, hyo'⟩ := valid_append_iff.mp hrest
  obtain ⟨z', c', x', rfl, hz', hc', hx'⟩ := valid_three hmid
  obtain ⟨z, c, x, rfl, hz, hc, hx⟩ := valid_three vx
  rw [hsl Y z c x z' c' x' yo yo' (hz.trans_eq hq) (hc.trans_eq hq) (hx.trans_eq hq) (hz'.trans_eq hq)
    (hc'.trans_eq hq) (hx'.trans_eq hq) hyo hyo']
  exact (gateFoldEntry_stripLaw (loD C f conj) (T.L.strand s) (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
    T.q (T.pass s) T.alphabet.dim (fun a => gateVal C f conj T s (gateLetter C f conj line ℓ₀ a)) hra hrb Y hYg
    yo yo' z c x z' c' x' hyo hyo' (hx.trans_eq hq) (hx'.trans_eq hq)).trans
    (stripLawF_eq Y z c x z' c' x' yo yo')

/-- **The enlarged leaf of the datum has the entries of its law** (Lemma 14.37): on a word `Z` of letters of the
names, the passage of the left rail through `Z` closed against the right rail is the coupon of the table at the leaf
shape. -/
theorem mapRep_dlEntry (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (rotTable : ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx z) o i = rotRailEntry T s z o i)
    (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)
    (hA : T.L.strand s ∈ κ.names) {lab : IslandShape → ℕ} (hdl : T.EnlargedLeafLaw lab s)
    (Z : Word) (named : ∀ y ∈ Z, y.1 ∈ κ.names) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat (dlEntry C f conj T s rotIdx rotIn rotOut Z)
      (T.alphabet.coupon (lab (.dl (T.L.strand s) Z)) ([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)]))
        Z) := by
  have hq : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
  have hra : (C.datum f conj).letterDim (loD C f conj (T.L.strand s, true)) = T.q := (hdim _ hA).trans hq
  rw [dlEntry, mapRep_castSource]
  refine (mapRep_leafFold (lo := loD C f conj) (A := T.L.strand s) (rot := rotC C f conj T s rotIdx rotIn rotOut)
    (cup := cupLR C f conj) (cap := capLR C f conj) (T.pass s) (C.dim_lo_dualLetter (f := f) (conj := conj))
    (fun m => m ∈ κ.names) (mapRep_rotC hf rotTable) (mapRep_cupLR hf) (mapRep_capLR hf)
    (capL C f conj (T.L.strand s, false)) (mapRep_capL hf _) Z named).congr fun y x => ?_
  have fitsX : Fits (C.datum f conj).letterDim (loD C f conj) T.alphabet.dim
      ([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])) := by
    intro a ha
    refine hdim a ?_
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha | rfl
    · exact hA
    · exact named a ha
    · exact hA
  have vy : Valid T.alphabet.dim Z (idxList (C.datum f conj).letterDim (Z.map (loD C f conj)) y) :=
    valid_idxList Z (fun a ha => hdim a (named a ha)) y
  have vx : Valid T.alphabet.dim ([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)]))
      (idxList (C.datum f conj).letterDim
        ([loD C f conj (T.L.strand s, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand s, false)])) x) :=
    valid_idxList_of_eq _ (by simp) fitsX x
  generalize idxList (C.datum f conj).letterDim (Z.map (loD C f conj)) y = r at vy ⊢
  generalize idxList (C.datum f conj).letterDim
    ([loD C f conj (T.L.strand s, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand s, false)])) x = i
    at vx ⊢
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := valid_append_iff.mp vx
  obtain ⟨c, rfl, hc⟩ := valid_one_letter h₁
  obtain ⟨w, l₃, rfl, hw, h₃⟩ := valid_append_iff.mp h₂
  obtain ⟨j, rfl, hj⟩ := valid_one_letter h₃
  rw [hdl Z c j r w (hc.trans_eq hq) (hj.trans_eq hq) vy hw]
  exact leafFoldEntry_wordBlock (C.datum f conj).letterDim (loD C f conj (T.L.strand s, true)) T.q (T.pass s) hra _
    (fun _ _ _ _ _ => rfl) Z j c r w (hj.trans_eq hq) (Valid.length vy) (Valid.length hw)

/-! ### Forcing -/

end Datum

/-! ## The strip and leaf entries of both shores -/

section Families

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (nodup : κ.names.Nodup) (T : ReplayTable L.K) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)

/-- The leg ports of the two shores, the ports the gates keep. -/
def legPorts : List (List (Fin (C.datum f conj).letters)) := [legW C f conj T false, legW C f conj T true]

theorem legW_mem_legPorts (s : Bool) : legW C f conj T s ∈ legPorts C f conj T := by
  cases s <;> simp [legPorts]

/-- **The gate family of the enlarged strips of both shores** (Lemma 14.37): at the leg port of a shore the gate of
the letter of the far letter with the rail coupons of that shore (`legGate`), at any other port its cup extension
(`cupGate`). -/
def stripGate (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    OExpr (C.datum f conj).signature Q ([farOf line ℓ₀ a] ++
      (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T) a Q ++ [dualOf (C.datum f conj) line ℓ₀ a])) :=
  if h₀ : Q = legW C f conj T false then
    castSource h₀.symm (castTarget (by
        rw [portNext, ite_eq_left (by rw [h₀]; exact legW_mem_legPorts C f conj T false), h₀])
      (legGate C f conj nodup T false (rotIdx false) (rotIn false) (rotOut false) line ℓ₀ a))
  else if h₁ : Q = legW C f conj T true then
    castSource h₁.symm (castTarget (by
        rw [portNext, ite_eq_left (by rw [h₁]; exact legW_mem_legPorts C f conj T true), h₁])
      (legGate C f conj nodup T true (rotIdx true) (rotIn true) (rotOut true) line ℓ₀ a))
  else castTarget (by rw [portNext, ite_eq_right (by simp [legPorts, h₀, h₁])]) (cupGate (C.datum f conj) line ℓ₀ a Q)

/-- The output word of the read gate of the letters of a word of line letters on the leg port of a shore. -/
theorem slOut_eq (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, line (loD C f conj y) = true) :
    (Y.map (loD C f conj)).map (farOf line ℓ₀) ++
        (innerPort (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T)) (Y.map (loD C f conj))
            (legW C f conj T s) ++
          ((Y.map (loD C f conj)).map (dualOf (C.datum f conj) line ℓ₀)).reverse) =
      (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map (loD C f conj) := by
  rw [innerPort_fixed _ (portNext_leg (C.datum f conj) line ℓ₀ _ (legW_mem_legPorts C f conj T s))]
  have e₁ : (Y.map (loD C f conj)).map (farOf line ℓ₀) = Y.map (loD C f conj) := by
    rw [List.map_map]
    exact List.map_congr_left fun y hy => farOf_of_line (hY y hy)
  have e₂ : (Y.map (loD C f conj)).map (dualOf (C.datum f conj) line ℓ₀) = Y.map (loD C f conj ∘ dualLetter) := by
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    simp only [Function.comp_apply, dualOf, farOf_of_line (hY y hy), loD_dualLetter]
  rw [e₁, e₂, List.map_append, List.map_append]
  simp [WordNode.dualWord, List.map_reverse, legW]

/-- **The entry of an enlarged strip** of the shore `s` on the word `Y` of line letters (Lemma 14.37): the read
gate of its letters on the leg port of the shore. -/
def slEntry (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, line (loD C f conj y) = true) :
    OExpr (C.datum f conj).signature (legW C f conj T s)
      ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map (loD C f conj)) :=
  castTarget (slOut_eq C f conj T line ℓ₀ s Y hY)
    (readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
      (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
      (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (Y.map (loD C f conj)) (legW C f conj T s))

/-- **The strip entries of the island cores** (Lemma 14.37): on a word of old line letters of the names, an
interval of an old ribbon, the enlarged strip of the shore, no entry otherwise. On the empty word it
is the read fold of no letter, the identity of the enlarged leg, as the passage of the
empty word (Section 14); the text bundles with the empty strip (Lemma 14.7). -/
def slAtOf (s : Bool) (Y : Word) :
    Option (OExpr (C.datum f conj).signature ((enlargedLegWord (T.L.strand s)).map C.lo)
      ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)) :=
  if h : (∀ y ∈ Y, y.1 ∈ T.oldLetters) ∧ (∀ y ∈ Y, y.1 ∈ κ.names) ∧ ∀ y ∈ Y, line (loD C f conj y) = true then
    some (slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y h.2.2)
  else none

/-- **The leaf entries of the island cores** (Lemma 14.37): on a word of letters of the names the enlarged leaf of
the shore, no entry otherwise. -/
def dlAtOf (s : Bool) (Z : Word) :
    Option (OExpr (C.datum f conj).signature (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo)
      (Z.map C.lo)) :=
  if ∀ y ∈ Z, y.1 ∈ κ.names then some (dlEntry C f conj T s (rotIdx s) (rotIn s) (rotOut s) Z) else none

variable {C f conj nodup T rotIdx rotIn rotOut line ℓ₀}

/-- The leg ports of the two shores differ when their strands do. -/
theorem legW_ne (hLR : T.L.strandL ≠ T.L.strandR) (hA : ∀ s, T.L.strand s ∈ κ.names) :
    legW C f conj T false ≠ legW C f conj T true := by
  intro h
  have e : loD C f conj (T.L.strand false, true) = loD C f conj (T.L.strand true, true) := by
    have := congrArg List.head? h
    simpa [legW, enlargedLegWord] using this
  have e' := congrArg (fun j => RouteCoupons.nameLetterOf (κ := κ) (toNames C f conj j)) e
  have l₀ : RouteCoupons.nameLetterOf (κ := κ) (toNames C f conj (loD C f conj (T.L.strand false, true))) =
      (T.L.strand false, true) := RouteCoupons.nameLetterOf_lo (C := C) (hA false)
  have l₁ : RouteCoupons.nameLetterOf (κ := κ) (toNames C f conj (loD C f conj (T.L.strand true, true))) =
      (T.L.strand true, true) := RouteCoupons.nameLetterOf_lo (C := C) (hA true)
  rw [l₀, l₁] at e'
  exact hLR (by simpa [PhysicalLabels.strand] using congrArg Prod.fst e')

theorem mapRep_stripGate_leg (hne : legW C f conj T false ≠ legW C f conj T true) (s : Bool)
    (a : Fin (C.datum f conj).letters) {G : List ℕ → List ℕ → L.K} :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
        (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a (legW C f conj T s)) G ↔
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
        (legGate C f conj nodup T s (rotIdx s) (rotIn s) (rotOut s) line ℓ₀ a) G := by
  cases s
  · unfold stripGate
    rw [dite_eq_left rfl, mapRep_castSource, mapRep_castTarget]
  · unfold stripGate
    rw [dite_eq_right (fun h => hne h.symm), dite_eq_left rfl, mapRep_castSource, mapRep_castTarget]

/-- **The enlarged strip of the datum has the entries of its law** (Lemma 14.37): on a word `Y` of line
letters of the names, with the rail coupons of the names carrying the strand blocks of the table and the letters of
the names of the dimensions of the table, the read gate of `Y` on the leg of the shore is the coupon of the table at
the strip shape. -/
theorem mapRep_slEntry (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (rotTable : ∀ s, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx s z) o i = rotRailEntry T s z o i)
    (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)
    (hA : ∀ s, T.L.strand s ∈ κ.names) (hne : legW C f conj T false ≠ legW C f conj T true)
    {lab : IslandShape → ℕ} (s : Bool) (hsl : T.EnlargedStripLaw lab s)
    (Y : Word) (hY : ∀ y ∈ Y, line (loD C f conj y) = true) (named : ∀ y ∈ Y, y.1 ∈ κ.names) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
      (slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y hY)
      (T.alphabet.coupon (lab (.sl (T.L.strand s) Y)) (enlargedLegWord (T.L.strand s))
        (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y))) := by
  have hG : ∀ a, MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
      (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a (legW C f conj T s))
      (gateVal C f conj T s (gateLetter C f conj line ℓ₀ a)) := fun a =>
    (mapRep_stripGate_leg hne s a).mpr (mapRep_legGate nodup line ℓ₀ hf (rotTable s) a)
  have h₁ := mapRep_gateFold (R := C.datum f conj) (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
    (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T)) (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
    (legW C f conj T s) (fun a => gateVal C f conj T s (gateLetter C f conj line ℓ₀ a))
    (portNext_leg (C.datum f conj) line ℓ₀ _ (legW_mem_legPorts C f conj T s)) hG (Y.map (loD C f conj)) _ rfl
  have h₂ : MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
      (slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y hY)
      (gateFoldEntry (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀) (legW C f conj T s)
        (fun a => gateVal C f conj T s (gateLetter C f conj line ℓ₀ a)) (Y.map (loD C f conj))) := by
    rw [slEntry, mapRep_castTarget]
    exact mapRep_readFold _ _ _ _ _ _ h₁
  exact h₂.congr fun y x => gateFoldEntry_slLaw line ℓ₀ hdim (hA s) hsl Y hY named y x

theorem slAtOf_eq {s : Bool} {Y : Word}
    {e : OExpr (C.datum f conj).signature ((enlargedLegWord (T.L.strand s)).map C.lo)
      ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)}
    (he : slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y = some e) :
    ∃ h : (∀ y ∈ Y, y.1 ∈ κ.names) ∧ ∀ y ∈ Y, line (loD C f conj y) = true,
      e = slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y h.2 := by
  unfold slAtOf at he
  split_ifs at he with h
  exact ⟨h.2, (Option.some.inj he).symm⟩

/-- **The far word of a strip entry is a word of old letters** (Lemma 14.37: an interval of an old
ribbon). -/
theorem slAtOf_old {s : Bool} {Y : Word}
    {e : OExpr (C.datum f conj).signature ((enlargedLegWord (T.L.strand s)).map C.lo)
      ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)}
    (he : slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y = some e) : ∀ y ∈ Y, y.1 ∈ T.oldLetters := by
  unfold slAtOf at he
  split_ifs at he with h
  exact h.1

theorem dlAtOf_eq {s : Bool} {Z : Word}
    {e : OExpr (C.datum f conj).signature (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo)
      (Z.map C.lo)}
    (he : dlAtOf C f conj T rotIdx rotIn rotOut s Z = some e) :
    (∀ y ∈ Z, y.1 ∈ κ.names) ∧ e = dlEntry C f conj T s (rotIdx s) (rotIn s) (rotOut s) Z := by
  unfold dlAtOf at he
  split_ifs at he with h
  exact ⟨h, (Option.some.inj he).symm⟩

/-- **The strip entries represent the strip coupons of the table** (Lemma 14.37), under the strip law of both shores. -/
theorem slAtOf_mapRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (rotTable : ∀ s, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx s z) o i = rotRailEntry T s z o i)
    (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)
    (hA : ∀ s, T.L.strand s ∈ κ.names) (hLR : T.L.strandL ≠ T.L.strandR) {lab : IslandShape → ℕ}
    (hsl : ∀ s, T.EnlargedStripLaw lab s) :
    ∀ s Y e, slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y = some e →
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
        (T.alphabet.coupon (lab (.sl (T.L.strand s) Y)) (enlargedLegWord (T.L.strand s))
          (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y))) := by
  intro s Y e he
  obtain ⟨h, rfl⟩ := slAtOf_eq he
  exact mapRep_slEntry hf rotTable hdim hA (legW_ne hLR hA) s (hsl s) Y h.2 h.1

/-- **The leaf entries represent the leaf coupons of the table** (Lemma 14.37), under the leaf law of both shores. -/
theorem dlAtOf_mapRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (rotTable : ∀ s, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx s z) o i = rotRailEntry T s z o i)
    (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)
    (hA : ∀ s, T.L.strand s ∈ κ.names) {lab : IslandShape → ℕ} (hdl : ∀ s, T.EnlargedLeafLaw lab s) :
    ∀ s Z e, dlAtOf C f conj T rotIdx rotIn rotOut s Z = some e →
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
        (T.alphabet.coupon (lab (.dl (T.L.strand s) Z)) ([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)]))
          Z) := by
  intro s Z e he
  obtain ⟨h, rfl⟩ := dlAtOf_eq he
  exact mapRep_dlEntry hf (rotTable s) hdim (hA s) (hdl s) Z h

end Families

end SymPlGH.Record.Direct

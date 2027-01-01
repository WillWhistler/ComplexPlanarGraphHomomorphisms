module

public import SymPlGH.Paper.Section14CompositeTreeValues

/-!
# A string crossing the branch of a detached tree (Section 14.10, Lemma 14.43, 'Trees')

A string `X` that crosses a branch of the tree of a map `φ_ψ` belongs to the string of the tree, so it crosses the
loop on both sides of the subtree; it is a wrap (C2) that crosses the three colour wires of the port of the disc of the
subtree: the loop, the branch and the dual colour. The dual colour passing `X` from its left is the colour passing `X`
from its right with its two colour legs bent (`bendColV`, `bendColV_f`). The crossings of the colour with the strings
of a list of ports, from the right, are those with the strings of its two parts one after the other
(`crossLeftRevV_append_f`). The wrap by `X` of the bent loop map of the subtree is the bent loop map of the subtree
with the crossing (`crossBent_eqOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

section Bent

variable (d : ℕ → ℕ)

/-- The entry of a composite, the sum over the string between the two maps. -/
theorem comp_f_mid {x y : NVal} (h : x.tgt = y.src) (o i : List ℕ) :
    (NVal.comp d x y).f o i = sumOver d x.tgt fun m => y.f o m * x.f m i := by
  show (if x.tgt = y.src then _ else _) = _
  rw [ite_cond_eq_true _ _ (eq_true h)]

/-- **A crossing from the right with its two colour legs bent**: for `T : Y A → A Y`, the map `A^∨ Y → Y A^∨`, the
cup of `A` on the right, `T` beside the identities of `A^∨`, and the pairing of `A` on the left. -/
def bendColV (T : NVal) (Y : Word) (A : Letter) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [A])))
    (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor T (NVal.idOn [(A.1, !A.2)])))
      (NVal.tensor (NVal.capOf [A]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(A.1, !A.2)]))))

theorem bendColV_src (T : NVal) (Y : Word) (A : Letter) : (bendColV d T Y A).src = [(A.1, !A.2)] ++ Y := by
  simp [bendColV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]

theorem bendColV_tgt (T : NVal) (Y : Word) (A : Letter) : (bendColV d T Y A).tgt = Y ++ [(A.1, !A.2)] := by
  simp [bendColV, NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf]

/-- The first factor of the bent transport: the identities of `N^∨` and `Y` beside the cup of `M`. -/
theorem bendColV_first_f (Y : Word) (A : Letter) {i₀ : ℕ} {u b : List ℕ} (lu : u.length = Y.length)
    (lb : b.length = Y.length) (a c e : ℕ) :
    (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [A]))).f
        ([a] ++ (b ++ ([c] ++ [e]))) (i₀ :: u) =
      (if a = i₀ then 1 else 0) * ((if b = u then 1 else 0) * (if e = c then 1 else 0)) := by
  simp [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, dualWord_one_letter, List.take_append,
    List.drop_append, lb, lu]
  split_ifs <;> simp_all

/-- The last factor of the bent transport: the pairing of `N` beside the identities of `Y` and `M^∨`. -/
theorem bendColV_last_f (Y : Word) (A : Letter) {v b : List ℕ} (lv : v.length = Y.length)
    (lb : b.length = Y.length) (j a n e : ℕ) :
    (NVal.tensor (NVal.capOf [A]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(A.1, !A.2)]))).f
        (v ++ [j]) ([a] ++ (([n] ++ b) ++ [e])) =
      (if n = a then 1 else 0) * ((if v = b then 1 else 0) * (if j = e then 1 else 0)) := by
  simp [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, dualWord_one_letter, List.take_append,
    List.drop_append, lb, lv]

/-- The middle factor of the bent transport: the transport beside the identities of `N^∨` and `M^∨`. -/
theorem bendColV_mid_f (Y : Word) (A : Letter) (Tf : List ℕ → List ℕ → ℂ) {b b' : List ℕ}
    (lb : b.length = Y.length) (lb' : b'.length = Y.length) (a c e a' n e' : ℕ) :
    (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor ⟨Y ++ [A], A :: Y, Tf⟩
        (NVal.idOn [(A.1, !A.2)]))).f ([a'] ++ (([n] ++ b') ++ [e'])) ([a] ++ (b ++ ([c] ++ [e]))) =
      (if a' = a then 1 else 0) * (Tf (n :: b') (b ++ [c]) * (if e' = e then 1 else 0)) := by
  simp [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, dualWord_one_letter, List.take_append,
    List.drop_append, lb, lb']
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  simp

/-- The second and third factors of the bent transport: the pairing of `N` after the transport. -/
theorem bendColV_tail_f (Y : Word) (A : Letter) (Tf : List ℕ → List ℕ → ℂ) {v b : List ℕ} (hv : Valid d Y v)
    (lb : b.length = Y.length) {j a : ℕ} (hj : j < d A.1) (ha : a < d A.1) (c e : ℕ) :
    (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor ⟨Y ++ [A], A :: Y, Tf⟩
        (NVal.idOn [(A.1, !A.2)])))
      (NVal.tensor (NVal.capOf [A]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(A.1, !A.2)])))).f
        (v ++ [j]) ([a] ++ (b ++ ([c] ++ [e]))) =
      (if j = e then 1 else 0) * Tf (a :: v) (b ++ [c]) := by
  have lv := valid_length hv
  have e2 : (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor ⟨Y ++ [A], A :: Y, Tf⟩
        (NVal.idOn [(A.1, !A.2)]))).tgt =
      (NVal.tensor (NVal.capOf [A]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(A.1, !A.2)]))).src := by
    simp [NVal.tensor, NVal.idOn, NVal.capOf, dualWord_one_letter]
  have w2 : (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor ⟨Y ++ [A], A :: Y, Tf⟩
        (NVal.idOn [(A.1, !A.2)]))).tgt = [(A.1, !A.2)] ++ (([A] ++ Y) ++ [(A.1, !A.2)]) := by
    simp [NVal.tensor, NVal.idOn]
  rw [comp_f_mid d e2, w2]
  simp only [sumOver_app, sumOver_one]
  calc _ = ∑ a' : Fin (d A.1), ∑ n' : Fin (d A.1), sumOver d Y (fun b' => ∑ e' : Fin (d A.1),
        ((if n'.val = a'.val then 1 else 0) * ((if v = b' then 1 else 0) * (if j = e'.val then 1 else 0))) *
          ((if a'.val = a then 1 else 0) * (Tf (n'.val :: b') (b ++ [c]) * (if e'.val = e then 1 else 0)))) := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun n' _ => sumOver_congr d Y fun b' hb' =>
          Finset.sum_congr rfl fun e' _ => ?_
        rw [bendColV_last_f Y A lv (valid_length hb'), bendColV_mid_f Y A Tf lb (valid_length hb')]
    _ = ∑ a' : Fin (d A.1), ∑ n' : Fin (d A.1), sumOver d Y (fun b' => (if v = b' then 1 else 0) *
        ((if n'.val = a'.val then 1 else 0) * (if a'.val = a then 1 else 0) * Tf (n'.val :: b') (b ++ [c]) *
          (if j = e then 1 else 0))) := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun n' _ => sumOver_congr d Y fun b' _ => ?_
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · by_cases h : j = e
          · subst h; simp only [if_true]; ring
          · simp [h]
        · intro e' _ he'
          have : ¬ j = e'.val := fun h => he' (Fin.ext h.symm)
          simp [this]
        · simp
    _ = ∑ a' : Fin (d A.1), ∑ n' : Fin (d A.1), (if n'.val = a'.val then 1 else 0) * (if a'.val = a then 1 else 0) *
          Tf (n'.val :: v) (b ++ [c]) * (if j = e then 1 else 0) := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun n' _ => ?_
        exact sumOver_delta_l d Y v hv (fun b' => (if n'.val = a'.val then 1 else 0) * (if a'.val = a then 1 else 0) *
          Tf (n'.val :: b') (b ++ [c]) * (if j = e then 1 else 0))
    _ = _ := by
        rw [Finset.sum_eq_single ⟨a, ha⟩]
        · rw [Finset.sum_eq_single ⟨a, ha⟩]
          · simp [mul_comm]
          · intro n' _ hn'
            have : ¬ n'.val = a := fun h => hn' (Fin.ext h)
            simp [this]
          · simp
        · intro a' _ ha'
          have : ¬ a'.val = a := fun h => ha' (Fin.ext h)
          simp [this]
        · simp

/-- **The entry of the bent transport**: at the input `i₀ :: u` and the output `v ++ [j]`, the entry of `T` at the
input `u ++ [j]` and the output `i₀ :: v`. -/
theorem bendColV_f (T : NVal) (Y : Word) (A : Letter) (hs : T.src = Y ++ [A]) (ht : T.tgt = A :: Y)
    {i₀ j : ℕ} {u v : List ℕ} (hi₀ : i₀ < d A.1) (hj : j < d A.1) (hu : Valid d Y u) (hv : Valid d Y v) :
    (bendColV d T Y A).f (v ++ [j]) (i₀ :: u) = T.f (i₀ :: v) (u ++ [j]) := by
  obtain ⟨Ts, Tt, Tf⟩ := T
  dsimp only at hs ht
  subst hs ht
  have lu := valid_length hu
  have e1 : (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [A]))).tgt =
      (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor ⟨Y ++ [A], A :: Y, Tf⟩
        (NVal.idOn [(A.1, !A.2)])))
        (NVal.tensor (NVal.capOf [A]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(A.1, !A.2)])))).src := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, dualWord_one_letter]
  have w1 : (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [A]))).tgt =
      [(A.1, !A.2)] ++ (Y ++ ([A] ++ [(A.1, !A.2)])) := by
    simp [NVal.tensor, NVal.idOn, NVal.cupOf, dualWord_one_letter]
  unfold bendColV
  rw [comp_f_mid d e1, w1]
  simp only [sumOver_app, sumOver_one]
  calc _ = ∑ a : Fin (d A.1), sumOver d Y (fun b => ∑ c : Fin (d A.1), ∑ e : Fin (d A.1),
        ((if j = e.val then 1 else 0) * Tf (a.val :: v) (b ++ [c.val])) *
          ((if a.val = i₀ then 1 else 0) * ((if b = u then 1 else 0) * (if e.val = c.val then 1 else 0)))) := by
        refine Finset.sum_congr rfl fun a _ => sumOver_congr d Y fun b hb => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun e _ => ?_
        rw [bendColV_tail_f d Y A Tf hv (valid_length hb) hj a.isLt, bendColV_first_f Y A lu (valid_length hb)]
    _ = ∑ a : Fin (d A.1), sumOver d Y (fun b => (if u = b then 1 else 0) *
        ((if a.val = i₀ then 1 else 0) * Tf (a.val :: v) (b ++ [j]))) := by
        refine Finset.sum_congr rfl fun a _ => sumOver_congr d Y fun b _ => ?_
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · by_cases h : b = u
            · subst h; simp
            · have h' : ¬ u = b := fun e => h e.symm
              simp [h, h']
          · intro e _ he
            have : ¬ j = e.val := fun h => he (Fin.ext h.symm)
            simp [this]
          · simp
        · intro c _ hc
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases h : e.val = c.val
          · have : ¬ j = e.val := fun h' => hc (Fin.ext (h'.trans h).symm)
            simp [this]
          · simp [h]
        · simp
    _ = ∑ a : Fin (d A.1), (if a.val = i₀ then 1 else 0) * Tf (a.val :: v) (u ++ [j]) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sumOver_delta_l d Y u hu (fun b => (if a.val = i₀ then 1 else 0) * Tf (a.val :: v) (b ++ [j]))
    _ = _ := sum_fin_delta hi₀ (fun a => Tf (a :: v) (u ++ [j]))

/-! ## The entries of the loop maps -/

theorem valid_one_of {A : Letter} {c : ℕ} (hc : c < d A.1) : Valid d [A] [c] := List.Forall₂.cons hc List.Forall₂.nil

/-- **A loop map at its input** `[b, c]`: the tree at the branch `b`, the crossings at the loop `c`. -/
theorem loopV_f (A : Letter) (tm CL : NVal) (htm : tm.src = [A]) (hCL : CL.src = tm.tgt ++ [A]) (O : List ℕ)
    {b c : ℕ} (hc : c < d A.1) :
    (NVal.comp d (NVal.tensor tm (NVal.idOn [A])) CL).f O [b, c] =
      sumOver d tm.tgt fun z => CL.f O (z ++ [c]) * tm.f z [b] := by
  rw [comp_f_mid d (by simp [NVal.tensor, NVal.idOn, hCL])]
  show sumOver d (tm.tgt ++ [A]) _ = _
  rw [sumOver_app]
  refine sumOver_congr d tm.tgt fun z vz => ?_
  have lz := valid_length vz
  have e : ∀ e, Valid d [A] e → CL.f O (z ++ e) * (NVal.tensor tm (NVal.idOn [A])).f (z ++ e) [b, c] =
      CL.f O (z ++ e) * tm.f z [b] * (if e = [c] then 1 else 0) := by
    intro e _
    simp only [NVal.tensor_f, NVal.idOn, htm, List.length_singleton]
    rw [List.take_left' lz, List.drop_left' lz]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    ring
  rw [sumOver_congr d [A] e, sumOver_delta_r d [A] [c] (valid_one_of d hc)]

/-- The identity beside a map, at split indices. -/
theorem idL_f (U : Word) (g : NVal) {a a' o i : List ℕ} (ha : a.length = U.length) (ha' : a'.length = U.length) :
    ((NVal.idOn U).tensor g).f (a ++ o) (a' ++ i) = (if a = a' then 1 else 0) * g.f o i := by
  simp only [NVal.tensor_f, NVal.idOn]
  rw [← ha, List.take_left' rfl, List.drop_left' rfl, ha, ← ha', List.take_left' rfl, List.drop_left' rfl]

/-- A map beside the identity, at split indices. -/
theorem idR_f (g : NVal) (U : Word) {a a' o i : List ℕ} (ho : o.length = g.tgt.length) (hi : i.length = g.src.length) :
    (g.tensor (NVal.idOn U)).f (o ++ a) (i ++ a') = g.f o i * (if a = a' then 1 else 0) := by
  simp only [NVal.tensor_f, NVal.idOn]
  rw [← ho, List.take_left' rfl, List.drop_left' rfl, ← hi, List.take_left' rfl, List.drop_left' rfl]

/-- **The crossings of a string with the three colour wires**, `A^∨ A A X → X A^∨ A A`: the string passes the loop,
then the branch (`R`), then the dual colour (`Dv`). -/
def chiV (A : Letter) (R Dv : NVal) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2), A]) R)
    (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor R (NVal.idOn [A])))
      (NVal.tensor Dv (NVal.idOn [A, A])))

theorem chiV_f (A : Letter) (X : Word) (R Dv : NVal) (hRs : R.src = A :: X) (hRt : R.tgt = X ++ [A])
    (hDs : Dv.src = (A.1, !A.2) :: X) (hDt : Dv.tgt = X ++ [(A.1, !A.2)]) {x w : List ℕ} {u b c u' b' c' : ℕ}
    (vx : Valid d X x) (vw : Valid d X w) (hu : u < d A.1) (hb : b < d A.1) (hb' : b' < d A.1) (hc' : c' < d A.1) :
    (chiV d A R Dv).f (x ++ [u', b', c']) ([u, b, c] ++ w) =
      sumOver d X fun w1 => sumOver d X fun w2 =>
        Dv.f (x ++ [u']) ([u] ++ w2) * R.f (w2 ++ [b']) ([b] ++ w1) * R.f (w1 ++ [c']) ([c] ++ w) := by
  have lw := valid_length vw
  have lx := valid_length vx
  unfold chiV
  rw [comp_f_mid d (by simp [NVal.tensor, NVal.idOn, NVal.comp, hRt, hRs])]
  show sumOver d ([(A.1, !A.2), A] ++ R.tgt) _ = _
  rw [sumOver_app, hRt]
  have s1 : ∀ p, Valid d [(A.1, !A.2), A] p → (sumOver d (X ++ [A]) fun q =>
      (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor R (NVal.idOn [A])))
        (NVal.tensor Dv (NVal.idOn [A, A]))).f (x ++ [u', b', c']) (p ++ q) *
        ((NVal.idOn [(A.1, !A.2), A]).tensor R).f (p ++ q) ([u, b] ++ ([c] ++ w))) =
      (if [u, b] = p then 1 else 0) * sumOver d (X ++ [A]) fun q =>
        (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor R (NVal.idOn [A])))
          (NVal.tensor Dv (NVal.idOn [A, A]))).f (x ++ [u', b', c']) (p ++ q) * R.f q ([c] ++ w) := by
    intro p vp
    rw [← sumOver_mul_left]
    refine sumOver_congr d _ fun q _ => ?_
    rw [idL_f [(A.1, !A.2), A] R (valid_length vp) rfl]
    by_cases h : p = [u, b]
    · subst h; simp
    · simp [h, Ne.symm h]
  have e0 : ([u, b, c] ++ w) = [u, b] ++ ([c] ++ w) := rfl
  rw [e0, sumOver_congr d _ s1]
  rw [sumOver_delta_l d [(A.1, !A.2), A] [u, b] (List.Forall₂.cons hu (List.Forall₂.cons hb List.Forall₂.nil))]
  rw [sumOver_app]
  refine sumOver_congr d X fun w1 vw1 => ?_
  have lw1 := valid_length vw1
  -- the second and third crossings
  have hG : ∀ c1, Valid d [A] c1 →
      (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2)]) (NVal.tensor R (NVal.idOn [A])))
        (NVal.tensor Dv (NVal.idOn [A, A]))).f (x ++ [u', b', c']) ([u, b] ++ (w1 ++ c1)) =
      (if [c'] = c1 then 1 else 0) *
        sumOver d X fun w2 => Dv.f (x ++ [u']) ([u] ++ w2) * R.f (w2 ++ [b']) ([b] ++ w1) := by
    intro c1 vc1
    have lc1 := valid_length vc1
    rw [comp_f_mid d (by simp [NVal.tensor, NVal.idOn, hRt, hDs])]
    show sumOver d ([(A.1, !A.2)] ++ (R.tgt ++ [A])) _ = _
    rw [hRt, sumOver_app]
    simp only [sumOver_app d (X ++ [A]) [A]]
    have t1 : ∀ p', Valid d [(A.1, !A.2)] p' → (sumOver d (X ++ [A]) fun wb => sumOver d [A] fun c2 =>
        (Dv.tensor (NVal.idOn [A, A])).f (x ++ [u', b', c']) (p' ++ (wb ++ c2)) *
          ((NVal.idOn [(A.1, !A.2)]).tensor (R.tensor (NVal.idOn [A]))).f (p' ++ (wb ++ c2))
            ([u, b] ++ (w1 ++ c1))) =
        (if [u] = p' then 1 else 0) * sumOver d (X ++ [A]) fun wb => sumOver d [A] fun c2 =>
          (Dv.tensor (NVal.idOn [A, A])).f (x ++ [u', b', c']) (p' ++ (wb ++ c2)) *
            (R.f wb ([b] ++ w1) * (if c2 = c1 then 1 else 0)) := by
      intro p' vp'
      rw [← sumOver_mul_left]
      refine sumOver_congr d _ fun wb vwb => ?_
      rw [← sumOver_mul_left]
      refine sumOver_congr d _ fun c2 vc2 => ?_
      have e1 : [u, b] ++ (w1 ++ c1) = [u] ++ (([b] ++ w1) ++ c1) := by simp
      rw [e1, idL_f [(A.1, !A.2)] _ (valid_length vp') rfl,
        idR_f R [A] (by rw [hRt]; exact valid_length vwb) (by rw [hRs]; simp [lw1])]
      by_cases h : p' = [u]
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [sumOver_congr d _ t1, sumOver_delta_l d [(A.1, !A.2)] [u] (List.Forall₂.cons hu List.Forall₂.nil)]
    rw [sumOver_app, ← sumOver_mul_left]
    refine sumOver_congr d X fun w2 vw2 => ?_
    have lw2 := valid_length vw2
    have t2 : ∀ b1, Valid d [A] b1 → ∀ c2, Valid d [A] c2 →
        (Dv.tensor (NVal.idOn [A, A])).f (x ++ [u', b', c']) ([u] ++ ((w2 ++ b1) ++ c2)) *
          (R.f (w2 ++ b1) ([b] ++ w1) * (if c2 = c1 then 1 else 0)) =
        (if [b'] = b1 then 1 else 0) * ((if [c'] = c2 then 1 else 0) *
          (Dv.f (x ++ [u']) ([u] ++ w2) * R.f (w2 ++ b1) ([b] ++ w1) * (if c2 = c1 then 1 else 0))) := by
      intro b1 vb1 c2 vc2
      obtain ⟨β, rfl⟩ := List.length_eq_one_iff.mp (valid_length vb1)
      obtain ⟨γ, rfl⟩ := List.length_eq_one_iff.mp (valid_length vc2)
      have e2 : x ++ [u', b', c'] = (x ++ [u']) ++ [b', c'] := by simp
      have e3 : [u] ++ ((w2 ++ [β]) ++ [γ]) = ([u] ++ w2) ++ [β, γ] := by simp
      rw [e2, e3, idR_f Dv [A, A] (by rw [hDt]; simp [lx]) (by rw [hDs]; simp [lw2])]
      by_cases h1 : b' = β <;> by_cases h2 : c' = γ <;> simp [h1, h2] <;> ring
    rw [sumOver_congr d _ fun b1 vb1 => sumOver_congr d _ fun c2 vc2 => t2 b1 vb1 c2 vc2]
    simp only [sumOver_mul_left]
    rw [sumOver_delta_l d [A] [b'] (List.Forall₂.cons hb' List.Forall₂.nil)]
    rw [sumOver_delta_l d [A] [c'] (List.Forall₂.cons hc' List.Forall₂.nil)]
    by_cases h : [c'] = c1
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sumOver_congr d [A] fun c1 vc1 => by rw [hG c1 vc1, mul_assoc],
    sumOver_delta_l d [A] [c'] (List.Forall₂.cons hc' List.Forall₂.nil), mul_comm, ← sumOver_mul_left]
  exact sumOver_congr d X fun w2 _ => by ring

theorem dualWord_dualWord_x (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

/-- **The entries of a wrap** (C2) by `X` round a disc with the port `A^∨ A A`: the cup of `X` beside the port, the
crossings `χ`, and the term `B` of the disc inside between `X` and `X^∨`. -/
theorem wrapV_f (A : Letter) (X Yc : Word) (chi B : NVal) (hcs : chi.src = [(A.1, !A.2), A, A] ++ X)
    (hct : chi.tgt = X ++ [(A.1, !A.2), A, A]) (hBs : B.src = [(A.1, !A.2), A, A]) (hBt : B.tgt = Yc)
    {x m x' : List ℕ} {u b c : ℕ} (vx : Valid d X x) (vm : Valid d Yc m) (vx' : Valid d (WordNode.dualWord X) x')
    (hu : u < d A.1) (hb : b < d A.1) (hc : c < d A.1) :
    (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2), A, A]) (NVal.cupOf X))
      (NVal.comp d (NVal.tensor chi (NVal.idOn (WordNode.dualWord X)))
        (NVal.tensor (NVal.idOn X) (NVal.tensor B (NVal.idOn (WordNode.dualWord X)))))).f (x ++ (m ++ x')) [u, b, c] =
      sumOver d [(A.1, !A.2), A, A] fun h => chi.f (x ++ h) ([u, b, c] ++ x'.reverse) * B.f m h := by
  have lx := valid_length vx
  have lm := valid_length vm
  have lx' := valid_length vx'
  have hd : (WordNode.dualWord X).length = X.length := length_dualWord X
  rw [comp_f_mid d (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hcs])]
  show sumOver d ([(A.1, !A.2), A, A] ++ (X ++ WordNode.dualWord X)) _ = _
  rw [sumOver_app]
  simp only [sumOver_app d X (WordNode.dualWord X)]
  -- the middle and last layers
  have mid : ∀ p w w', Valid d [(A.1, !A.2), A, A] p → Valid d X w → Valid d (WordNode.dualWord X) w' →
      (NVal.comp d (NVal.tensor chi (NVal.idOn (WordNode.dualWord X)))
        (NVal.tensor (NVal.idOn X) (NVal.tensor B (NVal.idOn (WordNode.dualWord X))))).f (x ++ (m ++ x'))
          (p ++ (w ++ w')) =
        (if x' = w' then 1 else 0) * sumOver d [(A.1, !A.2), A, A] fun h => chi.f (x ++ h) (p ++ w) * B.f m h := by
    intro p w w' vp vw vw'
    rw [comp_f_mid d (by simp [NVal.tensor, NVal.idOn, hct, hBs])]
    rw [show (chi.tensor (NVal.idOn (WordNode.dualWord X))).tgt = (X ++ [(A.1, !A.2), A, A]) ++ WordNode.dualWord X
      by simp [NVal.tensor, NVal.idOn, hct]]
    rw [sumOver_app]
    simp only [sumOver_app d X [(A.1, !A.2), A, A]]
    have st : ∀ g h h2, Valid d X g → Valid d [(A.1, !A.2), A, A] h → Valid d (WordNode.dualWord X) h2 →
        (NVal.tensor (NVal.idOn X) (NVal.tensor B (NVal.idOn (WordNode.dualWord X)))).f (x ++ (m ++ x'))
            (g ++ h ++ h2) *
          (NVal.tensor chi (NVal.idOn (WordNode.dualWord X))).f (g ++ h ++ h2) (p ++ (w ++ w')) =
        (if x = g then 1 else 0) * ((if x' = h2 then 1 else 0) * ((if h2 = w' then 1 else 0) *
          (chi.f (g ++ h) (p ++ w) * B.f m h))) := by
      intro g h h2 vg vh vh2
      have lg := valid_length vg
      have lh := valid_length vh
      have e1 : g ++ h ++ h2 = g ++ (h ++ h2) := List.append_assoc _ _ _
      have e2 : p ++ (w ++ w') = (p ++ w) ++ w' := (List.append_assoc _ _ _).symm
      rw [e2, idR_f chi _ (by rw [hct]; simp [lg, lh]) (by rw [hcs]; simp [valid_length vp, valid_length vw]; omega), e1,
        idL_f X _ lx lg, idR_f B _ (by rw [hBt]; exact lm) (by rw [hBs]; exact lh)]
      by_cases k1 : x = g <;> by_cases k2 : x' = h2 <;> by_cases k3 : h2 = w' <;> simp [k1, k2, k3] <;> ring
    rw [sumOver_congr d X fun g vg => sumOver_congr d _ fun h vh => sumOver_congr d _ fun h2 vh2 =>
      st g h h2 vg vh vh2]
    simp only [sumOver_mul_left, sumOver_delta_l d X x vx]
    simp only [sumOver_delta_l d _ x' vx', sumOver_mul_left]
  have top : ∀ p w w', Valid d [(A.1, !A.2), A, A] p → Valid d X w → Valid d (WordNode.dualWord X) w' →
      (NVal.tensor (NVal.idOn [(A.1, !A.2), A, A]) (NVal.cupOf X)).f (p ++ (w ++ w')) [u, b, c] =
        (if p = [u, b, c] then 1 else 0) * (if w' = w.reverse then 1 else 0) := by
    intro p w w' vp vw vw'
    have lw := valid_length vw
    rw [show [u, b, c] = [u, b, c] ++ ([] : List ℕ) from rfl, idL_f _ _ (valid_length vp) rfl]
    simp [NVal.cupOf, List.take_left' lw, List.drop_left' lw]
  rw [sumOver_congr d _ fun p vp => sumOver_congr d _ fun w vw => sumOver_congr d _ fun w' vw' => by
    rw [mid p w w' vp vw vw', top p w w' vp vw vw']]
  have vr : Valid d X x'.reverse := by
    have := valid_dualWord_reverse vx'
    rwa [dualWord_dualWord_x] at this
  have inner : ∀ p, Valid d [(A.1, !A.2), A, A] p → (sumOver d X fun w => sumOver d (WordNode.dualWord X) fun w' =>
      (if x' = w' then 1 else 0) * (sumOver d [(A.1, !A.2), A, A] fun h => chi.f (x ++ h) (p ++ w) * B.f m h) *
        ((if p = [u, b, c] then 1 else 0) * (if w' = w.reverse then 1 else 0))) =
      (if [u, b, c] = p then 1 else 0) * sumOver d [(A.1, !A.2), A, A] fun h =>
        chi.f (x ++ h) (p ++ x'.reverse) * B.f m h := by
    intro p vp
    have e : ∀ w, Valid d X w → (sumOver d (WordNode.dualWord X) fun w' =>
        (if x' = w' then 1 else 0) * (sumOver d [(A.1, !A.2), A, A] fun h => chi.f (x ++ h) (p ++ w) * B.f m h) *
          ((if p = [u, b, c] then 1 else 0) * (if w' = w.reverse then 1 else 0))) =
        (if x'.reverse = w then 1 else 0) * ((if [u, b, c] = p then 1 else 0) *
          sumOver d [(A.1, !A.2), A, A] fun h => chi.f (x ++ h) (p ++ w) * B.f m h) := by
      intro w vw
      rw [sumOver_congr d _ fun w' _ => mul_assoc _ _ _, sumOver_delta_l d _ x' vx']
      have : (x' = w.reverse) ↔ (x'.reverse = w) := by
        constructor
        · rintro rfl; simp
        · rintro rfl; simp
      by_cases h1 : x'.reverse = w
      · have h1' : x' = w.reverse := this.mpr h1
        by_cases h2 : p = [u, b, c]
        · subst h2; simp [h1']
        · simp [h1', h2, Ne.symm h2]
      · have h1' : ¬ x' = w.reverse := fun e => h1 (this.mp e)
        simp [h1, h1']
    rw [sumOver_congr d X e, sumOver_delta_l d X x'.reverse vr]
  rw [sumOver_congr d _ inner, sumOver_delta_l d [(A.1, !A.2), A, A] [u, b, c]
    (List.Forall₂.cons hu (List.Forall₂.cons hb (List.Forall₂.cons hc List.Forall₂.nil)))]

/-- A sum over the indices of a string commutes with a finite sum. -/
theorem sumOver_fin_comm (W : Word) {n : ℕ} (f : List ℕ → Fin n → ℂ) :
    (sumOver d W fun l => ∑ i, f l i) = ∑ i, sumOver d W fun l => f l i := by
  induction W generalizing f with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver_cons_letter]
      rw [Finset.sum_congr rfl fun (j : Fin (d a.1)) _ => ih (fun l i => f ((j : ℕ) :: l) i), Finset.sum_comm]

/-- The indices of the dual of a string are the reversed indices of the string. -/
theorem sumOver_dual_rev (X : Word) (g : List ℕ → ℂ) :
    sumOver d (WordNode.dualWord X) g = sumOver d X fun w => g w.reverse := by
  have e1 : (sumOver d X fun w => g w.reverse) = sumOver d X fun w => sumOver d (WordNode.dualWord X) fun y =>
      (if y = w.reverse then 1 else 0) * g y := by
    refine sumOver_congr d X fun w vw => ?_
    rw [sumOver_reverse_delta d X w vw]
  rw [e1, sumOver_comm]
  refine sumOver_congr d _ fun y vy => ?_
  have vr : Valid d X y.reverse := by
    have := valid_dualWord_reverse vy
    rwa [dualWord_dualWord_x] at this
  have e2 : ∀ w, (if y = w.reverse then (1 : ℂ) else 0) * g y = (if y.reverse = w then 1 else 0) * g y := by
    intro w
    have : (y = w.reverse) ↔ (y.reverse = w) := by
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    by_cases h : y.reverse = w
    · simp [h, this.mpr h]
    · have h' : ¬ y = w.reverse := fun e => h (this.mp e)
      simp [h, h']
  rw [sumOver_congr d X fun w _ => e2 w, sumOver_delta_l d X y.reverse vr]

/-- **A string crossing the branch of a subtree** (Section 14.10, Lemma 14.43, 'Trees'): the wrap (C2) by the string
`X` of the bent loop map of the subtree, `X` crossing the loop, the branch (`R`) and the dual colour (`Dv`), is the bent
loop map of the subtree with the crossing: the cup of `X` beside the branch, the branch passing `X` from its left, the
subtree, and the loop passing the string `X (Ys) X^∨` of the tree from its right (`CL`). The crossings are given by
their entries: `R` through the crossing `Q1` of the colour with `X^∨` from the right, `Dv` through the crossing `Q2`
with `X`, and `CL` as `Q1`, then the crossings `CLc` of the subtree, then `Q2`. -/
theorem crossBent_eqOn (A : Letter) (X Yc : Word) (R Dv tmc CLc CL : NVal) (Q1 Q2 : List ℕ → List ℕ → ℂ)
    (hRs : R.src = A :: X) (hRt : R.tgt = X ++ [A])
    (hRf : ∀ y z v x, Valid d X y → Valid d X z → v < d A.1 → x < d A.1 →
      R.f (y ++ [v]) ([x] ++ z) = Q1 ([v] ++ z.reverse) (y.reverse ++ [x]))
    (hDs : Dv.src = (A.1, !A.2) :: X) (hDt : Dv.tgt = X ++ [(A.1, !A.2)])
    (hDf : ∀ y z v x, Valid d X y → Valid d X z → v < d A.1 → x < d A.1 →
      Dv.f (y ++ [v]) ([x] ++ z) = Q2 (x :: y) (z ++ [v]))
    (hts : tmc.src = [A]) (htt : tmc.tgt = Yc) (hCcs : CLc.src = Yc ++ [A]) (hCct : CLc.tgt = A :: Yc)
    (hCs : CL.src = (X ++ (Yc ++ WordNode.dualWord X)) ++ [A])
    (hCt : CL.tgt = A :: (X ++ (Yc ++ WordNode.dualWord X)))
    (hCf : ∀ x m x' zx zm zx' u c, Valid d X x → Valid d Yc m → Valid d (WordNode.dualWord X) x' → Valid d X zx →
      Valid d Yc zm → Valid d (WordNode.dualWord X) zx' → u < d A.1 → c < d A.1 →
      CL.f (u :: (x ++ (m ++ x'))) ((zx ++ (zm ++ zx')) ++ [c]) =
        ∑ k2 : Fin (d A.1), ∑ k1 : Fin (d A.1),
          Q2 (u :: x) (zx ++ [(k2 : ℕ)]) * CLc.f ((k2 : ℕ) :: m) (zm ++ [(k1 : ℕ)]) * Q1 ((k1 : ℕ) :: x') (zx' ++ [c])) :
    NVal.EqOn d
      (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2), A, A]) (NVal.cupOf X))
        (NVal.comp d (NVal.tensor (chiV d A R Dv) (NVal.idOn (WordNode.dualWord X)))
          (NVal.tensor (NVal.idOn X) (NVal.tensor
            (bentV d (A.1, !A.2) A (NVal.comp d (NVal.tensor tmc (NVal.idOn [A])) CLc) Yc)
            (NVal.idOn (WordNode.dualWord X))))))
      (bentV d (A.1, !A.2) A (NVal.comp d (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf X))
          (NVal.comp d (NVal.tensor R (NVal.idOn (WordNode.dualWord X)))
            (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn (WordNode.dualWord X)))))) (NVal.idOn [A])) CL)
        (X ++ (Yc ++ WordNode.dualWord X))) := by
  have hAd : WordNode.dualWord [A] = [(A.1, !A.2)] := rfl
  have chs : (chiV d A R Dv).src = [(A.1, !A.2), A, A] ++ X := by simp [chiV, NVal.comp, NVal.tensor, NVal.idOn, hRs]
  have cht : (chiV d A R Dv).tgt = X ++ [(A.1, !A.2), A, A] := by
    simp [chiV, NVal.comp, NVal.tensor, NVal.idOn, hDt]
  have bLs : (NVal.comp d (NVal.tensor tmc (NVal.idOn [A])) CLc).src = [A, A] := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, hts]
  have bLt : (NVal.comp d (NVal.tensor tmc (NVal.idOn [A])) CLc).tgt = A :: Yc := by simp [NVal.comp, hCct]
  have tms : (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf X))
          (NVal.comp d (NVal.tensor R (NVal.idOn (WordNode.dualWord X)))
            (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn (WordNode.dualWord X)))))).src = [A] := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]
  have tmt : (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf X))
          (NVal.comp d (NVal.tensor R (NVal.idOn (WordNode.dualWord X)))
            (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn (WordNode.dualWord X)))))).tgt =
        X ++ (Yc ++ WordNode.dualWord X) := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, htt]
  have Ls : (NVal.comp d (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf X))
          (NVal.comp d (NVal.tensor R (NVal.idOn (WordNode.dualWord X)))
            (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn (WordNode.dualWord X)))))) (NVal.idOn [A])) CL).src
        = [A, A] := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]
  have Lt : (NVal.comp d (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf X))
          (NVal.comp d (NVal.tensor R (NVal.idOn (WordNode.dualWord X)))
            (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn (WordNode.dualWord X)))))) (NVal.idOn [A])) CL).tgt
        = A :: (X ++ (Yc ++ WordNode.dualWord X)) := by
    simp [NVal.comp, hCt]
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, bentV, NVal.cupOf],
    by simp [NVal.comp, NVal.tensor, NVal.idOn, bentV, NVal.capOf, hCct], fun o i ho hi => ?_⟩
  have ho' : Valid d (X ++ (Yc ++ WordNode.dualWord X)) o := by
    simpa [NVal.comp, NVal.tensor, NVal.idOn, bentV, NVal.capOf, hCct] using ho
  have hi' : Valid d [(A.1, !A.2), A, A] i := by
    simpa [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf] using hi
  obtain ⟨x, mx, rfl, vx, vmx⟩ := valid_split d ho'
  obtain ⟨m, x', rfl, vm, vx'⟩ := valid_split d vmx
  obtain ⟨u, r1, hu, h1, rfl⟩ := List.forall₂_cons_left_iff.mp hi'
  obtain ⟨b, r2, hb, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h1
  obtain ⟨c, r3, hc, h3, rfl⟩ := List.forall₂_cons_left_iff.mp h2
  obtain rfl := List.forall₂_nil_left_iff.mp h3
  have vxr : Valid d X x'.reverse := by
    have := valid_dualWord_reverse vx'
    rwa [dualWord_dualWord_x] at this
  -- the left side
  rw [wrapV_f d A X Yc _ _ chs cht (by simp [bentV, NVal.comp, NVal.tensor, NVal.idOn, hts])
    (by simp [bentV, NVal.comp, NVal.tensor, NVal.capOf, NVal.idOn]) vx vm vx' hu hb hc]
  simp only [sumOver]
  have LHS : ∀ (u' b' c' : Fin (d A.1)),
      (chiV d A R Dv).f (x ++ [(u' : ℕ), (b' : ℕ), (c' : ℕ)]) ([u, b, c] ++ x'.reverse) *
        (bentV d (A.1, !A.2) A (NVal.comp d (tmc.tensor (NVal.idOn [A])) CLc) Yc).f m [(u' : ℕ), (b' : ℕ), (c' : ℕ)] =
      sumOver d X fun w1 => sumOver d X fun w2 => sumOver d Yc fun zm =>
        Q2 (u :: x) (w2 ++ [(u' : ℕ)]) * Q1 ([(b' : ℕ)] ++ w1.reverse) (w2.reverse ++ [b]) *
          Q1 ([(c' : ℕ)] ++ x') (w1.reverse ++ [c]) * (CLc.f ((u' : ℕ) :: m) (zm ++ [(c' : ℕ)]) * tmc.f zm [(b' : ℕ)]) := by
    intro u' b' c'
    rw [chiV_f d A X R Dv hRs hRt hDs hDt vx vxr hu hb b'.isLt c'.isLt,
      bentV_f (A.1, !A.2) A hAd _ Yc bLs bLt vm u'.isLt, loopV_f d A tmc CLc hts (by rw [hCcs, htt]) _ c'.isLt, htt]
    rw [← sumOver_mul_right]
    refine sumOver_congr d X fun w1 vw1 => ?_
    rw [← sumOver_mul_right]
    refine sumOver_congr d X fun w2 vw2 => ?_
    rw [hDf x w2 u' u vx vw2 u'.isLt hu, hRf w2 w1 b' b vw2 vw1 b'.isLt hb, hRf w1 x'.reverse c' c vw1 vxr c'.isLt hc,
      List.reverse_reverse, ← sumOver_mul_left]
  rw [Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => LHS u' b' c']
  -- the right side
  rw [bentV_f (A.1, !A.2) A hAd _ _ Ls Lt ho' hu, loopV_f d A _ CL tms (by rw [hCs, tmt]) _ hc, tmt, sumOver_app]
  simp only [sumOver_app d Yc (WordNode.dualWord X)]
  have RHS : ∀ zx zm zx', Valid d X zx → Valid d Yc zm → Valid d (WordNode.dualWord X) zx' →
      CL.f (u :: (x ++ (m ++ x'))) (zx ++ (zm ++ zx') ++ [c]) *
        (NVal.comp d ((NVal.idOn [A]).tensor (NVal.cupOf X))
          (NVal.comp d (R.tensor (NVal.idOn (WordNode.dualWord X)))
            ((NVal.idOn X).tensor (tmc.tensor (NVal.idOn (WordNode.dualWord X)))))).f (zx ++ (zm ++ zx')) [b] =
      ∑ a : Fin (d A.1), ∑ k2 : Fin (d A.1), ∑ k1 : Fin (d A.1),
        Q2 (u :: x) (zx ++ [(k2 : ℕ)]) * Q1 ([(a : ℕ)] ++ zx') (zx.reverse ++ [b]) * Q1 ((k1 : ℕ) :: x') (zx' ++ [c]) *
          (CLc.f ((k2 : ℕ) :: m) (zm ++ [(k1 : ℕ)]) * tmc.f zm [(a : ℕ)]) := by
    intro zx zm zx' vzx vzm vzx'
    have vzr : Valid d X zx'.reverse := by
      have := valid_dualWord_reverse vzx'
      rwa [dualWord_dualWord_x] at this
    rw [hCf x m x' zx zm zx' u c vx vm vx' vzx vzm vzx' hu hc,
      stripShape_f' d X (WordNode.dualWord X) rfl A R tmc (by rw [hRs]; rfl) hRt hts vzx (by rw [htt]; exact vzm)
        vzx' hb, sumOver_one_letter]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k1 _ => ?_
    rw [hRf zx zx'.reverse a b vzx vzr a.isLt hb, List.reverse_reverse]
    ring
  rw [sumOver_congr d X fun zx vzx => sumOver_congr d Yc fun zm vzm => sumOver_congr d _ fun zx' vzx' =>
    RHS zx zm zx' vzx vzm vzx']
  simp only [sumOver_dual_rev d X, sumOver_fin_comm d]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
  symm
  rw [sumOver_congr d X fun zx _ => sumOver_comm d Yc X _, sumOver_comm d X X]
  exact sumOver_congr d X fun w1 _ => sumOver_congr d X fun w2 _ => sumOver_congr d Yc fun zm _ => by
    simp only [List.singleton_append] <;> ring

end Bent

section Cross

variable {P : PlusData} (Cat : PlusCatalogue P) (d : ℕ → ℕ)

theorem idPortsV_f (Ys : List Word) {o i : List ℕ} (vo : Valid d Ys.flatten o) (vi : Valid d Ys.flatten i) :
    (idPortsV Ys).f o i = if o = i then 1 else 0 :=
  (idPortsV_eqOn (d := d) Ys).2.2 o i (by rw [idPortsV_tgt]; exact vo) (by rw [idPortsV_src]; exact vi)

/-- **One more crossing from the right**: the colour passes the last string `q` first, then the others. -/
theorem crossLeftRevV_cons_f (s c : Bool) (q : Word) (L : List Word) {O oq u uq : List ℕ} {a b : ℕ}
    (vO : Valid d L.reverse.flatten O) (vu : Valid d L.reverse.flatten u) (voq : Valid d q oq) (vuq : Valid d q uq) :
    (Cat.crossLeftRevV d s c (q :: L)).f ([a] ++ (O ++ oq)) ((u ++ uq) ++ [b]) =
      ∑ k : Fin (d (Cat.colourLetter s c).1), (Cat.crossLeft1V s c q).f ([(k : ℕ)] ++ oq) (uq ++ [b]) *
        (Cat.crossLeftRevV d s c L).f ([a] ++ O) (u ++ [(k : ℕ)]) := by
  have lu := valid_length vu
  have lO := valid_length vO
  have luq := valid_length vuq
  rw [PlusCatalogue.crossLeftRevV, comp_f_mid d (by
    simp [NVal.tensor, NVal.idOn, idPortsV_tgt, crossLeftRevV_src, PlusCatalogue.crossLeft1V, PlusCatalogue.passV,
      tableVal])]
  rw [show (NVal.tensor (idPortsV L.reverse) (Cat.crossLeft1V s c q)).tgt =
      L.reverse.flatten ++ (Cat.colourLetter s c :: q) by
    simp [NVal.tensor, idPortsV_tgt, PlusCatalogue.crossLeft1V, PlusCatalogue.passV, tableVal], sumOver_app]
  have e : ∀ g, Valid d L.reverse.flatten g → (sumOver d (Cat.colourLetter s c :: q) fun h =>
      (NVal.tensor (Cat.crossLeftRevV d s c L) (NVal.idOn q)).f ([a] ++ (O ++ oq)) (g ++ h) *
        (NVal.tensor (idPortsV L.reverse) (Cat.crossLeft1V s c q)).f (g ++ h) ((u ++ uq) ++ [b])) =
      (if u = g then 1 else 0) * ∑ k : Fin (d (Cat.colourLetter s c).1),
        (Cat.crossLeft1V s c q).f ([(k : ℕ)] ++ oq) (uq ++ [b]) *
          (Cat.crossLeftRevV d s c L).f ([a] ++ O) (g ++ [(k : ℕ)]) := by
    intro g vg
    have lg := valid_length vg
    rw [sumOver_cons_letter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e2 : ∀ h, Valid d q h → (NVal.tensor (Cat.crossLeftRevV d s c L) (NVal.idOn q)).f ([a] ++ (O ++ oq))
        (g ++ ((k : ℕ) :: h)) * (NVal.tensor (idPortsV L.reverse) (Cat.crossLeft1V s c q)).f (g ++ ((k : ℕ) :: h))
          ((u ++ uq) ++ [b]) =
        (if oq = h then 1 else 0) * ((if u = g then 1 else 0) *
          ((Cat.crossLeft1V s c q).f ([(k : ℕ)] ++ oq) (uq ++ [b]) *
            (Cat.crossLeftRevV d s c L).f ([a] ++ O) (g ++ [(k : ℕ)]))) := by
      intro h vh
      have e3 : g ++ ((k : ℕ) :: h) = (g ++ [(k : ℕ)]) ++ h := by simp
      have e4 : [a] ++ (O ++ oq) = ([a] ++ O) ++ oq := by simp
      rw [e3, e4, idR_f _ q (by rw [crossLeftRevV_tgt]; simp [lO]) (by rw [crossLeftRevV_src]; simp [lg])]
      rw [← e3]
      simp only [NVal.tensor_f, idPortsV_tgt, idPortsV_src]
      rw [List.take_left' lg, List.drop_left' lg, List.append_assoc, List.take_left' lu, List.drop_left' lu,
        idPortsV_f d L.reverse vg vu]
      by_cases h1 : oq = h
      · subst h1
        by_cases h2 : u = g
        · subst h2; simp [eq_comm]; ring
        · simp [h2, Ne.symm h2]
      · simp [h1]
    rw [sumOver_congr d q e2, sumOver_delta_l d q oq voq]
  rw [sumOver_congr d _ e, sumOver_delta_l d _ u vu]

/-- **The crossings from the right with two lists of strings**: the colour passes the strings of the second list
(given last first) and then those of the first. -/
theorem crossLeftRevV_append_f (s c : Bool) (l1 : List Word) :
    ∀ (l2 : List Word) {O1 O2 u1 u2 : List ℕ} {a b : ℕ}, Valid d l1.reverse.flatten O1 →
      Valid d l1.reverse.flatten u1 → Valid d l2.reverse.flatten O2 → Valid d l2.reverse.flatten u2 →
      b < d (Cat.colourLetter s c).1 →
      (Cat.crossLeftRevV d s c (l2 ++ l1)).f ([a] ++ (O1 ++ O2)) ((u1 ++ u2) ++ [b]) =
        ∑ k : Fin (d (Cat.colourLetter s c).1), (Cat.crossLeftRevV d s c l1).f ([a] ++ O1) (u1 ++ [(k : ℕ)]) *
          (Cat.crossLeftRevV d s c l2).f ([(k : ℕ)] ++ O2) (u2 ++ [b])
  | [], O1, O2, u1, u2, a, b, vO1, vu1, vO2, vu2, hb => by
      obtain rfl := List.forall₂_nil_left_iff.mp vO2
      obtain rfl := List.forall₂_nil_left_iff.mp vu2
      simp only [List.nil_append, List.append_nil, PlusCatalogue.crossLeftRevV, NVal.idOn]
      rw [Finset.sum_eq_single ⟨b, hb⟩ (fun k _ hk => by
        have : ¬ (k : ℕ) = b := fun e => hk (Fin.ext e)
        simp [this]) (by simp)]
      simp
  | q :: rest, O1, O2, u1, u2, a, b, vO1, vu1, vO2, vu2, hb => by
      simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at vO2 vu2
      obtain ⟨O2', oq, rfl, vO2', voq⟩ := valid_split d vO2
      obtain ⟨u2', uq, rfl, vu2', vuq⟩ := valid_split d vu2
      have vO12 : Valid d (rest ++ l1).reverse.flatten (O1 ++ O2') := by
        simp only [List.reverse_append, List.flatten_append]; exact valid_append_iff.mpr ⟨_, _, rfl, vO1, vO2'⟩
      have vu12 : Valid d (rest ++ l1).reverse.flatten (u1 ++ u2') := by
        simp only [List.reverse_append, List.flatten_append]; exact valid_append_iff.mpr ⟨_, _, rfl, vu1, vu2'⟩
      rw [List.cons_append, show O1 ++ (O2' ++ oq) = (O1 ++ O2') ++ oq by simp,
        show u1 ++ (u2' ++ uq) = (u1 ++ u2') ++ uq by simp,
        crossLeftRevV_cons_f Cat d s c q (rest ++ l1) vO12 vu12 voq vuq]
      simp only [crossLeftRevV_append_f s c l1 rest vO1 vu1 vO2' vu2' (Fin.isLt _), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [crossLeftRevV_cons_f Cat d s c q rest vO2' vu2' voq vuq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- **The crossings from the right with the strings of two lists of ports**, the second list first. -/
theorem crossLeftV_append_f (s c : Bool) (P1 P2 : List Word) {O1 O2 u1 u2 : List ℕ} {a b : ℕ}
    (vO1 : Valid d P1.flatten O1) (vu1 : Valid d P1.flatten u1) (vO2 : Valid d P2.flatten O2)
    (vu2 : Valid d P2.flatten u2) (hb : b < d (Cat.colourLetter s c).1) :
    (Cat.crossLeftV d s c (P1 ++ P2)).f ([a] ++ (O1 ++ O2)) ((u1 ++ u2) ++ [b]) =
      ∑ k : Fin (d (Cat.colourLetter s c).1), (Cat.crossLeftV d s c P1).f ([a] ++ O1) (u1 ++ [(k : ℕ)]) *
        (Cat.crossLeftV d s c P2).f ([(k : ℕ)] ++ O2) (u2 ++ [b]) := by
  unfold PlusCatalogue.crossLeftV
  rw [List.reverse_append]
  exact crossLeftRevV_append_f Cat d s c P1.reverse P2.reverse (by simpa using vO1) (by simpa using vu1)
    (by simpa using vO2) (by simpa using vu2) hb

/-- **The crossing from the right with one string** is the crossing coupon. -/
theorem crossLeftV_single_f (s c : Bool) (Y : Word) {o u : List ℕ} {a b : ℕ} (vo : Valid d Y o) (vu : Valid d Y u)
    (ha : a < d (Cat.colourLetter s c).1) :
    (Cat.crossLeftV d s c [Y]).f ([a] ++ o) (u ++ [b]) = (Cat.passV s c Y).f ([a] ++ o) (u ++ [b]) := by
  unfold PlusCatalogue.crossLeftV
  have := crossLeftRevV_cons_f Cat d s c Y [] (O := []) (u := []) (a := a) (b := b) List.Forall₂.nil List.Forall₂.nil
    vo vu
  simp only [List.nil_append] at this
  rw [List.reverse_singleton, this]
  simp only [PlusCatalogue.crossLeftRevV, NVal.idOn, PlusCatalogue.crossLeft1V]
  rw [Finset.sum_eq_single ⟨a, ha⟩ (fun k _ hk => by
    have : ¬ a = (k : ℕ) := fun e => hk (Fin.ext e.symm)
    simp [this]) (by simp)]
  simp

end Cross

end SymPlGH.Paper.Section14Composite

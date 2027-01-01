module

public import SymPlGH.Paper.Section14RecordPlusValueOps

/-!
# The transport of a bank wire bent at its current legs (Section 14.10, 'The expansion of the closed diagram')

The inverse map `β` of a string `Y` past a bank wire of the dual current `N^∨` goes from `N^∨ Y` to `Y M^∨`, `N` the
current `M` transported past `Y`. It is the transport `T : Y M → N Y` with its two current legs bent: the cup of
`M` on the right, the transport beside the identities of `N^∨` and `M^∨`, the pairing of `N` on the left
(`currentBendV`). Its entry at the input `i₀ :: u` and the output `v ++ [j]` is the entry of `T` at the input `u ++ [j]` and
the output `i₀ :: v` (`currentBendV_f`, `currentBendV_eqOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable (d : ℕ → ℕ)

/-- **The transport `T : Y M → N Y` with its current legs bent**, `N^∨ Y → Y M^∨`. -/
def currentBendV (T : NVal) (Y : Word) (N M : ℕ) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [(M, false)])))
    (NVal.comp d (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor T (NVal.idOn [(M, true)])))
      (NVal.tensor (NVal.capOf [(N, false)]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(M, true)]))))

theorem dualWord_one_letter (a : Letter) : WordNode.dualWord [a] = [(a.1, !a.2)] := rfl

theorem currentBendV_src (T : NVal) (Y : Word) (N M : ℕ) : (currentBendV d T Y N M).src = [(N, true)] ++ Y := by
  simp [currentBendV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]

theorem currentBendV_tgt (T : NVal) (Y : Word) (N M : ℕ) : (currentBendV d T Y N M).tgt = Y ++ [(M, true)] := by
  simp [currentBendV, NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf]

/-- The first factor of the bent transport: the identities of `N^∨` and `Y` beside the cup of `M`. -/
theorem currentBendV_first_f (Y : Word) (N M : ℕ) {i₀ : ℕ} {u b : List ℕ} (lu : u.length = Y.length)
    (lb : b.length = Y.length) (a c e : ℕ) :
    (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [(M, false)]))).f
        ([a] ++ (b ++ ([c] ++ [e]))) (i₀ :: u) =
      (if a = i₀ then 1 else 0) * ((if b = u then 1 else 0) * (if e = c then 1 else 0)) := by
  simp [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, dualWord_one_letter, List.take_append,
    List.drop_append, lb, lu]
  split_ifs <;> simp_all

/-- The last factor of the bent transport: the pairing of `N` beside the identities of `Y` and `M^∨`. -/
theorem currentBendV_last_f (Y : Word) (N M : ℕ) {v b : List ℕ} (lv : v.length = Y.length)
    (lb : b.length = Y.length) (j a n e : ℕ) :
    (NVal.tensor (NVal.capOf [(N, false)]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(M, true)]))).f
        (v ++ [j]) ([a] ++ (([n] ++ b) ++ [e])) =
      (if n = a then 1 else 0) * ((if v = b then 1 else 0) * (if j = e then 1 else 0)) := by
  simp [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, dualWord_one_letter, List.take_append,
    List.drop_append, lb, lv]

/-- The middle factor of the bent transport: the transport beside the identities of `N^∨` and `M^∨`. -/
theorem currentBendV_mid_f (Y : Word) (N M : ℕ) (Tf : List ℕ → List ℕ → ℂ) {b b' : List ℕ}
    (lb : b.length = Y.length) (lb' : b'.length = Y.length) (a c e a' n e' : ℕ) :
    (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor ⟨Y ++ [(M, false)], (N, false) :: Y, Tf⟩
        (NVal.idOn [(M, true)]))).f ([a'] ++ (([n] ++ b') ++ [e'])) ([a] ++ (b ++ ([c] ++ [e]))) =
      (if a' = a then 1 else 0) * (Tf (n :: b') (b ++ [c]) * (if e' = e then 1 else 0)) := by
  simp [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, dualWord_one_letter, List.take_append,
    List.drop_append, lb, lb']
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  simp

theorem sumOver_one (x : Letter) (f : List ℕ → ℂ) : sumOver d [x] f = ∑ a : Fin (d x.1), f [a.val] := rfl

theorem valid_one' {x : Letter} {y : List ℕ} (h : Valid d [x] y) : ∃ y₀, y = [y₀] ∧ y₀ < d x.1 := by
  cases h with
  | cons h₁ h₂ => cases h₂; exact ⟨_, rfl, h₁⟩

theorem sum_fin_delta {n k : ℕ} (hk : k < n) (g : ℕ → ℂ) :
    ∑ a : Fin n, (if a.val = k then (1 : ℂ) else 0) * g a.val = g k := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro a _ ha
    have : a.val ≠ k := fun h => ha (Fin.ext h)
    simp [this]
  · simp

/-- The second and third factors of the bent transport: the pairing of `N` after the transport. -/
theorem currentBendV_tail_f (Y : Word) (N M : ℕ) (Tf : List ℕ → List ℕ → ℂ) {v b : List ℕ} (hv : Valid d Y v)
    (lb : b.length = Y.length) {j a : ℕ} (hj : j < d M) (ha : a < d N) (c e : ℕ) :
    (NVal.comp d (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor ⟨Y ++ [(M, false)], (N, false) :: Y, Tf⟩
        (NVal.idOn [(M, true)])))
      (NVal.tensor (NVal.capOf [(N, false)]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(M, true)])))).f
        (v ++ [j]) ([a] ++ (b ++ ([c] ++ [e]))) =
      (if j = e then 1 else 0) * Tf (a :: v) (b ++ [c]) := by
  have lv := valid_length hv
  have e2 : (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor ⟨Y ++ [(M, false)], (N, false) :: Y, Tf⟩
        (NVal.idOn [(M, true)]))).tgt =
      (NVal.tensor (NVal.capOf [(N, false)]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(M, true)]))).src := by
    simp [NVal.tensor, NVal.idOn, NVal.capOf, dualWord_one_letter]
  have w2 : (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor ⟨Y ++ [(M, false)], (N, false) :: Y, Tf⟩
        (NVal.idOn [(M, true)]))).tgt = [(N, true)] ++ (([(N, false)] ++ Y) ++ [(M, true)]) := by
    simp [NVal.tensor, NVal.idOn]
  rw [NVal.comp_f_plus d e2, w2]
  simp only [sumOver_app, sumOver_one]
  calc _ = ∑ a' : Fin (d N), ∑ n' : Fin (d N), sumOver d Y (fun b' => ∑ e' : Fin (d M),
        ((if n'.val = a'.val then 1 else 0) * ((if v = b' then 1 else 0) * (if j = e'.val then 1 else 0))) *
          ((if a'.val = a then 1 else 0) * (Tf (n'.val :: b') (b ++ [c]) * (if e'.val = e then 1 else 0)))) := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun n' _ => sumOver_congr d Y fun b' hb' =>
          Finset.sum_congr rfl fun e' _ => ?_
        rw [currentBendV_last_f Y N M lv (valid_length hb'), currentBendV_mid_f Y N M Tf lb (valid_length hb')]
    _ = ∑ a' : Fin (d N), ∑ n' : Fin (d N), sumOver d Y (fun b' => (if v = b' then 1 else 0) *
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
    _ = ∑ a' : Fin (d N), ∑ n' : Fin (d N), (if n'.val = a'.val then 1 else 0) * (if a'.val = a then 1 else 0) *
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
theorem currentBendV_f (T : NVal) (Y : Word) (N M : ℕ) (hs : T.src = Y ++ [(M, false)]) (ht : T.tgt = (N, false) :: Y)
    {i₀ j : ℕ} {u v : List ℕ} (hi₀ : i₀ < d N) (hj : j < d M) (hu : Valid d Y u) (hv : Valid d Y v) :
    (currentBendV d T Y N M).f (v ++ [j]) (i₀ :: u) = T.f (i₀ :: v) (u ++ [j]) := by
  obtain ⟨Ts, Tt, Tf⟩ := T
  dsimp only at hs ht
  subst hs ht
  have lu := valid_length hu
  have e1 : (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [(M, false)]))).tgt =
      (NVal.comp d (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor ⟨Y ++ [(M, false)], (N, false) :: Y, Tf⟩
        (NVal.idOn [(M, true)])))
        (NVal.tensor (NVal.capOf [(N, false)]) (NVal.tensor (NVal.idOn Y) (NVal.idOn [(M, true)])))).src := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, dualWord_one_letter]
  have w1 : (NVal.tensor (NVal.idOn [(N, true)]) (NVal.tensor (NVal.idOn Y) (NVal.cupOf [(M, false)]))).tgt =
      [(N, true)] ++ (Y ++ ([(M, false)] ++ [(M, true)])) := by
    simp [NVal.tensor, NVal.idOn, NVal.cupOf, dualWord_one_letter]
  unfold currentBendV
  rw [NVal.comp_f_plus d e1, w1]
  simp only [sumOver_app, sumOver_one]
  calc _ = ∑ a : Fin (d N), sumOver d Y (fun b => ∑ c : Fin (d M), ∑ e : Fin (d M),
        ((if j = e.val then 1 else 0) * Tf (a.val :: v) (b ++ [c.val])) *
          ((if a.val = i₀ then 1 else 0) * ((if b = u then 1 else 0) * (if e.val = c.val then 1 else 0)))) := by
        refine Finset.sum_congr rfl fun a _ => sumOver_congr d Y fun b hb => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun e _ => ?_
        rw [currentBendV_tail_f d Y N M Tf hv (valid_length hb) hj a.isLt, currentBendV_first_f Y N M lu (valid_length hb)]
    _ = ∑ a : Fin (d N), sumOver d Y (fun b => (if u = b then 1 else 0) *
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
    _ = ∑ a : Fin (d N), (if a.val = i₀ then 1 else 0) * Tf (a.val :: v) (u ++ [j]) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sumOver_delta_l d Y u hu (fun b => (if a.val = i₀ then 1 else 0) * Tf (a.val :: v) (b ++ [j]))
    _ = _ := sum_fin_delta hi₀ (fun a => Tf (a :: v) (u ++ [j]))

/-- **The bent transport on the indices of its strings**: the entry at the input `i` and the output `o` is the entry of
`T` at the input `i.drop 1 ++ o.drop Y.length` and the output `i.take 1 ++ o.take Y.length`. -/
theorem currentBendV_eqOn (T : NVal) (Y : Word) (N M : ℕ) (hs : T.src = Y ++ [(M, false)]) (ht : T.tgt = (N, false) :: Y) :
    NVal.EqOn d (currentBendV d T Y N M) ⟨[(N, true)] ++ Y, Y ++ [(M, true)], fun o i =>
      T.f (i.take 1 ++ o.take Y.length) (i.drop 1 ++ o.drop Y.length)⟩ := by
  refine ⟨currentBendV_src d T Y N M, currentBendV_tgt d T Y N M, fun o i ho hi => ?_⟩
  rw [currentBendV_tgt] at ho
  rw [currentBendV_src] at hi
  obtain ⟨v, jj, rfl, hv, hjj⟩ := valid_split d ho
  obtain ⟨ii, u, rfl, hii, hu⟩ := valid_split d hi
  obtain ⟨j, rfl, hj⟩ := valid_one' d hjj
  obtain ⟨i₀, rfl, hi₀⟩ := valid_one' d hii
  have lv := valid_length hv
  show _ = T.f (([i₀] ++ u).take 1 ++ (v ++ [j]).take Y.length) (([i₀] ++ u).drop 1 ++ (v ++ [j]).drop Y.length)
  rw [List.take_left' lv, List.drop_left' lv]
  exact currentBendV_f d T Y N M hs ht hi₀ hj hu hv

end SymPlGH.Paper.Section14Record

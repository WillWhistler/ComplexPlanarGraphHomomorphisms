module

public import SymPlGH.Paper.Section14RecordPlusValueRot

/-!
# The transport past a concatenation (Section 14.10, 'The expansion of the closed diagram')

A transport of a current `M` past a string `Y`, `Y M → N Y`, is a value on `Y ++ [(M, false)]` and `(N, false) :: Y`.
When its entries are the contraction, over the current `R` carried past `Z`, of the entries of the transports past `X`
and past `Z` (the fold of the letter transports, `transFold_append`), the transport past `X Z` is the transport past
`Z` beside the identity of `X`, followed by the transport past `X` beside the identity of `Z`
(`transNV_append_eqOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable (d : ℕ → ℕ)

/-- **The transport past `X Z` is the composite of the transports past `Z` and past `X`**, when its entries are the
contraction of theirs over the current between them. -/
theorem transNV_append_eqOn (X Z : Word) (M R N : ℕ) (FXZ FX FZ : List ℕ → List ℕ → ℂ)
    (hF : ∀ (n : ℕ) (oX oZ iX iZ : List ℕ) (m : ℕ), n < d N → Valid d X oX → Valid d Z oZ → Valid d X iX → Valid d Z iZ →
      FXZ (n :: (oX ++ oZ)) (iX ++ iZ ++ [m]) =
        ∑ r : Fin (d R), FX (n :: oX) (iX ++ [r.val]) * FZ (r.val :: oZ) (iZ ++ [m])) :
    NVal.EqOn d ⟨(X ++ Z) ++ [(M, false)], (N, false) :: (X ++ Z), FXZ⟩
      (NVal.comp d (NVal.tensor (NVal.idOn X) ⟨Z ++ [(M, false)], (R, false) :: Z, FZ⟩)
        (NVal.tensor ⟨X ++ [(R, false)], (N, false) :: X, FX⟩ (NVal.idOn Z))) := by
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn], by simp [NVal.comp, NVal.tensor, NVal.idOn],
    fun o i ho hi => ?_⟩
  change Valid d ((N, false) :: (X ++ Z)) o at ho
  change Valid d ((X ++ Z) ++ [(M, false)]) i at hi
  obtain ⟨o0, o', rfl, h0, ho'⟩ := valid_split d (A := [(N, false)]) (B := X ++ Z) ho
  obtain ⟨n, rfl⟩ : ∃ n, o0 = [n] := by
    have := valid_length h0
    match o0, this with
    | [n], _ => exact ⟨n, rfl⟩
  obtain ⟨oX, oZ, rfl, hoX, hoZ⟩ := valid_split d ho'
  obtain ⟨iXZ, im, rfl, hiXZ, him⟩ := valid_split d hi
  obtain ⟨iX, iZ, rfl, hiX, hiZ⟩ := valid_split d hiXZ
  obtain ⟨m, rfl⟩ : ∃ m, im = [m] := by
    have := valid_length him
    match im, this with
    | [m], _ => exact ⟨m, rfl⟩
  simp only [List.singleton_append]
  have lX := valid_length hoX
  have lZ := valid_length hoZ
  have liX := valid_length hiX
  have liZ := valid_length hiZ
  show FXZ (n :: (oX ++ oZ)) (iX ++ iZ ++ [m]) = (if X ++ (R, false) :: Z = (X ++ [(R, false)]) ++ Z then
    sumOver d (X ++ (R, false) :: Z) _ else 0)
  rw [ite_eq_left (by simp : X ++ (R, false) :: Z = X ++ [(R, false)] ++ Z)]
  rw [sumOver_app]
  have step : ∀ a, Valid d X a →
      sumOver d ((R, false) :: Z) (fun c =>
        (NVal.tensor ⟨X ++ [(R, false)], (N, false) :: X, FX⟩ (NVal.idOn Z)).f (n :: (oX ++ oZ)) (a ++ c) *
          (NVal.tensor (NVal.idOn X) ⟨Z ++ [(M, false)], (R, false) :: Z, FZ⟩).f (a ++ c) (iX ++ iZ ++ [m])) =
      (if iX = a then 1 else 0) *
        ∑ r : Fin (d R), FX (n :: oX) (a ++ [r.val]) * FZ (r.val :: oZ) (iZ ++ [m]) := by
    intro a ha
    have la := valid_length ha
    simp only [sumOver]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have inner : ∀ b, Valid d Z b →
        (NVal.tensor ⟨X ++ [(R, false)], (N, false) :: X, FX⟩ (NVal.idOn Z)).f (n :: (oX ++ oZ)) (a ++ r.val :: b) *
          (NVal.tensor (NVal.idOn X) ⟨Z ++ [(M, false)], (R, false) :: Z, FZ⟩).f (a ++ r.val :: b)
            (iX ++ iZ ++ [m]) =
        (if oZ = b then 1 else 0) *
          ((if iX = a then 1 else 0) * (FX (n :: oX) (a ++ [r.val]) * FZ (r.val :: oZ) (iZ ++ [m]))) := by
      intro b hb
      have lb := valid_length hb
      simp only [NVal.tensor, NVal.idOn, List.length_cons, List.length_append, List.length_nil, zero_add]
      have t1 : (n :: (oX ++ oZ)).take (X.length + 1) = n :: oX := by
        rw [List.take_succ_cons, ← lX, List.take_left]
      have t2 : (a ++ r.val :: b).take (X.length + 1) = a ++ [r.val] := by
        rw [← la, show a ++ r.val :: b = (a ++ [r.val]) ++ b by simp, List.take_left' (by simp)]
      have t3 : (n :: (oX ++ oZ)).drop (X.length + 1) = oZ := by
        rw [List.drop_succ_cons, ← lX, List.drop_left]
      have t4 : (a ++ r.val :: b).drop (X.length + 1) = b := by
        rw [← la, show a ++ r.val :: b = (a ++ [r.val]) ++ b by simp, List.drop_left' (by simp)]
      have t5 : (a ++ r.val :: b).take X.length = a := by rw [← la, List.take_left]
      have t6 : (iX ++ iZ ++ [m]).take X.length = iX := by
        rw [← liX, List.append_assoc, List.take_left]
      have t7 : (a ++ r.val :: b).drop X.length = r.val :: b := by rw [← la, List.drop_left]
      have t8 : (iX ++ iZ ++ [m]).drop X.length = iZ ++ [m] := by
        rw [← liX, List.append_assoc, List.drop_left]
      rw [t1, t2, t3, t4, t5, t6, t7, t8]
      by_cases e1 : oZ = b
      · subst e1
        by_cases e2 : iX = a
        · subst e2; simp
        · simp [e2, Ne.symm e2]
      · simp [e1]
    rw [sumOver_congr d Z inner, sumOver_delta_l d Z oZ hoZ]
  rw [sumOver_congr d X step, sumOver_delta_l d X iX hiX, hF n oX oZ iX iZ m (by cases h0 with | cons h _ => exact h) hoX hoZ hiX hiZ]

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshOpt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCompose

/-!
# The place of a port through the steps of the merged content (Theorem 14.10, `The diagram`)

A port `w` of the ports `W = L ++ w :: R` of a target keeps its letters through a step: for a list `T` with one entry
for each letter of `W` (the letters of the target, of the reading, or the pairs of the two), the port stands at a new
place `L' ++ w :: R'` of the ports after the step, and the entries of the letters of `w` are the same, read in the
list after the step (`rotO_place`, through a rotation; `closeO_place`, through a closing that does not close `w`;
`append_place_left`, `append_place_right`, through a juxtaposition).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem pLen_cons_place (w : ℕ × Bool) (R : List (ℕ × Bool)) : Cat.pLen ws (w :: R) = Cat.plen ws w + Cat.pLen ws R := by
  simp [PlusCatalogue.pLen]

theorem getElem?_rotate_place {α : Type} {l : List α} {n m : ℕ} (hm : m < l.length) :
    (l.rotate n)[m]? = l[(m + n) % l.length]? := by
  rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact hm), List.getElem_rotate,
    List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]

/-- **Through a rotation.** -/
theorem rotO_place {α : Type} {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} {W L R : List (ℕ × Bool)}
    {w : ℕ × Bool} {T : List α} (hf : RotFits o W) (hT : T.length = Cat.pLen ws W) (hW : W = L ++ w :: R) :
    ∃ L' R', rotOPorts o W = L' ++ w :: R' ∧ ∀ i < Cat.plen ws w,
      (T.rotate (Cat.rotOLen ws o))[Cat.pLen ws L' + i]? = T[Cat.pLen ws L + i]? := by
  cases o with
  | none => exact ⟨L, R, hW, fun i _ => by simp [PlusCatalogue.rotOLen]⟩
  | some YC =>
    obtain ⟨Y, C⟩ := YC
    have hYC := hf _ rfl
    simp only at hYC
    simp only [rotOPorts, PlusCatalogue.rotOLen]
    have htot : T.length = Cat.pLen ws Y + Cat.pLen ws C := by rw [hT, hYC, pLen_append]
    have hLw : Cat.pLen ws L + Cat.plen ws w ≤ T.length := by
      rw [hT, hW, pLen_append, pLen_cons_place]; omega
    rw [hYC] at hW
    rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hC⟩ | ⟨c', hY, hR⟩
    · -- the port lies in `C`
      refine ⟨a', R ++ Y, by rw [hC]; simp, fun i hi => ?_⟩
      have hLL : Cat.pLen ws L = Cat.pLen ws Y + Cat.pLen ws a' := by rw [hL, pLen_append]
      rw [getElem?_rotate_place (by omega)]
      congr 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · cases c' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hY hR
        subst hY
        refine ⟨[], R ++ Y, by rw [← hR]; simp, fun i hi => ?_⟩
        rw [getElem?_rotate_place (by simp [PlusCatalogue.pLen]; omega)]
        congr 1
        simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by simp [PlusCatalogue.pLen] at hLw; omega)]; omega
      | cons x c'' =>
        simp only [List.cons_append, List.cons.injEq] at hR
        obtain ⟨rfl, hR⟩ := hR
        refine ⟨C ++ L, c'', by rw [hY]; simp, fun i hi => ?_⟩
        have hYY : Cat.pLen ws Y = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws c'' := by
          rw [hY, pLen_append, pLen_cons_place]; omega
        rw [getElem?_rotate_place (by rw [pLen_append]; omega)]
        congr 1
        rw [pLen_append, htot, show Cat.pLen ws C + Cat.pLen ws L + i + Cat.pLen ws Y =
          Cat.pLen ws L + i + (Cat.pLen ws Y + Cat.pLen ws C) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]

/-- **Through a closing that does not close the port.** -/
theorem closeO_place {α : Type} {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}
    {W L R : List (ℕ × Bool)} {w : ℕ × Bool} {T : List α} (hf : CloseFits (Cat := Cat) (ws := ws) o W)
    (hT : T.length = Cat.pLen ws W) (hW : W = L ++ w :: R)
    (hn : ∀ t, o = some t → ∀ M, W = t.1 ++ M ++ t.2.2 → ¬ ∃ L' R', L = t.1 ++ L' ∧ M = L' ++ w :: R') :
    ∃ L' R', closeOPorts o W = L' ++ w :: R' ∧ ∀ i < Cat.plen ws w,
      (closeOTgt Cat ws o T)[Cat.pLen ws L' + i]? = T[Cat.pLen ws L + i]? := by
  cases o with
  | none => exact ⟨L, R, hW, fun i _ => rfl⟩
  | some t =>
    obtain ⟨A, y, B⟩ := t
    obtain ⟨M, hWM, hM⟩ := hf _ rfl
    simp only at hWM hM
    simp only [closeOPorts, closeOTgt]
    have hLw : Cat.pLen ws L + Cat.plen ws w ≤ T.length := by
      rw [hT, hW, pLen_append, pLen_cons_place]; omega
    have htot : T.length = Cat.pLen ws A + Cat.pLen ws M + Cat.pLen ws B := by
      rw [hT, hWM, pLen_append, pLen_append]
    rcases three_split (hWM.symm.trans hW) with ⟨a, hA⟩ | hmid | ⟨L'', hL, hB⟩
    · refine ⟨L, a ++ B, by rw [hA]; simp, fun i hi => ?_⟩
      have : Cat.pLen ws L + i < Cat.pLen ws A := by rw [hA, pLen_append, pLen_cons_place]; omega
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt this]
    · exact absurd hmid (hn _ rfl M hWM)
    · refine ⟨A ++ L'', R, by rw [hB, List.append_assoc], fun i hi => ?_⟩
      have hLL : Cat.pLen ws L = Cat.pLen ws A + Cat.pLen ws M + Cat.pLen ws L'' := by
        rw [hL, pLen_append, pLen_append]
      rw [pLen_append, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp only [List.length_take]
      rw [Nat.min_eq_left (by omega)]; omega

theorem append_place_left {α : Type} {W₁ W₂ L R : List (ℕ × Bool)} {w : ℕ × Bool} {T₁ T₂ : List α}
    (hT : T₁.length = Cat.pLen ws W₁) (hW : W₁ = L ++ w :: R) :
    W₁ ++ W₂ = L ++ w :: (R ++ W₂) ∧ ∀ i < Cat.plen ws w,
      (T₁ ++ T₂)[Cat.pLen ws L + i]? = T₁[Cat.pLen ws L + i]? := by
  refine ⟨by rw [hW]; simp, fun i hi => List.getElem?_append_left ?_⟩
  rw [hT, hW, pLen_append, pLen_cons_place]; omega

theorem append_place_right {α : Type} {W₁ W₂ L R : List (ℕ × Bool)} {w : ℕ × Bool} {T₁ T₂ : List α}
    (hT : T₁.length = Cat.pLen ws W₁) (hW : W₂ = L ++ w :: R) :
    W₁ ++ W₂ = (W₁ ++ L) ++ w :: R ∧ ∀ i < Cat.plen ws w,
      (T₁ ++ T₂)[Cat.pLen ws (W₁ ++ L) + i]? = T₂[Cat.pLen ws L + i]? := by
  refine ⟨by rw [hW]; simp, fun i hi => ?_⟩
  rw [pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hT, Nat.add_sub_cancel_left]

end SymPlGH.Paper.Section14Record

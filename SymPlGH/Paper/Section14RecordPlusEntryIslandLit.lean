module

public import SymPlGH.Paper.Section14RecordPlusEntryTokenUnitsProg
public import SymPlGH.Paper.Section14RecordPlusEntrySiteTemplates

/-!
# The island sites from the local tensors and the decoders (Section 14.10; Lemma 14.37)

The island sites with the bank start (`islandSitesB`) are computed from the local tensors of the expansion and the
decoders of the island core in the output form of the pass over the tokens (`UUnit`, coupons as numbers, the reads of
a decoder as one mark each): `islandSitesN` (`islandSitesB_eq_N`). The readouts are listed with the positions of their
first variables as the number of variables of the earlier local tensors (`readoutUnitsN_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH
open SymPlGH.Evaluation.Odd.Record (CouponSignature)

variable {d : ℕ}

/-! ## The sites on the output form -/

section Pure

variable (fcN : ℕ → Bool)

/-- The variables of a local tensor, one mark each. -/
def unitMarks (u : UUnit) : List Bool := u.2.1.filter id ++ [true] ++ u.2.2.filter id

/-- The forced labels of the variables of the local tensors. -/
def unitsForcedN (c₁ : Fin d) (U : List UUnit) : List (Option (Fin d)) :=
  U.flatMap fun u => (u.2.1.filter id).map (fun _ => none) ++ [if fcN u.1 then some c₁ else none] ++
    (u.2.2.filter id).map (fun _ => none)

/-- The position of the first variable of the local tensor `j`. -/
def unitOff (U : List UUnit) (j : ℕ) : ℕ := ((U.take j).flatMap unitMarks).length

/-- The listed readouts among the local tensors, with the positions of their first variables. -/
def readoutsN (U : List UUnit) : List (ℕ × UUnit) :=
  (U.mapIdx fun j u => (j, u)).flatMap fun p => if fcN p.2.1 then [] else [(unitOff U p.1, p.2)]

/-- The position of the variable of the output `o` of a listed readout at `off`, if the output carries one. -/
def outPosN (off : ℕ) (u : UUnit) (o : ℕ) : Option ℕ :=
  if u.2.2.getD o false then some (off + (u.2.1.filter id).length + 1 + ((u.2.2.take o).filter id).length) else none

/-- The sources of the variables of a decoder, read off a listed readout. -/
def decoderSrcN (ru : Option (ℕ × UUnit)) (marks : List Bool) : List (Option ℕ) :=
  match ru with
  | some (off, u) => some (off + (u.2.1.filter id).length) :: (marks.mapIdx fun o _ => o).map (outPosN off u)
  | none => none :: marks.map fun _ => none

/-- The bank start on the output form. -/
def bankSrcN : List UUnit → List (Option ℕ)
  | u :: _ =>
      if fcN u.1 then (u.2.1.mapIdx fun o b => (o, b)).flatMap fun p =>
        if p.2 then [some ((u.2.1.take p.1).filter id).length] else []
      else []
  | [] => []

/-- **The island sites on the output form.** -/
def islandSitesN (c₁ : Fin d) (U : List UUnit) (D : List (ℕ × List Bool)) :
    List (Option ℕ) × List (Option (Fin d)) :=
  (bankSrcN fcN U ++ (D.mapIdx fun j dm => (j, dm)).flatMap
      (fun p => decoderSrcN ((readoutsN fcN U)[p.1]?) p.2.2),
    unitsForcedN fcN c₁ U)

end Pure

/-! ## The sources lie among the forced labels -/

section Below

variable (fcN : ℕ → Bool)

theorem length_unitsForcedN (c₁ : Fin d) (U : List UUnit) :
    (unitsForcedN fcN c₁ U).length = (U.flatMap unitMarks).length := by
  simp [unitsForcedN, unitMarks, List.length_flatMap]

theorem filter_take_lt {l : List Bool} {o : ℕ} (h : l.getD o false = true) :
    ((l.take o).filter id).length < (l.filter id).length := by
  induction l generalizing o with
  | nil => simp at h
  | cons b l ih =>
      cases o with
      | zero => simp at h; simp [h]
      | succ o =>
          simp only [List.getD_cons_succ] at h
          have := ih h
          cases b <;> simp [List.filter_cons] <;> omega

theorem filter_take_le (l : List Bool) (o : ℕ) : ((l.take o).filter id).length ≤ (l.filter id).length := by
  induction l generalizing o with
  | nil => simp
  | cons b l ih =>
      cases o with
      | zero => simp
      | succ o => have := ih o; cases b <;> simp [List.filter_cons] <;> omega

theorem unitOff_add_le (U : List UUnit) (j : ℕ) (hj : j < U.length) :
    unitOff U j + (unitMarks U[j]).length ≤ (U.flatMap unitMarks).length := by
  unfold unitOff
  have h1 : (U.take (j + 1)).flatMap unitMarks = (U.take j).flatMap unitMarks ++ unitMarks U[j] := by
    rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some, List.flatMap_append]
    simp
  have h2 : ((U.take (j + 1)).flatMap unitMarks).length ≤ (U.flatMap unitMarks).length := by
    have := congrArg (fun l => (l.flatMap unitMarks).length) (List.take_append_drop (j + 1) U)
    simp only [List.flatMap_append, List.length_append] at this
    omega
  rw [h1, List.length_append] at h2
  exact h2

theorem mem_readoutsN {U : List UUnit} {off : ℕ} {u : UUnit} (h : (off, u) ∈ readoutsN fcN U) :
    off + (unitMarks u).length ≤ (U.flatMap unitMarks).length := by
  unfold readoutsN at h
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
  split_ifs at hq with hf
  · cases hq
  · simp only [List.mem_singleton, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact unitOff_add_le U j (by simpa using hj)

theorem srcBelow_islandSitesN (c₁ : Fin d) (U : List UUnit) (D : List (ℕ × List Bool)) :
    SrcBelow (islandSitesN fcN c₁ U D) := by
  intro o ho i hi
  simp only [islandSitesN, length_unitsForcedN] at ho ⊢
  rcases List.mem_append.mp ho with hb | hd
  · cases U with
    | nil => simp [bankSrcN] at hb
    | cons u U =>
        simp only [bankSrcN] at hb
        split_ifs at hb
        · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hb
          obtain ⟨o', ho', rfl⟩ := List.mem_mapIdx.mp hp
          split_ifs at hq with hb'
          · simp only [List.mem_singleton] at hq
            subst hq
            cases hi
            have := filter_take_le u.2.1 o'
            simp [List.flatMap_cons, unitMarks]
            omega
          · cases hq
        · cases hb
  · obtain ⟨p, -, hq⟩ := List.mem_flatMap.mp hd
    unfold decoderSrcN at hq
    split at hq
    · rename_i off u hr
      have hm := mem_readoutsN fcN (List.mem_of_getElem? hr)
      simp only [unitMarks, List.length_append, List.length_singleton] at hm
      rcases List.mem_cons.mp hq with rfl | hq
      · cases hi; omega
      · obtain ⟨o', -, rfl⟩ := List.mem_map.mp hq
        unfold outPosN at hi
        split_ifs at hi with hg
        · cases hi
          have := filter_take_lt hg
          omega
        · cases hi
    · rcases List.mem_cons.mp hq with rfl | hq
      · cases hi
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
        cases hi

end Below

/-! ## Agreement with the island sites -/

section Agree

variable {n : ℕ} {S : CouponSignature n} (fc : Fin S.coupons → Bool) (fcN : ℕ → Bool)
  (hfc : ∀ k : Fin S.coupons, fcN k.val = fc k)

/-- A local tensor in the output form. -/
abbrev WrapUnit.toN (u : WrapUnit S) : UUnit := (u.1.val, u.2)

theorem count_true_eq (l : List Bool) : l.count true = (l.filter id).length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [List.filter_cons, ih]

theorem nVars_eq_marks (u : WrapUnit S) : u.nVars = (unitMarks u.toN).length := by
  simp [WrapUnit.nVars, unitMarks, count_true_eq]
  omega

include hfc in
theorem unitsForced_eq_N (c₁ : Fin d) (U : List (WrapUnit S)) :
    unitsForced fc c₁ U = unitsForcedN fcN c₁ (U.map WrapUnit.toN) := by
  unfold unitsForced unitsForcedN
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro u _
  simp [hfc, count_true_eq, List.map_const']

theorem unitOff_cons (u : UUnit) (U : List UUnit) (j : ℕ) :
    unitOff (u :: U) (j + 1) = (unitMarks u).length + unitOff U j := by
  simp [unitOff, List.take_succ_cons]

theorem mapIdx_pair_cons' {α : Type} (a : α) (l : List α) :
    (a :: l).mapIdx (fun k x => (k, x)) = (0, a) :: (l.mapIdx fun k x => (k, x)).map fun p => (p.1 + 1, p.2) := by
  rw [List.mapIdx_cons]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp

theorem readoutsN_cons (u : UUnit) (U : List UUnit) :
    readoutsN fcN (u :: U) = (if fcN u.1 then [] else [(0, u)]) ++
      (readoutsN fcN U).map fun p => ((unitMarks u).length + p.1, p.2) := by
  unfold readoutsN
  rw [mapIdx_pair_cons', List.flatMap_cons, List.flatMap_map, List.map_flatMap]
  congr 1
  all_goals try (simp [unitOff]; done)
  apply List.flatMap_congr
  intro p _
  by_cases h : fcN p.2.1 <;> simp [h, unitOff_cons]

include hfc in
theorem readoutUnits_eq_N : ∀ (U : List (WrapUnit S)) (off : ℕ),
    (readoutUnits fc off U).map (fun p => (p.1, p.2.toN)) =
      (readoutsN fcN (U.map WrapUnit.toN)).map fun p => (off + p.1, p.2)
  | [], _ => by simp [readoutUnits, readoutsN]
  | u :: U, off => by
      rw [readoutUnits, List.map_cons, readoutsN_cons, List.map_append, List.map_append,
        readoutUnits_eq_N U (off + u.nVars), List.map_map, nVars_eq_marks]
      congr 1
      · by_cases h : fc u.1 <;> simp [h, hfc]
      · apply List.map_congr_left
        intro p _
        simp [Nat.add_assoc]

theorem outPos_eq_N (off : ℕ) (u : WrapUnit S) (o : ℕ) : outPos off u o = outPosN off u.toN o := by
  simp [outPos, outPosN, count_true_eq]

theorem mapIdx_replicate_fst (m : ℕ) : ((List.replicate m false).mapIdx fun o _ => o) = List.range m := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp

theorem decoderSrc_eq_N (ru : Option (ℕ × WrapUnit S)) (m : ℕ) :
    decoderSrc ru m = decoderSrcN (ru.map fun p => (p.1, p.2.toN)) (List.replicate m false) := by
  cases ru with
  | none => simp [decoderSrc, decoderSrcN, List.map_replicate]
  | some p =>
      obtain ⟨off, u⟩ := p
      simp only [decoderSrc, decoderSrcN, Option.map_some, mapIdx_replicate_fst, count_true_eq]
      congr 1
      apply List.map_congr_left
      intro o _
      exact outPos_eq_N off u o

theorem mapIdx_pair_eq_range (l : List Bool) :
    (l.mapIdx fun o b => (o, b)) = (List.range l.length).map fun o => (o, l.getD o false) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h₁ : j < l.length)]

theorem filter_map_eq_flatMap {α β : Type} (q : α → Bool) (g : α → β) :
    ∀ L : List α, (L.filter q).map g = L.flatMap fun o => if q o then [g o] else []
  | [] => rfl
  | a :: L => by
      by_cases h : q a <;> simp [List.filter_cons, h, filter_map_eq_flatMap q g L]

include hfc in
theorem bankSrc_eq_N (U : List (WrapUnit S)) : bankSrc fc U = bankSrcN fcN (U.map WrapUnit.toN) := by
  cases U with
  | nil => rfl
  | cons u U =>
      simp only [bankSrc, bankSrcN, List.map_cons, hfc]
      split_ifs
      · rw [mapIdx_pair_eq_range, List.flatMap_map, filter_map_eq_flatMap]
        apply List.flatMap_congr
        intro o _
        by_cases h : u.2.1.getD o false = true <;> simp [h, count_true_eq]
      · rfl

include hfc in
/-- **The island sites with the bank start are the island sites on the output form.** -/
theorem islandSitesB_eq_N (c₁ : Fin d) (c c' : CExpr S) :
    islandSitesB fc c₁ c c' = islandSitesN fcN c₁ (unitsOf c)
      ((decoderUnits c').map fun p => (p.1.val, List.replicate p.2 false)) := by
  have hR := readoutUnits_eq_N fc fcN hfc (wrapUnits c) 0
  simp only [Nat.zero_add, List.map_id'] at hR
  unfold islandSitesB islandSites islandSitesN
  simp only [Prod.mk.injEq]
  refine ⟨?_, unitsForced_eq_N fc fcN hfc c₁ _⟩
  rw [bankSrc_eq_N fc fcN hfc]
  congr 1
  have hz : (decoderUnits c').zipIdx = ((decoderUnits c').mapIdx fun j x => (j, x)).map Prod.swap := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp
  have hm : (((decoderUnits c').map fun p => (p.1.val, List.replicate p.2 false)).mapIdx fun j x => (j, x)) =
      ((decoderUnits c').mapIdx fun j x => (j, x)).map fun p => (p.1, (p.2.1.val, List.replicate p.2.2 false)) := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp
  rw [hz, hm, List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [decoderSrc_eq_N]
  congr 1
  rw [show unitsOf c = (wrapUnits c).map WrapUnit.toN from rfl, ← hR, List.getElem?_map]

include hfc in
/-- **The literal stream of the island sites** of a detached tree, from its local tensors and the decoders of its
island core. -/
theorem streamOf_islandLit (c₁ : Fin d) (c c' : CExpr S) :
    StreamOf (islandSitesB fc c₁ c c')
      (siteLit (islandSitesN fcN c₁ (unitsOf c) ((decoderUnits c').map fun p => (p.1.val, List.replicate p.2 false)))) := by
  rw [islandSitesB_eq_N fc fcN hfc]
  exact streamOf_lit (srcBelow_islandSitesN fcN c₁ _ _)

end Agree

end SymPlGH.Paper.Section14Record

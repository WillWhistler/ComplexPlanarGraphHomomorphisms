module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTensorRuns

/-!
# The runs of a content built by rotations, closings and juxtapositions

The letter of the content that a letter of its rotation goes back to (`PlusCatalogue.rotBack`) is a letter of the
content (`rotBack_letter`): zone by zone, a letter of a bend or of an identity of the rotation goes to a position of
the target of the content (`rotPos_lt`). In the same way the letter of `x` that a letter of its closing goes back to
(`PlusCatalogue.closeBack`) is a letter of `x` (`closeBack_letter`).

`RunRep` carries the runs of an expression back to old letters; it passes through rotations, closings and
juxtapositions, so that the runs of a content written from old contents by these steps are the runs of the old
contents joined at the closed pairs (`RunRep.linked_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Offset

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem mem_fst_shiftLB (l : List ((ℕ × ℕ) × Bool)) (a o : ℕ) (u : ℕ × ℕ) :
    shiftL o u ∈ (l.map (shiftLB (a + o))).map Prod.fst ↔ u ∈ (l.map (shiftLB a)).map Prod.fst := by
  simp only [List.map_map, List.mem_map, Function.comp_def, shiftLB, shiftL]
  constructor
  · rintro ⟨w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
    simp only at h1 h2
    exact Prod.ext (by simp only; omega) h2
  · rintro ⟨w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
    simp only at h1 h2
    exact Prod.ext (by simp only; omega) h2

/-- **A letter of an expression read from the leaf `o`** is a letter read from `0`, moved by `o`. -/
theorem letterAt_offset (c : CExpr S) (o : ℕ) (u : ℕ × ℕ) :
    LetterAt ws c o (shiftL o u) ↔ LetterAt ws c 0 u := by
  unfold LetterAt
  rw [leavesFrom_offset c o]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    simp only [shiftL] at h1
    refine ⟨e0, he0, by omega, ?_⟩
    simp only at h2
    rw [runSrc_offset _ e0.2 (e0.1 + o), runTgt_offset _ e0.2 (e0.1 + o), mem_fst_shiftLB, mem_fst_shiftLB] at h2
    rw [runSrc_offset _ e0.2 e0.1, runTgt_offset _ e0.2 e0.1]
    exact h2
  · rintro ⟨e0, he0, h1, h2⟩
    refine ⟨(e0.1 + o, e0.2), List.mem_map.mpr ⟨e0, he0, rfl⟩, by simp [shiftL, h1], ?_⟩
    simp only
    rw [runSrc_offset _ e0.2 (e0.1 + o), runTgt_offset _ e0.2 (e0.1 + o), mem_fst_shiftLB, mem_fst_shiftLB]
    rw [runSrc_offset _ e0.2 e0.1, runTgt_offset _ e0.2 e0.1] at h2
    exact h2

end Offset

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

section Rot

variable {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)}

/-- **A letter of the rotation outside the content goes to a position of the target of the content.** -/
theorem rotPos_lt {u : ℕ × ℕ} (hu : LetterAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u)
    (hout : ¬ (Cat.rotD ws Y ≤ u.1 ∧ u.1 < Cat.rotE2 ws x Y)) :
    Cat.rotPos ws x Y C u < Cat.pLen ws Y + Cat.pLen ws C := by
  have hlcu := lcu_le_rotD Cat ws (Y := Y)
  have h12 := rotD_le_E2 Cat ws (x := x) (Y := Y)
  have h2L := rotE2_le_EL Cat ws (x := x) (Y := Y)
  have hL3 := rotEL_lt_E3 Cat ws (x := x) (Y := Y)
  unfold PlusCatalogue.rotE at hu
  rcases letterAt_comp.mp hu with h | h
  · have hr := letterAt_range h
    obtain ⟨k, u', hk, hl⟩ := cupPorts_cover Cat ws _ 0 u h
    have hk' := (List.getElem?_eq_some_iff.mp hk).1
    rw [length_tgtL_cupPorts, pLen_dualPorts] at hk'
    rw [rotPos_cu Cat ws (u := u) (by omega), cupCls_linked Cat ws _ 0 hl, cupCls_tgt Cat ws _ 0 k u' hk,
      pLen_dualPorts]
    omega
  rw [Nat.zero_add] at h
  rcases letterAt_comp.mp h with h | h
  · rcases letterAt_tensor.mp h with h | h
    · have hm' := (passPiece_idPorts Cat ws _ _).letters u h
      obtain ⟨t, ht, hx⟩ := List.getElem_of_mem hm'
      have hget : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts Y))
          (leafCount (Cat.cupPorts ws (dualPorts Y))))[t]? = some u := by rw [← hx]; exact List.getElem?_eq_getElem ht
      have hr := tgtL_idPorts_range Cat ws _ _ hm'
      rw [length_tgtL_idPorts', pLen_dualPorts] at ht
      rw [rotPos_i1 Cat ws (u := u) hr.1 hr.2, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hget]
      omega
    rcases letterAt_tensor.mp h with h | h
    · have hr := letterAt_range h
      change Cat.rotD ws Y ≤ u.1 ∧ u.1 < Cat.rotD ws Y + leafCount x at hr
      exact absurd ⟨hr.1, hr.2⟩ hout
    · have hm' := (passPiece_idPorts Cat ws _ _).letters u h
      change u ∈ tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y) at hm'
      obtain ⟨t, ht, hx⟩ := List.getElem_of_mem hm'
      have hget : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws Y) (Cat.rotE2 ws x Y))[t]? = some u := by
        rw [← hx]; exact List.getElem?_eq_getElem ht
      have hr := tgtL_idPorts_range Cat ws _ _ hm'
      rw [length_tgtL_idPorts'] at ht
      rw [rotPos_i2 Cat ws (u := u) hr.1 hr.2, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hget]
      omega
  · have eL : leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Y))
        (CExpr.tensor x (Cat.idPorts ws Y))) = Cat.rotEL ws x Y := by
      simp only [leafCount, PlusCatalogue.rotEL, PlusCatalogue.rotE2, PlusCatalogue.rotD]; omega
    rw [eL] at h
    rcases letterAt_tensor.mp h with h | h
    · obtain ⟨k, u', hk, hl⟩ := capPorts_cover Cat ws _ _ u h
      have hr := letterAt_range h
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      rw [length_srcLs_capPorts] at hk'
      rw [rotPos_ca Cat ws (u := u) hr.1 hr.2, capCls_linked Cat ws _ _ hl, capCls_src Cat ws _ _ k u' hk]
      omega
    · have hm' := (passPiece_idPorts Cat ws _ _).letters u h
      change u ∈ tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y) at hm'
      obtain ⟨t, ht, hx⟩ := List.getElem_of_mem hm'
      have hget : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y))[t]? = some u := by
        rw [← hx]; exact List.getElem?_eq_getElem ht
      have hr := tgtL_idPorts_range Cat ws _ _ hm'
      rw [length_tgtL_idPorts', pLen_append] at ht
      rw [rotPos_i3 Cat ws (u := u) hr.1, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hget]
      exact Nat.mod_lt _ (by omega)

/-- **The letter of the content that a letter of its rotation goes back to is a letter of the content.** -/
theorem rotBack_letter (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) {u : ℕ × ℕ}
    (hu : LetterAt (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 u) :
    LetterAt (Cat.plusProgram ws) x 0 (Cat.rotBack ws x Y C u) := by
  by_cases hin : Cat.rotD ws Y ≤ u.1 ∧ u.1 < Cat.rotE2 ws x Y
  · rw [rotBack_in Cat ws hin.1 hin.2]
    refine (letterAt_offset _ x (Cat.rotD ws Y) _).mp ?_
    rw [shiftL_sub hin.1]
    have hlcu := lcu_le_rotD Cat ws (Y := Y)
    have h2L := rotE2_le_EL Cat ws (x := x) (Y := Y)
    unfold PlusCatalogue.rotE at hu
    rcases letterAt_comp.mp hu with h | h
    · have := letterAt_range h; omega
    rw [Nat.zero_add] at h
    rcases letterAt_comp.mp h with h | h
    · rcases letterAt_tensor.mp h with h | h
      · have := letterAt_range h
        change _ ≤ u.1 ∧ u.1 < Cat.rotD ws Y at this
        omega
      rcases letterAt_tensor.mp h with h | h
      · exact h
      · have := letterAt_range h
        change Cat.rotE2 ws x Y ≤ u.1 ∧ _ at this
        omega
    · have := letterAt_range h
      have eL : leafCount (Cat.cupPorts ws (dualPorts Y)) + leafCount (CExpr.tensor (Cat.idPorts ws (dualPorts Y))
          (CExpr.tensor x (Cat.idPorts ws Y))) = Cat.rotEL ws x Y := by
        simp only [leafCount, PlusCatalogue.rotEL, PlusCatalogue.rotE2, PlusCatalogue.rotD]; omega
      omega
  · rw [rotBack_out Cat ws hin]
    exact tgtL_letter (by rw [hm]; exact rotPos_lt Cat ws hu hin)

end Rot

section Close

variable {x : CExpr P.R.signature} {A : List (ℕ × Bool)} {y : ℕ × Bool} {B : List (ℕ × Bool)}

/-- **The letter of `x` that a letter of its closing goes back to is a letter of `x`.** -/
theorem closeBack_letter
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws B) {u : ℕ × ℕ}
    (hu : LetterAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u) :
    LetterAt (Cat.plusProgram ws) x 0 (Cat.closeBack ws x A y B u) := by
  have hlA := length_tgtL_idPorts' Cat ws A (leafCount x)
  have hlB := length_tgtL_idPorts' Cat ws B (leafCount x + leafCount (Cat.idPorts ws A) + 1)
  unfold PlusCatalogue.closeBack
  split
  · next hlt =>
    rcases letterAt_comp.mp hu with h | h
    · exact h
    · have := letterAt_range h; omega
  · next hlt =>
    refine tgtL_letter ?_
    rw [hm]
    rcases letterAt_comp.mp hu with h | h
    · exact absurd (letterAt_range h).2 (by simp only [Nat.zero_add]; omega)
    rw [Nat.zero_add, capStepM_eq, letterAt_tensor, letterAt_tensor] at h
    rcases h with h | h | h
    · have hmem := (passPiece_idPorts Cat ws A (leafCount x)).letters u h
      have hr := tgtL_idPorts_range Cat ws A (leafCount x) hmem
      have hi := List.idxOf_lt_length_iff.mpr hmem
      unfold PlusCatalogue.closePos
      rw [ite_t (by omega)]
      omega
    · obtain ⟨h1, h2⟩ := mem_lts (letterAt_cap' Cat ws (by simpa [PlusCatalogue.capPorts] using h))
      have e : Cat.plen ws y = (portWordAt (Cat.plusProgram ws) y).length := rfl
      unfold PlusCatalogue.closePos
      rw [ite_f (by omega), ite_t (by omega)]
      omega
    · have h' : LetterAt (Cat.plusProgram ws) (Cat.idPorts ws B)
          (leafCount x + leafCount (Cat.idPorts ws A) + 1) u := by
        have e : leafCount (Cat.capPorts ws [y]) = 1 := rfl
        rw [← e]; simpa [Nat.add_assoc] using h
      have hmem := (passPiece_idPorts Cat ws B _).letters u h'
      have hr := tgtL_idPorts_range Cat ws B _ hmem
      have hi := List.idxOf_lt_length_iff.mpr hmem
      unfold PlusCatalogue.closePos
      rw [ite_f (by omega), ite_f (by omega)]
      omega

end Close

/-! ## Runs carried back to old letters

`RunRep c R Dom L β`: the letters of `c` go by `β` to points of `L`; two points on one run of `c` go to points
joined by the classes of `R` (supported on `Dom`); and back, there is a map `δ` taking each step of `R` into one run
of `c`, and each letter of `c` lies on the run of `δ` of its image. Then two letters of `c` lie on one run exactly
when their images are `R`-equivalent (`RunRep.linked_iff`). The property passes through a rotation (`RunRep.rotE`),
a closing (`RunRep.close`, with the closed pairs added) and a juxtaposition (`RunRep.tensor`); every content is one,
with its own joins (`RunRep.base`). -/

theorem eqvGen_mono' {α : Type} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b) {a b : α}
    (hab : Relation.EqvGen r a b) : Relation.EqvGen s a b := by
  induction hab with
  | rel a b h' => exact Relation.EqvGen.rel _ _ (h a b h')
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The runs of `c` carried back to old letters** (see the head of the section). -/
structure RunRep (c : CExpr P.R.signature) (R : WPos → WPos → Prop) (Dom L : WPos → Prop) (β : ℕ × ℕ → WPos) :
    Prop where
  fwd : ∀ a b, LinkedAt (Cat.plusProgram ws) c 0 a b → Relation.EqvGen R (β a) (β b)
  back : ∃ δ : WPos → ℕ × ℕ, (∀ p q, R p q → LinkedAt (Cat.plusProgram ws) c 0 (δ p) (δ q)) ∧
    ∀ u, LetterAt (Cat.plusProgram ws) c 0 u → LinkedAt (Cat.plusProgram ws) c 0 u (δ (β u))
  dom : ∀ p q, R p q → Dom p ∧ Dom q
  letter : ∀ u, LetterAt (Cat.plusProgram ws) c 0 u → L (β u)
  sub : ∀ p, L p → Dom p

namespace RunRep

variable {Cat ws}

/-- **Two letters lie on one run exactly when their images are equivalent.** -/
theorem linked_iff {c : CExpr P.R.signature} {R : WPos → WPos → Prop} {Dom L : WPos → Prop} {β : ℕ × ℕ → WPos}
    (h : RunRep Cat ws c R Dom L β) {u v : ℕ × ℕ} (hu : LetterAt (Cat.plusProgram ws) c 0 u)
    (hv : LetterAt (Cat.plusProgram ws) c 0 v) :
    LinkedAt (Cat.plusProgram ws) c 0 u v ↔ Relation.EqvGen R (β u) (β v) := by
  refine ⟨h.fwd u v, fun hr => ?_⟩
  obtain ⟨δ, hR, hL⟩ := h.back
  have key : ∀ p q, Relation.EqvGen R p q → LinkedAt (Cat.plusProgram ws) c 0 (δ p) (δ q) := by
    intro p q hpq
    induction hpq with
    | rel a b h' => exact hR a b h'
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm'
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans' ih₂
  exact (hL u hu).trans' ((key _ _ hr).trans' (hL v hv).symm')

/-- **A content with its own joins**, at the face `f`. -/
theorem base (x : CExpr P.R.signature) (f : ℕ) :
    RunRep Cat ws x (fun a b => ∃ s t φ, a = .content f s ∧ b = .content f t ∧ RunJoins (Cat.plusProgram ws) x 0 s t φ)
      (fun p => ∃ z, p = .content f z) (fun p => ∃ z, p = .content f z ∧ LetterAt (Cat.plusProgram ws) x 0 z)
      (WPos.content f) where
  fwd a b hab := by
    induction hab with
    | rel a b h' => obtain ⟨φ, h'⟩ := h'; exact Relation.EqvGen.rel _ _ ⟨a, b, φ, rfl, rfl, h'⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  back := by
    refine ⟨fun p => match p with | .content _ z => z | .side _ _ _ => (0, 0), ?_, ?_⟩
    · rintro p q ⟨s, t, φ, rfl, rfl, h'⟩
      exact Relation.EqvGen.rel _ _ ⟨φ, h'⟩
    · intro u _; exact Relation.EqvGen.refl _
  dom := by rintro p q ⟨s, t, φ, rfl, rfl, -⟩; exact ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩
  letter u hu := ⟨u, rfl, hu⟩
  sub := by rintro p ⟨z, rfl, -⟩; exact ⟨z, rfl⟩

variable {x : CExpr P.R.signature} {R : WPos → WPos → Prop} {Dom L : WPos → Prop} {β : ℕ × ℕ → WPos}

/-- **Through a rotation**, the letters going back by `PlusCatalogue.rotBack`. -/
theorem rotE (h : RunRep Cat ws x R Dom L β) {Y C : List (ℕ × Bool)}
    (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) :
    RunRep Cat ws (Cat.rotE ws x Y C) R Dom L (β ∘ Cat.rotBack ws x Y C) where
  fwd a b hab := h.fwd _ _ (rotBack_linkedAt Cat ws hsrc hm hab)
  back := by
    obtain ⟨δ, hR, hL⟩ := h.back
    refine ⟨shiftL (Cat.rotD ws Y) ∘ δ, fun p q hpq => rotE_linked_of Cat ws (Y := Y) (C := C) (hR p q hpq), ?_⟩
    intro u hu
    exact (rotBack_linked Cat ws hsrc hm u hu).trans'
      (rotE_linked_of Cat ws (Y := Y) (C := C) (hL _ (rotBack_letter Cat ws hm hu)))
  dom := h.dom
  letter u hu := h.letter _ (rotBack_letter Cat ws hm hu)
  sub := h.sub

/-- The pairs of letters of the target of `x` closed by the pairing of `y` between `A` and `B`, carried by `β`. -/
def closeCut (Cat : PlusCatalogue P) (ws : WordProgram) (x : CExpr P.R.signature) (A : List (ℕ × Bool))
    (y : ℕ × Bool) (β : ℕ × ℕ → WPos) : List (WPos × WPos) :=
  (List.range (Cat.plen ws y)).map fun k =>
    (β ((tgtL (Cat.plusProgram ws) x 0).getD (Cat.pLen ws A + k) (0, 0)),
      β ((tgtL (Cat.plusProgram ws) x 0).getD (Cat.pLen ws A + 2 * Cat.plen ws y - 1 - k) (0, 0)))

/-- **Through a closing**, the letters going back by `PlusCatalogue.closeBack`, the closed pairs added. -/
theorem close (h : RunRep Cat ws x R Dom L β) {A : List (ℕ × Bool)} {y : ℕ × Bool} {B : List (ℕ × Bool)}
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws B) :
    RunRep Cat ws (.comp x (Cat.capStepM ws A y B)) (fun a b => R a b ∨ (a, b) ∈ closeCut Cat ws x A y β) Dom L
      (β ∘ Cat.closeBack ws x A y B) where
  fwd a b hab := by
    have h1 : Relation.EqvGen (Cat.CloseRel ws x A y) (Cat.closeBack ws x A y B a) (Cat.closeBack ws x A y B b) := by
      induction hab with
      | rel a b h' => exact close_join hm h'
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    clear hab
    suffices key : ∀ a' b', Relation.EqvGen (Cat.CloseRel ws x A y) a' b' →
        Relation.EqvGen (fun a b => R a b ∨ (a, b) ∈ closeCut Cat ws x A y β) (β a') (β b') from key _ _ h1
    intro a' b' h1
    induction h1 with
    | rel a b h' =>
      rcases h' with hj | ⟨k, hk, ha, hb⟩
      · exact eqvGen_mono' (fun _ _ r => Or.inl r) (h.fwd a b (Relation.EqvGen.rel _ _ hj))
      · refine Relation.EqvGen.rel _ _ (Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))
        simp only [List.getD_eq_getElem?_getD, ha, hb, Option.getD_some]
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  back := by
    obtain ⟨δ, hR, hL⟩ := h.back
    refine ⟨δ, ?_, ?_⟩
    · rintro p q (hpq | hpq)
      · exact (hR p q hpq).comp_left
      · obtain ⟨k, hk, he⟩ := List.mem_map.mp hpq
        rw [List.mem_range] at hk
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he.symm
        have i1 : Cat.pLen ws A + k < (tgtL (Cat.plusProgram ws) x 0).length := by omega
        have i2 : Cat.pLen ws A + 2 * Cat.plen ws y - 1 - k < (tgtL (Cat.plusProgram ws) x 0).length := by omega
        have l1 := (hL _ (tgtL_letter i1)).comp_left (g := Cat.capStepM ws A y B)
        have l2 := (hL _ (tgtL_letter i2)).comp_left (g := Cat.capStepM ws A y B)
        have l3 : LinkedAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0
            ((tgtL (Cat.plusProgram ws) x 0).getD (Cat.pLen ws A + k) (0, 0))
            ((tgtL (Cat.plusProgram ws) x 0).getD (Cat.pLen ws A + 2 * Cat.plen ws y - 1 - k) (0, 0)) :=
          close_rel (Relation.EqvGen.rel _ _ (Or.inr ⟨k, hk,
            by rw [List.getD_eq_getElem _ _ i1, List.getElem?_eq_getElem i1],
            by rw [List.getD_eq_getElem _ _ i2, List.getElem?_eq_getElem i2]⟩))
        exact l1.symm'.trans' (l3.trans' l2)
    · intro u hu
      exact (close_cover hu hm).trans' (hL _ (closeBack_letter Cat ws hm hu)).comp_left
  dom := by
    obtain ⟨δ, -, hL⟩ := h.back
    rintro p q (hpq | hpq)
    · exact h.dom p q hpq
    · obtain ⟨k, hk, he⟩ := List.mem_map.mp hpq
      rw [List.mem_range] at hk
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he.symm
      exact ⟨h.sub _ (h.letter _ (tgtL_letter (by omega))), h.sub _ (h.letter _ (tgtL_letter (by omega)))⟩
  letter u hu := h.letter _ (closeBack_letter Cat ws hm hu)
  sub := h.sub

/-- **Through a juxtaposition**, the letters of the second factor moved back by the leaves of the first, for
images on disjoint supports. -/
theorem tensor {x₁ x₂ : CExpr P.R.signature} {R₁ R₂ : WPos → WPos → Prop} {D₁ D₂ L₁ L₂ : WPos → Prop}
    {β₁ β₂ : ℕ × ℕ → WPos} (h₁ : RunRep Cat ws x₁ R₁ D₁ L₁ β₁) (h₂ : RunRep Cat ws x₂ R₂ D₂ L₂ β₂)
    (hdis : ∀ p, D₁ p → ¬ D₂ p) :
    RunRep Cat ws (.tensor x₁ x₂) (fun a b => R₁ a b ∨ R₂ a b) (fun p => D₁ p ∨ D₂ p) (fun p => L₁ p ∨ L₂ p)
      (fun u => if u.1 < leafCount x₁ then β₁ u else β₂ (unshiftL (leafCount x₁) u)) where
  fwd a b hab := by
    induction hab with
    | rel a b h' =>
      obtain ⟨φ, h'⟩ := h'
      simp only [RunJoins, Nat.zero_add] at h'
      rcases h' with h' | h'
      · obtain ⟨⟨-, ha⟩, ⟨-, hb⟩⟩ := joinsAt_range (ws := Cat.plusProgram ws) x₁ 0 ⟨φ, h'⟩
        simp only [Nat.zero_add] at ha hb
        rw [ite_t ha, ite_t hb]
        exact eqvGen_mono' (fun _ _ r => Or.inl r) (h₁.fwd a b (Relation.EqvGen.rel _ _ ⟨φ, h'⟩))
      · obtain ⟨⟨ha, -⟩, ⟨hb, -⟩⟩ := joinsAt_range (ws := Cat.plusProgram ws) x₂ _ ⟨φ, h'⟩
        rw [ite_f (by omega), ite_f (by omega)]
        exact eqvGen_mono' (fun _ _ r => Or.inr r)
          (h₂.fwd _ _ (linkedAt_unshift _ x₂ _ (Relation.EqvGen.rel _ _ ⟨φ, h'⟩)))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  back := by
    classical
    obtain ⟨δ₁, hR₁, hL₁⟩ := h₁.back
    obtain ⟨δ₂, hR₂, hL₂⟩ := h₂.back
    have lift₂ : ∀ a b, LinkedAt (Cat.plusProgram ws) x₂ 0 a b →
        LinkedAt (Cat.plusProgram ws) (.tensor x₁ x₂) 0 (shiftL (leafCount x₁) a) (shiftL (leafCount x₁) b) :=
      fun a b hab => LinkedAt.tensor_right (by rw [Nat.zero_add]; exact (linkedAt_offset _ x₂ _ a b).mpr hab)
    refine ⟨fun p => if D₁ p then δ₁ p else shiftL (leafCount x₁) (δ₂ p), ?_, ?_⟩
    · rintro p q (hpq | hpq)
      · obtain ⟨hp, hq⟩ := h₁.dom p q hpq
        simp only [ite_t hp, ite_t hq]
        exact (hR₁ p q hpq).tensor_left
      · obtain ⟨hp, hq⟩ := h₂.dom p q hpq
        simp only [ite_f (fun h => hdis p h hp), ite_f (fun h => hdis q h hq)]
        exact lift₂ _ _ (hR₂ p q hpq)
    · intro u hu
      rcases letterAt_tensor.mp hu with h | h
      · have hr := letterAt_range h
        simp only [Nat.zero_add] at hr
        have hD := h₁.sub _ (h₁.letter u h)
        simp only [ite_t hr.2, ite_t hD]
        exact (hL₁ u h).tensor_left
      · have hr := letterAt_range h
        simp only [Nat.zero_add] at hr
        have hu' : LetterAt (Cat.plusProgram ws) x₂ 0 (unshiftL (leafCount x₁) u) :=
          (letterAt_offset _ x₂ (leafCount x₁) _).mp (by
            rw [show unshiftL (leafCount x₁) u = (u.1 - leafCount x₁, u.2) from rfl, shiftL_sub hr.1]
            simpa using h)
        have hD := h₂.sub _ (h₂.letter _ hu')
        simp only [ite_f (show ¬ u.1 < leafCount x₁ by omega), ite_f (fun h => hdis _ h hD)]
        have := lift₂ _ _ (hL₂ _ hu')
        rwa [show unshiftL (leafCount x₁) u = (u.1 - leafCount x₁, u.2) from rfl, shiftL_sub hr.1] at this
  dom := by
    rintro p q (hpq | hpq)
    · exact ⟨.inl (h₁.dom p q hpq).1, .inl (h₁.dom p q hpq).2⟩
    · exact ⟨.inr (h₂.dom p q hpq).1, .inr (h₂.dom p q hpq).2⟩
  letter u hu := by
    rcases letterAt_tensor.mp hu with h | h
    · have hr := letterAt_range h
      simp only [Nat.zero_add] at hr
      simp only [ite_t hr.2]
      exact .inl (h₁.letter u h)
    · have hr := letterAt_range h
      simp only [Nat.zero_add] at hr
      simp only [ite_f (show ¬ u.1 < leafCount x₁ by omega)]
      refine .inr (h₂.letter _ ((letterAt_offset _ x₂ (leafCount x₁) _).mp ?_))
      rw [show unshiftL (leafCount x₁) u = (u.1 - leafCount x₁, u.2) from rfl, shiftL_sub hr.1]
      simpa using h
  sub := by
    rintro p (hp | hp)
    · exact .inl (h₁.sub p hp)
    · exact .inr (h₂.sub p hp)

end RunRep

/-! ## Lengths and sources -/

theorem runSrc_rotE (x : CExpr P.R.signature) (Y C : List (ℕ × Bool)) (o : ℕ) :
    runSrc (Cat.plusProgram ws) (Cat.rotE ws x Y C) o = [] := by
  simp only [PlusCatalogue.rotE, runSrc]
  exact runSrc_cupPorts Cat ws _ o

theorem length_tgtL_rotE (x : CExpr P.R.signature) (Y C : List (ℕ × Bool)) (o : ℕ) :
    (tgtL (Cat.plusProgram ws) (Cat.rotE ws x Y C) o).length = Cat.pLen ws C + Cat.pLen ws Y := by
  rw [tgtL_rotE, length_tgtL_idPorts', pLen_append]

theorem runSrc_close (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    runSrc (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) o = runSrc (Cat.plusProgram ws) x o := rfl

theorem length_tgtL_close (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (o : ℕ) : (tgtL (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) o).length = Cat.pLen ws A + Cat.pLen ws B := by
  rw [tgtL_comp, length_tgtL, PlusCatalogue.runTgt_capStepM, List.length_append, ← length_tgtL, ← length_tgtL,
    length_tgtL_idPorts', length_tgtL_idPorts']

theorem length_tgtL_tensor (f g : CExpr P.R.signature) (o : ℕ) :
    (tgtL (Cat.plusProgram ws) (.tensor f g) o).length =
      (tgtL (Cat.plusProgram ws) f 0).length + (tgtL (Cat.plusProgram ws) g 0).length := by
  rw [tgtL_tensor, List.length_append, tgtL_offset Cat ws f, tgtL_offset Cat ws g, List.length_map, List.length_map]

theorem runSrc_tensor (f g : CExpr P.R.signature) (o : ℕ) :
    runSrc (Cat.plusProgram ws) (.tensor f g) o =
      runSrc (Cat.plusProgram ws) f o ++ runSrc (Cat.plusProgram ws) g (o + leafCount f) := rfl

end SymPlGH.Paper.Section14Record

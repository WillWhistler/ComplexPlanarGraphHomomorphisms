module

public import SymPlGH.Decision.Even.Exist.MoreIds2
public import SymPlGH.Decision.Even.Exist.MoreIds3

/-!
# The identities of Theorem 42.1 from the laws of the table

Theorem 42.1 (tests 2–3) read in the converse direction: at matrices of the augmented shape with
its literals and well-formed roles, the laws of the table read from the roles (`RoleLaws`: the magic arrays and the
mate law of both strands, `H` Hadamard with its crossing, the cube of every letter, the natural coupons, the own and
opposite squares of the decoders) make every identity of the roles hold (`roleIds_of_laws`), the converse of
`roleLaws_of`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} {R : EvenRoles}

/-- The magic laws of one passage slot of a letter, from the magic arrays of the strand. -/
theorem magicAt_of_blocks {sh : Bool} (hm : MagicBlocks R.dim (List.range R.letters.length) lay.P (passR s lay A R sh))
    {x : Letter} (hx : x.1 < R.letters.length) :
    MagicAt lay.P (R.dim x.1) (passBlock ((evenAug s lay).mat A (R.slot sh x)) lay.P (R.dim x.1)) :=
  ⟨fun j i hj hi a b ha hb => hm.idempotent x (List.mem_range.2 hx) j i hj hi a b ha hb,
   fun j i a b => hm.selfAdjoint x (List.mem_range.2 hx) j i a b,
   fun j k i hj hk hi hjk a b ha hb => hm.orthogonal x (List.mem_range.2 hx) j k i hj hk hi hjk a b ha hb,
   fun j i k hj hi hk a b ha hb => hm.rowOrthogonal x (List.mem_range.2 hx) j i k hj hi hk a b ha hb,
   fun i hi a b ha hb => hm.column x (List.mem_range.2 hx) i hi a b ha hb,
   fun j hj a b ha hb => hm.row x (List.mem_range.2 hx) j hj a b ha hb⟩

/-- **The identities of Theorem 42.1 from the laws of the table** (the converse of `roleLaws_of`). -/
theorem roleIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : rolesOK s lay R = true) (hlaw : RoleLaws s lay A R) :
    ∀ e ∈ roleIds s lay R, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hP, hlet⟩, hH⟩, hS1⟩, hcoup⟩, hdec⟩ := hok
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hv := fun a (ha : a < lay.P * lay.P) => uqq_unit (s := s) hl ha
  have sizes : ∀ e ∈ R.letters, ∀ k ∈ [e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1],
      (evenAug s lay).rows k = e.1 * lay.P ∧ (evenAug s lay).cols k = lay.P * e.1 := by
    intro e he k hk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hlet e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    exacts [slotSize_aug h1, slotSize_aug h2, slotSize_aug h3, slotSize_aug h4]
  have units : ∀ e ∈ R.letters, ∀ a < e.1, (evenAug s lay).rows (R.unitSlots e.1 a) = e.1 ∧
      (evenAug s lay).cols (R.unitSlots e.1 a) = 1 ∧ (evenAug s lay).mat A (R.unitSlots e.1 a) = unitCol e.1 a := by
    intro e he a ha
    obtain ⟨⟨⟨-, hw⟩, -⟩, -⟩ := hlet e he
    exact unitSlot_aug hl (hw a (List.mem_range.2 ha))
  have slotSizes : ∀ (W : List (ℕ × Bool)), (∀ a ∈ W, a.1 < R.letters.length) → ∀ sh, ∀ a ∈ W,
      (evenAug s lay).rows (R.slot sh a) = R.dim a.1 * lay.P ∧
        (evenAug s lay).cols (R.slot sh a) = lay.P * R.dim a.1 :=
    fun W hW sh => slotSizes_of_rolesOK (by
      simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hP, hlet⟩, hH⟩, hS1⟩, hcoup⟩, hdec⟩) hW sh
  have hcrossAll : ∀ f c y x, f < lay.P → c < lay.P → y < lay.P → x < lay.P →
      (evenAug s lay).mat A (R.crossSlot 1) (f * lay.P + c) (y * lay.P + x) =
        crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x := hlaw.cross
  intro e he
  simp only [roleIds, List.mem_append] at he
  rcases he with ((((he | he) | he) | he) | he)
  · -- the identities of the letters
    obtain ⟨el, hel, he⟩ := List.mem_flatMap.1 he
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hel
    have hxe := letter_eq (R := R) hx
    have hd : R.dim x = (R.letters[x]).1 := by simp [EvenRoles.dim, hxe]
    have mg : ∀ sh b, MagicAt lay.P (R.letters[x]).1
        (passBlock ((evenAug s lay).mat A (R.slot sh (x, b))) lay.P (R.letters[x]).1) := by
      intro sh b
      have := magicAt_of_blocks (hlaw.magic sh) (x := (x, b)) hx
      rwa [hd] at this
    have hsl : R.slot false (x, false) = (R.letters[x]).2.1 ∧ R.slot false (x, true) = (R.letters[x]).2.2.1 ∧
        R.slot true (x, false) = (R.letters[x]).2.2.2.1 ∧ R.slot true (x, true) = (R.letters[x]).2.2.2.2.1 := by
      simp only [EvenRoles.slot, hxe, and_self]
    have mate : ∀ sh, ∀ j i a b, passBlock ((evenAug s lay).mat A (R.slot sh (x, true))) lay.P (R.letters[x]).1 j i a b =
        passBlock ((evenAug s lay).mat A (R.slot sh (x, false))) lay.P (R.letters[x]).1 i j b a := by
      intro sh j i a b
      have := hlaw.mate sh (x, false) hx j i a b
      simp only [hbOf, Bool.not_false] at this
      rwa [hd] at this
    simp only [List.mem_append] at he
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hSa⟩, hSb⟩ := hlet _ hel
    rcases he with ((((((he | he) | he) | he) | he) | he) | he)
    · have := mg false false; rw [hsl.1] at this
      exact magicIds_of_laws hu (sizes _ hel _ (by simp)) this e he
    · have := mg false true; rw [hsl.2.1] at this
      exact magicIds_of_laws hu (sizes _ hel _ (by simp)) this e he
    · have := mg true false; rw [hsl.2.2.1] at this
      exact magicIds_of_laws hu (sizes _ hel _ (by simp)) this e he
    · have := mg true true; rw [hsl.2.2.2] at this
      exact magicIds_of_laws hu (sizes _ hel _ (by simp)) this e he
    · have := mate false; rw [hsl.1, hsl.2.1] at this
      exact mateIds_of_laws hu (units _ hel) (sizes _ hel _ (by simp)) (sizes _ hel _ (by simp)) this e he
    · have := mate true; rw [hsl.2.2.1, hsl.2.2.2] at this
      exact mateIds_of_laws hu (units _ hel) (sizes _ hel _ (by simp)) (sizes _ hel _ (by simp)) this e he
    · refine cubeIds_of_laws hP hu hv (sizes _ hel _ (by simp)) (sizes _ hel _ (by simp)) (slotSize_aug hSa)
        (slotSize_aug hSb) (fun y x' k l i j hi hj => ?_) e he
      have := hlaw.cube x hx y x' k l i j (by rw [hd]; exact hi) (by rw [hd]; exact hj)
      simp only [hbOf, sigmaR, hxe] at this
      rw [hd, hsl.1, hsl.2.2.1] at this
      exact this
  · exact hadIds_of_laws hP hu (slotSize_aug hH) hlaw.hadamard e he
  · exact crossIds_of_laws hP hu hv (slotSize_aug hH) (slotSize_aug hS1) hcrossAll e he
  · obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    obtain ⟨hc1, hc2⟩ := hcoup c hc
    rcases List.mem_append.1 he with he | he
    · split_ifs at he with hsh
      · exact natIds_of_laws hP hu R.dim (R.slot false) c.2.1 (slotSizes _ hc2 false) (slotSize_aug hc1)
          (hlaw.natural c hc false hsh) e he
      · exact absurd he List.not_mem_nil
    · split_ifs at he with hsh
      · exact natIds_of_laws hP hu R.dim (R.slot true) c.2.1 (slotSizes _ hc2 true) (slotSize_aug hc1)
          (hlaw.natural c hc true hsh) e he
      · exact absurd he List.not_mem_nil
  · obtain ⟨D, hD, he⟩ := List.mem_flatMap.1 he
    obtain ⟨hD1, hD2⟩ := hdec D hD
    rcases List.mem_append.1 he with he | he
    · exact ownIds_of_laws hP hu R.dim (R.slot D.2.1) D.2.2.1 (slotSizes _ hD2 _) (slotSize_aug hD1)
        (hlaw.own D hD) e he
    · split_ifs at he with hs
      · exact oppIdsR_of_laws hP hu hv (slotSize_aug hS1) hcrossAll R.dim (R.slot false) D.2.2.1
          (slotSizes _ hD2 _) (slotSize_aug hD1) (hlaw.oppR D hD hs) e he
      · exact oppIdsL_of_laws hP hu hv (slotSize_aug hS1) hcrossAll R.dim (R.slot true) D.2.2.1
          (slotSizes _ hD2 _) (slotSize_aug hD1) (hlaw.oppL D hD (by simpa using hs)) e he

end SymPlGH.Decision.Even.Exist

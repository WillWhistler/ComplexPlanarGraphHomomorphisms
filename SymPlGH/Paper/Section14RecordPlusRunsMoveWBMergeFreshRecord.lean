module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotTrack
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelJoins
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvCounts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs

/-!
# The merged content, from the readings of the two faces (Theorem 14.10, `The diagram`)

At the record with the grown program, the two closings of the merge meet their bends whenever they are present:
the closing of `S` against `c` (`mg_c3`) and, when the root crossing is dead, the closing of its near side against its
far side after the five steps (`mg_c6`), the target items of the five steps reading `U Rt V` (`mg_track5`). A node
appended by the merge occurs only in the port of a bend that is its own dual (`bend_portOccs_fresh`). Together:
`Record.mergeFresh`, the runs, target, markers and occurrences of the merged content.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The first closing of the merge meets its bend, when there is one.** -/
theorem mg_c3 (hF : Cat.FlatCat) (hB : Backward r.program) (hk : (r.trees.flatMap RTree.keys).Nodup)
    {xB xD : CExpr P.R.signature} {tB tD t₁ t₂ t₄ : List Item} {U S V DP rest : List RItem}
    {o₁ o₂ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {TB TD : List WPos} {q n : ℕ}
    (rB : ReadTrack Cat K r tB (U ++ S ++ V) TB) (rD : ReadTrack Cat K r tD (DP ++ rest) TD)
    (bB : BackRep (Cat := Cat) (ws := r.program) xB (Cat.ports r.program tB) (Cat.flatAddr r.program q)
      (OccAtO Cat r.program xB 0 (Cat.flatAddr r.program q)) TB (Record.SlotOld Cat K r q))
    (bD : BackRep (Cat := Cat) (ws := r.program) xD (Cat.ports r.program tD) (Cat.flatAddr r.program q)
      (OccAtO Cat r.program xD 0 (Cat.flatAddr r.program q)) TD (Record.SlotOld Cat K r q))
    (sB : StepState (Cat := Cat) (ws := r.program) xB (Cat.ports r.program tB))
    (sD : StepState (Cat := Cat) (ws := r.program) xD (Cat.ports r.program tD))
    (h₁ : RotItems Cat r.program ((U ++ S).flatMap r.itemWord).length tB o₁ t₁) (n₁ : o₁ = none → U ++ S = [])
    (h₂ : RotItems Cat r.program (DP.flatMap r.itemWord).length tD o₂ t₂) (n₂ : o₂ = none → DP = [])
    (h₃ : CloseItems Cat r.program ((V ++ U).flatMap r.itemWord).length (t₁ ++ t₂) o₃ t₄)
    (hS3 : ∀ t, o₃ = some t → ∃ κ p p₀ post, S = [⟨κ, some true, p⟩] ∧ rest = ⟨κ, some false, p⟩ :: post ∧
      (κ, p) ∈ Record.crossingItems r ∧ t.2.1 = (Cat.flatAddr r.program p₀, true) ∧
      CloseNode r.program n (r.itemInv ⟨κ, some true, p⟩) p p₀ ∧ p₀ < r.program.length ∧ p < r.program.length)
    (hq : q < n) (hql : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q) :
    CapMeets (Cat := Cat) (ws := r.program) (mgT Cat r.program xB xD o₁ o₂) o₃
      (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD)) (Cat.flatAddr r.program q)
      (MgInhT Cat r.program xB xD o₁ o₂ (Cat.flatAddr r.program q)) := by
  intro t M ht
  obtain ⟨κ, p, p₀, post, hS, hrest, hcross, hy, hcn, hp₀, hp⟩ := hS3 t ht
  subst hS hrest ht
  obtain ⟨A, y, B⟩ := t
  simp only at hy
  subst hy
  obtain ⟨inv, hinv⟩ := crossing_inv hcross
  have hii := itemInv_of_lookup hk hinv ⟨κ, some true, p⟩ rfl
  rw [hii] at hcn
  exact capMeets_mg3 hF hB hk hcross hinv rB rD bB bD sB sD h₁ n₁ h₂ n₂ h₃ hcn hp₀ hp hq hql hpos _ M rfl


/-- The string of the node of the bend of a closing has the length of the string of the crossing. -/
theorem closeNode_wordLen (hF : Cat.FlatCat) (hB : Backward r.program) {n : ℕ} {b : Bool} {p p₀ : ℕ}
    (hcn : CloseNode r.program n b p p₀) (hp₀ : p₀ < r.program.length) :
    ∀ p', (Cat.flatAddr r.program p₀, true).1 = Cat.flatAddr r.program p' → p' < r.program.length →
      (r.program.word p').length = (r.program.word p).length := by
  intro p' he hp'
  have := flatAddr_eq_of_flatCat hF hB hp₀ hp' he
  subst this
  rcases hcn with ⟨-, rfl⟩ | ⟨-, -, hd⟩
  · rfl
  · have hdi : r.program[p₀] = .dual p := Option.some.inj ((List.getElem?_eq_getElem hp₀).symm.trans hd)
    have hpp : p < p₀ := by have := hB p₀ hp₀; rw [hdi] at this; exact this
    rw [word_dual r.program p₀ hp₀ p hpp hdi, length_dualWord]

/-- **The target items of the five steps read `U Rt V`**: the face beyond `U S V`, the disk `DP rest`, `S` closed
against the near side `c` at the head of `rest` when there is a closing (`rest` then ending with `Rt` after `DP`),
or no closing and `rest DP = Rt`. -/
theorem mg_track5 (hF : Cat.FlatCat) (hB : Backward r.program) {tB tD t₁ t₂ t₄ t₅ : List Item}
    {U S V DP rest Rt : List RItem} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {TB TD : List WPos} {n : ℕ}
    (rB : ReadTrack Cat K r tB (U ++ S ++ V) TB) (rD : ReadTrack Cat K r tD (DP ++ rest) TD)
    (h₁ : RotItems Cat r.program ((U ++ S).flatMap r.itemWord).length tB o₁ t₁) (n₁ : o₁ = none → U ++ S = [])
    (h₂ : RotItems Cat r.program (DP.flatMap r.itemWord).length tD o₂ t₂) (n₂ : o₂ = none → DP = [])
    (h₃ : CloseItems Cat r.program ((V ++ U).flatMap r.itemWord).length (t₁ ++ t₂) o₃ t₄)
    (h₅ : RotItems Cat r.program (V.flatMap r.itemWord).length t₄ o₅ t₅) (n₅ : o₅ = none → V = [])
    (hS3 : ∀ t, o₃ = some t → ∃ κ p p₀ post, S = [⟨κ, some true, p⟩] ∧ rest = ⟨κ, some false, p⟩ :: post ∧
      post ++ DP = Rt ∧ t.2.1 = (Cat.flatAddr r.program p₀, true) ∧
      CloseNode r.program n (r.itemInv ⟨κ, some true, p⟩) p p₀ ∧ p₀ < r.program.length)
    (hbare : o₃ = none → S = [] ∧ rest ++ DP = Rt) :
    ReadTrack Cat K r t₅ (U ++ Rt ++ V)
      ((closeOTgt Cat r.program o₃ (TB.rotate (Cat.rotOLen r.program o₁) ++
        TD.rotate (Cat.rotOLen r.program o₂))).rotate (Cat.rotOLen r.program o₅)) ∧
    rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD))) =
      Cat.ports r.program t₅ := by
  obtain ⟨r1, p1⟩ := ReadTrack.rot (X := U ++ S) (Y := V) rB h₁ n₁
  obtain ⟨r2, p2⟩ := ReadTrack.rot (X := DP) (Y := rest) rD h₂ n₂
  have r12 := r1.append r2
  rw [p1, p2, ← ports_append_items]
  obtain ⟨r4, p4⟩ : ReadTrack Cat K r t₄ (V ++ (U ++ Rt))
      (closeOTgt Cat r.program o₃ (TB.rotate (Cat.rotOLen r.program o₁) ++ TD.rotate (Cat.rotOLen r.program o₂))) ∧
      closeOPorts o₃ (Cat.ports r.program (t₁ ++ t₂)) = Cat.ports r.program t₄ := by
    cases o₃ with
    | none =>
      obtain ⟨hS, hr⟩ := hbare rfl
      subst hS
      simp only [CloseItems] at h₃
      subst h₃
      refine ⟨?_, rfl⟩
      have e : V ++ (U ++ []) ++ (rest ++ DP) = V ++ (U ++ Rt) := by rw [hr]; simp
      rw [e] at r12; exact r12
    | some t =>
      obtain ⟨κ, p, p₀, post, hS, hrest, hpd, hy, hcn, hp₀⟩ := hS3 t rfl
      subst hS hrest
      obtain ⟨A, y, B⟩ := t
      simp only at hy
      subst hy
      have e : V ++ (U ++ [(⟨κ, some true, p⟩ : RItem)]) ++ (⟨κ, some false, p⟩ :: post ++ DP) =
          (V ++ U) ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: (post ++ DP) := by simp
      rw [e] at r12
      have hab : ∀ p', (Cat.flatAddr r.program p₀, true).1 = Cat.flatAddr r.program p' → p' < r.program.length →
          (r.itemWord ⟨κ, some true, p⟩ ++ r.itemWord ⟨κ, some false, p⟩).length =
            2 * (r.program.word p').length := by
        intro p' h1 h2
        rw [List.length_append, itemWord_side_length, itemWord_side_length, closeNode_wordLen hF hB hcn hp₀ p' h1 h2]
        omega
      obtain ⟨r4, -, -, -, -, hpt⟩ := r12.close h₃ hab
      rw [hpd] at r4
      have e' : V ++ U ++ Rt = V ++ (U ++ Rt) := by simp
      rw [e'] at r4
      exact ⟨r4, hpt⟩
  obtain ⟨r5, p5⟩ := ReadTrack.rot (X := V) (Y := U ++ Rt) r4 h₅ n₅
  exact ⟨r5, by rw [p4, p5]⟩

/-- **The letters of the readings through the five steps**: they pass as the letters of the target, the first closing
closing the two sides of the crossing of `P` after the letters of `V U`. -/
theorem mg_slots5 (hF : Cat.FlatCat) (hB : Backward r.program) {tB tD t₁ t₂ t₄ t₅ : List Item}
    {U S V DP rest Rt : List RItem} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {n : ℕ}
    (rB : SlotTrack r tB (U ++ S ++ V)) (rD : SlotTrack r tD (DP ++ rest))
    (h₁ : RotItems Cat r.program ((U ++ S).flatMap r.itemWord).length tB o₁ t₁) (n₁ : o₁ = none → U ++ S = [])
    (h₂ : RotItems Cat r.program (DP.flatMap r.itemWord).length tD o₂ t₂) (n₂ : o₂ = none → DP = [])
    (h₃ : CloseItems Cat r.program ((V ++ U).flatMap r.itemWord).length (t₁ ++ t₂) o₃ t₄)
    (h₅ : RotItems Cat r.program (V.flatMap r.itemWord).length t₄ o₅ t₅) (n₅ : o₅ = none → V = [])
    (hS3 : ∀ t, o₃ = some t → ∃ κ p p₀ post, S = [⟨κ, some true, p⟩] ∧ rest = ⟨κ, some false, p⟩ :: post ∧
      post ++ DP = Rt ∧ t.2.1 = (Cat.flatAddr r.program p₀, true) ∧
      CloseNode r.program n (r.itemInv ⟨κ, some true, p⟩) p p₀ ∧ p₀ < r.program.length)
    (hbare : o₃ = none → S = [] ∧ rest ++ DP = Rt) :
    SlotTrack r t₅ (U ++ Rt ++ V) ∧
    Record.itemSlots Cat r (U ++ Rt ++ V) =
      (closeOTgt Cat r.program o₃ ((Record.itemSlots Cat r (U ++ S ++ V)).rotate (Cat.rotOLen r.program o₁) ++
        (Record.itemSlots Cat r (DP ++ rest)).rotate (Cat.rotOLen r.program o₂))).rotate (Cat.rotOLen r.program o₅) ∧
    ∀ t, o₃ = some t → ∃ κ p X₁ X₂, S = [⟨κ, some true, p⟩] ∧
      (Record.itemSlots Cat r (U ++ S ++ V)).rotate (Cat.rotOLen r.program o₁) ++
        (Record.itemSlots Cat r (DP ++ rest)).rotate (Cat.rotOLen r.program o₂) =
        Record.itemSlots Cat r (X₁ ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: X₂) ∧
      Cat.pLen r.program t.1 = (Record.itemSlots Cat r X₁).length ∧
      2 * Cat.plen r.program t.2.1 = (Record.itemSlots Cat r [⟨κ, some true, p⟩, ⟨κ, some false, p⟩]).length := by
  obtain ⟨r1, -, e1⟩ := SlotTrack.rot (X := U ++ S) (Y := V) rB h₁ n₁
  obtain ⟨r2, -, e2⟩ := SlotTrack.rot (X := DP) (Y := rest) rD h₂ n₂
  have r12 := r1.append r2
  have e12 : (Record.itemSlots Cat r (U ++ S ++ V)).rotate (Cat.rotOLen r.program o₁) ++
      (Record.itemSlots Cat r (DP ++ rest)).rotate (Cat.rotOLen r.program o₂) =
      Record.itemSlots Cat r (V ++ (U ++ S) ++ (rest ++ DP)) := by
    rw [← e1, ← e2]; simp only [itemSlots_append, List.append_assoc]
  obtain ⟨r4, e4, hreg⟩ : SlotTrack r t₄ (V ++ (U ++ Rt)) ∧
      Record.itemSlots Cat r (V ++ (U ++ Rt)) = closeOTgt Cat r.program o₃
        ((Record.itemSlots Cat r (U ++ S ++ V)).rotate (Cat.rotOLen r.program o₁) ++
          (Record.itemSlots Cat r (DP ++ rest)).rotate (Cat.rotOLen r.program o₂)) ∧
      ∀ t, o₃ = some t → ∃ κ p X₁ X₂, S = [⟨κ, some true, p⟩] ∧
        (Record.itemSlots Cat r (U ++ S ++ V)).rotate (Cat.rotOLen r.program o₁) ++
          (Record.itemSlots Cat r (DP ++ rest)).rotate (Cat.rotOLen r.program o₂) =
          Record.itemSlots Cat r (X₁ ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: X₂) ∧
        Cat.pLen r.program t.1 = (Record.itemSlots Cat r X₁).length ∧
        2 * Cat.plen r.program t.2.1 = (Record.itemSlots Cat r [⟨κ, some true, p⟩, ⟨κ, some false, p⟩]).length := by
    cases o₃ with
    | none =>
      obtain ⟨hS, hr⟩ := hbare rfl
      subst hS
      simp only [CloseItems] at h₃
      subst h₃
      have e : V ++ (U ++ []) ++ (rest ++ DP) = V ++ (U ++ Rt) := by rw [hr]; simp
      rw [e] at r12 e12
      exact ⟨r12, by rw [e12]; rfl, fun t ht => by cases ht⟩
    | some t =>
      obtain ⟨κ, p, p₀, post, hS, hrest, hpd, hy, hcn, hp₀⟩ := hS3 t rfl
      subst hS hrest
      obtain ⟨A, y, B⟩ := t
      simp only at hy
      subst hy
      have e : V ++ (U ++ [(⟨κ, some true, p⟩ : RItem)]) ++ (⟨κ, some false, p⟩ :: post ++ DP) =
          (V ++ U) ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: (post ++ DP) := by simp
      rw [e] at r12 e12
      have hab : ∀ p', (Cat.flatAddr r.program p₀, true).1 = Cat.flatAddr r.program p' → p' < r.program.length →
          (r.itemWord ⟨κ, some true, p⟩ ++ r.itemWord ⟨κ, some false, p⟩).length =
            2 * (r.program.word p').length := by
        intro p' h1 h2
        rw [List.length_append, itemWord_side_length, itemWord_side_length, closeNode_wordLen hF hB hcn hp₀ p' h1 h2]
        omega
      obtain ⟨r4, lA, lM⟩ := r12.close h₃ hab
      rw [hpd] at r4
      have e' : V ++ U ++ Rt = V ++ (U ++ Rt) := by simp
      rw [e'] at r4
      refine ⟨r4, ?_, fun t' ht' => ?_⟩
      · rw [e12, ← e', ← hpd, itemSlots_close (Cat := Cat) r (V ++ U) (post ++ DP) _ _ lA lM]
        rfl
      · cases ht'
        exact ⟨κ, p, V ++ U, post ++ DP, rfl, e12, lA, lM⟩
  obtain ⟨r5, -, e5⟩ := SlotTrack.rot (X := V) (Y := U ++ Rt) r4 h₅ n₅
  refine ⟨r5, ?_, hreg⟩
  rw [← e4, e5]

/-- **The closing of the dead root meets its bend, when there is one.** -/
theorem mg_c6 (hF : Cat.FlatCat) (hB : Backward r.program) (hk : (r.trees.flatMap RTree.keys).Nodup)
    {x : CExpr P.R.signature} {Inh : OccBlock → Prop} {t₅ t₆ : List Item} {U V : List RItem} {a : RItem}
    {W : List (ℕ × Bool)} {o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {T : List WPos} {q n : ℕ}
    (r5 : ReadTrack Cat K r t₅ (U ++ a :: V) T) (hW : W = Cat.ports r.program t₅)
    (b5 : BackRep (Cat := Cat) (ws := r.program) x W (Cat.flatAddr r.program q) Inh T (Record.SlotOld Cat K r q))
    (h₆ : CloseItems Cat r.program (U.flatMap r.itemWord).length t₅ o₆ t₆)
    (hS6 : ∀ t, o₆ = some t → ∃ κ p p₀ V', a = ⟨κ, some false, p⟩ ∧ V = ⟨κ, some true, p⟩ :: V' ∧
      (κ, p) ∈ Record.crossingItems r ∧ t.2.1 = (Cat.flatAddr r.program p₀, true) ∧
      CloseNode r.program n (!r.itemInv ⟨κ, some true, p⟩) p p₀ ∧ p₀ < r.program.length ∧ p < r.program.length)
    (hq : q < n) (hql : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q) :
    CapMeets (Cat := Cat) (ws := r.program) x o₆ W (Cat.flatAddr r.program q) Inh := by
  intro t M ht
  obtain ⟨κ, p, p₀, V', ha, hV, hcross, hy, hcn, hp₀, hp⟩ := hS6 t ht
  subst ha hV ht hW
  obtain ⟨A, y, B⟩ := t
  simp only at hy
  subst hy
  obtain ⟨inv, hinv⟩ := crossing_inv hcross
  have hii := itemInv_of_lookup hk hinv ⟨κ, some true, p⟩ rfl
  rw [hii] at hcn
  exact capMeets_mg6 hF hB hk hcross hinv r5 b5 h₆ hcn hp₀ hp hq hql hpos _ M rfl

theorem rotItems_inProgram {ws : WordProgram} {n : ℕ} {t t' : List Item}
    {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (h : RotItems Cat ws n t o t')
    (ht : ∀ it ∈ t, it.InProgram ws) : ∀ it ∈ t', it.InProgram ws := by
  cases o with
  | none => simp only [RotItems] at h; subst h; exact ht
  | some YC =>
    obtain ⟨cY, cC, hs, -, -, rfl⟩ := h
    have e := splitItems_append n t cY cC hs
    intro it hit
    exact ht it (by rw [e]; rcases List.mem_append.mp hit with h | h <;> simp [h])

theorem closeItems_inProgram {ws : WordProgram} {pos : ℕ} {t t' : List Item}
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (h : CloseItems Cat ws pos t o t')
    (ht : ∀ it ∈ t, it.InProgram ws) : ∀ it ∈ t', it.InProgram ws := by
  cases o with
  | none => simp only [CloseItems] at h; subst h; exact ht
  | some A =>
    obtain ⟨p, c₁, c₂, d₁, d₂, -, hs1, hs2, -, -, -, -, rfl⟩ := h
    have e1 := splitItems_append pos t c₁ c₂ hs1
    have e2 := splitItems_append _ c₂ d₁ d₂ hs2
    intro it hit
    exact ht it (by rw [e1, e2]; rcases List.mem_append.mp hit with h | h <;> simp [h])

theorem rotItems_mem {ws : WordProgram} {n : ℕ} {t t' : List Item}
    {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (h : RotItems Cat ws n t o t') : ∀ it ∈ t', it ∈ t := by
  cases o with
  | none => simp only [RotItems] at h; subst h; exact fun _ h => h
  | some YC =>
    obtain ⟨cY, cC, hs, -, -, rfl⟩ := h
    have e := splitItems_append n t cY cC hs
    intro it hit
    rw [e]; rcases List.mem_append.mp hit with h | h <;> simp [h]

theorem closeItems_mem {ws : WordProgram} {pos : ℕ} {t t' : List Item}
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (h : CloseItems Cat ws pos t o t') :
    ∀ it ∈ t', it ∈ t := by
  cases o with
  | none => simp only [CloseItems] at h; subst h; exact fun _ h => h
  | some A =>
    obtain ⟨p, c₁, c₂, d₁, d₂, -, hs1, hs2, -, -, -, -, rfl⟩ := h
    have e1 := splitItems_append pos t c₁ c₂ hs1
    have e2 := splitItems_append _ c₂ d₁ d₂ hs2
    intro it hit
    rw [e1, e2]; rcases List.mem_append.mp hit with h | h <;> simp [h]

/-- **A node after the node of a crossing occurs in the port of the bend closing it only if it is the bend's own
appended dual**, and then once. -/
theorem bend_portOccs_fresh (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws) {n : ℕ} {b : Bool}
    {p p₀ q : ℕ} (hc : CloseNode ws n b p p₀) (hpq : p < q) (hq : q < ws.length) (hp₀ : p₀ < ws.length)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p₀, true)) :
    p₀ = q ∧ n ≤ p₀ ∧ ∀ kd', kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p₀, true) →
      kd' = kd := by
  have hpl : p < ws.length := by omega
  have hlt : Cat.flatAddr ws p < Cat.flatAddr ws q := (hF ws hB p hpl q hq).2.2 hpq
  rcases hc with ⟨-, rfl⟩ | ⟨-, hn, hd⟩
  · rw [portOccs_of_lt _ (p := (Cat.flatAddr ws p₀, true)) hlt] at hk; exact absurd hk List.not_mem_nil
  · have hdg : ws.getD p₀ .empty = .dual p := by
      rw [List.getD_eq_getElem _ _ hp₀]; exact Option.some.inj ((List.getElem?_eq_getElem hp₀).symm.trans hd)
    have hdual := (hF ws hB p₀ hp₀ q hq).2.1 p hdg
    rw [portOccs_of_lt _ (p := (Cat.flatAddr ws p, true)) hlt, List.append_nil] at hdual
    have hl : ∀ kd', kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p₀, true) →
        p₀ = q ∧ kd' = (((Cat.plusProgram ws).word (Cat.flatAddr ws p₀)).length - 0 -
          ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, !false) := by
      intro kd' hk'
      rw [portOccs_true_eq, hdual] at hk'
      by_cases he : p₀ = q
      · rw [if_pos he] at hk'; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk'; exact ⟨he, hk'⟩
      · rw [if_neg he] at hk'; simp at hk'
    obtain ⟨he, h1⟩ := hl kd hk
    exact ⟨he, hn, fun kd' hk' => (hl kd' hk').2.trans h1.symm⟩

theorem drop_append_prefix_one {α : Type} {l D : List α} (hl : l.length ≤ 1) (hD : D <+: l) :
    l.drop D.length ++ D = l := by
  obtain ⟨t, rfl⟩ := hD
  rcases D with _ | ⟨d, _ | ⟨d', D⟩⟩
  · simp
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  · simp at hl

/-- **The merged content against the two old contents**, at the record with the grown program: its expansion is
`mgZ6` over the two contents; its runs are those of the two contents joined at the closed pairs (`merge_runs`), its
target reads their targets rotated and cut (`merge_tgt`), its markers are theirs (`merge_markers`); every occurrence of
an old node of positive length is chained to one of the two contents, to a bend or to the target (`merge_fresh`); and
any two occurrences of a node appended by the merge are chained, at the one bend that reads it; the letters of the
readings of the two faces pass through the steps as the letters of the target (`mg_slots5`). -/
theorem Record.mergeFresh' {letters : List ℕ} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program) (hFc : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt)
    (hcov : r₀.Covered Cat K) (hsh : MergeContentShape r₀ i vis) (ht : MergeTreeShape r₀ i vis)
    (hT : (r₀.mergeCloseRoot ops i vis).WellTyped K) (hBR : Backward (r₀.mergeCloseRoot ops i vis).program)
    (hc : FaceCover Cat K r₀) :
    ∃ (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
      (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (tB tD t₆ : List Item),
      (r₀.mergeCloseRoot ops i vis).exprLegs K
        (Record.faceContent (r₀.mergeCloseRoot ops i vis) (r₀.mgFaceIdx i)) = some ([], t₆) ∧
      Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis)
          (Record.faceContent (r₀.mergeCloseRoot ops i vis) (r₀.mgFaceIdx i)) =
        mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆ ∧
      RunRep Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (fun a b => (contentJoins Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) a b ∨
            contentJoins Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) a b) ∨
          (a, b) ∈ mergeCut Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (fun p => (∃ z, p = .content (r₀.faceIdx (r₀.graph.mgKz i)) z) ∨ ∃ z, p = .content (r₀.faceIdx i) z)
        (fun p => contentLetter Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) p ∨ contentLetter Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) p)
        (mergeBack Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) ∧
      StepState (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (mgPorts o₁ o₂ o₅ o₃ o₆ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD)) ∧
      mgPorts o₁ o₂ o₅ o₃ o₆ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD) = Cat.ports (r₀.mergeCloseRoot ops i vis).program t₆ ∧
      (tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0).map (mergeBack Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) =
        closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₆ ((closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃
          (((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++
            ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate
          (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅)) ∧
      MarkRep (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) (mergeBack Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (fun p l => (∃ e ∈ markers (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))), p = .content (r₀.faceIdx (r₀.graph.mgKz i)) (e.1, 0) ∧ l = e.2.1) ∨
          ∃ e ∈ markers (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))), p = .content (r₀.faceIdx i) (e.1, 0) ∧ l = e.2.1) ∧
      (∀ q < r₀.program.length, 0 < Record.itemLen Cat r₀ q →
        FreshRep (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program)
          (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
            (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
            (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
          (MgInh (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program)
            (xB := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
            (xD := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i)))
            (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) (o₆ := o₆)
            (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q))
          (mgPorts o₁ o₂ o₅ o₃ o₆ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB)
            (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD))
          (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q)) ∧
      (∀ q, r₀.program.length ≤ q → q < (r₀.mergeCloseRoot ops i vis).program.length →
        0 < Cat.qLen (r₀.mergeCloseRoot ops i vis).program (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) → ∀ B B',
        OccAtO Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) B →
        OccAtO Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) B' →
        ChainO Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) B B') ∧
      (∃ Xm : List RItem, ReadTrack Cat K ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) t₆ Xm
          (closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₆ ((closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃
          (((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++
            ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate
          (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅))) ∧
        (o₆ = none → Xm = r₀.mgU i ++ rootItems (r₀.mgRoot i vis) ++ r₀.mgV i vis) ∧
        (∀ t, o₆ = some t → ∃ ρ V', r₀.mgRoot i vis = some ρ ∧
          r₀.mgV i vis = ⟨ρ.1, some true, ρ.2.1⟩ :: V' ∧ Xm = r₀.mgU i ++ V')) ∧
      (∀ q < r₀.program.length, 0 < Record.itemLen Cat r₀ q →
        BackRep (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) (Cat.ports (r₀.mergeCloseRoot ops i vis).program t₆) (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q)
          (MgInh (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program)
            (xB := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
            (xD := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i)))
            (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) (o₆ := o₆)
            (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q))
          (closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₆ ((closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃
          (((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++
            ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate
          (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅))) (Record.SlotOld Cat K ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) q)) ∧
      ((o₃ = none ↔ r₀.mgS i vis = []) ∧
      (tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (mgT Cat (r₀.mergeCloseRoot ops i vis).program (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂) 0).map
          (mgBackT Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂) = ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++
          ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂) ∧
      (tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (mgZ5 Cat (r₀.mergeCloseRoot ops i vis).program (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃) 0).map
          (mgBack5 Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃) =
        (closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃ (((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++ ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅) ∧
      Record.itemSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) (r₀.mgU i ++ rootItems (r₀.mgRoot i vis) ++ r₀.mgV i vis) =
          (closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃ ((Record.readingSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) (r₀.faceIdx (r₀.graph.mgKz i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++ (Record.readingSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) (r₀.faceIdx i)).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅) ∧
        (∀ t, o₃ = some t → ∃ κ p X₁ X₂, r₀.mgS i vis = [⟨κ, some true, p⟩] ∧
          ((Record.readingSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) (r₀.faceIdx (r₀.graph.mgKz i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++ (Record.readingSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) (r₀.faceIdx i)).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂)) = Record.itemSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) (X₁ ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: X₂) ∧
          Cat.pLen (r₀.mergeCloseRoot ops i vis).program t.1 = (Record.itemSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) X₁).length ∧
          2 * Cat.plen (r₀.mergeCloseRoot ops i vis).program t.2.1 =
            (Record.itemSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) [⟨κ, some true, p⟩, ⟨κ, some false, p⟩]).length) ∧
        (∀ t, o₆ = some t → ∃ ρ V', r₀.mgRoot i vis = some ρ ∧ r₀.mgV i vis = ⟨ρ.1, some true, ρ.2.1⟩ :: V' ∧
          Cat.pLen (r₀.mergeCloseRoot ops i vis).program t.1 = (Record.itemSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) (r₀.mgU i)).length ∧
          2 * Cat.plen (r₀.mergeCloseRoot ops i vis).program t.2.1 =
            (Record.itemSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) [⟨ρ.1, some false, ρ.2.1⟩, ⟨ρ.1, some true, ρ.2.1⟩]).length)) ∧
      ((r₀.mergeCloseRoot ops i vis).exprLegs K (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))) = some ([], tB) ∧
        (r₀.mergeCloseRoot ops i vis).exprLegs K (r₀.contentOf (r₀.faceIdx i)) = some ([], tD) ∧
        StepState (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) ∧ StepState (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD) ∧
        RotFits o₁ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) ∧ RotFits o₂ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD) ∧
        CloseFits (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) o₃ (rotOPorts o₁ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) ++ rotOPorts o₂ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD)) ∧
        RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) ++ rotOPorts o₂ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD))) ∧
        CloseFits (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) ++ rotOPorts o₂ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD)))) ∧
        (∀ t, o₃ = some t → ∃ it, r₀.mgS i vis = [it] ∧ ∃ p₀,
          t.2.1 = (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program p₀, true) ∧
          CloseNode (r₀.mergeCloseRoot ops i vis).program r₀.program.length (r₀.itemInv it) it.node p₀ ∧
          p₀ < (r₀.mergeOp i vis ops).program.length) ∧
        (∀ t, o₆ = some t → ∃ ρ, r₀.mgRoot i vis = some ρ ∧ ∃ p₀,
          t.2.1 = (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program p₀, true) ∧
          CloseNode (r₀.mergeCloseRoot ops i vis).program (r₀.mergeOp i vis ops).program.length
            (!r₀.itemInv ⟨ρ.1, some true, ρ.2.1⟩) ρ.2.1 p₀) ∧
        (∀ q, r₀.program.length ≤ q → q < (r₀.mergeCloseRoot ops i vis).program.length →
          0 < Cat.qLen (r₀.mergeCloseRoot ops i vis).program (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) → ∀ B,
          OccAtO Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) B →
          ∃ a, (r₀.mergeCloseRoot ops i vis).program[q]? = some (.dual a))) ∧
      (o₆ = none ↔ ∀ ρ, r₀.mgRoot i vis = some ρ → ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves ≠ 0) := by
  set R := r₀.mergeCloseRoot ops i vis with hR
  obtain ⟨hext, o₁, o₂, o₅, o₃, o₆, tB, tD, t₁, t₂, t₄, t₅, t₆, hlB, hlD, h₁, ho₁, h₂, ho₂, h₃, ho₃, h₅, ho₅,
    hform5, h₆, ho₆, hl6, hform6, hY3, hY6⟩ :=
    Record.nodeTagged_mergeCloseRoot_close Cat K ops hl hold hCat hK hS hFs hcov hsh hT
  set r : Record := { r₀ with program := R.program } with hr
  have grow : Record.ProgGrow r₀ r := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r₀ r := ⟨hCat, hNew, hK, hS.growInv, hcov, grow⟩
  set fB := r₀.faceIdx (r₀.graph.mgKz i) with hfB
  set fD := r₀.faceIdx i with hfD
  -- the old contents
  have hmemB : r₀.faces.getD fB ([], [], 0) ∈ r₀.faces := by
    rw [List.getD_eq_getElem _ _ hsh.fB_lt]; exact List.getElem_mem _
  have hmemD : r₀.faces.getD fD ([], [], 0) ∈ r₀.faces := by
    rw [List.getD_eq_getElem _ _ hsh.fD_lt]; exact List.getElem_mem _
  obtain ⟨itsB, hitsB, -⟩ := hS.contentItems _ hmemB
  obtain ⟨itsD, hitsD, -⟩ := hS.contentItems _ hmemD
  have hcB : r₀.contentOf fB < r₀.exprs.length := Record.exprLegs_lt hitsB
  have hcD : r₀.contentOf fD < r₀.exprs.length := Record.exprLegs_lt hitsD
  have hon := itemsOn_of_wellTyped hS.typed
  have lB : r₀.exprLegs K (r₀.contentOf fB) = some ([], tB) := by
    rw [← exprLegs_extend hK hext hS.backward hS.exprsBelow hon _ hcB]; exact hlB
  have lD : r₀.exprLegs K (r₀.contentOf fD) = some ([], tD) := by
    rw [← exprLegs_extend hK hext hS.backward hS.exprsBelow hon _ hcD]; exact hlD
  have hxB : Record.nodeTagged Cat K R (r₀.contentOf fB) = Record.nodeTagged Cat K r (Record.faceContent r fB) := by
    rw [nodeTagged_extend_stage hCat hK hS hcov hext hcB]
    exact (E.taggedAll _).symm
  have hxD : Record.nodeTagged Cat K R (r₀.contentOf fD) = Record.nodeTagged Cat K r (Record.faceContent r fD) := by
    rw [nodeTagged_extend_stage hCat hK hS hcov hext hcD]
    exact (E.taggedAll _).symm
  -- the readings
  set U := r₀.mgU i with hU
  set S := r₀.mgS i vis with hSd
  set V := r₀.mgV i vis with hV
  set DP := r₀.mgDiskPre i vis with hDP
  set rest := (Record.faceReading (r₀.mgFD i)).drop DP.length with hrest
  have hrdB : Record.faceReading (r₀.faces.getD fB ([], [], 0)) = U ++ S ++ V := Record.faceReading_mgFB r₀ i vis
  have hrdD : Record.faceReading (r₀.faces.getD fD ([], [], 0)) = DP ++ rest := Record.reading_mgFD_split r₀ i vis
  have hnB : ∀ it ∈ U ++ S ++ V, it.node < r₀.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hmemB (by rw [hrdB]; exact hit))
  have hnD : ∀ it ∈ DP ++ rest, it.node < r₀.program.length := fun it hit =>
    allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hmemD (by rw [hrdD]; exact hit))
  obtain ⟨more, hm⟩ := hext.program
  have hw : ∀ X : List RItem, (∀ it ∈ X, it.node < r₀.program.length) →
      (itemsString r₀.program (X.map r₀.itemPair)).length = (X.flatMap r.itemWord).length := by
    intro X hX
    rw [itemsString_itemPair]
    congr 1
    exact List.flatMap_congr fun it hit => (itemWord_of_extends (r := r₀) (r₁ := r) rfl hm (hX it hit)).symm
  have nUS : ∀ it ∈ U ++ S, it.node < r₀.program.length := fun it h => hnB it (List.mem_append_left _ h)
  have nV : ∀ it ∈ V, it.node < r₀.program.length := fun it h => hnB it (List.mem_append_right _ h)
  have nU : ∀ it ∈ U, it.node < r₀.program.length := fun it h => nUS it (List.mem_append_left _ h)
  have nVU : ∀ it ∈ V ++ U, it.node < r₀.program.length := fun it h => by
    rcases List.mem_append.mp h with h | h
    · exact nV it h
    · exact nU it h
  have nDP : ∀ it ∈ DP, it.node < r₀.program.length := fun it h => hnD it (List.mem_append_left _ h)
  have h₁' : RotItems Cat r.program ((U ++ S).flatMap r.itemWord).length tB o₁ t₁ := by
    rw [← hw _ nUS]; exact h₁
  have h₂' : RotItems Cat r.program (DP.flatMap r.itemWord).length tD o₂ t₂ := by
    rw [← hw _ nDP]; exact h₂
  have h₃' : CloseItems Cat r.program ((V ++ U).flatMap r.itemWord).length (t₁ ++ t₂) o₃ t₄ := by
    rw [← hw _ nVU]; exact h₃
  have h₅' : RotItems Cat r.program (V.flatMap r.itemWord).length t₄ o₅ t₅ := by
    rw [← hw _ nV]; exact h₅
  have h₆' : CloseItems Cat r.program (U.flatMap r.itemWord).length t₅ o₆ t₆ := by
    rw [← hw _ nU]; exact h₆
  -- the tracks, the step states
  have rB := ReadTrack.face E hS hc hsh.fB_lt lB
  rw [hrdB] at rB
  have rD := ReadTrack.face E hS hc hsh.fD_lt lD
  rw [hrdD] at rD
  have sB := stepState_grow E hS hl hold hcov lB
  have sD := stepState_grow E hS hl hold hcov lD
  have n₁ : o₁ = none → U ++ S = [] := ho₁.mp
  have n₂ : o₂ = none → DP = [] := ho₂.mp
  have n₅ : o₅ = none → V = [] := ho₅.mp
  have i1 := rotItems_inProgram h₁' rB.prog
  have i2 := rotItems_inProgram h₂' rD.prog
  have i12 : ∀ it ∈ t₁ ++ t₂, it.InProgram r.program := fun it hit => by
    rcases List.mem_append.mp hit with h | h
    · exact i1 it h
    · exact i2 it h
  have i4 := closeItems_inProgram h₃' i12
  have i5 := rotItems_inProgram h₅' i4
  have f₁ := (rotItems_ports h₁').1
  have f₂ := (rotItems_ports h₂').1
  have p12 : rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD) =
      Cat.ports r.program (t₁ ++ t₂) := by
    rw [(rotItems_ports h₁').2, (rotItems_ports h₂').2, ports_append_items]
  have f₃ : CloseFits (Cat := Cat) (ws := r.program) o₃
      (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD)) := by
    rw [p12]; exact (closeItems_ports h₃' i12).1
  have p4 : closeOPorts o₃ (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD)) =
      Cat.ports r.program t₄ := by rw [p12]; exact (closeItems_ports h₃' i12).2
  have f₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ (Cat.ports r.program tB) ++
      rotOPorts o₂ (Cat.ports r.program tD))) := by rw [p4]; exact (rotItems_ports h₅').1
  have p5 : rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ (Cat.ports r.program tB) ++
      rotOPorts o₂ (Cat.ports r.program tD))) = Cat.ports r.program t₅ := by
    rw [p4]; exact (rotItems_ports h₅').2
  have f₆ : CloseFits (Cat := Cat) (ws := r.program) o₆ (rotOPorts o₅ (closeOPorts o₃
      (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD)))) := by
    rw [p5]; exact (closeItems_ports h₆' i5).1
  have hk : (r.trees.flatMap RTree.keys).Nodup := hS.keysNodup
  have hlen : r₀.program.length ≤ r.program.length := hext.programLength_le
  have hmO := (mergeOp_extends K ops hS i vis).1
  have hlenO : r₀.program.length ≤ (r₀.mergeOp i vis ops).program.length := by
    obtain ⟨m', hm'⟩ := hmO; rw [hm', List.length_append]; omega
  have hmr := merge_runs (Cat := Cat) (ws := r.program) (fB := fB) (fD := fD) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅)
    (o₃ := o₃) (o₆ := o₆) hsh.fB_ne sB sD f₁ f₂ f₃ f₅ f₆
  have hmt := merge_tgt (Cat := Cat) (ws := r.program) (fB := fB) (fD := fD) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅)
    (o₃ := o₃) (o₆ := o₆) sB sD f₁ f₂ f₃ f₅ f₆
  have hmk := merge_markers (Cat := Cat) (ws := r.program) (fB := fB) (fD := fD) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅)
    (o₃ := o₃) (o₆ := o₆) (xB := Record.nodeTagged Cat K r (Record.faceContent r fB))
    (xD := Record.nodeTagged Cat K r (Record.faceContent r fD))
  have p6 : mgPorts o₁ o₂ o₅ o₃ o₆ (Cat.ports r.program tB) (Cat.ports r.program tD) = Cat.ports r.program t₆ := by
    unfold mgPorts; rw [p5]; exact (closeItems_ports h₆' i5).2
  -- the readings of the two faces through the steps
  have p0lt : ∀ {n : ℕ} {b : Bool} {p p₀ : ℕ}, CloseNode r.program n b p p₀ → p < r.program.length →
      p₀ < r.program.length := by
    intro n b p p₀ hcn hp
    rcases hcn with ⟨-, rfl⟩ | ⟨-, -, hd⟩
    · exact hp
    · exact (List.getElem?_eq_some_iff.mp hd).1
  have rtLen : (rootItems (r₀.mgRoot i vis)).length ≤ 1 := by
    unfold rootItems; cases r₀.mgRoot i vis <;> simp
  have hpre : DP <+: Record.faceReading (r₀.mgFD i) := by
    rw [hDP]
    unfold Record.mgDiskPre
    split
    · exact List.takeWhile_prefix _
    · exact List.nil_prefix
  have hS3g : ∀ t, o₃ = some t → ∃ κ p p₀ post, S = [⟨κ, some true, p⟩] ∧ rest = ⟨κ, some false, p⟩ :: post ∧
      post ++ DP = rootItems (r₀.mgRoot i vis) ∧ t.2.1 = (Cat.flatAddr r.program p₀, true) ∧
      CloseNode r.program r₀.program.length (r.itemInv ⟨κ, some true, p⟩) p p₀ ∧ p₀ < r.program.length := by
    intro t ht
    obtain ⟨it, hSit, p₀, hy, hcn, -⟩ := hY3 t ht
    obtain ⟨κ, p, -, hit, post, hrd, hperm⟩ := hsh.far it hSit
    subst hit
    have hp : p < r.program.length :=
      lt_of_lt_of_le (nUS ⟨κ, some true, p⟩ (List.mem_append_right _ (by rw [hSit]; simp))) hlen
    exact ⟨κ, p, p₀, post, hSit, by rw [hrest, hrd, List.drop_left], eq_of_perm_length_le_one hperm rtLen, hy,
      hcn, p0lt hcn hp⟩
  have hbareg : o₃ = none → S = [] ∧ rest ++ DP = rootItems (r₀.mgRoot i vis) := by
    intro h0
    have hS0 := ho₃.mp h0
    refine ⟨hS0, ?_⟩
    have hb := hsh.bare hS0
    rw [hrest, drop_append_prefix_one (by rw [hb]; exact rtLen) hpre, hb]
  have newFacts : ∀ q, r₀.program.length ≤ q → q < R.program.length →
      0 < Cat.qLen R.program (Cat.flatAddr R.program q) →
      (∀ B B', OccAtO Cat r.program (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr r.program q) B →
        OccAtO Cat r.program (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr r.program q) B' →
        ChainO Cat r.program (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr r.program q) B B') ∧
      (∀ B, OccAtO Cat r.program (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr r.program q) B →
        ∃ a, R.program[q]? = some (.dual a)) := by
    intro q hq0 hq1 hQ
    have p0lt : ∀ {n : ℕ} {b : Bool} {p p₀ : ℕ}, CloseNode r.program n b p p₀ → p < r.program.length →
        p₀ < r.program.length := by
      intro n b p p₀ hcn hp
      rcases hcn with ⟨-, rfl⟩ | ⟨-, -, hd⟩
      · exact hp
      · exact (List.getElem?_eq_some_iff.mp hd).1
    have inB : ∀ it ∈ tB, it.InProgram r₀.program := fun it hit =>
      Record.exprLegs_inProgram K r₀ hS.typed _ _ lB it (List.mem_append_right _ hit)
    have inD : ∀ it ∈ tD, it.InProgram r₀.program := fun it hit =>
      Record.exprLegs_inProgram K r₀ hS.typed _ _ lD it (List.mem_append_right _ hit)
    have hnew : ∀ t : List Item, (∀ it ∈ t, it ∈ tB ∨ it ∈ tD) → ∀ w ∈ Cat.ports r.program t,
        portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w = [] := by
      intro t ht w hw
      have hin : ∀ it ∈ t, it.InProgram r₀.program := fun it hit => by
        rcases ht it hit with h | h
        · exact inB it h
        · exact inD it h
      rw [PlusCatalogue.ports_ren (Record.ProgGrow.prog_ext E.cat E.inv E.grow) t hin] at hw
      obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
      exact portOccs_outside E.ren (E.newAddr hq0 hq1) _ _
    have m1 := rotItems_mem h₁'
    have m2 := rotItems_mem h₂'
    have m4 := closeItems_mem h₃'
    have m5 := rotItems_mem h₅'
    have m6 := closeItems_mem h₆'
    have s12 : ∀ it ∈ t₁ ++ t₂, it ∈ tB ∨ it ∈ tD := fun it hit => by
      rcases List.mem_append.mp hit with h | h
      · exact .inl (m1 it h)
      · exact .inr (m2 it h)
    have s5 : ∀ it ∈ t₅, it ∈ tB ∨ it ∈ tD := fun it hit => s12 it (m4 it (m5 it hit))
    have s6 : ∀ it ∈ t₆, it ∈ tB ∨ it ∈ tD := fun it hit => s5 it (m6 it hit)
    have noTgt : ∀ {x : CExpr P.R.signature} {W : List (ℕ × Bool)} (t : List Item),
        (∀ it ∈ t, it ∈ tB ∨ it ∈ tD) → W = Cat.ports r.program t → ∀ L w R kd TB,
        TgtBlockAt (Cat := Cat) (ws := r.program) x W (Cat.flatAddr r.program q) TB L w R kd → False := by
      intro x W t ht hW L w R kd TB hTB
      have hw : w ∈ Cat.ports r.program t := by rw [← hW, hTB.1]; simp
      have := hTB.2.1
      rw [hnew t ht w hw] at this
      exact absurd this List.not_mem_nil
    have c₃' : CapMeets (Cat := Cat) (ws := r.program)
        (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) o₃
        (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD)) (Cat.flatAddr r.program q)
        (MgInhT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ (Cat.flatAddr r.program q)) :=
      fun _ _ _ _ L w R kd TB hTB _ => (noTgt (t₁ ++ t₂) s12 p12 L w R kd TB hTB).elim
    have c₆' : CapMeets (Cat := Cat) (ws := r.program)
        (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) o₆
        (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD))))
        (Cat.flatAddr r.program q)
        (MgInh5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (Cat.flatAddr r.program q)) :=
      fun _ _ _ _ L w R kd TB hTB _ => (noTgt t₅ s5 p5 L w R kd TB hTB).elim
    have fr := merge_fresh hQ sB sD f₁ f₂ f₃ f₅ f₆ c₃' c₆'
    -- every occurrence is chained to a bend
    have oldNo : ∀ (c : ℕ) (X : OccBlock), ¬ OccAtO Cat r.program (Record.nodeTagged Cat K r c) 0
        (Cat.flatAddr r.program q) X := by
      intro c X hX
      rw [E.taggedAll c] at hX
      exact (E.newAbsent hq0 hq1 _).2 X hX
    have toCap : ∀ X, OccAtO Cat r.program (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr r.program q) X →
        ∃ C, ((∃ t, o₃ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 ∧
            C = shiftB (Cat.rotOShift r.program o₅) (capBlock (Cat := Cat) (ws := r.program)
              (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
                (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) t.1 kd)) ∨
          (∃ t, o₆ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 ∧
            C = capBlock (Cat := Cat) (ws := r.program)
              (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
                (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) t.1 kd)) ∧
        ChainO Cat r.program (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr r.program q) X C := by
      intro X hX
      rcases fr X hX with ⟨C, hI, hch⟩ | ⟨L, w, R, kd, TB, ht, -⟩
      · rcases hI with ⟨B₀, h₀, -⟩ | ⟨B₀, h₀, -⟩ | h3 | h6
        · exact (oldNo _ B₀ h₀).elim
        · exact (oldNo _ B₀ h₀).elim
        · exact ⟨C, .inl h3, hch⟩
        · exact ⟨C, .inr h6, hch⟩
      · exact (noTgt t₆ s6 p6 L w R kd TB ht).elim
    -- the bends of the two closings read the new node at most once
    have nS : ∀ it ∈ S, it.node < r₀.program.length := fun it h => nUS it (List.mem_append_right _ h)
    have capEq : ∀ C C', ((∃ t, o₃ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram r.program)
          (Cat.flatAddr r.program q) t.2.1 ∧ C = shiftB (Cat.rotOShift r.program o₅) (capBlock (Cat := Cat)
            (ws := r.program) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) t.1 kd)) ∨
        (∃ t, o₆ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 ∧
          C = capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program
            (Record.nodeTagged Cat K r (Record.faceContent r fB))
            (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) t.1 kd)) →
        ((∃ t, o₃ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram r.program)
          (Cat.flatAddr r.program q) t.2.1 ∧ C' = shiftB (Cat.rotOShift r.program o₅) (capBlock (Cat := Cat)
            (ws := r.program) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) t.1 kd)) ∨
        (∃ t, o₆ = some t ∧ ∃ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 ∧
          C' = capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program
            (Record.nodeTagged Cat K r (Record.faceContent r fB))
            (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) t.1 kd)) → C = C' := by
      have b3 : ∀ t, o₃ = some t → ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 →
          ∃ p₀, p₀ = q ∧ p₀ < (r₀.mergeOp i vis ops).program.length ∧
            ∀ kd', kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 → kd' = kd := by
        intro t ht kd hk
        obtain ⟨it, hSit, p₀, hy, hcn, hlt0⟩ := hY3 t ht
        rw [hy] at hk ⊢
        have hit : it.node < r₀.program.length := nS it (by rw [hSit]; simp)
        obtain ⟨he, -, hu⟩ := bend_portOccs_fresh hFc hBR hcn (by omega) hq1 (p0lt hcn (by omega)) hk
        exact ⟨p₀, he, hlt0, hu⟩
      have b6 : ∀ t, o₆ = some t → ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 →
          ∃ p₀, p₀ = q ∧ (r₀.mergeOp i vis ops).program.length ≤ p₀ ∧
            ∀ kd', kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 → kd' = kd := by
        intro t ht kd hk
        obtain ⟨ρ, hρ, p₀, hy, hcn⟩ := hY6 t ht
        rw [hy] at hk ⊢
        have hρlt := Record.mgRoot_node_lt K hS hsh hρ
        obtain ⟨he, hn, hu⟩ := bend_portOccs_fresh hFc hBR hcn (by omega) hq1 (p0lt hcn (by omega)) hk
        exact ⟨p₀, he, hn, hu⟩
      rintro C C' (⟨t, ht, kd, hk, rfl⟩ | ⟨t, ht, kd, hk, rfl⟩) (⟨t', ht', kd', hk', rfl⟩ | ⟨t', ht', kd', hk', rfl⟩)
      · rw [ht] at ht'; cases ht'
        obtain ⟨-, -, -, hu⟩ := b3 t ht kd hk
        rw [hu kd' hk']
      · obtain ⟨p₀, h1, h2, -⟩ := b3 t ht kd hk
        obtain ⟨p₁, h3, h4, -⟩ := b6 t' ht' kd' hk'
        omega
      · obtain ⟨p₀, h1, h2, -⟩ := b6 t ht kd hk
        obtain ⟨p₁, h3, h4, -⟩ := b3 t' ht' kd' hk'
        omega
      · rw [ht] at ht'; cases ht'
        obtain ⟨-, -, -, hu⟩ := b6 t ht kd hk
        rw [hu kd' hk']
    refine ⟨fun B B' hB hB' => ?_, fun B hB => ?_⟩
    · obtain ⟨C, hC, hch⟩ := toCap B hB
      obtain ⟨C', hC', hch'⟩ := toCap B' hB'
      rw [capEq C C' hC hC'] at hch
      exact hch.trans _ _ _ (Relation.EqvGen.symm _ _ hch')
    · obtain ⟨C, hC, -⟩ := toCap B hB
      rcases hC with ⟨t, ht, kd, hk, -⟩ | ⟨t, ht, kd, hk, -⟩
      · obtain ⟨it, hSit, p₀, hy, hcn, -⟩ := hY3 t ht
        rw [hy] at hk
        have hit : it.node < r₀.program.length := nS it (by rw [hSit]; simp)
        obtain ⟨he, -, -⟩ := bend_portOccs_fresh hFc hBR hcn (by omega) hq1 (p0lt hcn (by omega)) hk
        subst he
        rcases hcn with ⟨-, he⟩ | ⟨-, -, hd⟩
        · omega
        · exact ⟨_, hd⟩
      · obtain ⟨ρ, hρ, p₀, hy, hcn⟩ := hY6 t ht
        rw [hy] at hk
        have hρlt := Record.mgRoot_node_lt K hS hsh hρ
        obtain ⟨he, -, -⟩ := bend_portOccs_fresh hFc hBR hcn (by omega) hq1 (p0lt hcn (by omega)) hk
        subst he
        rcases hcn with ⟨-, he⟩ | ⟨-, -, hd⟩
        · omega
        · exact ⟨_, hd⟩

  refine ⟨o₁, o₂, o₅, o₃, o₆, tB, tD, t₆, hl6, by rw [hform6, hform5]; rfl, by rw [hxB, hxD]; exact hmr.1,
    by rw [hxB, hxD]; exact hmr.2, p6, by rw [hxB, hxD]; exact hmt, by rw [hxB, hxD]; exact hmk, ?_, ?_, ?_, ?_, ?_,
    ⟨hlB, hlD, by rw [hxB]; exact sB, by rw [hxD]; exact sD, f₁, f₂, f₃, f₅, f₆, hY3, hY6, fun q hq0 hq1 hQ B hB => by rw [hxB, hxD] at hB; exact (newFacts q hq0 hq1 hQ).2 B hB⟩, ho₆⟩
  intro q hq hpos
  have hpos' : 0 < Record.itemLen Cat r q := by rw [Record.ProgGrow.itemLen grow hq]; exact hpos
  have hql : q < r.program.length := by omega
  have bB := backRep_face (Cat := Cat) (K := K) (r := r) (f := fB) (W := Cat.ports r.program tB) hql hpos'
  have bD := backRep_face (Cat := Cat) (K := K) (r := r) (f := fD) (W := Cat.ports r.program tD) hql hpos'
  rw [hxB, hxD]
  have hQ : 0 < Cat.qLen r.program (Cat.flatAddr r.program q) := qLen_pos hql hpos'
  have lB' := rB.slots.2.1.trans rB.slots.1
  have lD' := rD.slots.2.1.trans rD.slots.1
  have p0lt : ∀ {n : ℕ} {b : Bool} {p p₀ : ℕ}, CloseNode r.program n b p p₀ → p < r.program.length →
      p₀ < r.program.length := by
    intro n b p p₀ hcn hp
    rcases hcn with ⟨-, rfl⟩ | ⟨-, -, hd⟩
    · exact hp
    · exact (List.getElem?_eq_some_iff.mp hd).1
  -- the first closing
  have hS3 : ∀ t, o₃ = some t → ∃ κ p p₀ post, S = [⟨κ, some true, p⟩] ∧ rest = ⟨κ, some false, p⟩ :: post ∧
      (κ, p) ∈ Record.crossingItems r ∧ t.2.1 = (Cat.flatAddr r.program p₀, true) ∧
      CloseNode r.program r₀.program.length (r.itemInv ⟨κ, some true, p⟩) p p₀ ∧ p₀ < r.program.length ∧
      p < r.program.length := by
    intro t ht
    obtain ⟨it, hSit, p₀, hy, hcn, -⟩ := hY3 t ht
    obtain ⟨κ, p, post, -, hit, hrd, -, hcross⟩ := mg_far_shape K hS hsh hSit
    subst hit
    have hp : p < r.program.length := by
      exact lt_of_lt_of_le (nUS ⟨κ, some true, p⟩ (List.mem_append_right _ (by rw [hSit]; simp))) hlen
    refine ⟨κ, p, p₀, post, hSit, ?_, by rw [Record.ProgGrow.crossings grow]; exact hcross, hy, hcn,
      p0lt hcn hp, hp⟩
    rw [hrest, hrd, List.drop_left]
  have c₃ := mg_c3 (r := r) hFc hBR hk rB rD bB bD sB sD h₁' n₁ h₂' n₂ h₃' hS3 hq hql hpos'
  -- the closing of the dead root
  have c₆ : CapMeets (Cat := Cat) (ws := r.program)
      (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) o₆
      (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD))))
      (Cat.flatAddr r.program q)
      (MgInh5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (Cat.flatAddr r.program q)) := by
    intro t M ht6
    obtain ⟨ρ, hρ, p₀, hy, hcn⟩ := hY6 t ht6
    have hd : ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0 := by
      by_contra hne
      have h0 := ho₆.mpr (fun ρ' hρ' => by rw [hρ] at hρ'; cases hρ'; exact hne)
      rw [h0] at ht6; cases ht6
    obtain ⟨-, hhead⟩ := ht.dead ρ hρ hd
    obtain ⟨V', hV'⟩ : ∃ V', V = ⟨ρ.1, some true, ρ.2.1⟩ :: V' := by
      rw [hV]
      cases h : r₀.mgV i vis with
      | nil => rw [h] at hhead; simp at hhead
      | cons b V' => rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
    have hroot : rootItems (r₀.mgRoot i vis) = [⟨ρ.1, some false, ρ.2.1⟩] := by rw [hρ]; rfl
    have hS3' : ∀ t, o₃ = some t → ∃ κ p p₀ post, S = [⟨κ, some true, p⟩] ∧ rest = ⟨κ, some false, p⟩ :: post ∧
        post ++ DP = [⟨ρ.1, some false, ρ.2.1⟩] ∧ t.2.1 = (Cat.flatAddr r.program p₀, true) ∧
        CloseNode r.program r₀.program.length (r.itemInv ⟨κ, some true, p⟩) p p₀ ∧ p₀ < r.program.length := by
      intro t' ht'
      obtain ⟨κ, p, p₁, post, hSs, hr', -, hy', hcn', hp₁, -⟩ := hS3 t' ht'
      obtain ⟨κ', p', -, hit', post', hrd', hperm⟩ := hsh.far _ hSs
      simp only [RItem.mk.injEq] at hit'
      obtain ⟨rfl, -, rfl⟩ := hit'
      have hpp : post' = post := by
        have h1 : rest = ⟨κ, some false, p⟩ :: post' := by rw [hrest, hrd', List.drop_left]
        rw [hr'] at h1; exact (List.cons.inj h1).2.symm
      subst hpp
      refine ⟨κ, p, p₁, post', hSs, hr', ?_, hy', hcn', hp₁⟩
      rw [← hroot]
      exact eq_of_perm_length_le_one hperm (by rw [hroot]; simp)
    have hbare : o₃ = none → S = [] ∧ rest ++ DP = [⟨ρ.1, some false, ρ.2.1⟩] := by
      intro h0
      have hS0 := ho₃.mp h0
      refine ⟨hS0, ?_⟩
      have hb := hsh.bare hS0
      rw [hroot] at hb
      have hpre : DP <+: Record.faceReading (r₀.mgFD i) := by
        rw [hDP]
        unfold Record.mgDiskPre
        split
        · exact List.takeWhile_prefix _
        · exact List.nil_prefix
      rw [hrest, drop_append_prefix_one (by rw [hb]; simp) hpre, hb]
    obtain ⟨r5, p5'⟩ := mg_track5 (r := r) hFc hBR rB rD h₁' n₁ h₂' n₂ h₃' h₅' n₅ hS3' hbare
    rw [show U ++ [(⟨ρ.1, some false, ρ.2.1⟩ : RItem)] ++ V = U ++ ⟨ρ.1, some false, ρ.2.1⟩ :: V by simp] at r5
    have b5 := merge_back5 (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) hQ sB sD f₁ f₂ f₃ f₅ lB' lD' bB bD
    have hcross : (ρ.1, ρ.2.1) ∈ Record.crossingItems r := by
      rw [Record.ProgGrow.crossings grow]; exact mgRoot_mem hρ
    have hρlt : ρ.2.1 < r.program.length := by have := Record.mgRoot_node_lt K hS hsh hρ; omega
    refine mg_c6 (r := r) hFc hBR hk r5 p5' b5 h₆' (n := (r₀.mergeOp i vis ops).program.length)
      (fun t' ht' => ?_) (by omega) hql hpos' t M ht6
    obtain ⟨ρ', hρ', p₁, hy', hcn'⟩ := hY6 t' ht'
    rw [hρ] at hρ'; cases hρ'
    exact ⟨ρ.1, ρ.2.1, p₁, V', rfl, hV', hcross, hy', hcn', p0lt hcn' hρlt, hρlt⟩
  exact merge_fresh hQ sB sD f₁ f₂ f₃ f₅ f₆ c₃ c₆

  -- the nodes appended by the merge
  · intro q hq0 hq1 hQ B B' hB hB'
    rw [hxB, hxD] at hB hB' ⊢
    exact (newFacts q hq0 hq1 hQ).1 B B' hB hB'
  -- the reading of the target of the merged content
  · rw [hxB, hxD]
    obtain ⟨r5, -⟩ := mg_track5 (r := r) (Rt := rootItems (r₀.mgRoot i vis)) hFc hBR rB rD h₁' n₁ h₂' n₂ h₃' h₅' n₅
      hS3g hbareg
    cases o₆ with
    | none =>
      simp only [CloseItems] at h₆'
      subst h₆'
      exact ⟨_, r5, fun _ => rfl, fun t ht => absurd ht (by simp)⟩
    | some t =>
      obtain ⟨ρ, hρ, p₀, hy, hcn⟩ := hY6 t rfl
      have hd : ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0 := by
        by_contra hne
        have h0 := ho₆.mpr (fun ρ' hρ' => by rw [hρ] at hρ'; cases hρ'; exact hne)
        cases h0
      obtain ⟨-, hhead⟩ := ht.dead ρ hρ hd
      obtain ⟨V', hV'⟩ : ∃ V', V = ⟨ρ.1, some true, ρ.2.1⟩ :: V' := by
        rw [hV]
        cases h : r₀.mgV i vis with
        | nil => rw [h] at hhead; simp at hhead
        | cons b V' => rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
      have hroot : rootItems (r₀.mgRoot i vis) = [⟨ρ.1, some false, ρ.2.1⟩] := by rw [hρ]; rfl
      rw [hroot, hV', show U ++ [(⟨ρ.1, some false, ρ.2.1⟩ : RItem)] ++ (⟨ρ.1, some true, ρ.2.1⟩ :: V') =
        U ++ ⟨ρ.1, some false, ρ.2.1⟩ :: ⟨ρ.1, some true, ρ.2.1⟩ :: V' by simp] at r5
      obtain ⟨A, y, B⟩ := t
      simp only at hy
      subst hy
      have hρlt : ρ.2.1 < r.program.length := by have := Record.mgRoot_node_lt K hS hsh hρ; omega
      have hab : ∀ p', (Cat.flatAddr r.program p₀, true).1 = Cat.flatAddr r.program p' → p' < r.program.length →
          (r.itemWord ⟨ρ.1, some false, ρ.2.1⟩ ++ r.itemWord ⟨ρ.1, some true, ρ.2.1⟩).length =
            2 * (r.program.word p').length := by
        intro p' h1 h2
        rw [List.length_append, itemWord_side_length, itemWord_side_length,
          closeNode_wordLen hFc hBR hcn (p0lt hcn hρlt) p' h1 h2]
        have e : (R.program.word ρ.2.1).length = (r.program.word ρ.2.1).length := rfl
        omega
      obtain ⟨r6, -⟩ := r5.close h₆' hab
      exact ⟨U ++ V', r6, fun h => absurd h (by simp), fun t' _ => ⟨ρ, V', hρ, hV', rfl⟩⟩
  -- the old occurrences at the target of the merged content
  · intro q hq hpos
    rw [hxB, hxD]
    have hpos' : 0 < Record.itemLen Cat r q := by rw [Record.ProgGrow.itemLen grow hq]; exact hpos
    have hql : q < r.program.length := by omega
    have hQ : 0 < Cat.qLen r.program (Cat.flatAddr r.program q) := qLen_pos hql hpos'
    have bB := backRep_face (Cat := Cat) (K := K) (r := r) (f := fB) (W := Cat.ports r.program tB) hql hpos'
    have bD := backRep_face (Cat := Cat) (K := K) (r := r) (f := fD) (W := Cat.ports r.program tD) hql hpos'
    have lB' := rB.slots.2.1.trans rB.slots.1
    have lD' := rD.slots.2.1.trans rD.slots.1
    have b5 := merge_back5 (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) hQ sB sD f₁ f₂ f₃ f₅ lB' lD' bB bD
    have lT : (((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).map
        (WPos.content fB)).rotate (Cat.rotOLen r.program o₁) ++
        ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).map
          (WPos.content fD)).rotate (Cat.rotOLen r.program o₂)).length =
        Cat.pLen r.program (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD)) := by
      rw [List.length_append, List.length_rotate, List.length_rotate, lB', lD', pLen_append, pLen_rotOPorts f₁,
        pLen_rotOPorts f₂]
    have l5 := length_closeOTgt f₃ lT
    rw [← List.length_rotate (n := Cat.rotOLen r.program o₅), ← pLen_rotOPorts f₅] at l5
    have b6 := b5.closeO' f₆ l5
    rw [← p6]
    exact b6.mono fun B hB => by
      obtain ⟨B₀, hB₀ | ⟨t, ht, kd, hkd, rfl⟩, rfl⟩ := hB
      · rcases hB₀ with ⟨B₁, h1, rfl⟩ | ⟨B₁, ⟨B₂, h2, rfl⟩, rfl⟩
        · exact .inl ⟨B₁, h1, rfl⟩
        · exact .inr (.inl ⟨B₂, h2, rfl⟩)
      · exact .inr (.inr (.inl ⟨t, ht, kd, hkd, rfl⟩))
  -- the letters of the readings through the steps
  · obtain ⟨s5, z5, reg3⟩ := mg_slots5 (r := r) (Rt := rootItems (r₀.mgRoot i vis)) hFc hBR rB.slotTrack rD.slotTrack
      h₁' n₁ h₂' n₂ h₃' h₅' n₅ hS3g hbareg
    have rsB : Record.readingSlots Cat r fB = Record.itemSlots Cat r (U ++ S ++ V) := by
      rw [readingSlots_eq_itemSlots]; exact congrArg _ hrdB
    have rsD : Record.readingSlots Cat r fD = Record.itemSlots Cat r (DP ++ rest) := by
      rw [readingSlots_eq_itemSlots]; exact congrArg _ hrdD
    have iv : (tgtL (Cat.plusProgram r.program) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) 0).map
        (mgBackT Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) =
        ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).map (WPos.content fB)).rotate (Cat.rotOLen r.program o₁) ++
          ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).map (WPos.content fD)).rotate (Cat.rotOLen r.program o₂) := by
      have e : mgBackT Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ = fun u =>
          if u.1 < leafCount (Cat.rotO r.program o₁ (Record.nodeTagged Cat K r (Record.faceContent r fB))) then
            (WPos.content fB ∘ Cat.rotOBack r.program o₁ (Record.nodeTagged Cat K r (Record.faceContent r fB))) u
          else (WPos.content fD ∘ Cat.rotOBack r.program o₂ (Record.nodeTagged Cat K r (Record.faceContent r fD)))
            (unshiftL (leafCount (Cat.rotO r.program o₁ (Record.nodeTagged Cat K r (Record.faceContent r fB)))) u) := rfl
      simp only [mgT]
      rw [e, tgtL_tensor_back]
      exact congrArg₂ (· ++ ·) (tgtL_rotO_back' sB f₁) (tgtL_rotO_back' sD f₂)
    have v : (tgtL (Cat.plusProgram r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) 0).map
        (mgBack5 Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) =
        (closeOTgt Cat r.program o₃
          (((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).map (WPos.content fB)).rotate (Cat.rotOLen r.program o₁) ++
          ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).map (WPos.content fD)).rotate (Cat.rotOLen r.program o₂))).rotate
          (Cat.rotOLen r.program o₅) := by
      have sT := (sB.rotO f₁).tensor (sD.rotO f₂)
      have s3 := sT.closeO f₃
      simp only [mgZ5, mgBack5, mgBack3, mgZ3]
      exact (tgtL_rotO_back' s3 f₅).trans (congrArg (fun l => l.rotate (Cat.rotOLen r.program o₅))
        ((tgtL_closeO_back' sT f₃).trans (congrArg (closeOTgt Cat r.program o₃) iv)))
    refine ⟨ho₃, by rw [hxB, hxD]; exact iv, by rw [hxB, hxD]; exact v, by rw [rsB, rsD]; exact z5,
      fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨κ, p, X₁, X₂, h1, h2, h3, h4⟩ := reg3 t ht
      exact ⟨κ, p, X₁, X₂, h1, by rw [rsB, rsD]; exact h2, h3, h4⟩
    · subst ht
      obtain ⟨ρ, hρ, p₀, hy, hcn⟩ := hY6 t rfl
      have hd : ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0 := by
        by_contra hne
        have h0 := ho₆.mpr (fun ρ' hρ' => by rw [hρ] at hρ'; cases hρ'; exact hne)
        cases h0
      obtain ⟨-, hhead⟩ := ht.dead ρ hρ hd
      obtain ⟨V', hV'⟩ : ∃ V', V = ⟨ρ.1, some true, ρ.2.1⟩ :: V' := by
        rw [hV]
        cases h : r₀.mgV i vis with
        | nil => rw [h] at hhead; simp at hhead
        | cons b V' => rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
      have hroot : rootItems (r₀.mgRoot i vis) = [⟨ρ.1, some false, ρ.2.1⟩] := by rw [hρ]; rfl
      rw [hroot, hV', show U ++ [(⟨ρ.1, some false, ρ.2.1⟩ : RItem)] ++ (⟨ρ.1, some true, ρ.2.1⟩ :: V') =
        U ++ ⟨ρ.1, some false, ρ.2.1⟩ :: ⟨ρ.1, some true, ρ.2.1⟩ :: V' by simp] at s5
      obtain ⟨A, y, B⟩ := t
      simp only at hy
      subst hy
      have hρlt : ρ.2.1 < r.program.length := by have := Record.mgRoot_node_lt K hS hsh hρ; omega
      have hab : ∀ p', (Cat.flatAddr r.program p₀, true).1 = Cat.flatAddr r.program p' → p' < r.program.length →
          (r.itemWord ⟨ρ.1, some false, ρ.2.1⟩ ++ r.itemWord ⟨ρ.1, some true, ρ.2.1⟩).length =
            2 * (r.program.word p').length := by
        intro p' h1 h2
        rw [List.length_append, itemWord_side_length, itemWord_side_length,
          closeNode_wordLen hFc hBR hcn (p0lt hcn hρlt) p' h1 h2]
        have e : (R.program.word ρ.2.1).length = (r.program.word ρ.2.1).length := rfl
        omega
      obtain ⟨-, lA, lM⟩ := s5.close h₆' hab
      exact ⟨ρ, V', hρ, hV', lA, lM⟩


/-- **The merged content against the two old contents** (`Record.mergeFresh'` without the letters of the
readings), with the closing of the dead root present exactly when the root crossing keeps no leaf. -/
theorem Record.mergeFresh {letters : List ℕ} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program) (hFc : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt)
    (hcov : r₀.Covered Cat K) (hsh : MergeContentShape r₀ i vis) (ht : MergeTreeShape r₀ i vis)
    (hT : (r₀.mergeCloseRoot ops i vis).WellTyped K) (hBR : Backward (r₀.mergeCloseRoot ops i vis).program)
    (hc : FaceCover Cat K r₀) :
    ∃ (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
      (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (tB tD t₆ : List Item),
      (r₀.mergeCloseRoot ops i vis).exprLegs K
        (Record.faceContent (r₀.mergeCloseRoot ops i vis) (r₀.mgFaceIdx i)) = some ([], t₆) ∧
      Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis)
          (Record.faceContent (r₀.mergeCloseRoot ops i vis) (r₀.mgFaceIdx i)) =
        mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆ ∧
      RunRep Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (fun a b => (contentJoins Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) a b ∨
            contentJoins Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) a b) ∨
          (a, b) ∈ mergeCut Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (fun p => (∃ z, p = .content (r₀.faceIdx (r₀.graph.mgKz i)) z) ∨ ∃ z, p = .content (r₀.faceIdx i) z)
        (fun p => contentLetter Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) p ∨ contentLetter Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) p)
        (mergeBack Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) ∧
      StepState (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (mgPorts o₁ o₂ o₅ o₃ o₆ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD)) ∧
      mgPorts o₁ o₂ o₅ o₃ o₆ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB) (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD) = Cat.ports (r₀.mergeCloseRoot ops i vis).program t₆ ∧
      (tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0).map (mergeBack Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) =
        closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₆ ((closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃
          (((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++
            ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate
          (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅)) ∧
      MarkRep (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) (mergeBack Cat (r₀.mergeCloseRoot ops i vis).program (r₀.faceIdx (r₀.graph.mgKz i)) (r₀.faceIdx i) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
        (fun p l => (∃ e ∈ markers (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))), p = .content (r₀.faceIdx (r₀.graph.mgKz i)) (e.1, 0) ∧ l = e.2.1) ∨
          ∃ e ∈ markers (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))), p = .content (r₀.faceIdx i) (e.1, 0) ∧ l = e.2.1) ∧
      (∀ q < r₀.program.length, 0 < Record.itemLen Cat r₀ q →
        FreshRep (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program)
          (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
            (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
            (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆)
          (MgInh (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program)
            (xB := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
            (xD := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i)))
            (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) (o₆ := o₆)
            (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q))
          (mgPorts o₁ o₂ o₅ o₃ o₆ (Cat.ports (r₀.mergeCloseRoot ops i vis).program tB)
            (Cat.ports (r₀.mergeCloseRoot ops i vis).program tD))
          (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q)) ∧
      (∀ q, r₀.program.length ≤ q → q < (r₀.mergeCloseRoot ops i vis).program.length →
        0 < Cat.qLen (r₀.mergeCloseRoot ops i vis).program (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) → ∀ B B',
        OccAtO Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) B →
        OccAtO Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) B' →
        ChainO Cat (r₀.mergeCloseRoot ops i vis).program (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
          (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q) B B') ∧
      (∃ Xm : List RItem, ReadTrack Cat K ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) t₆ Xm
          (closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₆ ((closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃
          (((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++
            ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate
          (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅))) ∧
        (o₆ = none → Xm = r₀.mgU i ++ rootItems (r₀.mgRoot i vis) ++ r₀.mgV i vis) ∧
        (∀ t, o₆ = some t → ∃ ρ V', r₀.mgRoot i vis = some ρ ∧
          r₀.mgV i vis = ⟨ρ.1, some true, ρ.2.1⟩ :: V' ∧ Xm = r₀.mgU i ++ V')) ∧
      (∀ q < r₀.program.length, 0 < Record.itemLen Cat r₀ q →
        BackRep (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program) (mgZ6 Cat (r₀.mergeCloseRoot ops i vis).program (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) o₁ o₂ o₅ o₃ o₆) (Cat.ports (r₀.mergeCloseRoot ops i vis).program t₆) (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q)
          (MgInh (Cat := Cat) (ws := (r₀.mergeCloseRoot ops i vis).program)
            (xB := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i))))
            (xD := Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i)))
            (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) (o₆ := o₆)
            (Cat.flatAddr (r₀.mergeCloseRoot ops i vis).program q))
          (closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₆ ((closeOTgt Cat (r₀.mergeCloseRoot ops i vis).program o₃
          (((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx (r₀.graph.mgKz i)))) 0).map (WPos.content (r₀.faceIdx (r₀.graph.mgKz i)))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₁) ++
            ((tgtL (Cat.plusProgram (r₀.mergeCloseRoot ops i vis).program) (Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) (r₀.contentOf (r₀.faceIdx i))) 0).map (WPos.content (r₀.faceIdx i))).rotate (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₂))).rotate
          (Cat.rotOLen (r₀.mergeCloseRoot ops i vis).program o₅))) (Record.SlotOld Cat K ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) q)) ∧
      (o₆ = none ↔ ∀ ρ, r₀.mgRoot i vis = some ρ → ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves ≠ 0) := by
  obtain ⟨o₁, o₂, o₅, o₃, o₆, tB, tD, t₆, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, -, a13⟩ :=
    Record.mergeFresh' ops hl hold hFc hCat hNew hK hS hFs hcov hsh ht hT hBR hc
  exact ⟨o₁, o₂, o₅, o₃, o₆, tB, tD, t₆, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a13⟩

end SymPlGH.Paper.Section14Record

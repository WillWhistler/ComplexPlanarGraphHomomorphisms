module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerSigmaTau
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRun

/-!
# The items to the right of the focus during the scan

See Section 17. The invariant of the
scan of a walk describes the items to the right of the focus through the frames of the vertices
on the stack (`renderItems`): at the current vertex with `j` legs done `headItems`, at an
ancestor the items left by the leg it descended through (`frameItems`): the second leg of a
pair created with it, and the centre while it is present.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable (steps : List WalkStep)

/-- The legs of `w` before position `k`. -/
def legsBefore (w k : ℕ) : ℕ :=
  ((List.range k).filter fun j => vertexAt steps j = w ∧ isLegAt steps j = true).length

/-- The leg `i` of `u` is the first of a pair created at the centre. -/
def FirstOfPair (u i : ℕ) : Prop :=
  (if u = 0 then i % 2 = 0 else i % 2 = 1) ∧ i + 1 < legCount steps u

instance (u i : ℕ) : Decidable (FirstOfPair steps u i) := by unfold FirstOfPair; infer_instance

/-- The centre of `u` is present after its leg `i` is created. -/
def CentrePresent (u i : ℕ) : Prop :=
  1 ≤ legCount steps u ∧ (degreeAt steps u % 2 = 0 ∨ i + 1 < legCount steps u)

instance (u i : ℕ) : Decidable (CentrePresent steps u i) := by unfold CentrePresent; infer_instance

/-- The items left at `u` while its leg `i` is processed. -/
def frameItems (u i : ℕ) : List Item :=
  (if FirstOfPair steps u i then [Item.leg (!outN steps (legPos steps u i))] else []) ++
    (if CentrePresent steps u i then [Item.centre u] else [])

/-- The items at the current vertex `u` with `j` legs done. -/
def headItems (u j : ℕ) : List Item :=
  if j = 0 then
    (if u = 0 then [Item.centre 0]
     else if legCount steps u = 0 then []
     else [Item.leg (outN steps (legPos steps u 0)), Item.centre u])
  else frameItems steps u (j - 1)

/-- The items to the right of the focus before position `k`. -/
def renderItems (k : ℕ) : List Item :=
  match (stackState steps k).1 with
  | [] => []
  | u :: anc => headItems steps u (legsBefore steps u k) ++
      anc.flatMap fun w => frameItems steps w (legsBefore steps w k - 1)

/-- The letter of an item. -/
def itemLetter {N : ℕ} : Item → CompiledLetter N
  | .leg o => .odd o
  | .centre _ => .even

/-- The word of a scan state. -/
def ScanState.word {N : ℕ} {W : Type} (st : ScanState N W) : List (CompiledLetter N) :=
  st.lines.map CompiledLetter.ofLine ++ st.done.map (fun d => .odd d.2) ++ st.items.map itemLetter

variable {steps}

/-- The number of legs of `w` before step `k + 1` is the number before step `k`, plus one if step
    `k` is a leg at `w`. -/
theorem legsBefore_succ (w k : ℕ) :
    legsBefore steps w (k + 1) = legsBefore steps w k +
      if vertexAt steps k = w ∧ isLegAt steps k = true then 1 else 0 :=
  filter_range_succ_length _ k

/-- The leg index of step `k` is the number of earlier legs at its vertex. -/
theorem legIndex_eq (k : ℕ) : legIndex steps k = legsBefore steps (vertexAt steps k) k := rfl

/-- The leg count of a vertex is the number of legs before it in the whole step list. -/
theorem legCount_eq (u : ℕ) : legCount steps u = legsBefore steps u steps.length := rfl

/-- Without legs of `w` in `[k, k')`, the count does not change. -/
theorem legsBefore_eq_of_none {w k : ℕ} : ∀ k', k ≤ k' →
    (∀ j, k ≤ j → j < k' → ¬ (vertexAt steps j = w ∧ isLegAt steps j = true)) →
    legsBefore steps w k' = legsBefore steps w k := by
  intro k' hkk h
  induction k' with
  | zero => simp_all
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hkk with rfl | hlt
    · rfl
    · rw [legsBefore_succ, ih (by omega) (fun j h1 h2 => h j h1 (by omega))]
      simp only [h k' (by omega) (by omega), ↓reduceIte, Nat.add_zero]

variable (hv : ValidWalk steps)
include hv

/-- **All legs of a vertex come before its up step.** -/
theorem legsBefore_up {p : ℕ} (hp : p < steps.length) (h : tagAt steps p = 1) :
    legsBefore steps (vertexAt steps p) p = legCount steps (vertexAt steps p) := by
  set u := vertexAt steps p with hu
  have hgone : u ∉ (stackState steps (p + 1)).1 := by
    rw [stackState_succ_up hp h]
    have hvp := vertexAt_eq steps hp
    cases hs : (stackState steps p).1 with
    | nil => simp
    | cons a l =>
      rw [hs] at hvp
      simp only [List.headD_cons] at hvp
      simp only [List.tail_cons]
      rw [hu, hvp]
      exact head_not_mem_tail hv (le_of_lt hp) hs
  have hlt : u < (stackState steps (p + 1)).2 :=
    vertexAt_lt_next hv (show p < p + 1 by omega) (by omega)
  rw [legCount_eq]
  symm
  apply legsBefore_eq_of_none _ (le_of_lt hp)
  intro j hj1 hj2 ⟨hvj, hlj⟩
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
  · simp [isLegAt, h] at hlj
  · exact not_mem_stack_of_le hv hgone hlt j (by omega) (by omega) (hvj ▸ vertexAt_mem hv hj2)

/-- A vertex entered at a down step has no leg before it. -/
theorem legsBefore_child {d : ℕ} (hd : d < steps.length) :
    legsBefore steps (childAt steps d) (d + 1) = 0 := by
  unfold legsBefore
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj
  simp only [List.mem_range] at hj
  simp only [decide_eq_true_eq, not_and]
  intro hvj
  exfalso
  have := lt_of_lt_of_le ((stackGood_stackState hv j (by omega)).2.2.2 _ (vertexAt_mem hv (by omega)))
    (next_mono hv (show j ≤ d by omega) (le_of_lt hd))
  rw [next_eq_childAt hv d (le_of_lt hd)] at this
  omega

/-- At its up step a vertex sits directly on the stack it was pushed onto. -/
theorem stack_at_up {p : ℕ} (hp : p < steps.length) (h : tagAt steps p = 1) :
    (stackState steps p).1 = vertexAt steps p ::
      (stackState steps (downInto steps (vertexAt steps p))).1 := by
  obtain ⟨-, hd0, hdp, hdc⟩ := upOf_eq_of_up hv hp h
  set d := downInto steps (vertexAt steps p) with hd
  set u := vertexAt steps p with hu
  have hdm : d < steps.length := by omega
  obtain ⟨p', hdp', hp', htag', hvert', hstay, hgone⟩ := exit_exists hv hdm hd0
  have hpp : p' = p := by
    have h1 := upOf_eq_of_exit hv hdm hp' htag' hvert' hstay
    rw [hdc, (upOf_eq_of_up hv hp h).1] at h1
    exact h1.symm
  subst hpp
  rw [hdc] at hstay
  have hinv : ∀ j, d < j → j ≤ p' → ∃ pre, (stackState steps j).1 = pre ++ u :: (stackState steps d).1 ∧
      u ∉ pre := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (show d + 1 ≤ j + 1 by omega) with he | hlt
      · have hj : j = d := by omega
        subst hj
        refine ⟨[], ?_, by simp⟩
        rw [stackState_succ_down hdm hd0, next_eq_childAt hv d (le_of_lt hdm), hdc]
        rfl
      · obtain ⟨pre, hpre, hnu⟩ := ih (by omega) (by omega)
        have hjm : j < steps.length := by omega
        rcases tag_cases hv hjm with ht | ht | ht
        · refine ⟨(stackState steps j).2 :: pre, ?_, ?_⟩
          · rw [stackState_succ_down hjm ht, hpre]; rfl
          · simp only [List.mem_cons, not_or]
            refine ⟨fun e => ?_, hnu⟩
            have := (stackGood_stackState hv j (le_of_lt hjm)).2.2.2 u (by rw [hpre]; simp)
            omega
        · cases pre with
          | nil =>
            exfalso
            have hmem := hstay (j + 1) (by omega) (by omega)
            rw [stackState_succ_up hjm ht, hpre] at hmem
            simp only [List.nil_append, List.tail_cons] at hmem
            have := head_not_mem_tail hv (le_of_lt hjm)
              (show (stackState steps j).1 = u :: (stackState steps d).1 by simpa using hpre)
            exact this hmem
          | cons a pre =>
            refine ⟨pre, ?_, fun e => hnu (List.mem_cons_of_mem _ e)⟩
            rw [stackState_succ_up hjm ht, hpre]; rfl
        · exact ⟨pre, by rw [stackState_succ_leg hjm ht, hpre], hnu⟩
  obtain ⟨pre, hpre, hnu⟩ := hinv p' hdp' (le_refl _)
  have hvp := vertexAt_eq steps hp
  cases pre with
  | nil => simpa using hpre
  | cons a pre =>
    rw [hpre] at hvp
    simp only [List.cons_append, List.headD_cons] at hvp
    rw [← hu] at hvp
    exact absurd (hvp ▸ List.mem_cons_self) hnu

/-- Before step `k` the stack has the vertex of step `k` on top. -/
theorem stack_cons {k : ℕ} (hk : k < steps.length) :
    (stackState steps k).1 = vertexAt steps k :: (stackState steps k).1.tail := by
  have hne := (stackGood_stackState hv k (le_of_lt hk)).1
  rw [vertexAt_eq steps hk]
  cases h : (stackState steps k).1 with
  | nil => exact absurd h hne
  | cons a l => rfl

/-- Vertices below the top of the stack differ from the current vertex. -/
theorem tail_ne {k : ℕ} (hk : k < steps.length) {w : ℕ} (hw : w ∈ (stackState steps k).1.tail) :
    w ≠ vertexAt steps k := by
  intro e
  have := head_not_mem_tail hv (le_of_lt hk) (stack_cons hv hk)
  rw [e] at hw
  exact this hw

/-- **Render after a leg.** -/
theorem renderItems_leg {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 2) :
    renderItems steps k = headItems steps (vertexAt steps k) (legIndex steps k) ++
      (stackState steps k).1.tail.flatMap (fun w => frameItems steps w (legsBefore steps w k - 1)) ∧
    renderItems steps (k + 1) = headItems steps (vertexAt steps k) (legIndex steps k + 1) ++
      (stackState steps k).1.tail.flatMap (fun w => frameItems steps w (legsBefore steps w k - 1)) := by
  have hs := stack_cons hv hk
  have hl : isLegAt steps k = true := by simp [isLegAt, h]
  constructor
  · unfold renderItems; rw [hs]; rfl
  · unfold renderItems
    rw [stackState_succ_leg hk h, hs]
    simp only
    rw [legsBefore_succ]
    simp only [hl, and_self, ↓reduceIte]
    congr 1
    apply List.flatMap_congr
    intro w hw
    rw [legsBefore_succ]
    simp [Ne.symm (tail_ne hv hk hw)]

/-- **Render after a down step.** -/
theorem renderItems_down {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 0) :
    renderItems steps (k + 1) = headItems steps (childAt steps k) 0 ++
      frameItems steps (vertexAt steps k) (legIndex steps k) ++
      (stackState steps k).1.tail.flatMap (fun w => frameItems steps w (legsBefore steps w k - 1)) := by
  have hs := stack_cons hv hk
  have hl : isLegAt steps k = true := by simp [isLegAt, h]
  unfold renderItems
  rw [stackState_succ_down hk h, hs, next_eq_childAt hv k (le_of_lt hk)]
  simp only [List.flatMap_cons, List.append_assoc]
  rw [legsBefore_child hv hk, legsBefore_succ]
  simp only [hl, and_self, ↓reduceIte, Nat.add_sub_cancel, ← legIndex_eq]
  congr 2
  apply List.flatMap_congr
  intro w hw
  rw [legsBefore_succ]
  simp [Ne.symm (tail_ne hv hk hw)]

/-- **Render at an up step**: the items of the vertex left, then those after the step. -/
theorem renderItems_up {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 1) :
    renderItems steps k = headItems steps (vertexAt steps k) (legCount steps (vertexAt steps k)) ++
      renderItems steps (k + 1) := by
  have hs := stack_at_up hv hk h
  obtain ⟨-, hd0, hdk, -⟩ := upOf_eq_of_up hv hk h
  set d := downInto steps (vertexAt steps k) with hd
  have hdm : d < steps.length := by omega
  have hsd := stack_cons hv hdm
  have hl : isLegAt steps k = false := by simp [isLegAt, h]
  unfold renderItems
  rw [stackState_succ_up hk h, hs]
  simp only [List.tail_cons]
  rw [legsBefore_up hv hk h, hsd]
  simp only [List.flatMap_cons]
  have hk1 : ∀ w, legsBefore steps w (k + 1) = legsBefore steps w k := by
    intro w; rw [legsBefore_succ]; simp [hl]
  rw [hk1]
  have hpos : 1 ≤ legsBefore steps (vertexAt steps d) k := by
    have h1 := legsBefore_eq_of_none (steps := steps) (w := vertexAt steps d) (k := d + 1) (d + 1)
      le_rfl (by intro j _ _; omega)
    have h2 : legsBefore steps (vertexAt steps d) (d + 1) = legsBefore steps (vertexAt steps d) d + 1 := by
      rw [legsBefore_succ]; simp [isLegAt, hd0]
    have hmono : legsBefore steps (vertexAt steps d) (d + 1) ≤ legsBefore steps (vertexAt steps d) k :=
      filter_range_length_mono _ (by omega)
    omega
  simp only [headItems, show legsBefore steps (vertexAt steps d) k ≠ 0 by omega, ↓reduceIte]
  congr 2
  apply List.flatMap_congr
  intro w _
  rw [hk1]

section Orientation

variable (hl : LegsPaired steps)
include hl

/-- **The two legs created by an arm cup have opposite letters.** -/
theorem outN_pair {u i : ℕ} (hp : FirstOfPair steps u i) :
    outN steps (legPos steps u (i + 1)) = !outN steps (legPos steps u i) := by
  have hiK : i < legCount steps u := by have := hp.2; omega
  have hσ : sigmaN steps (legPos steps u i) = legPos steps u (i + 1) := by
    have hsp : sigmaPart steps (legPos steps u i) = some (legPos steps u (i + 1)) := by
      rw [sigmaPart_legPos hiK]
      obtain ⟨hpar, hlt⟩ := hp
      by_cases hu : u = 0
      · subst hu; simp only [↓reduceIte] at hpar ⊢; simp [hpar, hlt]
      · simp only [hu, ↓reduceIte] at hpar ⊢
        simp [show i ≠ 0 by omega, hpar, hlt]
    simp [sigmaN, hsp]
  rw [← hσ, outN_sigmaN hv hl (legPos_spec hiK).1]

/-- **The first leg of a vertex continues the strand of its parent.** -/
theorem outN_first_leg {d : ℕ} (hd : d < steps.length) (h : tagAt steps d = 0)
    (hK : 1 ≤ legCount steps (childAt steps d)) :
    outN steps (legPos steps (childAt steps d) 0) = outN steps d := by
  obtain ⟨p, hup, hdp, hp, htag, hvert⟩ := upOf_childAt hv hd h
  have hτ : tauN steps d = p := by simp [tauN, h, hup]
  have hσ : sigmaN steps p = legPos steps (childAt steps d) 0 := by
    have : sigmaPart steps p = some (legPos steps (childAt steps d) 0) := by
      rw [sigmaPart_up htag, hvert]; simp [hK]
    simp [sigmaN, this]
  rw [← hσ, outN_sigmaN hv hl hp, ← hτ, outN_tauN hv hl hd]
  simp

/-- The up step of a vertex has the letter opposite to the down step into it. -/
theorem outN_up {d : ℕ} (hd : d < steps.length) (h : tagAt steps d = 0) :
    outN steps (upOf steps (childAt steps d)) = !outN steps d := by
  obtain ⟨p, hup, -, -, -, -⟩ := upOf_childAt hv hd h
  have hτ : tauN steps d = upOf steps (childAt steps d) := by simp [tauN, h]
  rw [← hτ, outN_tauN hv hl hd]

end Orientation

end SymPlGH.Evaluation.Ordinary.TypedRecord

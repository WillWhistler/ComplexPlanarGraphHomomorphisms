module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentForms

/-!
# The unshaded bigon on records: the content beyond the stem, step by step (Theorem 14.10, `The content`)

The three steps of `vacBeyondStep` (rotation by the letters of `Y₁`, juxtaposition with `β_N`, rotation by the
letters of `Y₂`) give a sound form whose node reads, at `L₁ x L₂`, the old content at `L₁ L₂` times `β_N` at `x`
(`vacBeyond_sound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A rotation step, or none**: the facts of `vacRotStep` for any list of items. -/
theorem vacRotStep_sound' (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (r₀ : Record) (Y : List RItem)
    {rf : Record × BVForm} (hP : VacProg rf.1) (hf : rf.1.FormSoundAt K Kt rf.2) (hR : OptBank bank true rf.2.right)
    (hL : OptBank bank false rf.2.left)
    (hYn : ∀ it ∈ Y, it.node < rf.1.program.length ∧ rf.1.program.word it.node = r₀.program.word it.node)
    (hon : MagicBlocks.OnWord letters (Y.flatMap r₀.itemWord)) {R : Word}
    (hv : (nodeValue K rf.1 rf.2.node).tgt = Y.flatMap r₀.itemWord ++ R)
    (hJ : (nodeValue K rf.1 rf.2.map).tgt = Y.flatMap r₀.itemWord ++ R) (hg : Gen (nodeValue K rf.1 rf.2.map)) :
    (vacRotStep ops r₀ Y rf).1.FormSoundAt K Kt (vacRotStep ops r₀ Y rf).2 ∧
      (∀ A B : List ℕ, A.length = (Y.flatMap r₀.itemWord).length → B.length = R.length →
        (nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.node).f (B ++ A) [] =
          (nodeValue K rf.1 rf.2.node).f (A ++ B) []) ∧
      OptBank bank true (vacRotStep ops r₀ Y rf).2.right ∧ OptBank bank false (vacRotStep ops r₀ Y rf).2.left ∧
      (nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.node).tgt = R ++ Y.flatMap r₀.itemWord ∧
      (nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.map).tgt = R ++ Y.flatMap r₀.itemWord ∧
      Gen (nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.map) ∧
      VacProg (vacRotStep ops r₀ Y rf).1 ∧ rf.1.Extends (vacRotStep ops r₀ Y rf).1 ∧
      (vacRotStep ops r₀ Y rf).1.program.length ≤ rf.1.program.length + 2 * Y.length ∧
      (vacRotStep ops r₀ Y rf).1.exprs.length ≤ rf.1.exprs.length + 5 := by
  by_cases hY : Y = []
  · subst hY
    have e : vacRotStep ops r₀ [] rf = rf := by simp [vacRotStep]
    rw [e]
    simp only [List.flatMap_nil, List.nil_append, List.append_nil] at hv hJ ⊢
    refine ⟨hf, fun A B hA hB => ?_, hR, hL, hv, hJ, hg, hP, ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩, by simp, by simp⟩
    have : A = [] := List.length_eq_zero_iff.mp hA
    subst this; simp
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
      vacRotStep_sound hK hdim PL ops M hbl r₀ hY hP hf hR hL hYn hon hv hJ hg
    refine ⟨h₁, fun A B hA hB => ?_, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, ?_⟩
    · rw [h₂]
      exact rotateOut_f_split _ _ A B hA (by rw [hv]; simp [hA, hB]) []
    · have e : vacRotStep ops r₀ Y rf = ((rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1).pushExprs
          (rotateNodes ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1) rf.2
            (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y)),
          rotateForm ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1) rf.2
            (dualChain r₀ rf.1.program.length Y).2) := by
        unfold vacRotStep; rw [ite_eq_right hY]
      rw [e, Record.pushExprs_length]
      simp [rotateNodes, Record.vacPushWords]

/-- **The content beyond the stem after the three steps**, before it is stored: a sound form whose node reads the old
content with `β_N` at the place between `Y₁` and `Y₂`. -/
theorem vacBeyond_sound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (r₀ : Record) (Y₁ Y₂ : List RItem) {N pA : ℕ}
    {r : Record} {fm : BVForm} (hP : VacProg r) (hf : r.FormSoundAt K Kt fm) (hR : OptBank bank true fm.right)
    (hL : OptBank bank false fm.left) (hN : bank false N) (hpA : pA < r.program.length)
    (hpw : r.program.word pA = [K.wire N])
    (hYn : ∀ it ∈ Y₁ ++ Y₂, it.node < r.program.length ∧ r.program.word it.node = r₀.program.word it.node)
    (hon₁ : MagicBlocks.OnWord letters (Y₁.flatMap r₀.itemWord))
    (hon₂ : MagicBlocks.OnWord letters (Y₂.flatMap r₀.itemWord))
    (hv : (nodeValue K r fm.node).tgt = Y₁.flatMap r₀.itemWord ++ Y₂.flatMap r₀.itemWord)
    (hJ : (nodeValue K r fm.map).tgt = Y₁.flatMap r₀.itemWord ++ Y₂.flatMap r₀.itemWord)
    (hg : Gen (nodeValue K r fm.map)) :
    let rf := vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))
    rf.1.FormSoundAt K Kt rf.2 ∧
      (∀ L₁ L₂ : List ℕ, ∀ x : ℕ, L₁.length = (Y₁.flatMap r₀.itemWord).length →
        L₂.length = (Y₂.flatMap r₀.itemWord).length →
        (nodeValue K rf.1 rf.2.node).f (L₁ ++ x :: L₂) [] =
          (nodeValue K r fm.node).f (L₁ ++ L₂) [] * (K.fixedVal (ops.baseTag N) [] [K.wire N]).f [x] []) ∧
      OptBank bank true rf.2.right ∧ OptBank bank false rf.2.left ∧
      (nodeValue K rf.1 rf.2.node).tgt = Y₁.flatMap r₀.itemWord ++ K.wire N :: Y₂.flatMap r₀.itemWord ∧
      (nodeValue K rf.1 rf.2.map).tgt = Y₁.flatMap r₀.itemWord ++ K.wire N :: Y₂.flatMap r₀.itemWord ∧
      Gen (nodeValue K rf.1 rf.2.map) ∧ VacProg rf.1 ∧ r.Extends rf.1 ∧
      rf.1.program.length ≤ r.program.length + 2 * Y₁.length + 2 * Y₂.length + 4 ∧
      rf.1.exprs.length ≤ r.exprs.length + 17 := by
  intro rf
  -- the first rotation
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁⟩ := vacRotStep_sound' (R := Y₂.flatMap r₀.itemWord) hK hdim PL ops M hbl r₀ Y₁
    (rf := (r, fm)) hP hf hR hL (fun it hit => hYn it (List.mem_append_left _ hit)) hon₁ hv hJ hg
  set rf₁ := vacRotStep ops r₀ Y₁ (r, fm) with hrf₁
  simp only at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁
  -- the juxtaposition
  have hpA₁ : pA < rf₁.1.program.length := lt_of_lt_of_le hpA a₉.programLength_le
  have hpw₁ : rf₁.1.program.word pA = [K.wire N] := by rw [a₉.word pA hpA, hpw]
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := vacJuxtStep_sound hK hdim ops M hbl (rf := rf₁) a₈ a₁ a₃ a₄ hN hpA₁ hpw₁
    (by rw [a₅, a₆]) a₇
  set rf₂ := vacJuxtStep ops N pA rf₁ with hrf₂
  have hv₂ : (nodeValue K rf₂.1 rf₂.2.node).tgt =
      Y₂.flatMap r₀.itemWord ++ (Y₁.flatMap r₀.itemWord ++ [K.wire N]) := by
    rw [b₂]
    show (nodeValue K rf₁.1 rf₁.2.node).tgt ++ [K.wire N] = _
    rw [a₅, List.append_assoc]
  have hJ₂ : (nodeValue K rf₂.1 rf₂.2.map).tgt =
      Y₂.flatMap r₀.itemWord ++ (Y₁.flatMap r₀.itemWord ++ [K.wire N]) := by rw [← b₅, hv₂]
  have ext₂ : r.Extends rf₂.1 := ⟨by
    obtain ⟨m₁, e₁⟩ := a₉.program; obtain ⟨m₂, e₂⟩ := b₈.program
    exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩, by
    obtain ⟨m₁, e₁⟩ := a₉.exprs; obtain ⟨m₂, e₂⟩ := b₈.exprs
    exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩⟩
  -- the second rotation
  have hYn₂ : ∀ it ∈ Y₂, it.node < rf₂.1.program.length ∧ rf₂.1.program.word it.node = r₀.program.word it.node := by
    intro it hit
    obtain ⟨h₁, h₂⟩ := hYn it (List.mem_append_right _ hit)
    exact ⟨lt_of_lt_of_le h₁ ext₂.programLength_le, by rw [ext₂.word _ h₁, h₂]⟩
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁⟩ := vacRotStep_sound' (R := Y₁.flatMap r₀.itemWord ++ [K.wire N]) hK hdim PL ops M hbl
    r₀ Y₂ (rf := rf₂) b₇ b₁ b₃ b₄ hYn₂ hon₂ hv₂ hJ₂ b₆
  have hjl : rf₂.1.exprs.length = rf₁.1.exprs.length + 7 := by
    simp [hrf₂, vacJuxtStep, juxtNodes, Record.pushExprs_length, Record.vacPushWords, Record.pushExpr]
  have hjp : rf₂.1.program.length ≤ rf₁.1.program.length + 4 := by
    simp only [hrf₂, vacJuxtStep, Record.pushExprs_program, Record.pushExpr, Record.vacPushWords, List.length_append,
      wireNodes, List.length_map]
    have : ∀ o : Option ℕ, o.toList.length ≤ 1 := fun o => by cases o <;> simp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have t₁ := this (ops.gatherR rf₁.2.right rf₁.2.left none (some N))
    have t₂ := this (ops.gatherL rf₁.2.right rf₁.2.left none (some N))
    have t₃ := this rf₁.2.right
    have t₄ := this rf₁.2.left
    omega
  refine ⟨c₁, fun L₁ L₂ x h₁ h₂ => ?_, c₃, c₄, ?_, ?_, c₇, c₈, ?_, ?_, ?_⟩
  · have e := c₂ L₂ (L₁ ++ [x]) h₂ (by simp [h₁])
    rw [show L₁ ++ x :: L₂ = (L₁ ++ [x]) ++ L₂ by simp, e, b₂]
    simp only [NVal.tensor, List.take_nil, List.drop_nil]
    rw [a₅, show L₂ ++ (L₁ ++ [x]) = (L₂ ++ L₁) ++ [x] by simp, List.take_left' (by simp [h₁, h₂]),
      List.drop_left' (by simp [h₁, h₂]), a₂ L₁ L₂ h₁ h₂]
  · rw [c₅, List.append_assoc]; rfl
  · rw [c₆, List.append_assoc]; rfl
  · exact ⟨by
      obtain ⟨m₁, e₁⟩ := ext₂.program; obtain ⟨m₂, e₂⟩ := c₉.program
      exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩, by
      obtain ⟨m₁, e₁⟩ := ext₂.exprs; obtain ⟨m₂, e₂⟩ := c₉.exprs
      exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩⟩
  · change (vacRotStep ops r₀ Y₂ rf₂).1.program.length ≤ _
    omega
  · change (vacRotStep ops r₀ Y₂ rf₂).1.exprs.length ≤ _
    omega

end SymPlGH.Paper.Section14Record

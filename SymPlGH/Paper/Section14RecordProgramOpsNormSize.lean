module

public import SymPlGH.Paper.Section14RecordProgramOpsNormGood

/-!
# The fold of the normal form keeps its bounds (proof of Lemma 14.23, `Trees`)

`normAlg` is the fold of the normal form with its four machines (`normAlg_isNorm`). From a program `ws₀`, a fresh
key `k₀` and numbers of the tree at most `M`, its rules keep the bounds of `NormQV` and `NormQS` with the measure
`2 |code| + |steps|` and the step `10` (`normGood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (wordLens nodeLen word_length)

/-- **The fold of the normal form**, with its machines. -/
def normAlg : FoldAlg NormV NormS normVBits normSBits where
  v₀ := ((.equality .nil, []), [])
  eqP := normEqP
  crossProgram := normCrossP
  readoutP := normReadoutP
  cornerP := normCornerP

theorem normAlg_isNorm : normAlg.IsNorm :=
  ⟨normEqP_run, normCrossP_run, normReadoutP_run, normCornerP_run⟩

section Bounds

variable (ws₀ : WordProgram) (k₀ M : ℕ)

/-- The bound of the numbers after `n` rules. -/
def normP (n : ℕ) : ℕ := M + k₀ + ws₀.length + 3 + 3 * n

/-- The numbers of a node of the program are at most `X`. -/
def NodeOK (X : ℕ) (w : WordNode ℕ ℕ) : Prop :=
  (SymPlGH.Record.Direct.wordNodeCode w).2.1 ≤ X ∧ (SymPlGH.Record.Direct.wordNodeCode w).2.2 ≤ X

/-- **The bound of the state after `n` rules.** -/
def NormQS (n : ℕ) (s : NormS) : Prop :=
  ∃ more : WordProgram, s.1 = ws₀ ++ more ∧ more.length ≤ 3 * n ∧ (∀ w ∈ more, NodeOK (normP ws₀ k₀ M n) w) ∧
    s.2 ≤ k₀ + n

/-- The numbers of a step after `n` rules. -/
def NormStepOK (n : ℕ) (st : NormStep) : Prop :=
  ∀ y ∈ st.fields.2, y ≤ normP ws₀ k₀ M n ∨ y ≤ 2 ^ (ws₀.length + 3 * n)

/-- **The bound of a value after `n` rules.** -/
def NormQV (n : ℕ) (v : NormV) : Prop :=
  v.1.1.Payload (normP ws₀ k₀ M n) ∧ (∀ u ∈ v.1.2, u.Payload (normP ws₀ k₀ M n)) ∧
    (v.1.2.map fun u => u.code.length).sum ≤ v.1.1.code.length ∧ ∀ st ∈ v.2, NormStepOK ws₀ k₀ M n st

/-- The measure of a value: twice its tokens and its steps. -/
def normμ (v : NormV) : ℕ := 2 * v.1.1.code.length + v.2.length

theorem normP_mono {n : ℕ} : normP ws₀ k₀ M n + 3 = normP ws₀ k₀ M (n + 1) := by unfold normP; ring

theorem stepOK_mono {n : ℕ} {st : NormStep} (h : NormStepOK ws₀ k₀ M n st) : NormStepOK ws₀ k₀ M (n + 1) st := by
  intro y hy
  rcases h y hy with h | h
  · left; have := normP_mono ws₀ k₀ M (n := n); omega
  · right; exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem normQV_mono {n : ℕ} {v : NormV} (h : NormQV ws₀ k₀ M n v) : NormQV ws₀ k₀ M (n + 1) v := by
  have hP : normP ws₀ k₀ M n ≤ normP ws₀ k₀ M (n + 1) := by have := normP_mono ws₀ k₀ M (n := n); omega
  exact ⟨h.1.mono hP, fun u hu => (h.2.1 u hu).mono hP, h.2.2.1, fun st hst => stepOK_mono ws₀ k₀ M (h.2.2.2 st hst)⟩

theorem normQS_mono {n : ℕ} {s : NormS} (h : NormQS ws₀ k₀ M n s) : NormQS ws₀ k₀ M (n + 1) s := by
  obtain ⟨more, h1, h2, h3, h4⟩ := h
  have hP : normP ws₀ k₀ M n ≤ normP ws₀ k₀ M (n + 1) := by have := normP_mono ws₀ k₀ M (n := n); omega
  exact ⟨more, h1, by omega, fun w hw => ⟨(h3 w hw).1.trans hP, (h3 w hw).2.trans hP⟩, by omega⟩

theorem sum_le_collapse (l : List RTree) : (l.map fun t => t.code.length).sum ≤ (RTree.collapse l).code.length := by
  rw [collapse_code]
  rcases l with _ | ⟨t, _ | ⟨u, ts⟩⟩
  · simp
  · simp
  · simp [List.length_flatten, Function.comp_def]; omega

theorem sum_flatten_spl (vs : List NormV) :
    (((vs.map fun v => v.1.2).flatten).map fun t => t.code.length).sum =
      (vs.map fun v => (v.1.2.map fun t => t.code.length).sum).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.map_append, List.sum_append, ih, Function.comp_def]

theorem sum_spl_le (vs : List NormV) (h : ∀ v ∈ vs, (v.1.2.map fun t => t.code.length).sum ≤ v.1.1.code.length) :
    (vs.map fun v => (v.1.2.map fun t => t.code.length).sum).sum ≤ (vs.map fun v => v.1.1.code.length).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      have := h v (List.mem_cons_self ..)
      have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      omega

theorem sum_normμ (vs : List NormV) :
    (vs.map normμ).sum = 2 * (vs.map fun v => v.1.1.code.length).sum + ((vs.map Prod.snd).flatten).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [normμ, ih, List.length_flatten]; ring

theorem mergeNodes_bound (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) (X : ℕ) (h1 : p₁ ≤ X)
    (h2 : p₂ ≤ X) (h3 : ws.length ≤ X) :
    (mergeNodes ws p₁ inv₁ p₂ inv₂).1 ≤ ws.length + 1 ∧ ∃ nodes : WordProgram,
      (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 = ws ++ nodes ∧ nodes.length ≤ 2 ∧ ∀ w ∈ nodes, NodeOK X w := by
  unfold mergeNodes mergeNode
  split_ifs <;> refine ⟨by simp, _, rfl, by simp, ?_⟩ <;> intro w hw <;> simp at hw <;>
    (try rcases hw with rfl | rfl) <;> (try subst hw) <;>
    simp [NodeOK, SymPlGH.Record.Direct.wordNodeCode] <;> omega

theorem absorbNodes_bound (ws : WordProgram) (p z : ℕ) (inv : Bool) (X : ℕ) (h1 : p ≤ X) (h2 : z ≤ X)
    (h3 : ws.length + 1 ≤ X) : (absorbNodes ws p z inv).length = 3 ∧ ∀ w ∈ absorbNodes ws p z inv, NodeOK X w := by
  unfold absorbNodes
  split_ifs
  · refine ⟨rfl, fun w hw => ?_⟩
    simp at hw; rcases hw with rfl | rfl | rfl <;> simp [NodeOK, SymPlGH.Record.Direct.wordNodeCode] <;> omega
  · refine ⟨rfl, fun w hw => ?_⟩
    simp at hw; rcases hw with rfl | rfl | rfl <;> simp [NodeOK, SymPlGH.Record.Direct.wordNodeCode] <;> omega

theorem lens_le {ws : WordProgram} {n : ℕ} (hw : ws.length ≤ ws₀.length + 3 * n) (i : ℕ) :
    (wordLens ws).getD i 0 ≤ 2 ^ (ws₀.length + 3 * (n + 1)) :=
  (wordLens_le ws i).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- **The rules of the normal form keep the bounds.** -/
theorem normGood : normAlg.FoldGood M (NormQV ws₀ k₀ M) (NormQS ws₀ k₀ M) normμ 10 where
  monoV := fun n v h => normQV_mono ws₀ k₀ M h
  monoS := fun n s h => normQS_mono ws₀ k₀ M h
  v₀ := fun n => ⟨trivial, by simp [normAlg], by simp [normAlg], by simp [normAlg]⟩
  eq := by
    intro n vs s hv hs
    show NormQV ws₀ k₀ M (n + 1) (normEqP.run (vs, s)).1 ∧ NormQS ws₀ k₀ M (n + 1) (normEqP.run (vs, s)).2
    rw [normEqP_run]
    have hP : normP ws₀ k₀ M n ≤ normP ws₀ k₀ M (n + 1) := by have := normP_mono ws₀ k₀ M (n := n); omega
    have hl : ∀ u ∈ (vs.map fun v => v.1.2).flatten, u.Payload (normP ws₀ k₀ M (n + 1)) := by
      intro u hu
      obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hl
      exact ((hv v hv').2.1 u hu).mono hP
    refine ⟨⟨collapse_payload hl, hl, sum_le_collapse _, fun st hst => ?_⟩, normQS_mono ws₀ k₀ M hs⟩
    obtain ⟨l, hl', hst⟩ := List.mem_flatten.1 hst
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hl'
    exact stepOK_mono ws₀ k₀ M ((hv v hv').2.2.2 st hst)
  cross := by
    intro n f v s hf1 hf2 hv hs
    show NormQV ws₀ k₀ M (n + 1) (normCrossP.run (f, v, s)).1 ∧ NormQS ws₀ k₀ M (n + 1) (normCrossP.run (f, v, s)).2
    rw [normCrossP_run]
    obtain ⟨key, p, inv⟩ := f
    obtain ⟨⟨T, spl⟩, steps⟩ := v
    obtain ⟨ws, kf⟩ := s
    obtain ⟨hT, -, -, hsteps⟩ := hv
    obtain ⟨more, hws, hml, hmn, hkf⟩ := hs
    dsimp only at hf1 hf2 hT hsteps hws hkf
    have hP := normP_mono ws₀ k₀ M (n := n)
    have hMn : M ≤ normP ws₀ k₀ M n := by unfold normP; omega
    have hk : kf ≤ normP ws₀ k₀ M (n + 1) := by unfold normP; omega
    have hwl : ws.length ≤ ws₀.length + 3 * n := by rw [hws, List.length_append]; omega
    have hwP : ws.length + 1 ≤ normP ws₀ k₀ M n := by unfold normP; omega
    have hsm : ∀ st ∈ steps, NormStepOK ws₀ k₀ M (n + 1) st := fun st h => stepOK_mono ws₀ k₀ M (hsteps st h)
    have hqs : NormQS ws₀ k₀ M (n + 1) (ws, kf) := normQS_mono ws₀ k₀ M ⟨more, hws, hml, hmn, hkf⟩
    rcases T with ⟨_ | ⟨c, cs⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, d⟩ | c
    · refine ⟨⟨trivial, by simp [normCrossF, RTree.crossOn, RTree.spliceOne, RForest.trees], by
        simp [normCrossF, RTree.crossOn, RTree.spliceOne, RForest.trees], fun st hst => ?_⟩, hqs⟩
      simp only [normCrossF, RTree.crossOn, List.mem_append, List.mem_singleton] at hst
      rcases hst with hst | rfl
      · exact hsm st hst
      · intro y hy
        simp only [NormStep.fields, List.mem_cons, List.not_mem_nil, or_false] at hy
        left; rcases hy with rfl | rfl | rfl
        · omega
        · omega
        · cases inv <;> simp <;> omega
    · have hT' : RTree.Payload (normP ws₀ k₀ M (n + 1)) (.crossing key p inv (.equality (.cons c cs))) :=
        ⟨by omega, by omega, hT.mono (by omega)⟩
      refine ⟨⟨hT', ?_, ?_, ?_⟩, hqs⟩
      · intro u hu; simp [normCrossF, RTree.crossOn, RTree.spliceOne] at hu; subst hu; exact hT'
      · simp [normCrossF, RTree.crossOn, RTree.spliceOne]
      · intro st hst; simp only [normCrossF, RTree.crossOn, List.append_nil] at hst; exact hsm st hst
    · obtain ⟨hk₂, hp₂, hc₂⟩ := hT
      obtain ⟨hidx, nodes, hnodes, hnl, hnok⟩ :=
        mergeNodes_bound ws p inv p₂ inv₂ (normP ws₀ k₀ M n) (by omega) hp₂ (by omega)
      have hT' : RTree.Payload (normP ws₀ k₀ M (n + 1))
          (.crossing kf (mergeNodes ws p inv p₂ inv₂).1 (mergeNodes ws p inv p₂ inv₂).2.1 c₂) :=
        ⟨hk, by unfold normP at *; omega, hc₂.mono (by omega)⟩
      refine ⟨⟨hT', ?_, ?_, ?_⟩, ?_⟩
      · intro u hu; simp [normCrossF, RTree.crossOn, RTree.spliceOne] at hu; subst hu; exact hT'
      · simp [normCrossF, RTree.crossOn, RTree.spliceOne]
      · intro st hst
        simp only [normCrossF, RTree.crossOn, List.mem_append, List.mem_singleton] at hst
        rcases hst with hst | rfl
        · exact hsm st hst
        · intro y hy
          simp only [NormStep.fields, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
          · left; omega
          · left; omega
          · left; omega
          · right; rw [NormCross.crossWord_length]; exact lens_le ws₀ hwl _
          · right; rw [NormCross.crossWord_length]; exact lens_le ws₀ hwl _
          · left; unfold normP at *; omega
      · refine ⟨more ++ nodes, ?_, ?_, ?_, ?_⟩
        · simp only [normCrossF, RTree.crossOn]; rw [hnodes, hws, List.append_assoc]
        · simp only [List.length_append]; omega
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ⟨((hmn w hw).1).trans (by omega), ((hmn w hw).2).trans (by omega)⟩
          · exact ⟨((hnok w hw).1).trans (by omega), ((hnok w hw).2).trans (by omega)⟩
        · simp only [normCrossF, RTree.crossOn]; omega
    · obtain ⟨hkr, hk', hz, hd⟩ := hT
      obtain ⟨hal, hok⟩ := absorbNodes_bound ws p z inv (normP ws₀ k₀ M n) (by omega) hz hwP
      have hT' : RTree.Payload (normP ws₀ k₀ M (n + 1)) (.readout kf k (ws.length + 2) (d + 1)) :=
        ⟨hk, by omega, by omega, by omega⟩
      refine ⟨⟨hT', ?_, ?_, ?_⟩, ?_⟩
      · intro u hu; simp [normCrossF, RTree.crossOn, RTree.spliceOne] at hu; subst hu; exact hT'
      · simp [normCrossF, RTree.crossOn, RTree.spliceOne]
      · intro st hst
        simp only [normCrossF, RTree.crossOn, List.mem_append, List.mem_singleton] at hst
        rcases hst with hst | rfl
        · exact hsm st hst
        · intro y hy
          simp only [NormStep.fields, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
          · left; omega
          · left; omega
          · left; omega
          · right; rw [NormCross.crossWord_length]; exact lens_le ws₀ hwl _
          · right; rw [word_length]; exact lens_le ws₀ hwl _
          · left; omega
      · refine ⟨more ++ absorbNodes ws p z inv, ?_, ?_, ?_, ?_⟩
        · simp only [normCrossF, RTree.crossOn]; rw [hws, List.append_assoc]
        · simp only [List.length_append]; omega
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ⟨((hmn w hw).1).trans (by omega), ((hmn w hw).2).trans (by omega)⟩
          · exact ⟨((hok w hw).1).trans (by omega), ((hok w hw).2).trans (by omega)⟩
        · simp only [normCrossF, RTree.crossOn]; omega
    · have hT' : RTree.Payload (normP ws₀ k₀ M (n + 1)) (.crossing key p inv (.corner c)) :=
        ⟨by omega, by omega, le_trans (show c ≤ normP ws₀ k₀ M n from hT) (by omega)⟩
      refine ⟨⟨hT', ?_, ?_, ?_⟩, hqs⟩
      · intro u hu; simp [normCrossF, RTree.crossOn, RTree.spliceOne] at hu; subst hu; exact hT'
      · simp [normCrossF, RTree.crossOn, RTree.spliceOne]
      · intro st hst; simp only [normCrossF, RTree.crossOn, List.append_nil] at hst; exact hsm st hst
  readout := by
    intro n f s h1 h2 h3 h4 hs
    have hM : M ≤ normP ws₀ k₀ M (n + 1) := by unfold normP; omega
    have hT : RTree.Payload (normP ws₀ k₀ M (n + 1)) (.readout f.1 f.2.1 f.2.2.1 f.2.2.2) :=
      ⟨by omega, by omega, by omega, by omega⟩
    exact ⟨⟨hT, by simpa [normAlg, normReadoutP_run, normReadoutF] using hT,
      by simp [normAlg, normReadoutP_run, normReadoutF], by simp [normAlg, normReadoutP_run, normReadoutF]⟩,
      by simpa [normAlg, normReadoutP_run, normReadoutF] using normQS_mono ws₀ k₀ M hs⟩
  corner := by
    intro n x s h1 hs
    have hM : M ≤ normP ws₀ k₀ M (n + 1) := by unfold normP; omega
    have hT : RTree.Payload (normP ws₀ k₀ M (n + 1)) (.corner x) := show x ≤ _ by omega
    exact ⟨⟨hT, by simpa [normAlg, normCornerP_run, normCornerF] using hT,
      by simp [normAlg, normCornerP_run, normCornerF], by simp [normAlg, normCornerP_run, normCornerF]⟩,
      by simpa [normAlg, normCornerP_run, normCornerF] using normQS_mono ws₀ k₀ M hs⟩
  μv₀ := by simp [normAlg, normμ, RTree.code, RForest.code]
  μeq := by
    intro n vs s hv hs
    show normμ (normEqP.run (vs, s)).1 ≤ (vs.map normμ).sum + 10
    rw [normEqP_run, sum_normμ]
    have h1 := collapse_code_length ((vs.map fun v => v.1.2).flatten)
    have h2 := sum_spl_le vs fun v hv' => (hv v hv').2.2.1
    rw [← sum_flatten_spl] at h2
    simp only [normμ, normEqF]
    omega
  μcross := by
    intro n f v s hv hs
    show normμ (normCrossP.run (f, v, s)).1 ≤ normμ v + 10
    rw [normCrossP_run]
    obtain ⟨key, p, inv⟩ := f
    obtain ⟨⟨T, spl⟩, steps⟩ := v
    rcases T with ⟨_ | ⟨c, cs⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, d⟩ | c <;>
      simp [normμ, normCrossF, RTree.crossOn, RTree.code] <;> omega
  μreadout := by intro f s; simp [normAlg, normReadoutP_run, normReadoutF, normμ, RTree.code]
  μcorner := by intro x s; simp [normAlg, normCornerP_run, normCornerF, normμ, RTree.code]

end Bounds

end SymPlGH.Paper.Section14Record

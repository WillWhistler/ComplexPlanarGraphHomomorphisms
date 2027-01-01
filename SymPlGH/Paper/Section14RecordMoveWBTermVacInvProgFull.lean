module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvProgram

/-!
# The unshaded bigon on records: the program after the vacuum step (Theorem 14.10, `The content`)

After the vacuum step every node of the program writes a nonempty word of listed letters and the fixed tensors and
maps stand at most at `K.arity` letters (`vacFull_progArity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem vacNodes_ok (letters : List ℕ) (n : ℕ) (M : Letter) (hM : M.1 ∈ letters) :
    ∀ cr : Option (ℕ × ℕ × Bool), (∀ x ∈ cr, x.2.1 < n) →
      ∀ k (hk : k < (vacNodes n M cr).length), VacWordOK letters (n + k) (vacNodes n M cr)[k]
  | none, _, k, hk => by
    simp only [vacNodes, List.length_singleton] at hk
    rcases (by omega : k = 0) with rfl; exact hM
  | some (κ, p, false), h, k, hk => by
    have hp : p < n := h _ rfl
    simp only [vacNodes, List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hM
    · show n < n + 1 ∧ p < n + 1; omega
  | some (κ, p, true), h, k, hk => by
    have hp : p < n := h _ rfl
    simp only [vacNodes, List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact hM
    · show p < n + 1; omega
    · show n < n + 2 ∧ n + 1 < n + 2; omega

/-- **The program and the fixed tensors after the vacuum step.** -/
theorem vacFull_progArity (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    ProgOKvi letters (r.vacFull ops i).program ∧ ArityOKvi K (r.vacFull ops i) := by
  have hS := C.stage
  have hpr : ProgOKvi letters r.program := fun p hp => ⟨hS.wordsNonempty p hp, hS.programOn p hp⟩
  obtain ⟨hP, hcr, ⟨fm, hfm, -, -⟩, ⟨fm₂, hfm₂, -, -⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact ⟨hpr, hS.fixedArity⟩
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨hA, O₂, -, -, -, -, -, -, -, ext₂, keep₂, -, -⟩ := vac_disk_stage C hF hK hdim PL ops M hbl hvac hfm hL
  set r₁ := r.vacTrees i (K.wire N) with hr₁
  -- the joined crossing
  have ext₀ : r.Extends r₁ := vacTrees_extends r i (K.wire N)
  have hpr₁ : ProgOKvi letters r₁.program := by
    rw [hr₁, vacTrees_program]
    exact progOK_append _ hpr (vacNodes_ok letters _ _ (hbl false N hN) _ hcr)
  have hA₁ : ArityOKvi K r₁ := arity_extend ext₀ hP hS.fixedArity (D := []) (by simp [hr₁, vacTrees_exprs]) (by simp)
  have hP₁ : VacProg r₁ := vacTrees_vacProg hP (K.wire N) hcr
  have hpA₁ : r.program.length < r₁.program.length := by
    rw [hr₁, vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  -- the disk step
  obtain ⟨hp₂, he₂, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ with hr₂
  have hpr₂ : ProgOKvi letters r₂.program := by
    rw [hp₂, ← List.append_assoc]
    have h1 := progOK_snoc hpr₁ (n := .dual r.program.length) hpA₁
    rcases hRc : fm.right with _ | b
    · simpa using h1
    · have h2 := progOK_snoc h1 (n := .letter (K.wire b).1 (K.wire b).2) (hbl true b (hR b (by rw [hRc]; rfl)))
      simpa using h2
  have ext₁₂ : r₁.Extends r₂ := hA.applyExtends
  have wB : ∀ b, fm.right = some b → (r₂.program.word (r₁.program.length + 1)).length = 1 := fun b hb => by
    rw [hp₂, hb, show r₁.program ++ ([WordNode.dual r.program.length] ++ (some b).toList.map fun b =>
      WordNode.letter (K.wire b).1 (K.wire b).2) = (r₁.program ++ [WordNode.dual r.program.length]) ++
        [WordNode.letter (K.wire b).1 (K.wire b).2] by simp]
    rw [show r₁.program.length + 1 = (r₁.program ++ [WordNode.dual r.program.length]).length by simp, word_snoc]
    rfl
  have hA₂ : ArityOKvi K r₂ := by
    refine arity_extend ext₁₂ hP₁ hA₁ he₂ fun e he => ?_
    have hpos := ops.arity_pos
    rcases hRc : fm.right with _ | b
    · rw [hRc] at he
      simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [legWord]
    · rw [hRc] at he
      have hw := wB b hRc
      simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      have h6 := ops.arity_six
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [legWord, List.flatMap_nil, List.flatMap_cons, List.append_nil, List.length_nil, Nat.zero_add] <;>
        first | trivial | omega
  have hP₂ : VacProg r₂ := ⟨O₂.backward, O₂.below⟩
  -- the face beyond
  have hpA : r.program.length < r₂.program.length := lt_of_lt_of_le hpA₁ ext₁₂.programLength_le
  have hpw : r₂.program.word r.program.length = [K.wire N] := by rw [ext₁₂.word _ hpA₁, vacTrees_word_pA]
  have hYn₂ : ∀ it ∈ (r.vacSplit i (K.wire N)).1 ++ (r.vacSplit i (K.wire N)).2,
      it.node < r₂.program.length ∧ r₂.program.word it.node = r.program.word it.node := fun it hit =>
    ⟨lt_of_lt_of_le (hYn it hit) ext₂.programLength_le, ext₂.word _ (hYn it hit)⟩
  obtain ⟨u₁, u₂⟩ := vacBeyond_progArity hK hdim PL ops M hbl r (r.vacSplit i (K.wire N)).1 (r.vacSplit i (K.wire N)).2
    (N := N) (pA := r.program.length) (r := r₂) (fm := fm₂) hP₂ hpr₂ hA₂ (formSoundAt_keep keep₂ ext₂ hf₂) hR₂ hL₂ hN
    hpA hpw hYn₂ hon₁ (by rw [keep₂ _ hf₂.1]; exact hv₂) (by rw [keep₂ _ hf₂.2.1]; exact hJ₂)
    (by rw [keep₂ _ hf₂.2.1]; exact hg₂)
  have hR_eq := vacFull_eq ops hfm hL hfm₂
  rw [hR_eq]
  exact ⟨u₁, u₂⟩

end SymPlGH.Paper.Section14Record

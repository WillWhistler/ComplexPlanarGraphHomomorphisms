module

public import SymPlGH.Paper.Section14RecordMoveSizeNorm
public import SymPlGH.Paper.Section14RecordMoveSizeLeafPipe
public import SymPlGH.Paper.Section14RecordMoveWLPDetached
public import SymPlGH.Paper.Section14RecordProgramOpsM2SizeTokens

/-!
# The contraction inside a move: its parts (proof of Lemma 14.23)

The contraction (`m2Op`) appends to the expressions nodes that are no detached trees (`m2Op_appends`); its dart code
has five lists of one entry for each dart (`m2Op_width`); it keeps the number of faces and writes at most one more
form (`m2Op_faces_forms`). The normal form of the trees of a record whose tokens are at most `Y` has its free numbers
at most `3 Y + 4 + 12 C`, `C` the tokens of the trees (`normRec_freeFields`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The expressions of `r'` are those of `r` followed by nodes that are no detached trees.** -/
def Record.AppendsNonDet (r r' : Record) : Prop := ∃ l, r'.exprs = r.exprs ++ l ∧ ∀ e ∈ l, e.isDet = false

theorem Record.AppendsNonDet.trans {r₁ r₂ r₃ : Record} (h₁ : r₁.AppendsNonDet r₂) (h₂ : r₂.AppendsNonDet r₃) :
    r₁.AppendsNonDet r₃ := by
  obtain ⟨l₁, e₁, d₁⟩ := h₁
  obtain ⟨l₂, e₂, d₂⟩ := h₂
  refine ⟨l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc], fun e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact d₁ e he
  · exact d₂ e he

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The contraction appends no detached tree.** -/
theorem m2Op_appends {r r' : Record} {d : ℕ} (h : m2Op ops r d = some r') : r.AppendsNonDet r' := by
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  have h₁ : r.AppendsNonDet (m2RotStage ops r d) := by
    unfold m2RotStage
    split
    · unfold Record.rotFace
      split
      · exact ⟨[], by simp, by simp⟩
      · rename_i fm _
        refine ⟨rotateNodes ops ({ r with program := (r.m2RotDual d).2 } : Record) fm (r.m2RotDual d).1
          ((r.m2RotDual d).2.word (r.m2RotDual d).1).length, ?_, fun e he => ?_⟩
        · simp only [Record.setForm, Record.setContent, Record.pushExprs_eq]
        · simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · cases fm.right <;> rfl
          · cases fm.left <;> rfl
          all_goals rfl
    · exact ⟨[], by simp, by simp⟩
  have h₂' : (m2RotStage ops r d).AppendsNonDet r₂ := by
    refine ⟨_, by rw [m2Core_exprs h₂, List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he <;> exact cupChain_isDet _ _ _ _ _ e he
  have h₃ : r₂.AppendsNonDet (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂) := by
    unfold m2CloseStage
    split
    · refine ⟨_, rfl, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl
    · exact ⟨[], by simp, by simp⟩
  exact (h₁.trans h₂').trans h₃

theorem m2RotStage_forms_length (r : Record) (d : ℕ) : (m2RotStage ops r d).forms.length = r.forms.length := by
  unfold m2RotStage
  split
  · unfold Record.rotFace
    split
    · rfl
    · simp [Record.setForm, Record.setContent, Record.pushExprs_eq]
  · rfl

theorem m2RotStage_faces_length (r : Record) (d : ℕ) : (m2RotStage ops r d).faces.length = r.faces.length := by
  have := congrArg List.length (m2RotStage_agree ops r d).faces
  simpa using this

/-- **The contraction keeps the number of faces, writes at most one more form, and its dart code has one entry
for each dart in each of its five lists.** -/
theorem m2Op_size_parts {r r' : Record} {d : ℕ} (h : m2Op ops r d = some r') :
    r'.faces.length = r.faces.length ∧ r'.forms.length ≤ r.forms.length + 1 ∧
      r'.graph.width = 5 * r'.graph.count := by
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [m2Core_eq] at h₂
  simp only [Option.some.injEq] at h₂
  subst h₂
  have hf := m2RotStage_faces_length ops r d
  have hb := m2RotStage_forms_length ops r d
  refine ⟨?_, ?_, ?_⟩
  · unfold m2CloseStage; split <;> simp [hf]
  · have : ∀ x : Record, (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
        ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 x).forms.length = x.forms.length := by
      intro x; unfold m2CloseStage; split <;> simp
    rw [this]
    simp only
    split
    · omega
    · simp only [List.length_append, List.length_singleton]
      have := List.length_filter_le (fun fm : BVForm => decide (fm.node ≠ ((m2RotStage ops r d).m2CupFace d).2.2))
        (m2RotStage ops r d).forms
      omega
  · have : ∀ x : Record, (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
        ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 x).graph = x.graph := by
      intro x; unfold m2CloseStage; split <;> rfl
    rw [this]
    simp [DartCode.m2Code, DartCode.restrict, DartCode.width]
    omega

/-! ## The normal form from the tokens -/

/-- **The free numbers of the normal form of a record of tokens at most `Y`.** -/
theorem normRec_freeFields {r : Record} {Y : ℕ} (hY : 1 ≤ Y) (h : AllLe Y r.tokens) :
    (normRec r).FreeFieldsLe (3 * Y + 4 + 12 * treesCode r.trees) := by
  have O := old_of_tokens h
  have hcodes : ∀ t ∈ r.trees, AllLe Y t.code := by
    intro t ht
    unfold Record.trees at ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      exact (O.vtree v hv).2
    · obtain ⟨s, hs, ht'⟩ := List.mem_flatMap.1 ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht'
      exact (O.stretch s hs).2.2 u hu
  have hpay := normRec_payload hY hcodes (O.items_key)
  have hp := O.plen
  refine ⟨O.count.trans (by omega), fun x hx => (O.left x hx).trans (by omega),
    fun x hx => (O.right x hx).trans (by omega), fun x hx => (O.names x hx).trans (by omega),
    fun t ht => (hpay t ht).mono (by omega), fun e he => (freeLe_of_code (O.expr e he)).mono (by omega),
    O.q.trans (by omega)⟩

end SymPlGH.Paper.Section14Record

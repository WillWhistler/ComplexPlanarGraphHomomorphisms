module

public import SymPlGH.Paper.Section14CompositeDiscsStagesRot
public import SymPlGH.Paper.Section14CompositeSourcesMoveM2
public import SymPlGH.Paper.Section14RecordMoveM2Assembly
public import SymPlGH.Paper.Section14RecordMoveM2InvOp
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered
public import SymPlGH.Paper.Section14RecordProgramOpsM2SizePos

/-!
# The discs at the contraction (Lemma 14.8 on records; Section 14.10, Lemma 14.43)

The contraction (`m2Op`) rotates the content of a face (`m2RotStage`), places the chains of cups of the pieces in the
content of the face of `ra` and in the map of its form (`m2Core`), and closes them (`m2CloseStage`). The rotation
grows the record when the sides of the rotations are read; a chain of placed cups on a node that is not loose is not
loose (`cupChain_not_loose`), so the new form and the new contents have maps and nodes that are not loose, and no
node of the chains or of the closing is critical. So the contraction checks the discs (`m2_moveSpecDisc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

/-! ## Chains of placed cups -/

/-- **The nodes of a chain of placed cups on a node that is not loose are not loose.** -/
theorem cupChain_not_loose {Rf : Record} (ws : WordProgram) (ps : List ℕ) (a i n : ℕ)
    (hat : ∀ j (hj : j < ps.length), Rf.exprs[n + j]? = some ((cupChain ws ps a i n)[j]'(by
      rw [cupChain_eq]; simpa using hj)))
    (ha : ¬ Record.Loose Rf a) : ∀ j, j < ps.length → ¬ Record.Loose Rf (n + j) := by
  intro j
  induction j with
  | zero =>
      intro hj
      have h0 := hat 0 hj
      simp only [cupChain_eq, List.getElem_map, List.getElem_range, if_pos rfl] at h0
      exact not_loose_placeCup h0 ha
  | succ j ih =>
      intro hj
      have h1 := hat (j + 1) hj
      simp only [cupChain_eq, List.getElem_map, List.getElem_range, Nat.add_one_ne_zero, if_false] at h1
      rw [show n + (j + 1) - 1 = n + j by omega] at h1
      exact not_loose_placeCup h1 (ih (by omega))

theorem cupChainTop_not_loose {Rf : Record} (ws : WordProgram) (ps : List ℕ) (a i n : ℕ)
    (hat : ∀ j (hj : j < ps.length), Rf.exprs[n + j]? = some ((cupChain ws ps a i n)[j]'(by
      rw [cupChain_eq]; simpa using hj)))
    (ha : ¬ Record.Loose Rf a) : ¬ Record.Loose Rf (cupChainTop ps a n) := by
  unfold cupChainTop
  split_ifs with h
  · exact ha
  · have hl : 0 < ps.length := List.length_pos_of_ne_nil h
    have := cupChain_not_loose ws ps a i n hat ha (ps.length - 1) (by omega)
    rwa [show n + (ps.length - 1) = n + ps.length - 1 by omega] at this

theorem cupChain_length (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) : (cupChain ws ps a i n).length = ps.length := by
  rw [cupChain_eq]; simp

theorem cupChain_not_discCritical (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ∀ e ∈ cupChain ws ps a i n, ¬ ENode.DiscCritical e := by
  intro e he
  rw [cupChain_eq] at he
  simp only [List.mem_map] at he
  obtain ⟨j, -, rfl⟩ := he
  simp [ENode.DiscCritical]

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop}

/-! ## The steps of the contraction -/

/-- **The rotation stage of the contraction grows the record.** -/
theorem dGrow_m2RotStage (ops : KitFormOps K Kt letters bank Gen) (hR : RotReadSpec Cat dimE wk m leg ops)
    {r : Record} (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (d : ℕ) : Record.DGrow Cat dimE K wk m leg bank r (m2RotStage ops r d) := by
  have hon₁ := m2RotStage_progOn (d := d) ops hI hon
  unfold m2RotStage at hon₁ ⊢
  split
  · next hw =>
    rw [if_pos hw] at hon₁
    have hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := m2RotItems_below hI
    obtain ⟨⟨more, hm⟩, hp⟩ := m2RotDual_grow hI.backward hw hl
    rw [rotFace_program] at hon₁
    refine (dGrow_of_same (s := r) (s' := ({ r with program := (r.m2RotDual d).2 } : Record)) ⟨more, hm⟩ rfl rfl
      (fun _ h => h)).trans ?_
    exact dGrow_rotFace hR _ _ _ _ hp rfl (hon₁ _ hp)
  · exact Record.DGrow.refl r

/-- **The contraction with its cups grows the record.** -/
theorem dGrow_m2Core {r r₂ : Record} {d : ℕ} (h : m2Core r d = some r₂) :
    Record.DGrow Cat dimE K wk m leg bank r r₂ := by
  have hex := m2Core_exprs h
  set C₁ := cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length with hC₁
  set C₂ := cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d) (r.exprs.length + (r.m2Pn d).length)
    with hC₂
  have hn : r₂.exprs = r.exprs ++ (C₁ ++ C₂) := by rw [hex, List.append_assoc]
  have hl1 : C₁.length = (r.m2Pn d).length := cupChain_length _ _ _ _ _
  have hl2 : C₂.length = (r.m2Pn d).length := cupChain_length _ _ _ _ _
  have hlen : r₂.exprs.length = r.exprs.length + 2 * (r.m2Pn d).length := by
    rw [hn]; simp only [List.length_append, hl1, hl2]; omega
  have hext : r.Extends r₂ := ⟨m2Core_program h, ⟨_, hn⟩⟩
  -- the fields of the contraction
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  have hforms : r₂.forms = if r.m2Pn d = [] then r.forms else
      r.forms.filter (fun fm => fm.node ≠ (r.m2CupFace d).2.2) ++
        [⟨cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length, (r.m2Form d).right, (r.m2Form d).left,
          cupChainTop (r.m2Pn d) (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length)⟩] := by
    rw [← h]; rfl
  have hfaces : ∀ f ∈ r₂.faces, ∃ g ∈ r.faces, f.2.2 = g.2.2 ∨
      f.2.2 = cupChainTop (r.m2Pn d) g.2.2 r.exprs.length := by
    intro f hf
    rw [← h] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    refine ⟨g, hg, ?_⟩
    dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- the new nodes in a final record
  have at₁ : ∀ {Rf : Record}, r₂.Extends Rf → ∀ j (hj : j < (r.m2Pn d).length),
      Rf.exprs[r.exprs.length + j]? = some (C₁[j]'(by rw [hl1]; exact hj)) := by
    intro Rf hR j hj
    have := at_new hn hR (i := j) (by simp only [List.length_append, hl1, hl2]; omega)
    rw [this, List.getElem_append_left]
  have at₂ : ∀ {Rf : Record}, r₂.Extends Rf → ∀ j (hj : j < (r.m2Pn d).length),
      Rf.exprs[r.exprs.length + (r.m2Pn d).length + j]? = some (C₂[j]'(by rw [hl2]; exact hj)) := by
    intro Rf hR j hj
    have := at_new hn hR (i := (r.m2Pn d).length + j) (by simp only [List.length_append, hl1, hl2]; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getElem_append_right (by rw [hl1]; omega)]
    congr 1
    simp only [hl1, Nat.add_sub_cancel_left]
  -- the content of the face of `ra` and the map of its form are not loose
  have hcf : ∀ {Rf : Record}, DF Rf r → ¬ Record.Loose Rf (r.m2CupFace d).2.2 := by
    intro Rf hF
    rcases cupFace_mem_or_default r d with hm | hm
    · exact hF.faces _ hm
    · rw [hm]; exact hF.zero
  have hfm : (r.m2Form d) ∈ r.forms ∨
      (r.m2Form d) = ⟨(r.m2CupFace d).2.2, none, none, (r.m2CupFace d).2.2⟩ := by
    unfold Record.m2Form
    cases hfd : r.forms.find? (fun fm => fm.node == (r.m2CupFace d).2.2) with
    | none => exact Or.inr rfl
    | some g => exact Or.inl (List.mem_of_find?_eq_some hfd)
  refine ⟨hext, ?_, fun hb Rf hR hH hF => ⟨⟨?_, ?_, hF.zero⟩, dCrit_of_none hn hR ?_⟩⟩
  · intro hb g hg
    rw [hforms] at hg
    split_ifs at hg
    · exact hb g hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hb g (List.mem_of_mem_filter hg)
      · rw [List.mem_singleton] at hg
        subst hg
        rcases hfm with h' | h'
        · have h2 := hb _ h'; exact ⟨h2.1, h2.2⟩
        · rw [h']; exact ⟨fun b hb => by simp at hb, fun b hb => by simp at hb⟩
  · intro g hg
    rw [hforms] at hg
    split_ifs at hg with hpn
    · exact hF.old (by omega) hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hF.old (by omega) (List.mem_of_mem_filter hg)
      · rw [List.mem_singleton] at hg
        subst hg
        have hpos : 0 < (r.m2Pn d).length := List.length_pos_of_ne_nil hpn
        refine ⟨?_, ?_⟩
        · show cupChainTop (r.m2Pn d) (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length) < r₂.exprs.length
          unfold cupChainTop; rw [if_neg hpn, hlen]; omega
        · refine cupChainTop_not_loose _ _ _ _ _ (at₂ hR) ?_
          rcases hfm with h' | h'
          · exact (hF.maps _ h').2
          · rw [h']; exact hcf hF
  · intro f hf
    obtain ⟨g, hg, h1 | h1⟩ := hfaces f hf
    · rw [h1]; exact hF.faces g hg
    · rw [h1]
      unfold cupChainTop
      split_ifs with hpn
      · exact hF.faces g hg
      · have hpos : 0 < (r.m2Pn d).length := List.length_pos_of_ne_nil hpn
        have := cupChain_not_loose _ _ _ _ _ (at₁ hR) (hcf hF) ((r.m2Pn d).length - 1) (by omega)
        rwa [show r.exprs.length + ((r.m2Pn d).length - 1) = r.exprs.length + (r.m2Pn d).length - 1 by omega] at this
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact cupChain_not_discCritical _ _ _ _ _ e he
    · exact cupChain_not_discCritical _ _ _ _ _ e he

/-- **The closing of the cups grows the record** when the node it closes is not loose. -/
theorem dGrow_m2CloseStage (dead : Bool) (top pos y : ℕ) (r₂ : Record)
    (htop : dead = true → ∀ Rf, r₂.Extends Rf → Record.DiscHyps Cat dimE K wk m leg Rf → DF Rf r₂ →
      ¬ Record.Loose Rf top) :
    Record.DGrow Cat dimE K wk m leg bank r₂ (m2CloseStage dead top pos y r₂) := by
  cases dead with
  | false => exact Record.DGrow.refl r₂
  | true =>
  set fm := (r₂.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩ with hfmd
  set n := r₂.exprs.length
  have hn : (m2CloseStage true top pos y r₂).exprs = r₂.exprs ++ [.close fm.map pos r₂.program.length,
      .close top pos r₂.program.length] := rfl
  have hfm : fm ∈ r₂.forms ∨ fm = ⟨top, none, none, top⟩ := by
    rw [hfmd]
    cases hfd : r₂.forms.find? (fun fm => fm.node == top) with
    | none => exact Or.inr rfl
    | some g => exact Or.inl (List.mem_of_find?_eq_some hfd)
  refine ⟨⟨⟨[.dual y], rfl⟩, ⟨_, hn⟩⟩, ?_, fun hb Rf hR hH hF => ⟨⟨?_, ?_, hF.zero⟩, dCrit_of_none hn hR ?_⟩⟩
  · intro hb g hg
    change g ∈ r₂.forms.map (fun g => if g.node = top then ⟨n + 1, fm.right, fm.left, n⟩ else g) at hg
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    split_ifs
    · rcases hfm with h' | h'
      · have h2 := hb _ h'; exact ⟨h2.1, h2.2⟩
      · rw [h']; exact ⟨fun b hb => by simp at hb, fun b hb => by simp at hb⟩
    · exact hb h hh
  · intro g hg
    change g ∈ r₂.forms.map (fun g => if g.node = top then ⟨n + 1, fm.right, fm.left, n⟩ else g) at hg
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    have a0 := at_new hn hR (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at a0
    split_ifs
    · refine ⟨(show n < (m2CloseStage true top pos y r₂).exprs.length by rw [hn]; simp [n]), not_loose_close a0 ?_⟩
      rcases hfm with h' | h'
      · exact (hF.maps _ h').2
      · rw [h']; exact htop rfl Rf (extends_trans ⟨⟨[.dual y], rfl⟩, ⟨_, hn⟩⟩ hR) hH hF
    · exact hF.old (show r₂.exprs.length ≤ (m2CloseStage true top pos y r₂).exprs.length by rw [hn]; simp) hh
  · intro f hf
    change f ∈ r₂.faces.map (fun f => if f.2.2 = top then (f.1, f.2.1, n + 1) else f) at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    split_ifs
    · have a1 := at_new hn hR (i := 1) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a1
      exact not_loose_close a1 (htop rfl Rf (extends_trans ⟨⟨[.dual y], rfl⟩, ⟨_, hn⟩⟩ hR) hH hF)
    · exact hF.faces g hg
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [ENode.DiscCritical]

/-- **The content of the face of `ra` after its cups is not loose.** -/
theorem m2CupTop_not_loose {r r₂ : Record} {d : ℕ} (h : m2Core r d = some r₂) {Rf : Record} (hR : r₂.Extends Rf)
    (hF : DF Rf r₂) : ¬ Record.Loose Rf (r.m2CupTop d) := by
  have hex := m2Core_exprs h
  set C₁ := cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length with hC₁
  set C₂ := cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d) (r.exprs.length + (r.m2Pn d).length)
  have hn : r₂.exprs = r.exprs ++ (C₁ ++ C₂) := by rw [hex, List.append_assoc]
  have hl1 : C₁.length = (r.m2Pn d).length := cupChain_length _ _ _ _ _
  have at₁ : ∀ j (hj : j < (r.m2Pn d).length),
      Rf.exprs[r.exprs.length + j]? = some (C₁[j]'(by rw [hl1]; exact hj)) := by
    intro j hj
    have := at_new hn hR (i := j) (by simp only [List.length_append, hl1]; omega)
    rw [this, List.getElem_append_left]
  unfold Record.m2CupTop
  cases hfd : r.faces.find? (fun f => decide (r.m2Ra d ∈ f.1)) with
  | none =>
      have hc0 : (r.m2CupFace d).2.2 = 0 := by unfold Record.m2CupFace; rw [hfd]; rfl
      have h0 : ¬ Record.Loose Rf (r.m2CupFace d).2.2 := by rw [hc0]; exact hF.zero
      exact cupChainTop_not_loose _ _ _ _ _ at₁ h0
  | some f =>
      have hcf : r.m2CupFace d = f := by unfold Record.m2CupFace; rw [hfd]; rfl
      rw [hcf]
      have hfm := List.mem_of_find?_eq_some hfd
      have hra : r.m2Ra d ∈ f.1 := by simpa using List.find?_some hfd
      unfold m2Core at h
      simp only [Option.some.injEq] at h
      have hmem : ∃ f' ∈ r₂.faces, f'.2.2 = cupChainTop (r.m2Pn d) f.2.2 r.exprs.length := by
        rw [← h]
        refine ⟨_, List.mem_map.mpr ⟨f, hfm, rfl⟩, ?_⟩
        simp only [Record.m2Ra] at hra
        dsimp only
        rw [if_pos hra]
        rfl
      obtain ⟨f', hf', he⟩ := hmem
      rw [← he]; exact hF.faces f' hf'

/-- **The contraction grows the record**, at a record of the run whose program is on the listed letters, when the
sides of the rotations are read. -/
theorem dGrow_m2Op (ops : KitFormOps K Kt letters bank Gen) (hR : RotReadSpec Cat dimE wk m leg ops) {r r'' : Record}
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) {d : ℕ}
    (hop : m2Op ops r d = some r'') : Record.DGrow Cat dimE K wk m leg bank r r'' := by
  obtain ⟨r₂, h₂, rfl⟩ := m2Op_eq ops hop
  refine (dGrow_m2RotStage ops hR hI hon d).trans ((dGrow_m2Core h₂).trans ?_)
  exact dGrow_m2CloseStage _ _ _ _ _ fun _ Rf hRf _ hF => m2CupTop_not_loose h₂ hRf hF

/-! ## The move -/

section Move

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp) {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The contraction checks the discs** (Lemma 14.8 on records), when the sides of the rotations are read. -/
theorem m2_moveSpecDisc (ops : KitFormOps K Kt letters bank Gen) (hR : RotReadSpec Cat dimE wk m leg ops) :
    MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank .contraction (m2Op ops) := by
  refine moveSpecDisc_of_dGrow' D fun x r r'' d hH _ hop _ => ?_
  obtain ⟨nm, Dt, _, _, st, -, -, -, hon, -, -⟩ := hH.2.2.2.2.2.2.2.2.2
  exact dGrow_m2Op ops hR hH.1 hon hop

end Move

end SymPlGH.Paper.Section14Composite

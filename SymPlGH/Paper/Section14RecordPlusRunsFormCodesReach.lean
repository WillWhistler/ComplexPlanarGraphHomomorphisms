module

public import SymPlGH.Paper.Section14RecordPlusRunsFormCodes
public import SymPlGH.Paper.Section14RecordPlusRunsFormRen
public import SymPlGH.Paper.Section14RecordPlusRunsFlow
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes

/-!
# The codes of the markers of an expansion come from the nodes below it

The expansion of a node of the expressions (`Record.nodeTagged`) writes its own local tensors with the markers of its
legs, labelled by codes of its own index, and otherwise the expansions of the nodes it refers to and pieces without
markers. So the code of every marker of the expansion of `c` names a node below `c` (`markers_code_reach`,
`Record.below`). The pieces are those of `blk_nodePlus`, with any family of local tensors that contains those of the
node (`blk_nodePlusQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The pieces of the expansion of a node**, for a family `Q` of local tensors that contains those of the node and
of the expansions of the nodes it reads. -/
theorem blk_nodePlusQ (htr : Cat.TransColour) (r : Record) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) {Q : ℕ → ℕ → Word → Word → Prop} (i : ℕ) (hQi : ∀ j u v, Q i j u v)
    (henv : ∀ j c, env j = some c → Blk Cat r.program Q c)
    (e : ENode) (hcov : Cat.NodeCovered r.program K e) :
    ∀ c, Cat.nodePlus r.program (Cat.legTag r.program) K legs env i e = some c → Blk Cat r.program Q c := by
  intro c h
  cases e with
  | fixed t s g =>
      exact blk_occSelAt i 0 _ _ _ (fun _ => hQi _ _ _) (flatW_listed' _) (flatW_listed' _) c h
  | fixedMap t s g =>
      exact blk_occSelAt i 0 _ _ _ (fun _ => hQi _ _ _) (flatW_listed' _) (flatW_listed' _) c h
  | cup p => cases h; exact .plain trivial
  | ident p => cases h; exact .plain trivial
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, -, lL, -, lJ, -, cJ, -, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := h
      have hD : (cJ.1.all (itemIsNode r.program)) = true →
          ∀ a ∈ dualPorts (Cat.ports r.program cJ.1), a.1 < Cat.n1 r.program :=
        fun hok => dualPorts_lt (ports_lt_of_nodes hok)
      have hcl : Cat.BankClosed := hcov.1
      exact .comp (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (Blk.of_allFlow (allFlow_cupPorts _)))
        (.comp (.tensor (.comp (.tensor (Blk.of_allFlow (allFlow_idPorts _))
              (blk_sideE htr hcl _ _ hD _ _ (henv _ _ hxL)))
            (.tensor (blk_sideE htr hcl _ _ hD _ _ (henv _ _ hxR)) (Blk.of_allFlow (allFlow_idPorts _))))
            (Blk.of_allFlow (allFlow_idPorts _)))
          (.comp (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.tensor (henv _ _ hxJ) (Blk.of_allFlow (allFlow_idPorts _))))
            (.tensor (Blk.of_allFlow (allFlow_capPorts _)) (Blk.of_allFlow (allFlow_idPorts _)))))
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .tensor (henv _ _ hx) (henv _ _ hy)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .tensor (henv _ _ hx) (henv _ _ hy)
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .comp (henv _ _ hx) (henv _ _ hy)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .comp (henv _ _ hx) (henv _ _ hy)
  | scalar c' a => exact henv _ _ h
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact .comp (henv _ _ hx) (.tensor (Blk.of_allFlow (allFlow_idPorts _))
        (.tensor (.plain trivial) (Blk.of_allFlow (allFlow_idPorts _))))
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact .comp (Blk.of_allFlow (allFlow_cupPorts _))
        (.comp (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (.tensor (henv _ _ hx) (Blk.of_allFlow (allFlow_idPorts _))))
          (.tensor (Blk.of_allFlow (allFlow_capPorts _)) (Blk.of_allFlow (allFlow_idPorts _))))
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, dd, -, rfl⟩ := h
      exact .comp (henv _ _ hx) (.tensor (Blk.of_allFlow (allFlow_idPorts _))
        (.tensor (.plain trivial) (Blk.of_allFlow (allFlow_idPorts _))))
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact .comp (.tensor (Blk.of_allFlow (allFlow_cupPorts _)) (Blk.of_allFlow (allFlow_idPorts _)))
        (.tensor (Blk.of_allFlow (allFlow_idPorts _)) (henv _ _ hx))
  | transport p w inv =>
      have hp : p < r.program.length := hcov.1
      have hfp1 : Cat.flatAddr r.program p < Cat.n1 r.program := PlusCatalogue.low_flatAddr p hp false
      rcases hcov.2 with ⟨M', nn, hm', hbank, hshape, hnn⟩ |
          ⟨N', nn, hinv, hincl, hm', hbank, hround, -, -, hnn⟩
      · have hM : (M', false) ∈ Cat.letters := Cat.wl_listed (K.wire w) _ (by rw [hm']; simp)
        have hN : ∀ x, Cat.wl nn = [x] → x ∈ Cat.letters := fun x hx => Cat.wl_listed nn _ (by rw [hx]; simp)
        simp only [PlusCatalogue.nodePlus, hm', if_pos hbank] at h
        cases inv
        · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h hnn
          subst h
          exact .comp (.plain ⟨rfl, rfl, _, hfp1, false, Or.inr ⟨_, _, hM, hN _ hnn, rfl, rfl, htr _ _ hbank, rfl, rfl⟩⟩)
            (.tensor (.plain trivial) (.plain trivial))
        · simp only [ite_true, Option.some.injEq] at h hnn
          subst h
          refine .comp (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial)))
            (.comp (.tensor (.plain trivial) (.tensor (.comp (.plain ⟨rfl, rfl, _, hfp1, true, Or.inr ⟨_, _, hM,
              hN _ hnn, rfl, rfl, htr _ _ hbank, rfl, rfl⟩⟩) (.tensor (.plain trivial) (.plain trivial)))
              (.plain trivial)))
              (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial))))
      · subst hinv
        have hNt : (N', true) ∈ Cat.letters := Cat.wl_listed (K.wire w) _ (by rw [hm']; simp)
        have hNf : (N', false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        have hMt : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N', true) ∈ Cat.letters :=
          Cat.wl_listed nn _ (by rw [hnn]; simp)
        have hMf : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N', false) ∈ Cat.letters := by
          simpa using Cat.letters_dual _ hMt
        have hcol := htr (Cat.flatW (r.program.word p)) _ hbank
        rw [hround] at hcol
        simp only [PlusCatalogue.nodePlus, hm'] at h
        rw [if_pos ⟨trivial, hincl, hbank, hround⟩, Option.some.injEq] at h
        subst h
        exact .comp (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial)))
          (.comp (.tensor (.plain trivial) (.tensor (.comp (.plain ⟨rfl, rfl, _, hfp1, false, Or.inr ⟨_, _, hMf,
            hNf, rfl, rfl, hcol, rfl, rfl⟩⟩) (.tensor (.plain trivial) (.plain trivial)))
            (.plain trivial)))
            (.tensor (.plain trivial) (.tensor (.plain trivial) (.plain trivial))))
  | detached t w =>
      obtain ⟨m, hm, _, _, _, htc⟩ := hcov
      simp only [PlusCatalogue.nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, hl, rfl⟩ := h
        rename_i m' hm'
        have hmm : m' = m := by rw [hm] at hm'; exact (List.singleton_inj.mp hm').symm
        subst hmm
        have hY : ∀ q ∈ Cat.ports r.program (dualItems l), q.1 < Cat.n1 r.program := by
          refine PlusCatalogue.low_ports (Cat := Cat) (dualItems l) fun it hit => ?_
          have hl' := PlusCatalogue.items_inProgram _ t htc l hl
          simp only [dualItems, List.mem_map, List.mem_reverse] at hit
          obtain ⟨it', h', rfl⟩ := hit
          cases it' with
          | node i b =>
              have := hl' _ h'
              simpa [Item.dual, Item.InProgram] using this
          | wire a => simp [Item.dual, Item.InProgram]
        obtain ⟨btm, -⟩ := blk_treeMap i _ t 2 htc tm htm
        have hQt : ∀ i' jj u v, treeQ i (RTree.localWords Cat (Cat.side m') t 2).1 i' jj u v → Q i' jj u v := by
          rintro i' jj u v ⟨rfl, -⟩
          exact hQi _ _ _
        have bi := blk_occAt (Q := Q) i 0 _ _ _ (fun _ => hQi _ _ _) (Cat.wl_listed m') (colourPair_listed _) incl hincl
        have bo := blk_occAt (Q := Q) i 1 _ _ _ (fun _ => hQi _ _ _) (by simp) (by simp [Cat.colourLetter_mem]) one hone
        have bt := blk_occAt (Q := Q) i tm.2 _ _ _ (fun _ => hQi _ _ _) (colourPair_listed _) (by simp) two htwo
        exact .comp bi (.comp (.tensor (.plain trivial) (.tensor (.comp bo (Blk.mono hQt btm)) (.plain trivial)))
          (.comp (.tensor (.plain trivial) (Blk.of_allFlow (allFlow_crossLeft _ _ _ hY)))
            (.tensor bt (Blk.of_allFlow (allFlow_idPorts _)))))
      · cases h

/-! ## The codes of the pieces -/

theorem codesAt_readsAt_mem (ws : WordProgram) (i j : ℕ) : ∀ (off : ℕ) (v : Word) (o : ℕ),
    ∀ m ∈ codesAt (Cat.readsAt ws (Cat.legTag ws i j) off v) o, ∃ off', m = legCode i j off'
  | off, [], o, m, hm => by simp [PlusCatalogue.readsAt, codesAt, leavesFrom, mcode] at hm
  | off, a :: v, o, m, hm => by
      simp only [PlusCatalogue.readsAt] at hm
      rw [codesAt_tensor] at hm
      rcases List.mem_append.mp hm with hm | hm
      · simp [codesAt, leavesFrom, PlusCatalogue.legTag, mcode] at hm
        exact ⟨off, hm⟩
      · exact codesAt_readsAt_mem ws i j (off + 1) v 0 m hm

/-- **The codes of the markers of pieces** are codes of legs of their local tensors. -/
theorem blk_codes {ws : WordProgram} {S : ℕ → Prop} : ∀ {c : CExpr P.R.signature},
    Blk Cat ws (fun i' _ _ _ => S i') c → ∀ o, ∀ m ∈ codesAt c o, S (legOfCode m).1
  | _, .plain h, o, m, hm => by
      rename_i c
      cases c with
      | table l s t =>
          simp only [PlusCatalogue.FlowLeaf, PlusCatalogue.GoodTable] at h
          simp [codesAt, leavesFrom, mcode, h.1] at hm
      | _ => first | (simp [codesAt, leavesFrom, mcode] at hm; done) | (simp [PlusCatalogue.FlowLeaf] at h)
  | _, .occ (i := i) (j := j) h _ _, o, m, hm => by
      simp only [PlusCatalogue.wrapOcc] at hm
      rw [codesAt_comp, codesAt_comp, codesAt_occ] at hm
      simp only [List.nil_append, List.mem_append] at hm
      rcases hm with hm | hm <;>
      · obtain ⟨off', rfl⟩ := codesAt_readsAt_mem ws i j _ _ 0 m hm
        rw [legOfCode_legCode]; exact h
  | _, .comp hf hg, o, m, hm => by
      rw [codesAt_comp] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact blk_codes hf 0 m hm
      · exact blk_codes hg 0 m hm
  | _, .tensor hf hg, o, m, hm => by
      rw [codesAt_tensor] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact blk_codes hf 0 m hm
      · exact blk_codes hg 0 m hm

/-! ## The nodes below a node -/

/-- The expansion of a node reads the expansions of the nodes it refers to only. -/
theorem nodePlus_env_congr (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) {env env' : ℕ → Option (CExpr P.R.signature)} (i : ℕ) :
    ∀ e : ENode, (∀ j ∈ e.refs, env j = env' j) →
      Cat.nodePlus ws leg K legs env i e = Cat.nodePlus ws leg K legs env' i e := by
  intro e h
  have h1 : ∀ {a : ℕ}, a ∈ e.refs → env a = env' a := fun ha => h _ ha
  cases e with
  | juxt a b => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs]), h1 (a := b) (by simp [ENode.refs])]
  | mtensor a b => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs]), h1 (a := b) (by simp [ENode.refs])]
  | mcomp a b => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs]), h1 (a := b) (by simp [ENode.refs])]
  | apply m a => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs]), h1 (a := m) (by simp [ENode.refs])]
  | placeCup p a n => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs])]
  | rotate a n => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs])]
  | close a n p => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs])]
  | scalar c a => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs])]
  | bend a n => simp only [PlusCatalogue.nodePlus, h1 (a := a) (by simp [ENode.refs])]
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, h1 (a := tR) (by simp [ENode.refs]), h1 (a := tL) (by simp [ENode.refs]),
        h1 (a := j) (by simp [ENode.refs])]
  | _ => rfl

theorem below_mono (r : Record) : ∀ {f f' : ℕ}, f ≤ f' → ∀ i, ∀ x ∈ r.below f i, x ∈ r.below f' i
  | 0, _, _, _, x, hx => by simp [Record.below] at hx
  | f + 1, 0, h, _, _, _ => by omega
  | f + 1, f' + 1, h, i, x, hx => by
      simp only [Record.below, List.mem_cons, List.mem_flatMap] at hx ⊢
      rcases hx with rfl | ⟨j, hj, hx⟩
      · exact .inl rfl
      · exact .inr ⟨j, hj, below_mono r (by omega) j x hx⟩

/-- **The code of every marker of the expansion of a node names a node below it.** -/
theorem markers_code_reach (htr : Cat.TransColour) {r : Record} (hcov : r.Covered Cat K) :
    ∀ c, ∀ e ∈ markers (Record.nodeTagged Cat K r c), (legOfCode e.2.1).1 ∈ r.below (c + 1) c := by
  suffices key : ∀ c, Blk Cat r.program (fun i' _ _ _ => i' ∈ r.below (c + 1) c) (Record.nodeTagged Cat K r c) by
    intro c e he
    have hm : e.2.1 ∈ codesAt (Record.nodeTagged Cat K r c) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he
    exact blk_codes (key c) 0 _ hm
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    have hc0 : c ∈ r.below (c + 1) c := by simp [Record.below]
    by_cases hc : c < r.exprs.length
    · have e0 : Record.nodeTagged Cat K r c =
          (Record.plusAt Cat (Cat.legTag r.program) K r c).getD (.identity (Cat.emptyAddr r.program, false)) := rfl
      rw [e0, plusAt_eq Cat _ K r c hc]
      set e := r.exprs[c]
      have hmem : e ∈ r.exprs := List.getElem_mem hc
      let env' : ℕ → Option (CExpr P.R.signature) := fun j =>
        if j < c ∧ j ∈ e.refs then Record.plusAt Cat (Cat.legTag r.program) K r j else none
      rw [nodePlus_env_congr (Cat := Cat) (K := K) r.program _ _ (env' := env') c e (fun j hj => by
        by_cases hjc : j < c
        · simp [env', hjc, hj]
        · simp [env', hjc])]
      cases hx : Cat.nodePlus r.program (Cat.legTag r.program) K (r.exprLegs K) env' c e with
      | none => exact .plain trivial
      | some x =>
        refine blk_nodePlusQ (Cat := Cat) (K := K) htr r (r.exprLegs K) env' c (fun _ _ _ => hc0) ?_ e (hcov e hmem) x hx
        intro j y hy
        simp only [env'] at hy
        split at hy
        · rename_i hj
          have hyt : Record.nodeTagged Cat K r j = y := nodeTagged_eq_of_plusAt hy
          have hb := ih j hj.1
          rw [hyt] at hb
          refine Blk.mono (fun i' _ _ _ hi' => ?_) hb
          have hsub : r.below c j ⊆ r.below (c + 1) c := by
            intro z hz
            simp only [Record.below, List.mem_cons, List.mem_flatMap]
            refine .inr ⟨j, ?_, hz⟩
            rw [List.getD_eq_getElem _ _ hc]; exact hj.2
          exact hsub (below_mono r (by omega) j i' hi')
        · cases hy
    · have e0 : Record.nodeTagged Cat K r c = .identity (Cat.emptyAddr r.program, false) := by
        unfold Record.nodeTagged
        rw [List.getD_eq_default _ _ (by rw [plusFrom_length_grow]; simp; omega)]
        rfl
      rw [e0]; exact .plain trivial

/-- **The code of every marker of the expansion of a node names a node below it**, with the fuel of all the
expressions. -/
theorem markers_code_reach_len (htr : Cat.TransColour) {r : Record} (hcov : r.Covered Cat K) :
    ∀ c e, e ∈ markers (Record.nodeTagged Cat K r c) → (legOfCode e.2.1).1 ∈ r.below (r.exprs.length + 1) c := by
  intro c e he
  by_cases hc : c < r.exprs.length
  · exact below_mono r (by omega) c _ (markers_code_reach htr hcov c e he)
  · have e0 : Record.nodeTagged Cat K r c = .identity (Cat.emptyAddr r.program, false) := by
      unfold Record.nodeTagged
      rw [List.getD_eq_default _ _ (by rw [plusFrom_length_grow]; simp; omega)]
      rfl
    rw [e0] at he
    simp [markers, leavesFrom] at he

end SymPlGH.Paper.Section14Record

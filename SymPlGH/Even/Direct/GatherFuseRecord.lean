module

public import SymPlGH.Even.Direct.GatherFuseAddrs
public import SymPlGH.Even.Direct.White.WhitePetalGatherParts
public import SymPlGH.Even.Direct.White.WhitePetalUnglue
public import SymPlGH.Even.Direct.RetireProbes

/-!
# The fused owner and the unglued owner are nodes of the record

Lemmas 14.23 and 14.34: a node of the record is an old
coupon or an owner whose recipe reads labels of the record and words of old letters and of the letters of the strands
(`ReplayTable.RecordLetter`). The fusion of a disk
of nodes of the record writes such an owner (`ReplayTable.FoldedExtraction.fusedOwner_recordNode`): its coupons are
those of the disk, the transport, the adjoint products and the vacua (`TriplesIn` of `fuseWrite_spec`), all labels of
the record, and its recipe reads the addresses of the fusion, of the ports and rows of the disk and of the recipes of
its owners (`Expr.AddrsIn`, GatherFuseAddrs), whose words read letters of the record. The words the fusion writes
read old letters (`ReplayTable.FoldedExtraction.fuseMoreOf_letters`). Ungluing the last factor of an owner of the
record keeps it a node of the record: the unglued owner reads the labels of the owner it splits and the current cup
(`ReplayTable.unglueLast_labels`), the cup of the word of its vacuum and the words written after the program read the
letters of that word, and the current cup is an old coupon (`ReplayTable.unglueLast_recordNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The labels of a recipe are the labels of its triples. -/
theorem Expr.labels_eq_triples : ∀ e : Expr, e.labels = (recipeTriples e).map Prod.fst :=
  fun e => (recipeTriples_fst e).symm

/-- A recipe within `n` has its addresses below `n`. -/
theorem Expr.within_addrsIn {n : ℕ} : ∀ e : Expr, e.Within n → e.AddrsIn (· < n)
  | .coupon _ _ _, h => h
  | .identity _, h => h
  | .cup _, h => h
  | .cap _, h => h
  | .comp f g, h => ⟨Expr.within_addrsIn f h.1, Expr.within_addrsIn g h.2⟩
  | .tensor f g, h => ⟨Expr.within_addrsIn f h.1, Expr.within_addrsIn g h.2⟩

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The first part of a factor split of an open factor is admissible. -/
theorem factorOK_factorSplit {ws : WordProgram} {s : Bool} {e : Expr} (h : T.OpenFactor ws s e) :
    T.FactorOK s (factorSplit e).1 := by
  rcases h with (⟨w, rfl, -⟩ | ⟨l, hl, x, y, rfl⟩) | ⟨w, rfl⟩
  · exact T.factorOK_none s
  · intro ω e
    simp only [factorSplit, Option.some.injEq] at e
    exact e ▸ hl
  · exact T.factorOK_none s

/-- The second part of a factor split keeps the addresses in `P`. -/
theorem addrsIn_factorSplit {P : ℕ → Prop} {e : Expr} (h : e.AddrsIn P) : (factorSplit e).2.AddrsIn P := by
  cases e with
  | coupon l x y => exact h.2
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

variable (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))

/-- **The inputs of the fusion of a disk**: the program fits its addresses, the ports of the disk fit their addresses,
and the row of every node reads its port words. -/
alias fuseWrite_inputs := SymPlGH.Record.Direct.ReplayTable.FoldedExtraction.fuseWrite_reads

/-- The crossing lists of the fusion read the entries: the listed ribbon addresses, the atoms and the rows. -/
theorem fuseLists_entries (Q : ℕ → Prop) (ws : WordProgram) (vl rs : List ℕ) (rows : List (List (ℕ × Bool)))
    (hrs : ∀ r ∈ rs, Q r) (hatom : ∀ M, Q (atomAddr ws.length vl M)) (hrows : ∀ row ∈ rows, ∀ c ∈ row, Q c.1) :
    ∀ ξ ∈ X.fuseLists ws vl rs rows, ∀ e ∈ ξ.map Prod.fst, Q e := by
  have entryQ : ∀ c ∈ fuseEntries ws.length vl rs, Q c.1 := by
    intro c hc
    simp only [fuseEntries,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,
      or_false] at hc
    rcases hc with ⟨r,hr,rfl | rfl⟩ | ⟨M,hM,rfl⟩
    · exact hrs r hr
    · exact hrs r hr
    · exact hatom M
  intro ξ hξ e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hξ
  simp only [fuseKeys,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_range] at hk
  rcases hk with ((⟨c,hc,rfl⟩ | ⟨c,hc,M,hM,rfl | rfl⟩) | ⟨L,hL,R,hR,rfl⟩) | ⟨i,hi,rfl⟩
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rw [he]; exact entryQ c hc
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact entryQ c hc
    · exact hatom _
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact hatom _
    · exact entryQ c hc
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hatom _
    · exact hatom _
    · exact hatom _
  · simp only [fuseKeyList] at he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have hrow : rows.getD i [] ∈ rows := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      exact List.getElem_mem _
    exact hrows _ hrow c hc

/-- **The words the fusion writes read old letters** (for Lemma 14.13): its atoms are the currents
of the vacua and its other
nodes concatenate the words of the ribbons of the disk and the atoms, so every node written after a program `ws` that
the drawing extends reads letters of the record. -/
theorem fuseMoreOf_letters (ws : WordProgram) (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (pre : ∃ more : WordProgram, m.1 = ws ++ more)
    (oldWords : ∀ e ∈ IO ++ Bd.map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters)
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst) :
    ∀ n ∈ X.fuseMoreOf m O IO Bd, NodeLetters ws T.LetterOK n := by
  obtain ⟨more, hm⟩ := pre
  have lenLe : ws.length ≤ m.1.length := by rw [hm]; simp
  have refOf : ∀ e ∈ IO ++ Bd.map Prod.fst, RefLetters ws T.LetterOK (m.address e) := by
    intro e he
    by_cases hlt : m.address e < ws.length
    · right
      intro a ha
      have hw : ws.word (m.address e) = macroWord m e := by
        rw [macroWord_eq_address, hm, WordProgram.word_append _ _ hlt]
      rw [hw] at ha
      exact Or.inl (oldWords e he a ha)
    · left; omega
  intro n hn
  simp only [fuseMoreOf, fuseMore, List.mem_append] at hn
  rcases hn with hn | hn
  · simp only [fuseAtoms, List.mem_cons, List.mem_map] at hn
    rcases hn with rfl | ⟨M, hM, rfl⟩
    · trivial
    · show T.LetterOK M
      simp only [vacLetters, List.mem_map, List.mem_append] at hM
      obtain ⟨ω, hω, rfl⟩ := hM
      rcases hω with hω | hω
      · exact Or.inl (X.letterOld true ω hω)
      · exact Or.inl (X.letterOld false ω hω)
  · refine crossNodesSeq_letters ws T.LetterOK id _ ?_ _ (by omega) n hn
    refine X.fuseLists_entries (fun e => RefLetters ws T.LetterOK (id e)) m.1 X.vacLetters _ _
      (fun r hr => ?_) (fun M => ?_) (fun row hrow c hc => ?_)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact refOf e he
    · left
      have : m.1.length ≤ atomAddr m.1.length X.vacLetters M := by unfold atomAddr; omega
      show ws.length ≤ atomAddr m.1.length X.vacLetters M
      omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      exact refOf q.1 (port_in v hv q hq)

variable {X}

/-- **A node of a disk starts the fusion reading old and physical letters.** -/
theorem nodeAddrs_initPay {ws : WordProgram} {cross : List ℕ} {F : FuseAddrs} {pa : ℕ × Bool → ℕ}
    {rowAddr : ℕ → ℕ} {word : ℕ → Word} {es : List ℕ} (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {v : MacroVertex} {i : ℕ} (hv : X.FuseNode ws word v)
    (hports : ∀ q ∈ v.2, q.1 ∈ es) (hrow : T.OKAt ws (rowAddr i))
    (hrec : ∀ recipe, v.1 = .inr recipe → recipe.AddrsIn (T.OKAt ws)) :
    NodeAddrs (T := T) ws es (v.2, initPay T F pa rowAddr i v) := by
  refine ⟨hports, ?_⟩
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, -⟩ | ⟨vb, va, J₀, hr, hb, ha, -⟩
  · simp only at hl
    subst hl
    have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [initPay, hnt, hnf]
    rw [e]
    exact ⟨⟨X.okAt_e₀ fits, hrow⟩, T.factorOK_none true, T.factorOK_none false⟩
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    have hr : r ∈ es := hports (r,false) (by simp)
    have okr : T.OKAt ws (pa (r,false)) := X.okAt_cross fits (pf.cross r hr false)
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), some ω, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact ⟨okr, fun _ h => (Option.some.inj h) ▸ ht, T.factorOK_none false⟩
    · have hf : ω ∈ T.vacua false := by
        cases s with
        | false => exact hω
        | true => exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), none, some ω, 1⟩ := by
        simp [initPay, ht, hf]
      rw [e]
      exact ⟨okr, T.factorOK_none true, fun _ h => (Option.some.inj h) ▸ hf⟩
  · simp only at hr
    subst hr
    have h := hrec _ rfl
    exact ⟨⟨⟨addrsIn_factorSplit h.1.1, addrsIn_factorSplit h.1.2⟩, h.2⟩, factorOK_factorSplit hb,
      factorOK_factorSplit ha⟩

variable (X)

/-- **The owner of the fused disk reads old and physical letters** (Lemmas 14.23 and 14.34), when the disk's ribbons
carry old words and the recipes of its owners read old and physical letters. -/
theorem fusedOwner_addrsIn (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (recOK : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses, ∀ a ∈ m.1.word w, T.RecordLetter a.1) :
    (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).AddrsIn
      (T.OKAt (m.1 ++ X.fuseMoreOf m O IO Bd)) := by
  obtain ⟨fits, pf, rowsOK⟩ := X.fuseWrite_inputs m O IO Bd wf hn in_names oldBased
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have portName : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun v hv q hq => wf.ports v (inO v hv) q hq
  have wordSame : ∀ e ∈ m.2.1.map Prod.fst,
      macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)) e = macroWord m e :=
    fun e he => macroWord_extendWords m wf _ e he
  have kinds' : ∀ v ∈ O, X.FuseNode (m.1 ++ X.fuseMoreOf m O IO Bd)
      (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) v := by
    intro v hv
    refine FuseNode.congr_word X (FuseNode.append X (kinds v hv) (wf.recipes v (inO v hv)) _) fun q hq => ?_
    exact wordSame q.1 (portName v hv q hq)
  have start : ∀ x ∈ X.fuseStart m O IO Bd,
      NodeAddrs (T := T) (m.1 ++ X.fuseMoreOf m O IO Bd) (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    refine nodeAddrs_initPay fits pf (kinds' _ hvO) (port_in _ hvO) ?_ ?_
    · intro a ha
      rw [rowsOK n hn'] at ha
      obtain ⟨q, hq, ha'⟩ := List.mem_flatMap.mp ha
      have hq' := port_in _ hvO q hq
      have old := (oldBased q.1 hq').1
      rw [← wordSame q.1 (in_names q.1 hq')] at old
      refine Or.inl ?_
      obtain ⟨e, bb⟩ := q
      cases bb
      · exact old a ha'
      · simp only [portWord, ↓reduceIte, WordNode.dualWord, List.mem_reverse, List.mem_map] at ha'
        obtain ⟨b, hb, rfl⟩ := ha'
        exact old b hb
    · intro recipe hr
      rw [Expr.addrsIn_iff]
      intro w hw a ha
      have within := Expr.within_addrsIn recipe (wf.recipes _ (inO _ hvO) recipe hr)
      have wlt : w < m.1.length := (Expr.addrsIn_iff recipe).mp within w hw
      rw [WordProgram.word_append _ _ wlt] at ha
      exact recOK _ hvO recipe hr w hw a ha
  have closed := NodeAddrs.closeNF X fits _ (NodeAddrs.eliminateNF X fits pf IO.length _ start)
  have node := NodeAddrs.rotKNF X fits pf ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0,false))) _ closed
  exact X.addrsIn_ownerRecipe fits node.2

/-- **The fused owner is a node of the record** (for Lemma 14.13): the fusion of a disk of nodes of the record
writes an owner whose recipe reads labels of the record (the labels of the disk, the transport label, the adjoint
products and the vacua) and words of old and physical letters. -/
theorem fusedOwner_recordNode (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (recNodes : ∀ v ∈ O, T.RecordNode m v) :
    T.RecordNode (X.fuseWrite m O IO Bd) (X.fusedOwner m O IO Bd) := by
  obtain ⟨-, -, -, -, -, -, -, tr, prog, -, -, -⟩ :=
    X.fuseWrite_spec m O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  have port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst := by
    intro v hv q hq
    have h1 := ports.subset (List.mem_flatMap.mpr ⟨v,hv,hq⟩)
    rcases List.mem_append.mp h1 with h2 | h2
    · exact List.mem_append_left _ (mem_bothEnds.mp h2)
    · exact List.mem_append_right _ (List.mem_map_of_mem h2)
  have recOK : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses, ∀ a ∈ m.1.word w,
      T.RecordLetter a.1 := by
    intro v hv recipe hr
    rcases recNodes v hv with ⟨l, -, hl⟩ | ⟨recipe', hr', -, adds⟩
    · rw [hr] at hl; cases hl
    · rw [hr] at hr'
      cases hr'
      exact adds
  have addrs := X.fusedOwner_addrsIn m O IO Bd wf hn kinds in_names oldBased port_in recOK
  refine Or.inr ⟨_, rfl, fun l hl => ?_, fun w hw a ha => ?_⟩
  · rw [Expr.labels_eq_triples] at hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    rcases tr c hc with (⟨v, hv, l, hvl, hcl, -, -⟩ | ⟨v, hv, recipe, hr, hcr⟩) | atom
    · rw [hcl]
      rcases recNodes v hv with ⟨l', hl', hvl'⟩ | ⟨recipe, hr, -, -⟩
      · rw [hvl] at hvl'
        cases hvl'
        simp [ReplayTable.recordLabels, hl']
      · rw [hvl] at hr; cases hr
    · rcases recNodes v hv with ⟨l', -, hvl'⟩ | ⟨recipe', hr', labs, -⟩
      · rw [hr] at hvl'; cases hvl'
      · rw [hr] at hr'
        cases hr'
        exact labs _ (by rw [Expr.labels_eq_triples]; exact List.mem_map_of_mem hcr)
    · rcases atom with ⟨s, ω, hω, W, -, -, hcl, -, -⟩ | ⟨s, ωL, hL, ωR, hR, hcl, -, -⟩ | ⟨s, ω, hω, hcl, -, -⟩
      · rw [hcl]; simp [ReplayTable.recordLabels]
      · rw [hcl]; simp [ReplayTable.recordLabels, (X.productAdjointOld _ _).1]
      · rw [hcl]; simp [ReplayTable.recordLabels, T.vacuaOld s ω hω]
  · rw [prog] at ha
    exact (Expr.addrsIn_iff _).mp addrs w hw a ha

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The owner with its last factor unglued reads labels of the owner it splits, and its current cup.** -/
theorem unglueLast_labels {κ e₀ w : ℕ} {vb J : Expr} {ω x y z l : ℕ}
    (hl : l ∈ (unglueLast κ e₀ w vb J y z).labels) :
    l ∈ (Expr.comp (.tensor vb (.coupon ω x y)) J).labels ∨ l = κ := by
  simp only [unglueLast, cupSnake, Expr.labels, List.append_nil, List.nil_append, List.mem_append,
    List.mem_singleton] at hl
  simp only [Expr.labels, List.mem_append, List.mem_singleton]
  tauto

/-- **The owner with its last factor unglued stays a node of the record** (for Lemma 14.13): the cup of the word of
its vacuum and the words written after the program read the letters of that word, and the current cup is old. -/
theorem unglueLast_recordNode (m : Macro) (v : MacroVertex) {vb J : Expr} {κ ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (rec : T.RecordNode m v)
    (within : (Expr.comp (.tensor vb (.coupon ω x y)) J).Within m.1.length) (hκ : κ ∈ T.oldLabels) (r : ℕ) :
    T.RecordNode (unglueWriteLast m v vb J κ ω x y r)
      (.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length), v.2 ++ [(r,true)]) := by
  rcases rec with ⟨l, -, hl⟩ | ⟨recipe, hr, labs, adds⟩
  · rw [hv] at hl; cases hl
  rw [hv] at hr
  cases hr
  have prog : (unglueWriteLast m v vb J κ ω x y r).1 = m.1 ++ unglueWords m y := rfl
  have wIn := (Expr.addrsIn_iff _).mp (Expr.within_addrsIn _ within)
  have iy : y < m.1.length := wIn y (by simp [Expr.addresses])
  obtain ⟨-, oldW, wz, ww, -⟩ := unglueWords_spec m iy
  have yLetters : ∀ a ∈ m.1.word y, T.RecordLetter a.1 := adds y (by simp [Expr.addresses])
  have dualLetters : ∀ a ∈ WordNode.dualWord (m.1.word y), T.RecordLetter a.1 := by
    intro a ha
    simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact yLetters b hb
  refine Or.inr ⟨_, rfl, fun l hl => ?_, fun w hw a ha => ?_⟩
  · rcases unglueLast_labels (ω := ω) (x := x) hl with hl | rfl
    · exact labs l hl
    · exact T.mem_recordLabels_of_old hκ
  · rw [prog] at ha
    simp only [unglueLast, cupSnake, Expr.addresses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hw
    have old : ∀ w', w' ∈ (Expr.comp (.tensor vb (.coupon ω x y)) J).addresses →
        ∀ a ∈ (m.1 ++ unglueWords m y).word w', T.RecordLetter a.1 := by
      intro w' hw' a' ha'
      rw [oldW w' (wIn w' hw')] at ha'
      exact adds w' hw' a' ha'
    rcases hw with ((hw | rfl) | hw | ((rfl | rfl) | rfl) | rfl | rfl)
    · exact old w (by simp [Expr.addresses, hw]) a ha
    · exact old w (by simp [Expr.addresses]) a ha
    · exact old w (by simp [Expr.addresses, hw]) a ha
    · exact old w (by simp [Expr.addresses]) a ha
    · rw [ww] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact dualLetters a ha
      · exact yLetters a ha
    · rw [wz] at ha
      exact dualLetters a ha
    · rw [wz] at ha
      exact dualLetters a ha
    · rw [wz] at ha
      exact dualLetters a ha

end ReplayTable

end SymPlGH.Record.Direct

module

public import SymPlGH.Paper.Section14RecordPlusRunsFormRotate
public import SymPlGH.Paper.Section14RecordPlusRunsSimSnakePath
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormPipeSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotBase
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcLetters
public import SymPlGH.Paper.Section14RecordPlusRunsGatherStarts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeMarkLetters
public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherAt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordPlusValueSides
public import SymPlGH.Paper.Section14RecordPlusEntryRailValues

/-!
# The runs of the stored form of a rotation at the nodes of a record

(Lemma 14.39, `A rotation, and the stored forms`.)

At a record `R` whose nodes have their expansions, the map of a rotated form (`.rotMap tR tL m k`, read through its
scalar) and the rotated node (`.rotate c k`) carry the runs of the map `m` against the node `c`
(`Record.rotRunsAt_holds`). Each side of the rotation map is the identity of the string of a node `p` of the program or
the inverse map `β` of it past a wire (`Record.RotSides`); the string of `p` is not empty, so `k = |p|` is positive and
the ports `D` of the first `k` letters of the target of `m` are not empty. The expansion of the side is then the
identity of `D`, the bent side at the dual current of a bank, or the snake side at an undualled bank current
(`rotSide_simP`), and the runs of the expansion of the rotation map against that of the rotated node follow from
`formRunsX_rotate`, with the same codes (`codesAt_rotMapE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Words

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The current carried past a list of ports is the current carried past its string, when the transports compose. -/
theorem trF_pws (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M
  | [], M => (hnil M).symm
  | a :: L, M => by rw [PlusCatalogue.trF, trF_pws hnil happ L M, ← happ, pws_cons]

theorem portsLen_append' (A B : List (ℕ × Bool)) :
    Cat.portsLen ws (A ++ B) = Cat.portsLen ws A + Cat.portsLen ws B := by
  simp [PlusCatalogue.portsLen]

end Words

section Sides

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-- The string of a node of the program of a record whose words of the leaves that are not shared have letters is not
empty: a shared leaf is a letter. -/
theorem word_ne_nil_of_pos
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    {p : ℕ} (hp : p < R.program.length) : R.program.word p ≠ [] := by
  by_cases hs : Record.SharedLeaf K R p
  · obtain ⟨⟨c, o, hn, -⟩, -⟩ := hs
    have hw : R.program.word p = [(c, o)] := by rw [word_eq_readBefore, hn]; rfl
    rw [hw]; exact List.cons_ne_nil _ _
  · intro h
    have := hpos p hp hs
    rw [Cat.word_flatAddr R.program p hp, h] at this
    simp at this

/-- **A side of a rotation map, expanded** (see the head of the file): at the identity of the string of `p`, or the
inverse map `β` of it past a wire, with `k = |p|` positive and the dual of the string of the first items `J₁` of the
target of the map that of `p`, the side `sideE` past the dual ports `D` of `J₁` is a side with the paths of its wires,
without markers; its wires are leaves, and the letters of the target of the side are those of `D^∨` and its target
wires. -/
theorem rotSide_simP (hE : Record.ExpOKP Cat K R) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) (hcl : Cat.BankClosed)
    {t p k : ℕ} (ht : t < R.exprs.length) (hk : (R.program.word p).length = k) (hk0 : k ≠ 0)
    (hside : R.exprs[t]? = some (.ident p) ∨ ∃ w, R.exprs[t]? = some (.transport p w true))
    {lt : List Item × List Item} (hlt : R.exprLegs K t = some lt) {cS cT : List Item × List Item}
    (hcS : splitItems R.program ((itemsWord R.program lt.1).length - k) lt.1 = some cS)
    (hcT : splitItems R.program k lt.2 = some cT)
    {cJ1 : List Item} (hJ1 : ∀ it ∈ cJ1, it.InProgram R.program) (hok : cJ1.all (itemIsNode R.program) = true)
    (hJ : itemsWord R.program cS.2 = WordNode.dualWord (itemsWord R.program cJ1)) (x : CExpr P.R.signature) :
    dualPorts (Cat.ports R.program cJ1) ≠ [] ∧ ∃ wS wT,
      Cat.SideSimP R.program (Cat.sideE R.program (dualPorts (Cat.ports R.program cJ1)) true cS.1 cT.2 x)
        (dualPorts (Cat.ports R.program cJ1)) wS wT (Cat.flatAddr R.program)
        (fun q => q < R.program.length ∧ 0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
        (fun q => q < R.program.length ∧ ¬ Record.SharedLeaf K R q) ∧
      markers (Cat.sideE R.program (dualPorts (Cat.ports R.program cJ1)) true cS.1 cT.2 x) = [] ∧
      Cat.portsLen R.program (Cat.ports R.program cS.1) = wS ∧ Cat.portsLen R.program (Cat.ports R.program cT.2) = wT ∧
      (∀ a ∈ Cat.ports R.program cS.1, ∃ l ∈ Cat.letters, a = Cat.bentLeafPort R.program l) ∧
      (∀ a ∈ Cat.ports R.program cT.2, ∃ l ∈ Cat.letters, a = Cat.bentLeafPort R.program l) ∧
      (Cat.flatW (itemsWord R.program lt.2)).length =
        (Cat.flatW (WordNode.dualWord (itemsWord R.program cJ1))).length + wT := by
  -- the facts on the ports `D`, from the string of `p`
  have hDa : ∀ a ∈ dualPorts (Cat.ports R.program cJ1), a.1 < Cat.n1 R.program :=
    (nodePorts_dual (nodePorts_ports (Cat := Cat) hJ1 hok)).lt
  have haddr : ∀ q, ((q < R.program.length ∧ 0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length) ∨
      (q < R.program.length ∧ ¬ Record.SharedLeaf K R q)) → Cat.flatAddr R.program q < Cat.n0 R.program :=
    fun q hq => Cat.flatAddr_lt R.program q (hq.elim And.left And.left)
  have hposB : ∀ q, (q < R.program.length ∧ ¬ Record.SharedLeaf K R q) →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length := fun q hq => hE.pos q hq.1 hq.2
  have hposOB : ∀ q, ((q < R.program.length ∧
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length) ∨
      (q < R.program.length ∧ ¬ Record.SharedLeaf K R q)) →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length :=
    fun q hq => hq.elim And.right (hposB q)
  have common : ∀ (hS2 : cS.2 = [Item.node p false]),
      R.program.word p = WordNode.dualWord (itemsWord R.program cJ1) ∧
      dualPorts (Cat.ports R.program cJ1) ≠ [] ∧
      Cat.portsWord R.program (dualPorts (Cat.ports R.program cJ1)) = Cat.flatW (R.program.word p) := by
    intro hS2
    rw [hS2] at hJ
    have hJw : R.program.word p = WordNode.dualWord (itemsWord R.program cJ1) := by
      simpa [itemsWord, Item.word] using hJ
    refine ⟨hJw, ?_, ?_⟩
    · intro hnil'
      have hP : Cat.ports R.program cJ1 = [] := by
        simpa [dualPorts] using hnil'
      have hc : cJ1 = [] := by
        rcases cJ1 with _ | ⟨it, rest⟩
        · rfl
        · have hn := List.all_eq_true.mp hok it (List.mem_cons_self ..)
          cases it with
          | node i b => simp [PlusCatalogue.ports, PlusCatalogue.itemPorts] at hP
          | wire a => simp [itemIsNode] at hn
      have h0 : R.program.word p = [] := by rw [hJw, hc]; rfl
      have h1 := congrArg List.length h0
      rw [hk] at h1
      exact hk0 h1
    · show Cat.pws R.program (dualPorts (Cat.ports R.program cJ1)) = _
      rw [pws_dualPorts]
      show WordNode.dualWord ((Cat.ports R.program cJ1).flatMap (portWordAt (Cat.plusProgram R.program))) = _
      rw [PlusCatalogue.portWords_ports (Cat := Cat) cJ1 hJ1, hJw]
      unfold PlusCatalogue.flatW
      rw [Cat.flatMap_wl_dualWord]
  rcases hside with he | ⟨w, he⟩
  · -- the identity of the string of `p`
    have he' : R.exprs[t] = .ident p := by rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    have hL := exprLegs_eq K R t ht
    rw [hlt, he'] at hL
    simp only [ENode.legs, Option.some.injEq] at hL
    subst hL
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, Nat.sub_self,
      splitItems_zero] at hcS
    cases hcS
    have hcT' : cT = ([Item.node p false], []) := by
      simp only [splitItems, hk0, ↓reduceIte, Item.word, hk, le_refl, Nat.sub_self, Option.map_some] at hcT
      exact (Option.some.inj hcT).symm
    subst hcT'
    obtain ⟨hJw, hD, -⟩ := common rfl
    refine ⟨hD, 0, 0, ?_⟩
    simp only [PlusCatalogue.sideE, ite_true, ↓reduceIte, PlusCatalogue.sideCore]
    refine ⟨sideSimP_id _ _ _ _, markers_idPorts _, by simp [PlusCatalogue.ports, PlusCatalogue.portsLen],
      by simp [PlusCatalogue.ports, PlusCatalogue.portsLen], by simp [PlusCatalogue.ports],
      by simp [PlusCatalogue.ports], ?_⟩
    rw [show itemsWord R.program [Item.node p false] = R.program.word p by simp [itemsWord, Item.word], hJw,
      Nat.add_zero]
  · -- the inverse map `β` of the string of `p` past the wire `w`
    have he' : R.exprs[t] = .transport p w true := by
      rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    have hcov := hE.cov _ (List.getElem_mem ht)
    rw [he'] at hcov
    obtain ⟨-, hcase⟩ := hcov
    obtain ⟨nn, hsrc, htgt, hcur⟩ : ∃ nn, (K.transport (R.program.word p) w true).src = K.wire w :: R.program.word p ∧
        (K.transport (R.program.word p) w true).tgt = R.program.word p ++ [nn] ∧
        ((∃ M, Cat.wl (K.wire w) = [(M, false)] ∧ Cat.bank M ∧
          Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (R.program.word p))) M, false)]) ∨
        (∃ N, (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome ∧ Cat.wl (K.wire w) = [(N, true)] ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.flatW (R.program.word p))) N) ∧
          Cat.trW (Cat.flatW (R.program.word p)) (Cat.trW (WordNode.dualWord (Cat.flatW (R.program.word p))) N) = N ∧
          Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (R.program.word p))) N, true)])) := by
      rcases hcase with ⟨M, nn, hw, hbM, hif, hnn⟩ | ⟨N, nn, -, hinc, hw, hbM, hNM, hsrc, htgt, hnn⟩
      · simp only [↓reduceIte] at hif hnn
        exact ⟨nn, hif.1, hif.2, .inl ⟨M, hw, hbM, hnn⟩⟩
      · exact ⟨nn, hsrc, htgt, .inr ⟨N, hinc, hw, hbM, hNM, hnn⟩⟩
    have hL := exprLegs_eq K R t ht
    rw [hlt, he'] at hL
    simp only [ENode.legs, Option.some.injEq] at hL
    subst hL
    have hS1 : kitItems R.program p false (K.transport (R.program.word p) w true).src =
        [Item.wire (K.wire w), Item.node p false] := by
      rw [hsrc]; simp [kitItems]
    have hT1 : kitItems R.program p true (K.transport (R.program.word p) w true).tgt =
        [Item.node p false, Item.wire nn] := by
      rw [htgt]; simp [kitItems]
    simp only [Bool.not_true] at hcS hcT
    rw [hS1] at hcS
    rw [hT1] at hcT
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, List.length_cons,
      List.singleton_append, Nat.add_sub_cancel_left, splitItems, one_ne_zero, ↓reduceIte, List.length_singleton,
      le_refl, Nat.sub_self, splitItems_zero, Option.map_some] at hcS
    cases hcS
    have hcT' : cT = ([Item.node p false], [Item.wire nn]) := by
      simp only [splitItems, hk0, ↓reduceIte, Item.word, hk, le_refl, Nat.sub_self, splitItems_zero,
        Option.map_some] at hcT
      exact (Option.some.inj hcT).symm
    subst hcT'
    obtain ⟨hJw, hD, hpw⟩ := common rfl
    refine ⟨hD, 1, 1, ?_⟩
    have hlen : (Cat.flatW (itemsWord R.program [Item.node p false, Item.wire nn])).length =
        (Cat.flatW (WordNode.dualWord (itemsWord R.program cJ1))).length + (Cat.wl nn).length := by
      rw [show itemsWord R.program [Item.node p false, Item.wire nn] = R.program.word p ++ [nn] by
        simp [itemsWord, Item.word], hJw]
      simp [PlusCatalogue.flatW]
    rw [hT1, hlen]
    simp only [PlusCatalogue.sideE, ite_true, ↓reduceIte, PlusCatalogue.sideCore]
    rcases hcur with ⟨M, hw, hbM, hnn⟩ | ⟨N, hinc, hw, hbM, hNM, hnn⟩
    · -- an undualled bank current: the snake side
      have hMl : ((M, false) : Letter) ∈ Cat.letters := letters_of_bank hcl hbM false
      have hNb : Cat.bank (Cat.trW (WordNode.dualWord (Cat.flatW (R.program.word p))) M) := (hcl _ _ hbM).1
      have hNl := letters_of_bank hcl hNb false
      have hg : Cat.bank M ∧ Cat.wl nn = [(Cat.trF R.program (dualPorts (dualPorts (Cat.ports R.program cJ1))) M,
          false)] := by
        refine ⟨hbM, ?_⟩
        rw [hnn, trF_pws hnil happ, pws_dualPorts]
        have : Cat.pws R.program (dualPorts (Cat.ports R.program cJ1)) = Cat.flatW (R.program.word p) := hpw
        rw [this]
      rw [hw]
      simp only [hg, and_self, ↓reduceIte]
      refine ⟨snakeSide_simP hD hDa hcl hbM haddr hposOB, markers_snakeSide _ _, ?_, ?_, ?_, ?_, ?_⟩
      · simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hw, PlusCatalogue.portsLen,
          portWordAt_leaf Cat R.program _ hMl]
      · simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hg.2, PlusCatalogue.portsLen]
        rw [portWordAt_leaf Cat R.program _
          (letters_of_bank hcl (Cat.bank_trF (ws := R.program) hcl _ M hbM) false)]
        try rfl
      · intro a ha
        simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, hw, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at ha
        exact ⟨_, hMl, ha⟩
      · intro a ha
        simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, hnn, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at ha
        exact ⟨_, hNl, ha⟩
      · simp [hnn]
    · -- the dual current of a bank: the bent side
      set M := Cat.trW (WordNode.dualWord (Cat.flatW (R.program.word p))) N with hM
      have hNb : Cat.bank N := by have := (hcl (Cat.flatW (R.program.word p)) M hbM).1; rwa [hNM] at this
      have hNl : ((N, true) : Letter) ∈ Cat.letters := letters_of_bank hcl hNb true
      have hMl : ((M, true) : Letter) ∈ Cat.letters := letters_of_bank hcl hbM true
      have hg : (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome = true ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord R.program (dualPorts (Cat.ports R.program cJ1)))) N) ∧
          Cat.trF R.program (dualPorts (Cat.ports R.program cJ1))
            (Cat.trW (WordNode.dualWord (Cat.portsWord R.program (dualPorts (Cat.ports R.program cJ1)))) N) = N ∧
          Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.portsWord R.program (dualPorts (Cat.ports R.program cJ1)))) N,
            true)] := by
        rw [hpw, trF_pws hnil happ]
        have : Cat.pws R.program (dualPorts (Cat.ports R.program cJ1)) = Cat.flatW (R.program.word p) := hpw
        rw [this]
        exact ⟨hinc, hbM, hNM, hnn⟩
      rw [hw]
      simp only [hg, and_self, ↓reduceIte]
      rw [hpw]
      refine ⟨bentSide_simP hD hDa hcl hbM hNb haddr hposB, markers_bentSide _ _ _, ?_, ?_, ?_, ?_, ?_⟩
      · simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hw, PlusCatalogue.portsLen,
          portWordAt_leaf Cat R.program _ hNl]
      · simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, hnn, PlusCatalogue.portsLen,
          portWordAt_leaf Cat R.program _ hMl]
      · intro a ha
        simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, hw, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at ha
        exact ⟨_, hNl, ha⟩
      · intro a ha
        simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, hnn, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at ha
        exact ⟨_, hMl, ha⟩
      · simp [hnn]

end Sides

section Main

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-- **The runs through the rotation maps of a record** (see the head of the file): at a record whose nodes have their
expansions, with the words of the leaves that are not shared of positive length, whose rotation maps read sides of
rotations, over a catalogue whose transports keep the colours of the bank currents and compose, the runs of the map
of a form against its node give those of the rotated form, with the same codes. -/
theorem Record.rotRunsAt_holds (hE : Record.ExpOKP Cat K R) (htr : Cat.TransColour) (hrs : R.RotSides)
    (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    Record.RotRunsAt Cat K R := by
  intro c c' m m' m₀ tR tL k ci p hc' hm' hm₀ hcc hmm hm0' htRm htLm _ _ hT hNo hF
  obtain ⟨⟨sa, ta, hlm, hlc⟩, back, fwd, bB, bF, NM, NC, X⟩ := hF
  have hm₀l : m₀ < R.exprs.length := (List.getElem?_eq_some_iff.mp hm₀).1
  have hem₀ : R.exprs[m₀] = .rotMap tR tL m k := (List.getElem?_eq_some_iff.mp hm₀).2
  have hc'l : c' < R.exprs.length := (List.getElem?_eq_some_iff.mp hc').1
  have hec' : R.exprs[c'] = .rotate c k := (List.getElem?_eq_some_iff.mp hc').2
  -- the sides
  obtain ⟨⟨-, pR, hpR, hkR, hsR⟩, ⟨-, pL, hpL, hkL, hsL⟩⟩ := hrs m₀ tR tL m k hm₀
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hkR
    exact word_ne_nil_of_pos hE.pos hpR (List.eq_nil_of_length_eq_zero hkR)
  -- the items of the nodes
  obtain ⟨sR, tR', hlR, -, -, hinR⟩ := hE.typed tR (by omega)
  obtain ⟨sL, tL', hlL, -, -, hinL⟩ := hE.typed tL (by omega)
  obtain ⟨src0, tgt0, hl0, -, -, -⟩ := hE.typed m₀ hm₀l
  obtain ⟨sm, tm, hlm', -, -, hinm⟩ := hE.typed m (by omega)
  rw [hlm] at hlm'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlm')
  have e0 := exprLegs_eq K R m₀ hm₀l
  rw [hl0, hem₀] at e0
  simp only [ENode.legs, htRm, htLm, hmm, ↓reduceIte, hlR, hlL, hlm, Option.bind_some] at e0
  obtain ⟨⟨J1, J2⟩, hcJ, ⟨R1, R2⟩, hcR, ⟨L1, L2⟩, hc_l, ⟨Lt1, Lt2⟩, hcLt, ⟨Rt1, Rt2⟩, hcRt, hif⟩ := by
    simpa only [Option.bind_eq_some_iff] using e0.symm
  rw [Option.ite_none_right_eq_some] at hif
  obtain ⟨⟨j1, -, j3, j4, -, -⟩, hst⟩ := hif
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
  have hta : ta = J1 ++ J2 := (splitItems_spec R.program k ta _ hcJ).1
  have hJ1 : ∀ it ∈ J1, it.InProgram R.program := fun it hit =>
    hinm it (List.mem_append_right _ (by rw [hta]; exact List.mem_append_left _ hit))
  have hok : J1.all (itemIsNode R.program) = true :=
    List.all_eq_true.mpr fun it hit => hT sa ta hlm it (by rw [hta]; exact List.mem_append_left _ hit)
  have hcl : Cat.BankClosed := by
    have := hE.cov _ (List.getElem_mem hm₀l)
    rw [hem₀] at this
    exact (show Cat.BankClosed ∧ Cat.WiresOld from this).1
  -- the two sides, expanded
  obtain ⟨hD, wRS, wRT, sRs, mR, lRS, lRT, leafR1, -, wR⟩ :=
    rotSide_simP hE hnil happ hcl (show tR < R.exprs.length by omega) hkR hk0 hsR hlR hcR hcRt hJ1 hok j4
      (Record.nodeTagged Cat K R tR)
  obtain ⟨-, wLS, wLT, sLs, mL, lLS, lLT, leafL1, leafLt2, -⟩ :=
    rotSide_simP hE hnil happ hcl (show tL < R.exprs.length by omega) hkL hk0 hsL hlL hc_l hcLt hJ1 hok j1
      (Record.nodeTagged Cat K R tL)
  have hposOB : ∀ q, ((q < R.program.length ∧
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length) ∨
      (q < R.program.length ∧ ¬ Record.SharedLeaf K R q)) →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length :=
    fun q hq => hq.elim And.right (fun h => hE.pos q h.1 h.2)
  have hG := sidePair_simP hD sLs sRs lRS lLT
    (fun q hq β => noOcc_idPorts_leaves _ leafR1 (Cat.flatAddr_lt R.program q (hq.elim And.left And.left))
      (hposOB q hq) β)
    (fun q hq β => noOcc_idPorts_leaves _ leafLt2 (Cat.flatAddr_lt R.program q (hq.elim And.left And.left))
      (hposOB q hq) β)
    (fun q hq => hE.pos q hq.1 hq.2)
  have hLwl : Cat.portsLen R.program (Cat.ports R.program (R1 ++ L1)) =
      Cat.portsLen R.program (Cat.ports R.program R1) + wLS := by
    rw [ports_append', portsLen_append', lLS]
  rw [← hLwl] at hG
  have hGm : markers (CExpr.comp (.tensor (Cat.idPorts R.program (Cat.ports R.program R1))
        (Cat.sideE R.program (dualPorts (Cat.ports R.program J1)) true L1 Lt2 (Record.nodeTagged Cat K R tL)))
      (.tensor (Cat.sideE R.program (dualPorts (Cat.ports R.program J1)) true R1 Rt2 (Record.nodeTagged Cat K R tR))
        (Cat.idPorts R.program (Cat.ports R.program Lt2)))) = [] :=
    markers_comp_nil (markers_tensor_nil (markers_idPorts _) mL) (markers_tensor_nil mR (markers_idPorts _))
  have hLw : ∀ a ∈ Cat.ports R.program (R1 ++ L1), ∃ l ∈ Cat.letters, a = Cat.bentLeafPort R.program l := by
    intro a ha
    rw [ports_append', List.mem_append] at ha
    exact ha.elim (leafR1 a) (leafL1 a)
  -- the expansions of the map of the rotated form and of the rotated node
  have hpl := plusAt_eq Cat (Cat.legTag R.program) K R m₀ hm₀l
  rw [hE.toExpOK.plusAt hl0, hem₀] at hpl
  simp only [PlusCatalogue.nodePlus, htRm, htLm, hmm, ↓reduceIte, hE.toExpOK.plusAt hlR, hE.toExpOK.plusAt hlL,
    hE.toExpOK.plusAt hlm, Option.bind_some, hlR, hlL, hlm, hcJ, hcR, hc_l, hcLt, hcRt, Option.map_some,
    Option.some.injEq] at hpl
  have hN0 : Record.nodeTagged Cat K R m₀ = Cat.rotMapE R.program (Record.nodeTagged Cat K R m)
      (.comp (.tensor (Cat.idPorts R.program (Cat.ports R.program R1))
          (Cat.sideE R.program (dualPorts (Cat.ports R.program J1)) true L1 Lt2 (Record.nodeTagged Cat K R tL)))
        (.tensor (Cat.sideE R.program (dualPorts (Cat.ports R.program J1)) true R1 Rt2 (Record.nodeTagged Cat K R tR))
          (Cat.idPorts R.program (Cat.ports R.program Lt2))))
      (Cat.ports R.program (R1 ++ L1)) (Cat.ports R.program J1) (Cat.ports R.program J2) := by
    rw [hpl, hok]; rfl
  have hNm' : Record.nodeTagged Cat K R m' = Record.nodeTagged Cat K R m₀ := by
    have h := plusAt_scalar' (Cat := Cat) (K := K) hm' hm0'
    unfold Record.plusAt at h
    unfold Record.nodeTagged
    rw [h]
  have hLm' : R.exprLegs K m' = R.exprLegs K m₀ := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp hm'
    rw [exprLegs_eq K R m' hj, hej]
    simp [ENode.legs, hm0']
  have hX := hE.toExpOK.plusAt hlc
  unfold Record.plusAt at hX
  have hNc' : Record.nodeTagged Cat K R c' =
      Cat.rotE R.program (Record.nodeTagged Cat K R c) (Cat.ports R.program J1) (Cat.ports R.program J2) := by
    rw [hta] at hlc hcJ
    exact (nodeTagged_rotate Cat K R hc'l hec' hcc hlc hcJ hX).1
  -- the facts on the old map and the old node
  have hlenm := Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hlm 0
  have hlenc := Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hlc 0
  have hsrcx := (Record.runSrc_nodeTagged_nil hE.listed hE.old hE.typed hE.cov hlc).1
  have htxl : (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R c) 0).length =
      Cat.portsLen R.program (Cat.ports R.program J1) + Cat.portsLen R.program (Cat.ports R.program J2) := by
    rw [hlenc.2, hta, ports_append', ← portsLen_append']; rfl
  have hLt2 : ∀ it ∈ Lt2, it.InProgram R.program := fun it hit =>
    hinL it (List.mem_append_right _
      (by rw [(splitItems_spec R.program k _ _ hcLt).1]; exact List.mem_append_right _ hit))
  have hsa : ∀ it ∈ sa, it.InProgram R.program := fun it hit => hinm it (List.mem_append_left _ hit)
  have hwT : (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0).length =
      wRT + Cat.portsLen R.program (Cat.ports R.program Lt2) := by
    rw [hlenm.1, pLen_eq_flatW sa hsa]
    have e2 : Cat.portsLen R.program (Cat.ports R.program Lt2) = (Cat.flatW (itemsWord R.program Lt2)).length :=
      pLen_eq_flatW Lt2 hLt2
    have h3 := congrArg (fun u => (Cat.flatW u).length) j3
    simp only [PlusCatalogue.flatW, List.flatMap_append, List.length_append] at h3 wR e2 ⊢
    omega
  have hJnd : ((runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0).map Prod.fst).Nodup :=
    srcNodup_of_noCap _ _ 0 (Record.srcNoCap_nodeTagged (Cat := Cat) K R m)
  have hJf : ∀ vb ∈ runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0, vb.2 = false := by
    intro vb hvb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvb
    have h := runSrc_flag_false (W := Cat.plusProgram R.program) (c := Record.nodeTagged Cat K R m)
      (fun j hj l hl hjl => by
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hl] at hjl
        exact (List.Nodup.getElem_inj_iff hJnd (hi := by simpa using hj) (hj := by simpa using hl)).mp
          (by simpa using hjl)) hi
    rwa [List.getD_eq_getElem _ _ hi] at h
  have hJmk : ∀ e ∈ markers (Record.nodeTagged Cat K R m),
      LetterAt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0 (e.1, 0) := fun e he =>
    marker_letterAt he (by rw [marker_port_length htr hE.cov m he]; omega)
  have hNoSh : ∀ q, Record.SharedLeaf K R q → ∀ p y, ¬ OccLetter (Cat.plusProgram R.program)
      (Cat.rotE R.program (Record.nodeTagged Cat K R c) (Cat.ports R.program J1) (Cat.ports R.program J2))
      (Cat.flatAddr R.program q) p y := by
    rw [← hNc']; exact hNo
  obtain ⟨b', f', bB', bF', NM', NC', Y⟩ := formRunsX_rotate hG hGm hLw X hwT hsrcx htxl hJf hJnd hJmk hE.pos hNoSh
  refine ⟨⟨⟨R1 ++ L1, J2 ++ J1, by rw [hLm', hl0], ?_⟩, ?_⟩, ?_⟩
  · -- the items of the rotated node
    have e1 := exprLegs_eq K R c' hc'l
    rw [hec'] at e1
    simp only [ENode.legs, hcc, ↓reduceIte, ite_true, hlc, Option.bind_some, hcJ, Option.map_some] at e1
    exact e1
  · rw [hNm', hN0, hNc']
    exact ⟨_, _, _, _, _, _, Y⟩
  · rw [hNm', hN0]
    exact codesAt_rotMapE hGm

end Main

end SymPlGH.Paper.Section14Record

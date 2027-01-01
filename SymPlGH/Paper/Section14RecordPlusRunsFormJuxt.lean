module

public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherBox
public import SymPlGH.Paper.Section14RecordPlusRunsSimPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsSimRotate

/-!
# The runs of the form of a juxtaposition (proof of Lemma 14.23, `Boxes`, juxtaposition)

The form of the juxtaposition of two contents has the map `G ; (m₁ ⊗ m₂)`, the gathering map `G` composed before the
juxtaposed maps of the two forms, and the node `c₁ ⊗ c₂`. When the runs of `mᵢ` follow those of `cᵢ`, the runs of the
new map follow those of the new node (`formRunsE_juxt`): the simulations of the two forms are juxtaposed and moved past
`G`, all of whose letters are new; the runs of the new letters through `G` have their ends and starts by
`RunsShape.gather`. Beyond the two forms this takes the shape of `G` and what it asks of the runs from the source of
`m₁ ⊗ m₂`, the markers, starts and shared leaves of the new record, no occurrences in `G`, and the codes of the new map.

`formRunsE_of_sim_mk` is `formRunsE_of_sim` with the markers of the map sent to markers of the node with the same
leaf letter, start and auxiliary flag (instead of the same code).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs of a stored form from simulations**, the markers of the map going to markers of the node with the same
leaf letter, start and auxiliary flag. -/
theorem formRunsE_of_sim_mk {r : Record} {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop} {GB : ℕ → Prop}
    (hR : RunSim (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node)
      back NewM NewC)
    (hO : OccSim (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Record.nodeTagged Cat K r fm.node)
      back NewM NewC (Cat.flatAddr r.program) (fun q => IsProgLeaf r.program q ∧ ¬ Record.SharedLeaf K r q)
      GB bBack bFwd)
    (hGB : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → GB q)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hfj : ∀ c d, JoinsAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0 c d → ¬ NewC c →
      LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0 (fwd c) (fwd d))
    (hfb : ∀ x, LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0 x → ¬ NewM x →
      LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0 x (fwd (back x)))
    (hSrc : ∀ x, ExprSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → NewM x)
    (hTgtM : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0, ¬ NewM vb.1)
    (hTgtC : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0, ¬ NewC vb.1)
    (hTgtFwd : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0, fwd (back vb.1) = vb.1)
    (hShape : RunsShape (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) NewM
      (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2))
    (hMk : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ¬ NewM (e.1, 0) →
      ∃ e₀ ∈ markers (Record.nodeTagged Cat K r fm.node), back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) ∧
        Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
        Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
          Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
        Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e)
    (hMk' : ∀ e₀ ∈ markers (Record.nodeTagged Cat K r fm.node), ¬ NewC (e₀.1, 0) →
      ∃ e ∈ markers (Record.nodeTagged Cat K r fm.map), ¬ NewM (e.1, 0) ∧ back (e.1, 0) = (e₀.1, 0) ∧
        fwd (e₀.1, 0) = (e.1, 0))
    (sharedNoOcc : ∀ q p x, Record.SharedLeaf K r q →
      ¬ OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) p x)
    (codes : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ e' ∈ markers (Record.nodeTagged Cat K r fm.map),
      e.2.1 = e'.2.1 → e = e')
    (codesOther : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ f < r.faces.length,
      Record.faceContent r f ≠ fm.node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)), e.2.1 ≠ e'.2.1) :
    Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC := by
  set W := Cat.plusProgram r.program
  set A := Record.nodeTagged Cat K r fm.map
  set B := Record.nodeTagged Cat K r fm.node
  have eA : (runTgt W A 0).filter (keepP NewM) = runTgt W A 0 := by
    rw [List.filter_eq_self]; intro vb hvb; simp [keepP, hTgtM vb hvb]
  have eB : (runTgt W B 0).filter (keepP NewC) = runTgt W B 0 := by
    rw [List.filter_eq_self]; intro vb hvb; simp [keepP, hTgtC vb hvb]
  refine ⟨fun x y h hx => (hR.closedA' h).mp hx, fun x y h hx => (hR.closedB' h).mp hx, hSrc, hTgtM, hTgtC,
    hShape.ends, hShape.start, fun x hx hxn => hR.letter x hx hxn, fun a b φ h ha => hfj a b ⟨φ, h⟩ ha,
    fun a b φ h ha => hR.joinBack a b ⟨φ, h⟩ ha, fun x hx hxn => hfb x hx hxn, ?_, hTgtFwd, hMk, hMk',
    fun q p x hq hsh hx => hO.occ q ⟨hq, hsh⟩ p x hx, sharedNoOcc,
    fun q hq hsh β hβ => hO.block q (hGB q hq hsh) β hβ,
    fun q hq hsh β β' h1 h2 h3 => hO.step q (hGB q hq hsh) β β' h1 h2 h3,
    fun q hq hsh β hβ => hO.backFwd q (hGB q hq hsh) β hβ, codes, codesOther, ?_⟩
  · have := hR.tgt
    rw [eA, eB] at this
    exact this
  · intro q hq hsh β ks hβ hks
    have hks' : ∀ p < (W.word (Cat.flatAddr r.program q)).length,
        (tgtN W B NewC)[ks p]? = some (blockLetter W (Cat.flatAddr r.program q) β p) := by
      intro p hp
      obtain ⟨a, ha⟩ := hks p hp
      unfold tgtN; rw [eB, List.getElem?_map, ha]; rfl
    obtain ⟨D, hD, hDk, hDc⟩ := hO.tgtBlock q (hGB q hq hsh) (hpos q hq hsh) β ks hβ hks'
    refine ⟨D, hD, fun p hp => ?_, hDc⟩
    have := hDk p hp
    unfold tgtN at this; rw [eA] at this
    exact getElem?_map_fst_pair this

/-- **The ends and starts of the runs depend on the starts at the markers only.** -/
theorem RunsShape.congr_st {W : WordProgram} {E : CExpr P.R.signature} {N : ℕ × ℕ → Prop} {st st' : ℕ → Bool}
    (h : RunsShape W E N st) (hst : ∀ e ∈ markers E, st e.2.1 = st' e.2.1) : RunsShape W E N st' := by
  refine ⟨h.ends, fun x hx hn => ?_⟩
  obtain ⟨a, ⟨ha, hla⟩, hu⟩ := h.start x hx hn
  have conv : ∀ a', ((∃ e ∈ markers E, a' = (e.1, 0) ∧ st' e.2.1 = true) ∨ SrcStart W E st' a') ↔
      ((∃ e ∈ markers E, a' = (e.1, 0) ∧ st e.2.1 = true) ∨ SrcStart W E st a') := by
    intro a'
    constructor
    · rintro (⟨e, he, h1, h2⟩ | h')
      · exact .inl ⟨e, he, h1, by rw [hst e he]; exact h2⟩
      · exact .inr ⟨h'.1, fun e he hs hl => h'.2 e he (by rw [← hst e he]; exact hs) hl⟩
    · rintro (⟨e, he, h1, h2⟩ | h')
      · exact .inl ⟨e, he, h1, by rw [← hst e he]; exact h2⟩
      · exact .inr ⟨h'.1, fun e he hs hl => h'.2 e he (by rw [hst e he]; exact hs) hl⟩
  exact ⟨a, ⟨(conv a).mpr ha, hla⟩, fun a' ⟨ha', hla'⟩ => hu a' ⟨(conv a').mp ha', hla'⟩⟩

/-! ## The juxtaposition -/

/-- **The runs of the form of a juxtaposition** (see the head of the file): the new map is `G ; (m₁ ⊗ m₂)` and the new
node `c₁ ⊗ c₂` over the program of `r`, for the forms `f₁`, `f₂` of `r` with the maps `mᵢ` and the nodes `cᵢ`. -/
theorem formRunsE_juxt {r r' : Record} {f₁ f₂ fm' : BVForm} {back₁ fwd₁ back₂ fwd₂ : ℕ × ℕ → ℕ × ℕ}
    {bB₁ bF₁ bB₂ bF₂ : ℕ → OccBlock → OccBlock} {NM₁ NC₁ NM₂ NC₂ : ℕ × ℕ → Prop}
    (H₁ : Record.FormRunsE Cat K r f₁ back₁ fwd₁ bB₁ bF₁ NM₁ NC₁)
    (H₂ : Record.FormRunsE Cat K r f₂ back₂ fwd₂ bB₂ bF₂ NM₂ NC₂)
    (hBs₁ : (runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r f₁.node) 0).filter (keepP NC₁) = [])
    (hBs₂ : (runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r f₂.node) 0).filter (keepP NC₂) = [])
    (hON₁ : ∀ q, IsProgLeaf r.program q → ¬ Record.SharedLeaf K r q → ∀ p y,
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r f₁.node) (Cat.flatAddr r.program q) p y → ¬ NC₁ y)
    (hON₂ : ∀ q, IsProgLeaf r.program q → ¬ Record.SharedLeaf K r q → ∀ p y,
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r f₂.node) (Cat.flatAddr r.program q) p y → ¬ NC₂ y)
    {G : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape (Cat.plusProgram r.program) G nI nO oO cO)
    (hp : r'.program = r.program)
    (hm : Record.nodeTagged Cat K r' fm'.map =
      .comp G (.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)))
    (hn : Record.nodeTagged Cat K r' fm'.node = .tensor (Record.nodeTagged Cat K r f₁.node) (Record.nodeTagged Cat K r f₂.node))
    (hlen : (runSrc (Cat.plusProgram r.program)
      (.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)) 0).length = nO)
    (hnd : ∀ j < nO, ∀ k < nO,
      srcLetter (Cat.plusProgram r.program) (.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)) j =
        srcLetter (Cat.plusProgram r.program) (.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)) k →
        j = k)
    (hstart : ∀ j < nO, (Record.runStarts Cat K r' (legOfCode (cO j)).1 (legOfCode (cO j)).2.1 (legOfCode (cO j)).2.2 = true ↔
      (((runSrc (Cat.plusProgram r.program)
        (.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)) 0).getD j ((0, 0), false)).2 = false ∧
      ∀ e ∈ markers (CExpr.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)),
        LinkedAt (Cat.plusProgram r.program) (.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)) 0
          (srcLetter (Cat.plusProgram r.program)
            (.tensor (Record.nodeTagged Cat K r f₁.map) (Record.nodeTagged Cat K r f₂.map)) j) (e.1, 0) →
        Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = false)))
    (hml : ∀ e, (e ∈ markers (Record.nodeTagged Cat K r f₁.map) ∨ e ∈ markers (Record.nodeTagged Cat K r f₂.map) ∨
        e ∈ markers (Record.nodeTagged Cat K r f₁.node) ∨ e ∈ markers (Record.nodeTagged Cat K r f₂.node)) →
      Record.markerLeaf Cat r' e = Record.markerLeaf Cat r e)
    (hrs : ∀ e, (e ∈ markers (Record.nodeTagged Cat K r f₁.map) ∨ e ∈ markers (Record.nodeTagged Cat K r f₂.map) ∨
        e ∈ markers (Record.nodeTagged Cat K r f₁.node) ∨ e ∈ markers (Record.nodeTagged Cat K r f₂.node)) →
      Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (hma : ∀ e, (e ∈ markers (Record.nodeTagged Cat K r f₁.map) ∨ e ∈ markers (Record.nodeTagged Cat K r f₂.map) ∨
        e ∈ markers (Record.nodeTagged Cat K r f₁.node) ∨ e ∈ markers (Record.nodeTagged Cat K r f₂.node)) →
      Record.markerAux Cat K r' e = Record.markerAux Cat K r e)
    (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hGocc : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → ∀ β,
      ¬ OccAt (Cat.plusProgram r.program) G (Cat.flatAddr r.program q) β)
    (hGsh : ∀ q, Record.SharedLeaf K r q → ∀ p x, ¬ OccLetter (Cat.plusProgram r.program) G (Cat.flatAddr r.program q) p x)
    (codes : ∀ e ∈ markers (Record.nodeTagged Cat K r' fm'.map), ∀ e' ∈ markers (Record.nodeTagged Cat K r' fm'.map),
      e.2.1 = e'.2.1 → e = e')
    (codesOther : ∀ e ∈ markers (Record.nodeTagged Cat K r' fm'.map), ∀ f < r'.faces.length,
      Record.faceContent r' f ≠ fm'.node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)), e.2.1 ≠ e'.2.1) :
    Record.FormRuns Cat K r' fm' := by
  set W := Cat.plusProgram r.program with hW
  set m₁ := Record.nodeTagged Cat K r f₁.map
  set m₂ := Record.nodeTagged Cat K r f₂.map
  set c₁ := Record.nodeTagged Cat K r f₁.node
  set c₂ := Record.nodeTagged Cat K r f₂.node
  set L := leafCount G
  set l₁ := leafCount m₁
  set k₁ := leafCount c₁
  have eSh : Record.SharedLeaf K r' = Record.SharedLeaf K r := funext fun q => propext (hsh q)
  have S₁ := runSim_of_formRunsE H₁ hBs₁
  have S₂ := runSim_of_formRunsE H₂ hBs₂
  have O₁ := occSim_of_formRunsE H₁ hBs₁ hON₁
  have O₂ := occSim_of_formRunsE H₂ hBs₂ hON₂
  -- the source of the juxtaposed maps is new
  have hsA : ∀ vb ∈ runSrc W (.tensor m₁ m₂) 0, newC l₁ NM₁ NM₂ vb.1 := by
    intro vb hvb
    rw [runSrc_tensor0, List.mem_append] at hvb
    rcases hvb with h | h
    · have := letterAt_range (runSrc_letter (ws := W) m₁ 0 vb h)
      rw [newC_lt (by simpa using this.2)]; exact H₁.newSrc vb.1 ⟨vb.2, h⟩
    · obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
      show newC l₁ NM₁ NM₂ (shiftL l₁ vb₀.1)
      rw [newC_shift]; exact H₂.newSrc vb₀.1 ⟨vb₀.2, h0⟩
  have SM := RunSim.tensor S₁ S₂
  have OM := OccSim.tensor O₁ O₂ (fun q hq => hpos q hq.1 hq.2) S₁.tgtN_length S₁.srcN_length
  have hR := RunSim.prefixNew G SM hsA
  have hO := OccSim.prefixNew G OM SM hsA (fun q hq β => by
    rcases hq with ⟨⟨hq, -⟩, hs⟩ | ⟨hq, hs⟩
    · exact hGocc q hq hs β
    · exact hGocc q hq hs β)
  have R₁ : RunsShape W m₁ NM₁ (fun c => Record.runStarts Cat K r' (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    RunsShape.congr_st (st := fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2)
      ⟨H₁.newRuns, H₁.newStart⟩ (fun e he => (hrs e (.inl he)).symm)
  have R₂ : RunsShape W m₂ NM₂ (fun c => Record.runStarts Cat K r' (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    RunsShape.congr_st (st := fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2)
      ⟨H₂.newRuns, H₂.newStart⟩ (fun e he => (hrs e (.inr (.inl he))).symm)
  have RS := RunsShape.gather hG (RunsShape.tensor R₁ R₂) hlen
    hnd (fun j hj => hsA _ (List.mem_of_getElem? (getElem?_src (by omega)))) hstart
  -- the lift of the joins of the node
  let fwd : ℕ × ℕ → ℕ × ℕ := fun y => shiftL L (backC k₁ l₁ fwd₁ fwd₂ y)
  have hfj : ∀ c d, JoinsAt W (.tensor c₁ c₂) 0 c d → ¬ newC k₁ NC₁ NC₂ c →
      LinkedAt W (.comp G (.tensor m₁ m₂)) 0 (fwd c) (fwd d) := by
    intro c d hcd hc
    refine linkedAt_comp_right0 ?_
    rcases joinsAt_tensor0 c₁ c₂ hcd with ⟨h1, h2, ⟨φ, hj⟩⟩ | ⟨h1, h2, ⟨φ, hj⟩⟩
    · rw [newC_lt h1] at hc
      rw [backC_lt h1, backC_lt h2]
      exact LinkedAt.tensor_left (H₁.join c d φ hj hc)
    · rw [← shiftL_unshiftL h1, newC_shift] at hc
      rw [← shiftL_unshiftL h1, ← shiftL_unshiftL h2, backC_shift, backC_shift]
      exact linkedAt_tensor_right0 (H₂.join _ _ φ hj hc)
  -- the letters of the map away from the new letters
  have notNewL : ∀ {x : ℕ × ℕ}, ¬ newC L (fun _ => True) (newC l₁ NM₁ NM₂) x → L ≤ x.1 := fun hx => by
    by_contra h; exact hx (by rw [newC_lt (not_le.mp h)]; trivial)
  have hfb : ∀ x, LetterAt W (.comp G (.tensor m₁ m₂)) 0 x → ¬ newC L (fun _ => True) (newC l₁ NM₁ NM₂) x →
      LinkedAt W (.comp G (.tensor m₁ m₂)) 0 x (fwd (backC l₁ k₁ back₁ back₂ (unshiftL L x))) := by
    intro x hx hxn
    have hl := notNewL hxn
    rw [← shiftL_unshiftL hl, newC_shift] at hxn
    rcases (runLetter_comp0 W G _ x).mp hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    have e : shiftL L (unshiftL L x) = x := shiftL_unshiftL hl
    conv => lhs; rw [← e]
    refine linkedAt_comp_right0 ?_
    have hy : RunLetter W (.tensor m₁ m₂) (unshiftL L x) := hx
    generalize unshiftL L x = y at hy hxn ⊢
    rcases (runLetter_tensor0 m₁ m₂ y).mp hy with ⟨h1, hy⟩ | ⟨h1, hy⟩
    · rw [newC_lt h1] at hxn
      have hb := runLetter_lt W (H₁.letter _ hy hxn).1
      rw [backC_lt h1, backC_lt hb]
      exact LinkedAt.tensor_left (H₁.bf _ hy hxn)
    · have hy' : RunLetter W m₂ (unshiftL l₁ y) := hy
      have e' : shiftL l₁ (unshiftL l₁ y) = y := shiftL_unshiftL h1
      rw [← e', newC_shift] at hxn
      rw [← e', backC_shift, backC_shift]
      exact linkedAt_tensor_right0 (H₂.bf _ hy' hxn)
  -- the targets come back
  have tgtM : ∀ vb ∈ runTgt W (.tensor m₁ m₂) 0, vb ∈ runTgt W m₁ 0 ∨
      ∃ vb₀ ∈ runTgt W m₂ 0, vb = shiftLB l₁ vb₀ := by
    intro vb hvb
    have hvb' : vb ∈ runTgt W m₁ 0 ++ (runTgt W m₂ 0).map (shiftLB l₁) := by rw [← runTgt_zero_add]; exact hvb
    rcases List.mem_append.mp hvb' with h | h
    · exact .inl h
    · obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h; exact .inr ⟨vb₀, h0, rfl⟩
  have hTgtFwd : ∀ vb ∈ runTgt W (.comp G (.tensor m₁ m₂)) 0,
      fwd (backC l₁ k₁ back₁ back₂ (unshiftL L vb.1)) = vb.1 := by
    intro vb hvb
    rw [runTgt_comp0] at hvb
    obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp hvb
    show shiftL L (backC k₁ l₁ fwd₁ fwd₂ (backC l₁ k₁ back₁ back₂ (unshiftL L (shiftL L vb₀.1)))) = shiftL L vb₀.1
    rw [unshiftL_shiftL]
    congr 1
    rcases tgtM vb₀ h0 with h | ⟨vb₁, h1, rfl⟩
    · have hl := letterAt_range (runTgt_letter (ws := W) m₁ 0 vb₀ h)
      have hb := runLetter_lt W (H₁.letter _ (runTgt_letter (ws := W) m₁ 0 vb₀ h) (H₁.newTgtM vb₀ h)).1
      rw [backC_lt (b₁ := back₁) (show vb₀.1.1 < l₁ by simpa using hl.2), backC_lt hb]
      exact H₁.tgtFwd vb₀ h
    · show backC k₁ l₁ fwd₁ fwd₂ (backC l₁ k₁ back₁ back₂ (shiftL l₁ vb₁.1)) = shiftL l₁ vb₁.1
      rw [backC_shift, backC_shift, H₂.tgtFwd vb₁ h1]
  -- the markers
  have hMk : ∀ e ∈ markers (CExpr.comp G (.tensor m₁ m₂)), ¬ newC L (fun _ => True) (newC l₁ NM₁ NM₂) (e.1, 0) →
      ∃ e₀ ∈ markers (CExpr.tensor c₁ c₂), backC l₁ k₁ back₁ back₂ (unshiftL L (e.1, 0)) = (e₀.1, 0) ∧
        fwd (e₀.1, 0) = (e.1, 0) ∧ Record.markerLeaf Cat r' e₀ = Record.markerLeaf Cat r' e ∧
        Record.runStarts Cat K r' (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
          Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
        Record.markerAux Cat K r' e₀ = Record.markerAux Cat K r' e := by
    intro e he hn
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · exact absurd (by rw [newC_lt (show (e.1, 0).1 < L from markers_lt he)]; trivial) hn
    have hn' : ¬ newC l₁ NM₁ NM₂ (e'.1, 0) := by
      have : ((e'.1 + L, e'.2).1, 0) = shiftL L (e'.1, 0) := rfl
      rw [this, newC_shift] at hn; exact hn
    rcases markers_tensor_mem he' with ⟨he', hl⟩ | ⟨e'', he'', rfl⟩
    · rw [newC_lt hl] at hn'
      obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := H₁.marker e' he' hn'
      refine ⟨e₀, by rw [markers_tensor]; exact List.mem_append_left _ he₀, ?_, ?_,
        by rw [hml e₀ (.inr (.inr (.inl he₀)))]; exact (hml e' (.inl he')).symm ▸ h3,
        by rw [hrs e₀ (.inr (.inr (.inl he₀)))]; exact (hrs e' (.inl he')).symm ▸ h4,
        by rw [hma e₀ (.inr (.inr (.inl he₀)))]; exact (hma e' (.inl he')).symm ▸ h5⟩
      · show backC l₁ k₁ back₁ back₂ (unshiftL L (shiftL L (e'.1, 0))) = _
        rw [unshiftL_shiftL, backC_lt hl, h1]
      · show shiftL L (backC k₁ l₁ fwd₁ fwd₂ (e₀.1, 0)) = _
        rw [backC_lt (markers_lt he₀), h2]; rfl
    · have hn'' : ¬ NM₂ (e''.1, 0) := by
        have : ((e''.1 + l₁, e''.2).1, 0) = shiftL l₁ (e''.1, 0) := rfl
        rw [this, newC_shift] at hn'; exact hn'
      obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := H₂.marker e'' he'' hn''
      refine ⟨(e₀.1 + k₁, e₀.2), by rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map_of_mem he₀), ?_, ?_,
        (hml e₀ (.inr (.inr (.inr he₀)))).trans (h3.trans (hml e'' (.inr (.inl he''))).symm),
        (hrs e₀ (.inr (.inr (.inr he₀)))).trans (h4.trans (hrs e'' (.inr (.inl he''))).symm),
        (hma e₀ (.inr (.inr (.inr he₀)))).trans (h5.trans (hma e'' (.inr (.inl he''))).symm)⟩
      · show backC l₁ k₁ back₁ back₂ (unshiftL L (shiftL L (shiftL l₁ (e''.1, 0)))) = _
        rw [unshiftL_shiftL, backC_shift, h1]; rfl
      · show shiftL L (backC k₁ l₁ fwd₁ fwd₂ (shiftL k₁ (e₀.1, 0))) = _
        rw [backC_shift, h2]; rfl
  have hMk' : ∀ e₀ ∈ markers (CExpr.tensor c₁ c₂), ¬ newC k₁ NC₁ NC₂ (e₀.1, 0) →
      ∃ e ∈ markers (CExpr.comp G (.tensor m₁ m₂)), ¬ newC L (fun _ => True) (newC l₁ NM₁ NM₂) (e.1, 0) ∧
        backC l₁ k₁ back₁ back₂ (unshiftL L (e.1, 0)) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) := by
    intro e₀ he₀ hn
    rcases markers_tensor_mem he₀ with ⟨he₀, hl⟩ | ⟨e₁, he₁, rfl⟩
    · rw [newC_lt hl] at hn
      obtain ⟨e, he, h1, h2, h3⟩ := H₁.marker' e₀ he₀ hn
      have hel := markers_lt he
      refine ⟨(e.1 + L, e.2), mem_markers_comp.mpr (.inr ⟨e, by rw [markers_tensor]; exact List.mem_append_left _ he,
        rfl⟩), ?_, ?_, ?_⟩
      · show ¬ newC L _ _ (shiftL L (e.1, 0)); rw [newC_shift, newC_lt hel]; exact h1
      · show backC l₁ k₁ back₁ back₂ (unshiftL L (shiftL L (e.1, 0))) = _
        rw [unshiftL_shiftL, backC_lt hel, h2]
      · show shiftL L (backC k₁ l₁ fwd₁ fwd₂ (e₀.1, 0)) = _
        rw [backC_lt hl, h3]; rfl
    · have hn' : ¬ NC₂ (e₁.1, 0) := by
        have : ((e₁.1 + k₁, e₁.2).1, 0) = shiftL k₁ (e₁.1, 0) := rfl
        rw [this, newC_shift] at hn; exact hn
      obtain ⟨e, he, h1, h2, h3⟩ := H₂.marker' e₁ he₁ hn'
      refine ⟨(e.1 + l₁ + L, e.2), mem_markers_comp.mpr (.inr ⟨(e.1 + l₁, e.2), by
        rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map_of_mem he), rfl⟩), ?_, ?_, ?_⟩
      · show ¬ newC L _ _ (shiftL L (shiftL l₁ (e.1, 0))); rw [newC_shift, newC_shift]; exact h1
      · show backC l₁ k₁ back₁ back₂ (unshiftL L (shiftL L (shiftL l₁ (e.1, 0)))) = _
        rw [unshiftL_shiftL, backC_shift, h2]; rfl
      · show shiftL L (backC k₁ l₁ fwd₁ fwd₂ (shiftL k₁ (e₁.1, 0))) = _
        rw [backC_shift, h3]; rfl
  have hShOcc : ∀ q p x, Record.SharedLeaf K r q →
      ¬ OccLetter W (.comp G (.tensor m₁ m₂)) (Cat.flatAddr r.program q) p x := by
    intro q p x hq hx
    rcases occLetter_comp0 hx with ⟨-, hx⟩ | ⟨-, hx⟩
    · exact hGsh q hq p x hx
    · rcases occLetter_tensor0 hx with ⟨-, hx⟩ | ⟨-, hx⟩
      · exact H₁.sharedNoOcc q p _ hq hx
      · exact H₂.sharedNoOcc q p _ hq hx
  have hSrc : ∀ x, ExprSrc W (.comp G (.tensor m₁ m₂)) x → newC L (fun _ => True) (newC l₁ NM₁ NM₂) x := by
    rintro x ⟨b, h⟩
    have := letterAt_range (runSrc_letter (ws := W) G 0 _ h)
    rw [newC_lt (by simpa using this.2)]; trivial
  refine ⟨fun x => backC l₁ k₁ back₁ back₂ (unshiftL L x), fwd,
    fun q β => backBC l₁ k₁ bB₁ bB₂ q (unshiftB L β), fun q β => shiftB L (backBC k₁ l₁ bF₁ bF₂ q β),
    newC L (fun _ => True) (newC l₁ NM₁ NM₂), newC k₁ NC₁ NC₂, ?_⟩
  refine formRunsE_of_sim_mk (GB := fun q => q < r'.program.length ∧ ¬ Record.SharedLeaf K r' q)
    ?_ ?_ (fun q hq hs => ⟨hq, hs⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ codes codesOther
  · rw [hm, hn, hp]; exact hR
  · rw [hm, hn, hp, eSh]; exact hO
  · rw [hp, eSh]; exact hpos
  · rw [hm, hn, hp]; exact hfj
  · rw [hm, hp]; exact hfb
  · rw [hm, hp]; exact hSrc
  · rw [hm, hp]; exact tgt_comp_not_new G _ (tgt_tensor_not_new m₁ m₂ H₁.newTgtM H₂.newTgtM)
  · rw [hn, hp]; exact tgt_tensor_not_new c₁ c₂ H₁.newTgtC H₂.newTgtC
  · rw [hm, hp]; exact hTgtFwd
  · rw [hm, hp]; exact RS
  · rw [hm, hn]; exact hMk
  · rw [hm, hn]; exact hMk'
  · rw [hm, hp, eSh]; exact hShOcc

/-! ## A stored form in a larger record -/

/-- **The runs of a stored form in a record with the same program and the same expansions of its map and node**, the
same markers, starts and shared leaves, given the codes of the contents of the new record. -/
theorem formRunsE_congr {r r' : Record} {fm : BVForm} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC) (hp : r'.program = r.program)
    (hm : Record.nodeTagged Cat K r' fm.map = Record.nodeTagged Cat K r fm.map)
    (hn : Record.nodeTagged Cat K r' fm.node = Record.nodeTagged Cat K r fm.node)
    (hml : Record.markerLeaf Cat r' = Record.markerLeaf Cat r)
    (hrs : Record.runStarts Cat K r' = Record.runStarts Cat K r)
    (hma : Record.markerAux Cat K r' = Record.markerAux Cat K r)
    (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (hco : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ f < r'.faces.length,
      Record.faceContent r' f ≠ fm.node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)), e.2.1 ≠ e'.2.1) :
    Record.FormRunsE Cat K r' fm back fwd bBack bFwd NewM NewC := by
  have eSh : Record.SharedLeaf K r' = Record.SharedLeaf K r := funext fun q => propext (hsh q)
  cases H
  constructor <;> simp only [hm, hn, hp, hml, hrs, hma, eSh] <;> assumption

end SymPlGH.Paper.Section14Record

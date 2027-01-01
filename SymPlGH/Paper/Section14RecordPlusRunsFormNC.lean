module

public import SymPlGH.Paper.Section14RecordPlusRunsFormJuxtRecord

/-!
# The runs of the stored forms without the codes, through a juxtaposition

The runs of a stored form on two expressions (`FormRunsX`, the runs without the codes of the markers) follow from
simulations (`formRunsX_of_sim`); the runs of the maps of two forms against their nodes give the runs of the map of
their juxtaposition `G ; (m₁ ⊗ m₂)` against `c₁ ⊗ c₂` (`formRunsX_juxt`), as `formRunsE_juxt` without its codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem runSim_of_formRunsX {r : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC)
    (hBs : ((runSrc (Cat.plusProgram r.program) Ec 0).filter (keepP NewC)) = []) :
    RunSim (Cat.plusProgram r.program) Em Ec
      back NewM NewC := by
  set W := Cat.plusProgram r.program
  set A := Em
  set B := Ec
  have clA : ∀ x y, JoinsAt W A 0 x y → (NewM x ↔ NewM y) := fun x y hj =>
    ⟨H.newClosedM x y (Relation.EqvGen.rel _ _ hj), H.newClosedM y x (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
  have clB : ∀ x y, JoinsAt W B 0 x y → (NewC x ↔ NewC y) := fun x y hj =>
    ⟨H.newClosedC x y (Relation.EqvGen.rel _ _ hj), H.newClosedC y x (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
  have ljB : ∀ {u v : ℕ × ℕ}, LinkedAt W B 0 u v → LetterAt W B 0 u → LJ W B v := fun hl hu => by
    rcases linkedAt_ends hl with rfl | ⟨-, h⟩
    · exact .inl hu
    · exact .inr h
  refine ⟨clA, clB, fun x hx hxn => H.letter x hx hxn, ?_, ?_, ⟨fwd, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx hxn
    rcases hx with hx | ⟨y, hj | hj⟩
    · obtain ⟨h1, h2⟩ := H.letter x hx hxn; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := H.letter x (joinsAt_fst_letter W A 0 hj) hxn; exact ⟨.inl h1, h2⟩
    · have hy := joinsAt_fst_letter W A 0 hj
      have hyn : ¬ NewM y := fun h' => hxn ((clA y x hj).mp h')
      obtain ⟨h1, h2⟩ := H.letter y hy hyn
      obtain ⟨φ, hj⟩ := hj
      have hl := H.join' y x φ hj hyn
      exact ⟨ljB hl h1, fun h' => h2 (H.newClosedC _ _ (Relation.EqvGen.symm _ _ hl) h')⟩
  · rintro x y ⟨φ, hj⟩ hxn
    exact H.join' x y φ hj hxn
  · rintro c d ⟨φ, hj⟩ hc
    exact H.join c d φ hj hc
  · intro x hx hxn
    exact H.bf x hx hxn
  · have hA : ((runSrc W A 0).filter (keepP NewM)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro vb hvb
      simp [keepP, H.newSrc vb.1 ⟨vb.2, hvb⟩]
    rw [hA, hBs]; rfl
  · have hA : ((runTgt W A 0).filter (keepP NewM)) = runTgt W A 0 := by
      rw [List.filter_eq_self]
      intro vb hvb
      simp [keepP, H.newTgtM vb hvb]
    have hB : ((runTgt W B 0).filter (keepP NewC)) = runTgt W B 0 := by
      rw [List.filter_eq_self]
      intro vb hvb
      simp [keepP, H.newTgtC vb hvb]
    rw [hA, hB]
    exact H.tgt


/-- **The occurrences of the map of a stored form are simulated by those of its node**, for the leaves of the program
other than the shared ones (`GO`) and the nodes other than the shared leaves (`GB`), when no occurrence letter of the
node is a displacement letter and the node reads no source away from them. -/
theorem occSim_of_formRunsX {r : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC)
    (hBs : ((runSrc (Cat.plusProgram r.program) Ec 0).filter (keepP NewC)) = [])
 :
    OccSim (Cat.plusProgram r.program) Em Ec
      back NewM NewC (Cat.flatAddr r.program) (fun _ => False)
      (fun q => q < r.program.length ∧ ¬ Record.SharedLeaf K r q) bBack bFwd := by
  set W := Cat.plusProgram r.program
  have hAt : ∀ vb ∈ runTgt W Em 0, keepP NewM vb = true := fun vb hvb => by
    simp [keepP, H.newTgtM vb hvb]
  have hBt : ∀ vb ∈ runTgt W Ec 0, keepP NewC vb = true := fun vb hvb => by
    simp [keepP, H.newTgtC vb hvb]
  refine ⟨fun q hq => hq.elim, fun q hq => hq.elim,
    fun q hq β hβ => H.block q hq.1 hq.2 β hβ, fun q hq β β' h1 h2 h3 => H.step q hq.1 hq.2 β β' h1 h2 h3,
    fun q hq β hβ => H.backFwd q hq.1 hq.2 β hβ, ?_, ?_⟩
  · intro q hq _ β ks hβ hks
    have eA : tgtN W Em NewM = (runTgt W Em 0).map Prod.fst := by
      unfold tgtN; rw [List.filter_eq_self.mpr hAt]
    have eB : tgtN W Ec NewC = (runTgt W Ec 0).map Prod.fst := by
      unfold tgtN; rw [List.filter_eq_self.mpr hBt]
    rw [eB] at hks
    have hks' : ∀ p < (W.word (Cat.flatAddr r.program q)).length, ∃ a,
        (runTgt W Ec 0)[ks p]? = some (blockLetter W (Cat.flatAddr r.program q) β p, a) := by
      intro p hp
      have := hks p hp
      rw [List.getElem?_map] at this
      cases h : (runTgt W Ec 0)[ks p]? with
      | none => rw [h] at this; cases this
      | some vb => rw [h] at this; exact ⟨vb.2, by simp only [Option.map_some, Option.some.injEq] at this; rw [← this]⟩
    obtain ⟨D, hD, hDj, hDl⟩ := H.tgtBlock q hq.1 hq.2 β ks hβ hks'
    refine ⟨D, hD, fun p hp => ?_, hDl⟩
    rw [eA, List.getElem?_map]
    obtain ⟨a, ha⟩ := hDj p hp
    rw [ha]; rfl
  · intro q hq hpos β ks hβ hks
    exfalso
    have := hks 0 hpos
    unfold srcN at this
    rw [hBs] at this
    simp at this

/-- **The runs on two expressions from simulations** (as `formRunsE_of_sim_mk`, without the codes). -/
theorem formRunsX_of_sim {r : Record} {A B : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop} {GB : ℕ → Prop}
    (hR : RunSim (Cat.plusProgram r.program) A B
      back NewM NewC)
    (hO : OccSim (Cat.plusProgram r.program) A B
      back NewM NewC (Cat.flatAddr r.program) (fun _ => False) GB bBack bFwd)
    (hocc : ∀ q p x, IsProgLeaf r.program q → ¬ Record.SharedLeaf K r q →
      OccLetter (Cat.plusProgram r.program) A (Cat.flatAddr r.program q) p x →
      ¬ NewM x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) B (Cat.flatAddr r.program q) p y ∧
        LinkedAt (Cat.plusProgram r.program) B 0 y (back x))
    (hGB : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → GB q)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hfj : ∀ c d, JoinsAt (Cat.plusProgram r.program) B 0 c d → ¬ NewC c →
      LinkedAt (Cat.plusProgram r.program) A 0 (fwd c) (fwd d))
    (hfb : ∀ x, LetterAt (Cat.plusProgram r.program) A 0 x → ¬ NewM x →
      LinkedAt (Cat.plusProgram r.program) A 0 x (fwd (back x)))
    (hSrc : ∀ x, ExprSrc (Cat.plusProgram r.program) A x → NewM x)
    (hTgtM : ∀ vb ∈ runTgt (Cat.plusProgram r.program) A 0, ¬ NewM vb.1)
    (hTgtC : ∀ vb ∈ runTgt (Cat.plusProgram r.program) B 0, ¬ NewC vb.1)
    (hTgtFwd : ∀ vb ∈ runTgt (Cat.plusProgram r.program) A 0, fwd (back vb.1) = vb.1)
    (hShape : RunsShape (Cat.plusProgram r.program) A NewM
      (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2))
    (hMk : ∀ e ∈ markers A, ¬ NewM (e.1, 0) →
      ∃ e₀ ∈ markers B, back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) ∧
        Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
        Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
          Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
        Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e)
    (hMk' : ∀ e₀ ∈ markers B, ¬ NewC (e₀.1, 0) →
      ∃ e ∈ markers A, ¬ NewM (e.1, 0) ∧ back (e.1, 0) = (e₀.1, 0) ∧
        fwd (e₀.1, 0) = (e.1, 0))
    (sharedNoOcc : ∀ q p x, Record.SharedLeaf K r q →
      ¬ OccLetter (Cat.plusProgram r.program) A (Cat.flatAddr r.program q) p x) :
    FormRunsX Cat K r A B back fwd bBack bFwd NewM NewC := by
  set W := Cat.plusProgram r.program
  have eA : (runTgt W A 0).filter (keepP NewM) = runTgt W A 0 := by
    rw [List.filter_eq_self]; intro vb hvb; simp [keepP, hTgtM vb hvb]
  have eB : (runTgt W B 0).filter (keepP NewC) = runTgt W B 0 := by
    rw [List.filter_eq_self]; intro vb hvb; simp [keepP, hTgtC vb hvb]
  refine ⟨fun x y h hx => (hR.closedA' h).mp hx, fun x y h hx => (hR.closedB' h).mp hx, hSrc, hTgtM, hTgtC,
    hShape.ends, hShape.start, fun x hx hxn => hR.letter x hx hxn, fun a b φ h ha => hfj a b ⟨φ, h⟩ ha,
    fun a b φ h ha => hR.joinBack a b ⟨φ, h⟩ ha, fun x hx hxn => hfb x hx hxn, ?_, hTgtFwd, hMk, hMk',
    hocc, sharedNoOcc,
    fun q hq hsh β hβ => hO.block q (hGB q hq hsh) β hβ,
    fun q hq hsh β β' h1 h2 h3 => hO.step q (hGB q hq hsh) β β' h1 h2 h3,
    fun q hq hsh β hβ => hO.backFwd q (hGB q hq hsh) β hβ, ?_⟩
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

/-- **The runs of a juxtaposition on expressions** (see the head of the file): from the runs of `m₁` against `c₁` and
of `m₂` against `c₂`, the runs of `G ; (m₁ ⊗ m₂)` against `c₁ ⊗ c₂`. -/
theorem formRunsX_juxt {r : Record} {m₁ m₂ c₁ c₂ : CExpr P.R.signature} {back₁ fwd₁ back₂ fwd₂ : ℕ × ℕ → ℕ × ℕ}
    {bB₁ bF₁ bB₂ bF₂ : ℕ → OccBlock → OccBlock} {NM₁ NC₁ NM₂ NC₂ : ℕ × ℕ → Prop}
    (X₁ : FormRunsX Cat K r m₁ c₁ back₁ fwd₁ bB₁ bF₁ NM₁ NC₁)
    (X₂ : FormRunsX Cat K r m₂ c₂ back₂ fwd₂ bB₂ bF₂ NM₂ NC₂)
    (hBs₁ : (runSrc (Cat.plusProgram r.program) c₁ 0).filter (keepP NC₁) = [])
    (hBs₂ : (runSrc (Cat.plusProgram r.program) c₂ 0).filter (keepP NC₂) = [])
    {G : CExpr P.R.signature} {nI nO : ℕ} {oO cO : ℕ → ℕ}
    (hG : GatherShape (Cat.plusProgram r.program) G nI nO oO cO)
    (hlen : (runSrc (Cat.plusProgram r.program) (.tensor m₁ m₂) 0).length = nO)
    (hnd : ∀ j < nO, ∀ k < nO, srcLetter (Cat.plusProgram r.program) (.tensor m₁ m₂) j = srcLetter (Cat.plusProgram r.program) (.tensor m₁ m₂) k →
      j = k)
    (hstart : ∀ j < nO, (Record.runStarts Cat K r (legOfCode (cO j)).1 (legOfCode (cO j)).2.1 (legOfCode (cO j)).2.2 = true ↔
      (((runSrc (Cat.plusProgram r.program) (.tensor m₁ m₂) 0).getD j ((0, 0), false)).2 = false ∧
      ∀ e ∈ markers (CExpr.tensor m₁ m₂), LinkedAt (Cat.plusProgram r.program) (.tensor m₁ m₂) 0
          (srcLetter (Cat.plusProgram r.program) (.tensor m₁ m₂) j) (e.1, 0) →
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = false)))
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hGocc : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → ∀ β,
      ¬ OccAt (Cat.plusProgram r.program) G (Cat.flatAddr r.program q) β)
    (hGsh : ∀ q, Record.SharedLeaf K r q → ∀ p x, ¬ OccLetter (Cat.plusProgram r.program) G (Cat.flatAddr r.program q) p x) :
    ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K r (.comp G (.tensor m₁ m₂)) (.tensor c₁ c₂) back fwd bBack bFwd NewM NewC := by
  set W := Cat.plusProgram r.program with hW
  set L := leafCount G
  set l₁ := leafCount m₁
  set k₁ := leafCount c₁
  have S₁ := runSim_of_formRunsX X₁ hBs₁
  have S₂ := runSim_of_formRunsX X₂ hBs₂
  have O₁ := occSim_of_formRunsX X₁ hBs₁
  have O₂ := occSim_of_formRunsX X₂ hBs₂
  -- the source of the juxtaposed maps is new
  have hsA : ∀ vb ∈ runSrc W (.tensor m₁ m₂) 0, newC l₁ NM₁ NM₂ vb.1 := by
    intro vb hvb
    rw [runSrc_tensor0, List.mem_append] at hvb
    rcases hvb with h | h
    · have := letterAt_range (runSrc_letter (ws := W) m₁ 0 vb h)
      rw [newC_lt (by simpa using this.2)]; exact X₁.newSrc vb.1 ⟨vb.2, h⟩
    · obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
      show newC l₁ NM₁ NM₂ (shiftL l₁ vb₀.1)
      rw [newC_shift]; exact X₂.newSrc vb₀.1 ⟨vb₀.2, h0⟩
  have SM := RunSim.tensor S₁ S₂
  have OM := OccSim.tensor O₁ O₂ (fun q hq => hpos q hq.1 hq.2) S₁.tgtN_length S₁.srcN_length
  have hR := RunSim.prefixNew G SM hsA
  have hO := OccSim.prefixNew G OM SM hsA (fun q hq β => by
    rcases hq with hq | ⟨hq, hs⟩
    · exact hq.elim
    · exact hGocc q hq hs β)
  have R₁ : RunsShape W m₁ NM₁ (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    ⟨X₁.newRuns, X₁.newStart⟩
  have R₂ : RunsShape W m₂ NM₂ (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    ⟨X₂.newRuns, X₂.newStart⟩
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
      exact LinkedAt.tensor_left (X₁.join c d φ hj hc)
    · rw [← shiftL_unshiftL h1, newC_shift] at hc
      rw [← shiftL_unshiftL h1, ← shiftL_unshiftL h2, backC_shift, backC_shift]
      exact linkedAt_tensor_right0 (X₂.join _ _ φ hj hc)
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
      have hb := runLetter_lt W (X₁.letter _ hy hxn).1
      rw [backC_lt h1, backC_lt hb]
      exact LinkedAt.tensor_left (X₁.bf _ hy hxn)
    · have hy' : RunLetter W m₂ (unshiftL l₁ y) := hy
      have e' : shiftL l₁ (unshiftL l₁ y) = y := shiftL_unshiftL h1
      rw [← e', newC_shift] at hxn
      rw [← e', backC_shift, backC_shift]
      exact linkedAt_tensor_right0 (X₂.bf _ hy' hxn)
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
      have hb := runLetter_lt W (X₁.letter _ (runTgt_letter (ws := W) m₁ 0 vb₀ h) (X₁.newTgtM vb₀ h)).1
      rw [backC_lt (b₁ := back₁) (show vb₀.1.1 < l₁ by simpa using hl.2), backC_lt hb]
      exact X₁.tgtFwd vb₀ h
    · show backC k₁ l₁ fwd₁ fwd₂ (backC l₁ k₁ back₁ back₂ (shiftL l₁ vb₁.1)) = shiftL l₁ vb₁.1
      rw [backC_shift, backC_shift, X₂.tgtFwd vb₁ h1]
  -- the markers
  have hMk : ∀ e ∈ markers (CExpr.comp G (.tensor m₁ m₂)), ¬ newC L (fun _ => True) (newC l₁ NM₁ NM₂) (e.1, 0) →
      ∃ e₀ ∈ markers (CExpr.tensor c₁ c₂), backC l₁ k₁ back₁ back₂ (unshiftL L (e.1, 0)) = (e₀.1, 0) ∧
        fwd (e₀.1, 0) = (e.1, 0) ∧ Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
        Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
          Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
        Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e := by
    intro e he hn
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · exact absurd (by rw [newC_lt (show (e.1, 0).1 < L from markers_lt he)]; trivial) hn
    have hn' : ¬ newC l₁ NM₁ NM₂ (e'.1, 0) := by
      have : ((e'.1 + L, e'.2).1, 0) = shiftL L (e'.1, 0) := rfl
      rw [this, newC_shift] at hn; exact hn
    rcases markers_tensor_mem he' with ⟨he', hl⟩ | ⟨e'', he'', rfl⟩
    · rw [newC_lt hl] at hn'
      obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := X₁.marker e' he' hn'
      refine ⟨e₀, by rw [markers_tensor]; exact List.mem_append_left _ he₀, ?_, ?_, h3, h4, h5⟩
      · show backC l₁ k₁ back₁ back₂ (unshiftL L (shiftL L (e'.1, 0))) = _
        rw [unshiftL_shiftL, backC_lt hl, h1]
      · show shiftL L (backC k₁ l₁ fwd₁ fwd₂ (e₀.1, 0)) = _
        rw [backC_lt (markers_lt he₀), h2]; rfl
    · have hn'' : ¬ NM₂ (e''.1, 0) := by
        have : ((e''.1 + l₁, e''.2).1, 0) = shiftL l₁ (e''.1, 0) := rfl
        rw [this, newC_shift] at hn'; exact hn'
      obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := X₂.marker e'' he'' hn''
      refine ⟨(e₀.1 + k₁, e₀.2), by rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map_of_mem he₀), ?_, ?_,
        h3, h4, h5⟩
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
      obtain ⟨e, he, h1, h2, h3⟩ := X₁.marker' e₀ he₀ hn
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
      obtain ⟨e, he, h1, h2, h3⟩ := X₂.marker' e₁ he₁ hn'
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
      · exact X₁.sharedNoOcc q p _ hq hx
      · exact X₂.sharedNoOcc q p _ hq hx
  have hSrc : ∀ x, ExprSrc W (.comp G (.tensor m₁ m₂)) x → newC L (fun _ => True) (newC l₁ NM₁ NM₂) x := by
    rintro x ⟨b, h⟩
    have := letterAt_range (runSrc_letter (ws := W) G 0 _ h)
    rw [newC_lt (by simpa using this.2)]; trivial
  have hocc : ∀ q p x, IsProgLeaf r.program q → ¬ Record.SharedLeaf K r q →
      OccLetter W (.comp G (.tensor m₁ m₂)) (Cat.flatAddr r.program q) p x →
      ¬ newC L (fun _ => True) (newC l₁ NM₁ NM₂) x ∧ ∃ y, OccLetter W (.tensor c₁ c₂) (Cat.flatAddr r.program q) p y ∧
        LinkedAt W (.tensor c₁ c₂) 0 y (backC l₁ k₁ back₁ back₂ (unshiftL L x)) := by
    intro q p x hq hs hx
    rcases occLetter_comp0 hx with ⟨-, hx⟩ | ⟨hl, hx⟩
    · obtain ⟨-, B, hB, -⟩ := (occLetter_iff W _ _ p x).mp hx
      exact absurd hB (hGocc q hq.1 hs B)
    have e : shiftL L (unshiftL L x) = x := shiftL_unshiftL hl
    rw [← e, newC_shift, unshiftL_shiftL]
    generalize unshiftL L x = y at hx ⊢
    rcases occLetter_tensor0 hx with ⟨h1, hy⟩ | ⟨h1, hy⟩
    · obtain ⟨hn, z, hz, hlz⟩ := X₁.occ q p y hq hs hy
      refine ⟨by rw [newC_lt h1]; exact hn, z, occLetter_tensor_left0 hz, ?_⟩
      rw [backC_lt h1]; exact LinkedAt.tensor_left hlz
    · obtain ⟨hn, z, hz, hlz⟩ := X₂.occ q p _ hq hs hy
      have e' : shiftL l₁ (unshiftL l₁ y) = y := shiftL_unshiftL h1
      refine ⟨by rw [← e', newC_shift]; exact hn, shiftL k₁ z, ?_, ?_⟩
      · have := occLetter_tensor_right0 (f := c₁) hz; simpa [shiftL] using this
      · rw [← e', backC_shift]; exact linkedAt_tensor_right0 hlz
  exact ⟨fun x => backC l₁ k₁ back₁ back₂ (unshiftL L x), fwd,
    fun q β => backBC l₁ k₁ bB₁ bB₂ q (unshiftB L β), fun q β => shiftB L (backBC k₁ l₁ bF₁ bF₂ q β),
    newC L (fun _ => True) (newC l₁ NM₁ NM₂), newC k₁ NC₁ NC₂,
    formRunsX_of_sim (GB := fun q => q < r.program.length ∧ ¬ Record.SharedLeaf K r q) hR hO hocc
      (fun q hq hs => ⟨hq, hs⟩) hpos hfj hfb hSrc (tgt_comp_not_new G _ (tgt_tensor_not_new m₁ m₂ X₁.newTgtM X₂.newTgtM))
      (tgt_tensor_not_new c₁ c₂ X₁.newTgtC X₂.newTgtC) hTgtFwd RS hMk hMk' hShOcc⟩

/-! ## The runs of the stored forms without the codes -/

variable (Cat K) in
/-- **The runs of the stored forms of the contents without the codes** (`Record.FormsRun` without the codes of the
markers): the maps on the expansions of the map and the node of every stored form of a content. -/
def Record.FormsRunNC (r : Record) : Prop :=
  ∀ fm ∈ r.forms, ∀ f < r.faces.length, Record.faceContent r f = fm.node →
    ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K r (Record.nodeTagged Cat K r fm.map)
      (Record.nodeTagged Cat K r fm.node) back fwd bBack bFwd NewM NewC

theorem Record.FormsRun.nc {r : Record} (h : Record.FormsRun Cat K r) : Record.FormsRunNC Cat K r := by
  intro fm hfm f hf hc
  obtain ⟨a, b, c, d, e, g, H⟩ := h fm hfm f hf hc
  exact ⟨a, b, c, d, e, g, formRunsX_of_formRunsE H⟩

/-- The runs on the expansions in a record with the same program and the same old nodes, appended nodes without local
tensors of their own apart from new ones. -/
theorem formRunsX_extend (htr : Cat.TransColour) (hK : K.DetachedLocal) {r s : Record} (hcov : r.Covered Cat K)
    (hB : Backward r.program) (hE : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) {es : List ENode}
    (hp : s.program = r.program) (he : s.exprs = r.exprs ++ es) (hsh : ∀ q, Record.SharedLeaf K s q ↔ Record.SharedLeaf K r q)
    {a b : ℕ} {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b) back fwd bBack bFwd NewM NewC) :
    FormRunsX Cat K s (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b) back fwd bBack bFwd NewM NewC := by
  have hp' : s.program = r.program ++ [] := by rw [hp, List.append_nil]
  have hi : ∀ e, e ∈ markers (Record.nodeTagged Cat K r a) ∨ e ∈ markers (Record.nodeTagged Cat K r b) →
      (legOfCode e.2.1).1 < r.exprs.length := by
    rintro e (he' | he')
    · exact markers_code_lt htr hcov a e he'
    · exact markers_code_lt htr hcov b e he'
  exact formRunsX_congr X hp hsh (fun e h => markerLeaf_extends hB hE hp' he (hi e h))
    (fun e h => runStarts_extends hK hB hE hp' he (hi e h) _ _) (fun e h => markerAux_extends hK hB hE hp' he (hi e h))

/-! ## The expansions of the nodes of a juxtaposition -/

theorem nodeTagged_eq_of_plusAt {R : Record} {j : ℕ} {x : CExpr P.R.signature}
    (h : Record.plusAt Cat (Cat.legTag R.program) K R j = some x) : Record.nodeTagged Cat K R j = x := by
  unfold Record.nodeTagged; unfold Record.plusAt at h; rw [h]; rfl

theorem plusAt_binop {R : Record} {j a b : ℕ} {e : ENode} (he : R.exprs[j]? = some e) (ha : a < j) (hb : b < j)
    {x y : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x)
    (hy : Record.plusAt Cat (Cat.legTag R.program) K R b = some y)
    (hop : ∀ env : ℕ → Option (CExpr P.R.signature), env a = some x → env b = some y →
      Cat.nodePlus R.program (Cat.legTag R.program) K (R.exprLegs K) env j e = some (.tensor x y) ∨
      Cat.nodePlus R.program (Cat.legTag R.program) K (R.exprLegs K) env j e = some (.comp x y)) :
    Record.plusAt Cat (Cat.legTag R.program) K R j = some (.tensor x y) ∨
      Record.plusAt Cat (Cat.legTag R.program) K R j = some (.comp x y) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [plusAt_eq Cat _ K R j hj, hej]
  exact hop _ (by simp [ha, hx]) (by simp [hb, hy])

theorem plusAt_scalar' {R : Record} {j c a : ℕ} (he : R.exprs[j]? = some (.scalar c a)) (ha : a < j) :
    Record.plusAt Cat (Cat.legTag R.program) K R j = Record.plusAt Cat (Cat.legTag R.program) K R a := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [plusAt_eq Cat _ K R j hj, hej]
  simp [PlusCatalogue.nodePlus, ha]

/-! ## The juxtaposition on records -/

theorem faceContent_of_modify {r : Record} {fs : List (List ℕ × List (List RItem) × ℕ)} {fB c : ℕ}
    (h : r.faces = fs.modify fB fun x => (x.1, x.2.1, c)) (f : ℕ) :
    Record.faceContent r f = if f = fB ∧ fB < fs.length then c else (fs.getD f ([], [], 0)).2.2 := by
  unfold Record.faceContent
  rw [h]
  by_cases hf : f = fB
  · subst hf
    by_cases hl : f < fs.length
    · simp [List.getD_eq_getElem?_getD, hl]
    · simp [List.getD_eq_getElem?_getD, hl]
  · simp [List.getD_eq_getElem?_getD, hf, Ne.symm hf]

/-- **The runs of the stored forms without the codes after a juxtaposition** of the contents of the faces `fB` and
`fD`, with the forms `f₁` and `f₂`: the record `s` has the program after the letters of the wires, `s'` appends the
gathering map (a fixed map `t` with the coupon `k`) and `juxtNodes`, gives the face `fB` the juxtaposition, drops the
form of `f₂` and replaces that of `f₁` by the form of the juxtaposition. Beyond the runs of the forms of `s` this takes
the old expansions in `s'`, the shape of the gathering map and what `formRunsX_juxt` asks of the two forms. -/
theorem Record.formsRunNC_juxtStep (htr : Cat.TransColour) (hK : K.DetachedLocal) {s s' : Record}
    {f₁ f₂ : BVForm} {fB fD t ci : ℕ} {A B : List ℕ} {R L : Option ℕ} {k : Fin P.R.signature.coupons}
    (hfr : Record.FormsRun Cat K s) (hcov : s.Covered Cat K) (hB : Backward s.program)
    (hE : ∀ e ∈ s.exprs, e.NodesBelow s.program.length)
    (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs ++ (ENode.fixedMap t A B :: juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length ci))
    (hfaces : s'.faces = s.faces.modify fB fun x => (x.1, x.2.1, s.exprs.length + 4))
    (hforms : s'.forms = (s.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
      if h.node = f₁.node then ⟨s.exprs.length + 4, R, L, s.exprs.length + 3⟩ else h)
    (hf₁ : f₁ ∈ s.forms) (hf₂ : f₂ ∈ s.forms) (hfB : fB < s.faces.length) (hfD : fD < s.faces.length)
    (hcB : Record.faceContent s fB = f₁.node) (hcD : Record.faceContent s fD = f₂.node)
    (hlt : ∀ h ∈ s.forms, h.node < s.exprs.length ∧ h.map < s.exprs.length)
    (hplus : ∀ c < s.exprs.length, Record.plusAt Cat (Cat.legTag s'.program) K s' c = some (Record.nodeTagged Cat K s c))
    (hsh : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (hk : Cat.fixed t (legWord s'.program A) (legWord s'.program B) = some k)
    (hjuxt : ∀ {back₁ fwd₁ back₂ fwd₂ : ℕ × ℕ → ℕ × ℕ} {bB₁ bF₁ bB₂ bF₂ : ℕ → OccBlock → OccBlock}
      {NM₁ NC₁ NM₂ NC₂ : ℕ × ℕ → Prop},
      FormRunsX Cat K s' (Record.nodeTagged Cat K s f₁.map) (Record.nodeTagged Cat K s f₁.node) back₁ fwd₁ bB₁ bF₁ NM₁ NC₁ →
      FormRunsX Cat K s' (Record.nodeTagged Cat K s f₂.map) (Record.nodeTagged Cat K s f₂.node) back₂ fwd₂ bB₂ bF₂ NM₂ NC₂ →
      ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K s'
        (.comp (Cat.wrapOcc s'.program (Cat.legTag s'.program s.exprs.length 0) k (Cat.flatW (legWord s'.program A))
          (Cat.flatW (legWord s'.program B)))
          (.tensor (Record.nodeTagged Cat K s f₁.map) (Record.nodeTagged Cat K s f₂.map)))
        (.tensor (Record.nodeTagged Cat K s f₁.node) (Record.nodeTagged Cat K s f₂.node)) back fwd bBack bFwd NewM NewC) :
    Record.FormsRunNC Cat K s' := by
  set g := s.exprs.length with hg
  have hnodeOld : ∀ c < g, Record.nodeTagged Cat K s' c = Record.nodeTagged Cat K s c := fun c hc =>
    nodeTagged_eq_of_plusAt (hplus c hc)
  have hget : ∀ i (e : ENode), (ENode.fixedMap t A B :: juxtNodes (g + 1) f₁ f₂ g ci)[i]? = some e →
      s'.exprs[g + i]? = some e := by
    intro i e h; rw [he, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
  have hfc : ∀ f, Record.faceContent s' f = if f = fB ∧ fB < s.faces.length then g + 4 else Record.faceContent s f :=
    faceContent_of_modify hfaces
  have hext : ∀ {a b : ℕ} {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop},
      FormRunsX Cat K s (Record.nodeTagged Cat K s a) (Record.nodeTagged Cat K s b) back fwd bBack bFwd NewM NewC →
      FormRunsX Cat K s' (Record.nodeTagged Cat K s a) (Record.nodeTagged Cat K s b) back fwd bBack bFwd NewM NewC :=
    fun X => formRunsX_extend htr hK hcov hB hE hp he hsh X
  intro fm hfm f hf hcf
  rw [hforms] at hfm
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hfm
  obtain ⟨hhm, hh2⟩ := List.mem_filter.mp hh
  have hfl : s'.faces.length = s.faces.length := by rw [hfaces, List.length_modify]
  rw [hfl] at hf
  by_cases hh1 : h.node = f₁.node
  · -- the form of the juxtaposition
    simp only [hh1, ↓reduceIte] at hcf ⊢
    have hmap₁ := (hlt f₁ hf₁).2
    have hmap₂ := (hlt f₂ hf₂).2
    have hnd₁ := (hlt f₁ hf₁).1
    have hnd₂ := (hlt f₂ hf₂).1
    obtain ⟨a₁, b₁, c₁, d₁, e₁, g₁, H₁⟩ := hfr f₁ hf₁ fB hfB hcB
    obtain ⟨a₂, b₂, c₂, d₂, e₂, g₂, H₂⟩ := hfr f₂ hf₂ fD hfD hcD
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩ :=
      hjuxt (hext (formRunsX_of_formRunsE H₁)) (hext (formRunsX_of_formRunsE H₂))
    refine ⟨back, fwd, bBack, bFwd, NewM, NewC, ?_⟩
    have e0 : s'.exprs[g + 0]? = some (ENode.fixedMap t A B) := hget 0 _ rfl
    have e1 : s'.exprs[g + 1]? = some (ENode.mtensor f₁.map f₂.map) := hget 1 _ rfl
    have e2 : s'.exprs[g + 2]? = some (ENode.mcomp g (g + 1)) := hget 2 _ rfl
    have e3 : s'.exprs[g + 3]? = some (ENode.scalar ci (g + 2)) := hget 3 _ rfl
    have e4 : s'.exprs[g + 4]? = some (ENode.juxt f₁.node f₂.node) := hget 4 _ rfl
    have pG := plusAt_fixedMap (Cat := Cat) (K := K) (show s'.exprs[g]? = _ from e0) hk
    have p1 : Record.plusAt Cat (Cat.legTag s'.program) K s' (g + 1) =
        some (.tensor (Record.nodeTagged Cat K s f₁.map) (Record.nodeTagged Cat K s f₂.map)) := by
      rcases plusAt_binop (Cat := Cat) (K := K) e1 (by omega) (by omega) (hplus _ hmap₁) (hplus _ hmap₂)
        (fun env h1 h2 => .inl (by simp [PlusCatalogue.nodePlus, h1, h2])) with h | h
      · exact h
      · exfalso; obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e1
        rw [plusAt_eq Cat _ K s' _ hj, hej] at h
        simp [PlusCatalogue.nodePlus, hplus _ hmap₁, hplus _ hmap₂, show f₁.map < g + 1 by omega,
          show f₂.map < g + 1 by omega] at h
    have p2 : Record.plusAt Cat (Cat.legTag s'.program) K s' (g + 2) =
        some (.comp (Cat.wrapOcc s'.program (Cat.legTag s'.program g 0) k (Cat.flatW (legWord s'.program A))
          (Cat.flatW (legWord s'.program B)))
          (.tensor (Record.nodeTagged Cat K s f₁.map) (Record.nodeTagged Cat K s f₂.map))) := by
      obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e2
      rw [plusAt_eq Cat _ K s' _ hj, hej]
      simp [PlusCatalogue.nodePlus, pG, p1]
    have p3 := plusAt_scalar' (Cat := Cat) (K := K) e3 (by omega)
    have p4 : Record.plusAt Cat (Cat.legTag s'.program) K s' (g + 4) =
        some (.tensor (Record.nodeTagged Cat K s f₁.node) (Record.nodeTagged Cat K s f₂.node)) := by
      obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e4
      rw [plusAt_eq Cat _ K s' _ hj, hej]
      simp [PlusCatalogue.nodePlus, hplus _ hnd₁, hplus _ hnd₂, show f₁.node < g + 4 by omega,
        show f₂.node < g + 4 by omega]
    rw [nodeTagged_eq_of_plusAt (p3.trans p2), nodeTagged_eq_of_plusAt p4]
    exact X
  · -- an old form
    simp only [hh1, ↓reduceIte] at hcf ⊢
    have hfB' : f ≠ fB := by
      intro hfe
      rw [hfc, if_pos ⟨hfe, hfB⟩] at hcf
      have := (hlt h hhm).1; omega
    rw [hfc, if_neg (fun hc => hfB' hc.1)] at hcf
    obtain ⟨a, b, c, d, e, g', H⟩ := hfr h hhm f hf hcf
    refine ⟨a, b, c, d, e, g', ?_⟩
    rw [hnodeOld _ (hlt h hhm).2, hnodeOld _ (hlt h hhm).1]
    exact hext (formRunsX_of_formRunsE H)

end SymPlGH.Paper.Section14Record

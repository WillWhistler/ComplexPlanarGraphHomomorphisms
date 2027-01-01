module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshClose
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover

/-!
# The occurrences in the ports of the target of a rotation or a closing (Lemma 14.40, the occurrences)

`PortBlocks c W Q`: every occurrence of the node `Q` in a port of the ports `W` of the target of the expression `c`
stands, letter by letter, at an occurrence of `Q` in `c` at the target (`TgtBlockAt`). A rotation ends on identities
on its ports (`portBlocks_rotE`), and so does a closing on the ports left after it (`portBlocks_close`); the property
passes to a juxtaposition (`PortBlocks.tensor`). So the expansion after a step of a content that rotates or closes it
has it (`portBlocks_of_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The occurrences in the ports `W` stand at the target of `c`** (see the head of the file). -/
def PortBlocks (Cat : PlusCatalogue P) (ws : WordProgram) (c : CExpr P.R.signature) (W : List (ℕ × Bool))
    (Q : ℕ) : Prop :=
  ∀ L w R kd, W = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
    ∃ TB, TgtBlockAt (Cat := Cat) (ws := ws) c W Q TB L w R kd

theorem split_index {α : Type} {W L R : List α} {w : α} (hW : W = L ++ w :: R) :
    L.length < W.length ∧ W[L.length]? = some w ∧ W.take L.length = L ∧ W.drop (L.length + 1) = R := by
  subst hW
  exact ⟨by simp, by simp, by simp, by simp [List.drop_append]⟩

/-- **Runs ending an expression carry the occurrences of their ports.** -/
theorem portBlocks_runs {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Rs : List PRun} {Q : ℕ}
    (htgt : tgtL (Cat.plusProgram ws) c 0 = Cat.runsLetters ws Rs) (hp : Rs.map (·.2.1) = W)
    (hocc : ∀ R ∈ Rs, RunLeaf Cat ws c 0 R) : PortBlocks Cat ws c W Q := by
  intro L w R kd hW hk
  obtain ⟨hlt, hget, htake, hdrop⟩ := split_index hW
  have hlt' : L.length < Rs.length := by rw [← hp, List.length_map] at hlt; exact hlt
  have hR : Rs[L.length]? = some (Rs[L.length]'hlt') := List.getElem?_eq_getElem hlt'
  have hw : (Rs[L.length]'hlt').2.1 = w := by
    have := runs_port hp hR
    rw [hget] at this; exact (Option.some.inj this).symm
  have h := tgtBlock_runs (Cat := Cat) (ws := ws) htgt hp hocc hR (by rw [hw]; exact hk)
  rw [htake, hdrop, hw] at h
  exact ⟨_, h⟩

/-- **A rotation ends on identities on its ports.** -/
theorem portBlocks_rotE (x : CExpr P.R.signature) (Y C : List (ℕ × Bool)) (Q : ℕ) :
    PortBlocks Cat ws (Cat.rotE ws x Y C) (C ++ Y) Q := by
  intro L w R kd hW hk
  obtain ⟨hlt, hget, htake, hdrop⟩ := split_index hW
  have hlt' : L.length < (idRuns (C ++ Y) (Cat.rotE3 ws x Y)).length := by rw [length_idRuns]; exact hlt
  have hR : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[L.length]? = some ((idRuns (C ++ Y) (Cat.rotE3 ws x Y))[L.length]'hlt') :=
    List.getElem?_eq_getElem hlt'
  have hw : ((idRuns (C ++ Y) (Cat.rotE3 ws x Y))[L.length]'hlt').2.1 = w := by
    have := runs_port (idRuns_ports (C ++ Y) _) hR
    rw [hget] at this; exact (Option.some.inj this).symm
  have h := tgtBlock_rotE (Cat := Cat) (ws := ws) (x := x) hR (by rw [hw]; exact hk)
  rw [htake, hdrop, hw] at h
  exact ⟨_, h⟩

/-- **A closing ends on identities on the ports left after it.** -/
theorem portBlocks_close (x : CExpr P.R.signature) (A B : List (ℕ × Bool)) (y : ℕ × Bool) (Q : ℕ) :
    PortBlocks Cat ws (.comp x (Cat.capStepM ws A y B)) (A ++ B) Q := by
  set o₁ := leafCount x
  set o₂ := leafCount x + leafCount (Cat.idPorts ws A) + 1
  refine portBlocks_runs (Rs := idRuns A o₁ ++ idRuns B o₂) ?_ (by rw [List.map_append, idRuns_ports, idRuns_ports])
    ?_
  · rw [tgtL_comp, Nat.zero_add]
    show (runTgt (Cat.plusProgram ws) (Cat.capStepM ws A y B) o₁).map Prod.fst = _
    rw [PlusCatalogue.runTgt_capStepM, List.map_append, runsLetters_append]
    exact congrArg₂ (· ++ ·) (tgtL_idPorts_runs Cat ws A o₁) (tgtL_idPorts_runs Cat ws B o₂)
  · intro R hR
    refine RunLeaf.comp_right ?_
    rw [Nat.zero_add]
    rcases List.mem_append.mp hR with h | h
    · exact RunLeaf.tensor_left (runLeaf_idRuns Cat ws A o₁ h)
    · refine RunLeaf.tensor_right (RunLeaf.tensor_right ?_)
      have e : o₁ + leafCount (Cat.idPorts ws A) + leafCount (CExpr.cap y : CExpr P.R.signature) = o₂ := rfl
      rw [e]; exact runLeaf_idRuns Cat ws B o₂ h

/-- **Through a juxtaposition**, the first target having the letters of its ports. -/
theorem PortBlocks.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ}
    (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (h₁ : PortBlocks Cat ws f W₁ Q) (h₂ : PortBlocks Cat ws g W₂ Q) : PortBlocks Cat ws (.tensor f g) (W₁ ++ W₂) Q := by
  intro L w R kd hW hk
  rcases List.append_eq_append_iff.mp hW.symm with ⟨a', hL, hrest⟩ | ⟨c', hL, hW₂⟩
  · -- the port lies in `W₂`
    rcases a' with _ | ⟨a, a''⟩
    · simp only [List.append_nil] at hL
      subst hL
      obtain ⟨TB, ⟨-, hk', hTB, hlet⟩⟩ := h₂ [] w R kd (by simpa using hrest.symm) hk
      refine ⟨shiftB (leafCount f) TB, ⟨hW, hk', OccAtO.tensor_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q TB).mpr hTB),
        fun p hp => ?_⟩⟩
      have h1 := hlet p hp
      have e0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := by simp [PlusCatalogue.pLen]
      rw [e0, Nat.zero_add] at h1
      rw [tgtL_tensor, List.getElem?_append_right (by omega), hl,
        show Cat.pLen ws W₁ + Cat.occPos ws Q kd p - Cat.pLen ws W₁ = Cat.occPos ws Q kd p by omega,
        Nat.zero_add, tgtL_offset Cat ws g, List.getElem?_map, h1]
      rfl
    · simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, hR⟩ := hrest
      -- `W₁ = L ++ w :: a''`: the port lies in `W₁`
      obtain ⟨TB, ⟨-, hk', hTB, hlet⟩⟩ := h₁ L w a'' kd hL hk
      refine ⟨TB, ⟨hW, hk', hTB.tensor_left, fun p hp => ?_⟩⟩
      have h1 := hlet p hp
      rw [tgtL_tensor, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
      exact h1
  · obtain ⟨TB, ⟨-, hk', hTB, hlet⟩⟩ := h₂ c' w R kd hW₂ hk
    refine ⟨shiftB (leafCount f) TB, ⟨hW, hk', OccAtO.tensor_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q TB).mpr hTB),
      fun p hp => ?_⟩⟩
    have h1 := hlet p hp
    rw [hL, pLen_append, Nat.add_assoc, tgtL_tensor, List.getElem?_append_right (by omega), hl,
      Nat.add_sub_cancel_left, Nat.zero_add, tgtL_offset Cat ws g, List.getElem?_map, h1]
    rfl

/-- **After a rotation or a closing of a content**, the occurrences in the ports of the new target stand at it. -/
theorem portBlocks_of_rot {x : CExpr P.R.signature} {t cY cC : List Item} {k : ℕ}
    (_ : splitItems ws k t = some (cY, cC)) (Q : ℕ) :
    PortBlocks Cat ws (Cat.rotE ws x (Cat.ports ws cY) (Cat.ports ws cC)) (Cat.ports ws (cC ++ cY)) Q := by
  rw [show Cat.ports ws (cC ++ cY) = Cat.ports ws cC ++ Cat.ports ws cY by simp [PlusCatalogue.ports]]
  exact portBlocks_rotE x _ _ Q

theorem portBlocks_of_close {x : CExpr P.R.signature} {c₁ d₂ : List Item} {p : ℕ} (Q : ℕ) :
    PortBlocks Cat ws (.comp x (Cat.capStepM ws (Cat.ports ws c₁) (Cat.flatAddr ws p, true) (Cat.ports ws d₂)))
      (Cat.ports ws (c₁ ++ d₂)) Q := by
  rw [show Cat.ports ws (c₁ ++ d₂) = Cat.ports ws c₁ ++ Cat.ports ws d₂ by simp [PlusCatalogue.ports]]
  exact portBlocks_close x _ _ _ Q

/-- **A face whose content carries the occurrences of its ports at its target** has its ports covered, by the
occurrences of the content at the target. -/
theorem Record.slotOcc_of_portBlocks {K : RecordKit} {r : Record} {f : ℕ} (hf : f < r.faces.length)
    {t : List Item} {S : List (ℕ × ℕ × ℕ)} (hS : S.length = Cat.pLen r.program (Cat.ports r.program t))
    (hT : (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).length = S.length)
    (hPB : ∀ q < r.program.length, PortBlocks Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f))
      (Cat.ports r.program t) (Cat.flatAddr r.program q)) :
    Record.SlotOcc Cat K r (Cat.ports r.program t) S
      ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map
        (WPos.content f)) := by
  refine ⟨hS, by rw [List.length_map, hT], fun q hq _ L w R hW kd hk => .inr ?_⟩
  obtain ⟨TB, ⟨-, -, hTB, hlet⟩⟩ := hPB q hq L w R kd hW hk
  refine ⟨f, TB, ⟨hf, hTB⟩, fun p hp => ?_⟩
  have hlen := itemLen_eq_qLen (Cat := Cat) (r := r) hq
  have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by
    show p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length; rw [← hlen]; exact hp
  have e : occPos (Record.itemLen Cat r q) kd p = Cat.occPos r.program (Cat.flatAddr r.program q) kd p := by
    unfold occPos PlusCatalogue.occPos PlusCatalogue.qLen; rw [hlen]
  rw [e, List.getElem?_map, hlet p hp']
  rfl

end SymPlGH.Paper.Section14Record

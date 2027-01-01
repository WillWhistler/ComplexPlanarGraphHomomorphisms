module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh

/-!
# Occurrences of a rotation chained to its target

In the rotation of a content `x` by the ports `Y` (rest `C`), an occurrence of a node of nonempty string is the
occurrence of `x` at its place, or it is chained to an occurrence at the identities on `C Y` that end the rotation,
hence at the target (`FreshRep.rotE`): the wires of the rotation carry the occurrences of each port of `Y` along one
path (`rotE_path`), and an occurrence at the target of `x` meets the source of the cap or of the identities on `C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
variable {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)}

/-- **The six zones of a rotation.** -/
theorem rotE_zones {Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws (Cat.rotE ws x Y C) 0 Q B) :
    OccAtO Cat ws (Cat.cupPorts ws (dualPorts Y)) 0 Q B ∨
    OccAtO Cat ws (Cat.idPorts ws (dualPorts Y)) (leafCount (Cat.cupPorts ws (dualPorts Y))) Q B ∨
    OccAtO Cat ws x (Cat.rotD ws Y) Q B ∨ OccAtO Cat ws (Cat.idPorts ws Y) (Cat.rotE2 ws x Y) Q B ∨
    OccAtO Cat ws (Cat.capPorts ws Y) (Cat.rotEL ws x Y) Q B ∨
    OccAtO Cat ws (Cat.idPorts ws (C ++ Y)) (Cat.rotE3 ws x Y) Q B := by
  rw [rotE_eq] at h
  rcases h.of_comp with h | h
  · exact .inl h
  rcases h.of_comp with h | h
  · rw [Nat.zero_add] at h
    rcases h.of_tensor with h | h
    · exact .inr (.inl h)
    rcases h.of_tensor with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  · rw [rotEL_eq] at h
    rcases h.of_tensor with h | h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

theorem chainO_rot_x {Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws x (Cat.rotD ws Y) Q B B') :
    ChainO Cat ws (Cat.rotE ws x Y C) 0 Q B B' := by
  rw [rotE_eq]
  refine ChainO.comp_right (ChainO.comp_left (ChainO.tensor_right (ChainO.tensor_left ?_)))
  rw [Nat.zero_add]; exact h

theorem occAtO_rot_x {Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws x (Cat.rotD ws Y) Q B) :
    OccAtO Cat ws (Cat.rotE ws x Y C) 0 Q B := by
  rw [rotE_eq]
  refine OccAtO.comp_right (OccAtO.comp_left (OccAtO.tensor_right (OccAtO.tensor_left ?_)))
  rw [Nat.zero_add]; exact h

theorem tgtL_rotE_runs : tgtL (Cat.plusProgram ws) (Cat.rotE ws x Y C) 0 =
    Cat.runsLetters ws (idRuns (C ++ Y) (Cat.rotE3 ws x Y)) := by
  rw [tgtL_rotE, Nat.zero_add, tgtL_idPorts_runs]

/-- **The occurrences at the identities on `C Y` stand at the target of the rotation.** -/
theorem tgtBlock_rotE {Q i : ℕ} {R : PRun} (hR : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[i]? = some R)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    TgtBlockAt (Cat := Cat) (ws := ws) (Cat.rotE ws x Y C) (C ++ Y) Q (Cat.runBlock ws Q R kd)
      ((C ++ Y).take i) R.2.1 ((C ++ Y).drop (i + 1)) kd :=
  tgtBlock_idRuns tgtL_rotE_runs (fun _ hR' => runLeaf_rot_i3 Cat ws (runLeaf_idRuns Cat ws _ _ hR')) hR hk

/-- **The path of a port of `Y`**: the occurrences of `Q` at the runs of the port `Y[i]` are all chained to the one at
the identities on `C Y`. -/
theorem rot_chain_R3 (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) (Q : ℕ) {i : ℕ}
    (hi : i < Y.length) {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q Y[i]) :
    ∃ R3, (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[C.length + i]? = some R3 ∧ R3.2.1 = Y[i] ∧
      (∀ R, (idRuns Y (Cat.rotE2 ws x Y))[i]? = some R →
        ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q R kd)) ∧
      (∀ R, (Cat.cupRuns ws (dualPorts Y) 0)[Y.length + i]? = some R →
        ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q R kd)) ∧
      (∀ R, (Cat.cupRuns ws (dualPorts Y) 0)[Y.length - 1 - i]? = some R →
        ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd)
          (Cat.runBlock ws Q R (Cat.flipK ws Q Y[i] kd))) ∧
      (∀ R, (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))))[Y.length - 1 - i]? = some R →
        ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd)
          (Cat.runBlock ws Q R (Cat.flipK ws Q Y[i] kd))) ∧
      (∀ R, (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length - 1 - i]? = some R →
        ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd)
          (Cat.runBlock ws Q R (Cat.flipK ws Q Y[i] kd))) ∧
      (∀ R, (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i]? = some R →
        ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (Cat.runBlock ws Q R3 kd) (Cat.runBlock ws Q R kd)) := by
  have l3 : C.length + i < (idRuns (C ++ Y) (Cat.rotE3 ws x Y)).length := by
    rw [length_idRuns, List.length_append]; omega
  have l2 : i < (idRuns Y (Cat.rotE2 ws x Y)).length := by rw [length_idRuns]; exact hi
  have lc : ∀ k, k < 2 * Y.length → k < (Cat.cupRuns ws (dualPorts Y) 0).length := fun k hk => by
    rw [length_cupRuns]; simp [dualPorts]; omega
  have l1 : Y.length - 1 - i < (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))).length := by
    rw [length_idRuns]; simp [dualPorts]; omega
  have la : ∀ k, k < 2 * Y.length → k < (Cat.capRuns ws Y (Cat.rotEL ws x Y)).length := fun k hk => by
    rw [length_capRuns]; exact hk
  have hp := rotE_path Cat ws hsrc hm Q hi hk (List.getElem?_eq_getElem l3) (List.getElem?_eq_getElem l2)
    (List.getElem?_eq_getElem (lc _ (by omega))) (List.getElem?_eq_getElem (lc _ (by omega)))
    (List.getElem?_eq_getElem l1) (List.getElem?_eq_getElem (la _ (by omega)))
    (List.getElem?_eq_getElem (la _ (by omega)))
  obtain ⟨p2, pc2, pc1, p1, pa1, pa2⟩ := hp
  have hport : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[C.length + i].2.1 = Y[i] := by
    have := runs_port (idRuns_ports (C ++ Y) _) (List.getElem?_eq_getElem l3)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi] at this
    exact (Option.some.inj this).symm
  refine ⟨_, List.getElem?_eq_getElem l3, hport, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro R hR; rw [List.getElem?_eq_getElem (by first | exact l2 | exact l1 | exact lc _ (by omega) |
      exact la _ (by omega))] at hR; cases hR; assumption)

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsSimBentSide

/-!
# The two sides of a rotation, simulated by the identity of the ports

A side of a rotation across the ports `D` (Lemma 14.39, `A rotation, and the stored forms`) is simulated
by the identity of `D` when its runs and its occurrences are, its wires new: `wS` new letters before `D` in its source
and `wT` after `D` in its target (`PlusCatalogue.SideSim`). The identity of `D` is such a side without wires
(`sideSim_id`), and so is the bent side at the dual current of a bank (`sideSim_bent`). The two sides of a rotation,
`(1_{P_R} ⊗ x_L) ; (x_R ⊗ 1_{P_L})` with the identities of the wires beside them, again form such a side
(`sidePair_sim`), the wires of both sides new.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Ids

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem length_runSrc_idPorts' (L : List (ℕ × Bool)) :
    (runSrc (Cat.plusProgram ws) (Cat.idPorts ws L) 0).length = Cat.portsLen ws L := by
  cases L with
  | nil => simp [PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws, PlusCatalogue.portsLen]
  | cons a l => exact length_runSrc_idPorts Cat ws _ 0 (List.cons_ne_nil _ _)

theorem length_runTgt_idPorts' (L : List (ℕ × Bool)) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws L) 0).length = Cat.portsLen ws L := by
  cases L with
  | nil => simp [PlusCatalogue.idPorts, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws, PlusCatalogue.portsLen]
  | cons a l => rw [← runSrc_idPorts_eq_tgt Cat ws _ 0 (List.cons_ne_nil _ _)]; exact length_runSrc_idPorts' Cat ws (a :: l)

theorem keep_runSrc_idPorts' (L : List (ℕ × Bool)) :
    (runSrc (Cat.plusProgram ws) (Cat.idPorts ws L) 0).map (keepP (fun _ => False)) =
      List.replicate (Cat.portsLen ws L) true := by
  rw [keep_map_all (fun _ _ => id), length_runSrc_idPorts']

theorem keep_runTgt_idPorts' (L : List (ℕ × Bool)) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws L) 0).map (keepP (fun _ => False)) =
      List.replicate (Cat.portsLen ws L) true := by
  rw [keep_map_all (fun _ _ => id), length_runTgt_idPorts']

variable {Cat ws}

/-- **No flattened node of nonempty string occurs in the identity of leaves of letters.** -/
theorem noOcc_idPorts_leaves : ∀ (L : List (ℕ × Bool)), (∀ a ∈ L, ∃ l ∈ Cat.letters, a = Cat.bentLeafPort ws l) →
    ∀ {X : ℕ}, X < Cat.n0 ws → 0 < ((Cat.plusProgram ws).word X).length → ∀ β,
      ¬ OccAt (Cat.plusProgram ws) (Cat.idPorts ws L) X β
  | [], _, X, _, hXp, β, h => by
      obtain ⟨e, he, -, bp, hbp, -, hk⟩ := h
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp
      rw [portOccs_empty (Cat := Cat) hXp] at hk
      exact List.not_mem_nil hk
  | [a], hL, X, hX, _, β, h => by
      obtain ⟨l, hl, rfl⟩ := hL a (by simp)
      exact not_occAt_leafPort Cat ws hl rfl rfl hX β h
  | a :: b :: L, hL, X, hX, hXp, β, h => by
      change OccAt (Cat.plusProgram ws) (.tensor (.identity a) (Cat.idPorts ws (b :: L))) X β at h
      rcases occAt_tensor0' h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨l, hl, rfl⟩ := hL a (by simp)
        exact not_occAt_leafPort Cat ws hl rfl rfl hX β h
      · exact noOcc_idPorts_leaves (b :: L) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hX hXp _ h

end Ids

section Sides

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A side of a rotation across the ports `D`, simulated by their identity**, for the runs and the occurrences:
`wS` new letters before `D` in its source, `wT` new letters after `D` in its target. -/
def PlusCatalogue.SideSim (S : CExpr P.R.signature) (D : List (ℕ × Bool)) (wS wT : ℕ) (addr : ℕ → ℕ)
    (GO GB : ℕ → Prop) : Prop :=
  ∃ (back : ℕ × ℕ → ℕ × ℕ) (New : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock),
    RunSim (Cat.plusProgram ws) S (Cat.idPorts ws D) back New (fun _ => False) ∧
    OccSim (Cat.plusProgram ws) S (Cat.idPorts ws D) back New (fun _ => False) addr GO GB bB bF ∧
    (runSrc (Cat.plusProgram ws) S 0).map (keepP New) =
      List.replicate wS false ++ List.replicate (Cat.portsLen ws D) true ∧
    (runTgt (Cat.plusProgram ws) S 0).map (keepP New) =
      List.replicate (Cat.portsLen ws D) true ++ List.replicate wT false

variable {Cat ws}

/-- The identity of the ports is a side without wires. -/
theorem sideSim_id (D : List (ℕ × Bool)) (addr : ℕ → ℕ) (GO GB : ℕ → Prop) :
    Cat.SideSim ws (Cat.idPorts ws D) D 0 0 addr GO GB :=
  ⟨id, fun _ => False, fun _ => id, fun _ => id, RunSim.refl _, OccSim.refl _ addr GO GB,
    by rw [keep_runSrc_idPorts']; simp, by rw [keep_runTgt_idPorts']; simp⟩

/-- **The bent side at the dual current of a bank is a side**, one wire letter on each side. -/
theorem sideSim_bent {D : List (ℕ × Bool)} (hD : D ≠ []) (hDa : ∀ a ∈ D, a.1 < Cat.n1 ws) (hcl : Cat.BankClosed)
    {M : ℕ} (hM : Cat.bank M) {N : ℕ} (hN : Cat.bank N) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    Cat.SideSim ws (Cat.bentSide ws D N M) D 1 1 addr GO GB := by
  obtain ⟨b, Nw, bB, bF, h1, h2, h3, h4⟩ := bentSide_sim hD hDa hcl hM N hN haddr hpos
  exact ⟨b, Nw, bB, bF, h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩

/-- **The two sides of a rotation, with the identities of their wires beside them, form a side**: the wires of the
right side `P_R` before the left side `x_L`, then the right side `x_R` before the target wires `P_L` of the left one. -/
theorem sidePair_sim {SL SR : CExpr P.R.signature} {D PR PLt : List (ℕ × Bool)} (hD : D ≠ [])
    {wLS wLT wRS wRT : ℕ} {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (hL : Cat.SideSim ws SL D wLS wLT addr GO GB) (hR : Cat.SideSim ws SR D wRS wRT addr GO GB)
    (hPR : Cat.portsLen ws PR = wRS) (hPL : Cat.portsLen ws PLt = wLT)
    (hER : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt (Cat.plusProgram ws) (Cat.idPorts ws PR) (addr q) β)
    (hEL : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt (Cat.plusProgram ws) (Cat.idPorts ws PLt) (addr q) β)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    Cat.SideSim ws (.comp (.tensor (Cat.idPorts ws PR) SL) (.tensor SR (Cat.idPorts ws PLt))) D
      (Cat.portsLen ws PR + wLS) (wRT + Cat.portsLen ws PLt) addr GO GB := by
  set W := Cat.plusProgram ws
  obtain ⟨bL, NL, bBL, bFL, rL, oL, sL, tL⟩ := hL
  obtain ⟨bR, NR, bBR, bFR, rR, oR, sR, tR⟩ := hR
  have r₁ := RunSim.padL (Cat.idPorts ws PR) rL
  have o₁ := OccSim.padL (Cat.idPorts ws PR) oL hER
  have r₂ := RunSim.padR (Cat.idPorts ws PLt) rR
  have o₂ := OccSim.padR (Cat.idPorts ws PLt) oR hEL
  have lT := length_runTgt_idPorts' Cat ws PR
  have lS := length_runSrc_idPorts' Cat ws PLt
  have p : (runTgt W (.tensor (Cat.idPorts ws PR) SL) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws PR)) (fun _ => True) NL)) =
      (runSrc W (.tensor SR (Cat.idPorts ws PLt)) 0).map (keepP (newC (leafCount SR) NR (fun _ => True))) := by
    rw [keep_tgt_tensor0, keep_src_tensor0, keep_all_new, keep_all_new, tL, sR]
    rw [show (runTgt W (Cat.idPorts ws PR) 0).length = Cat.portsLen ws PR from lT,
      show (runSrc W (Cat.idPorts ws PLt) 0).length = Cat.portsLen ws PLt from lS, hPR, hPL, List.append_assoc]
  have pI : (runTgt W (Cat.idPorts ws D) 0).map (keepP (fun _ => False)) =
      (runSrc W (Cat.idPorts ws D) 0).map (keepP (fun _ => False)) := by
    rw [keep_runTgt_idPorts', keep_runSrc_idPorts']
  have rc := RunSim.comp r₁ r₂ p pI
  have oc := OccSim.comp o₁ o₂ hpos p pI (fun _ _ _ _ _ _ _ _ _ => id)
  simp only [newC_false_false] at rc oc
  have habs := RunSim.absorb (W := W) (I := Cat.idPorts ws D) (B := Cat.idPorts ws D)
    (runSrc_idPorts_eq_tgt Cat ws _ 0 hD) (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD)
    (idPorts_nodup Cat ws _ hD) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have hlift := LiftC.absorb (W := W) (I := Cat.idPorts ws D) (B := Cat.idPorts ws D)
    (runSrc_idPorts_eq_tgt Cat ws _ 0 hD) (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD)
    (idPorts_nodup Cat ws _ hD) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have oabs := idPorts_absorbOcc Cat ws (addr := addr) (GO := GO) (GB := GB) D hD
  refine ⟨_, _, _, _, RunSim.trans rc habs hlift, OccSim.trans oc oabs habs, ?_, ?_⟩
  · show (runSrc W (.comp (.tensor (Cat.idPorts ws PR) SL) _) 0).map _ = _
    rw [keep_src_comp0, keep_src_tensor0, keep_all_new, sL,
      show (runSrc W (Cat.idPorts ws PR) 0).length = Cat.portsLen ws PR from length_runSrc_idPorts' Cat ws PR,
      List.replicate_add, List.append_assoc]
  · show (runTgt W (.comp (.tensor (Cat.idPorts ws PR) SL) (.tensor SR (Cat.idPorts ws PLt))) 0).map _ = _
    rw [keep_tgt_comp0, keep_tgt_tensor0, keep_all_new, tR,
      show (runTgt W (Cat.idPorts ws PLt) 0).length = Cat.portsLen ws PLt from length_runTgt_idPorts' Cat ws PLt,
      List.replicate_add, List.append_assoc]

end Sides

end SymPlGH.Paper.Section14Record

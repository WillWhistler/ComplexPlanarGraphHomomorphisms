module

public import SymPlGH.Paper.Section14RecordPlusRunsSimBentPath

/-!
# The two sides of a rotation, with the paths of their wires

The identity of the ports is a side without wires (`sideSimP_id`): with every letter new, it is simulated by the
identity of the empty port. The two sides of a rotation, `(1_{P_R} ⊗ x_L) ; (x_R ⊗ 1_{P_L})`, form a side with the
paths of their wires (`sidePair_simP`): layer by layer, the wire identities beside the paths of the two sides, and the
identity layer absorbed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Sides

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The identity of the ports is a side without wires**, with the paths of its (no) wires. -/
theorem sideSimP_id (D : List (ℕ × Bool)) (addr : ℕ → ℕ) (GO GB : ℕ → Prop) :
    Cat.SideSimP ws (Cat.idPorts ws D) D 0 0 addr GO GB := by
  have hE := idLike_idPorts (Cat := Cat) (ws := ws) []
  have hs : runSrc (Cat.plusProgram ws) (Cat.idPorts ws []) 0 = [] := by
    simp [PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  have ht : runTgt (Cat.plusProgram ws) (Cat.idPorts ws []) 0 = [] := by rw [← hE.src_eq, hs]
  refine ⟨id, fun _ => False, fun _ => id, fun _ => id, fun _ => (0, 0), fun _ => True, Cat.idPorts ws [],
    RunSim.refl _, OccSim.refl _ addr GO GB, by rw [keep_runSrc_idPorts']; simp, by rw [keep_runTgt_idPorts']; simp,
    RunSim.toVoid _ hs ht hE.noJoins (0, 0), hE, compl_false_true _, by rw [hs]; rfl, by rw [ht]; rfl⟩

/-- **The two sides of a rotation form a side with the paths of their wires** (see the head of the file). -/
theorem sidePair_simP {SL SR : CExpr P.R.signature} {D PR PLt : List (ℕ × Bool)} (hD : D ≠ [])
    {wLS wLT wRS wRT : ℕ} {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (hL : Cat.SideSimP ws SL D wLS wLT addr GO GB) (hR : Cat.SideSimP ws SR D wRS wRT addr GO GB)
    (hPR : Cat.portsLen ws PR = wRS) (hPL : Cat.portsLen ws PLt = wLT)
    (hER : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt (Cat.plusProgram ws) (Cat.idPorts ws PR) (addr q) β)
    (hEL : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt (Cat.plusProgram ws) (Cat.idPorts ws PLt) (addr q) β)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    Cat.SideSimP ws (.comp (.tensor (Cat.idPorts ws PR) SL) (.tensor SR (Cat.idPorts ws PLt))) D
      (Cat.portsLen ws PR + wLS) (wRT + Cat.portsLen ws PLt) addr GO GB := by
  set W := Cat.plusProgram ws
  obtain ⟨bL, NL, bBL, bFL, bL', NL', BL, rL, oL, sL, tL, rL', iL, cL, lsL, ltL⟩ := hL
  obtain ⟨bR, NR, bBR, bFR, bR', NR', BR, rR, oR, sR, tR, rR', iR, cR, lsR, ltR⟩ := hR
  have hwL : wLS = wLT := by rw [← lsL, ← ltL, iL.src_eq]
  -- the simulation by the identity of the ports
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
  -- the paths of the wires
  have kTL : (runTgt W SL 0).map (keepP NL') =
      List.replicate (Cat.portsLen ws D) false ++ List.replicate wLT true := by
    rw [keep_compl cL (fun vb hvb => runTgt_letter (ws := W) _ 0 vb hvb),
      show (runTgt W SL 0).map (fun vb => !keepP NL vb) = ((runTgt W SL 0).map (keepP NL)).map (fun x => !x) by
        simp [List.map_map, Function.comp_def], tL]
    simp
  have kSR : (runSrc W SR 0).map (keepP NR') =
      List.replicate wRS true ++ List.replicate (Cat.portsLen ws D) false := by
    rw [keep_compl cR (fun vb hvb => runSrc_letter (ws := W) _ 0 vb hvb),
      show (runSrc W SR 0).map (fun vb => !keepP NR vb) = ((runSrc W SR 0).map (keepP NR)).map (fun x => !x) by
        simp [List.map_map, Function.comp_def], sR]
    simp
  have q₁ := RunSim.tensor (RunSim.refl (W := W) (Cat.idPorts ws PR)) rL'
  have q₂ := RunSim.tensor rR' (RunSim.refl (W := W) (Cat.idPorts ws PLt))
  have qp : (runTgt W (.tensor (Cat.idPorts ws PR) SL) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws PR)) (fun _ => False) NL')) =
      (runSrc W (.tensor SR (Cat.idPorts ws PLt)) 0).map (keepP (newC (leafCount SR) NR' (fun _ => False))) := by
    rw [keep_tgt_tensor0, keep_src_tensor0, keep_all_false, keep_all_false, kTL, kSR,
      show (runTgt W (Cat.idPorts ws PR) 0).length = Cat.portsLen ws PR from lT,
      show (runSrc W (Cat.idPorts ws PLt) 0).length = Cat.portsLen ws PLt from lS, hPR, hPL, List.append_assoc]
  have hlenB : (runTgt W (.tensor (Cat.idPorts ws PR) BL) 0).length = (runSrc W (.tensor BR (Cat.idPorts ws PLt)) 0).length := by
    show (runTgt W (Cat.idPorts ws PR) 0 ++ runTgt W BL (0 + _)).length =
      (runSrc W BR 0 ++ runSrc W (Cat.idPorts ws PLt) (0 + _)).length
    rw [runTgt_zero_add, runSrc_zero_add]
    simp only [List.length_append, List.length_map]
    rw [lT, lS, ltL, lsR, hPR, hPL]
  have qpB : (runTgt W (.tensor (Cat.idPorts ws PR) BL) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws PR)) (fun _ => False) (fun _ => False))) =
      (runSrc W (.tensor BR (Cat.idPorts ws PLt)) 0).map
        (keepP (newC (leafCount BR) (fun _ => False) (fun _ => False))) := by
    simp only [newC_false_false]
    rw [keep_all_false, keep_all_false, hlenB]
  have qc := RunSim.comp q₁ q₂ qp qpB
  simp only [newC_false_false] at qc
  obtain ⟨qa, qal⟩ := RunSim.absorbId (IdLike.tensor (idLike_idPorts (Cat := Cat) (ws := ws) PR) iL) hlenB
  refine ⟨_, _, _, _, _, _, .tensor BR (Cat.idPorts ws PLt), RunSim.trans rc habs hlift, OccSim.trans oc oabs habs,
    ?_, ?_, RunSim.trans qc qa qal, IdLike.tensor iR (idLike_idPorts (Cat := Cat) (ws := ws) PLt),
    Compl.comp (Compl.tensor (compl_true_false _) cL) (Compl.tensor cR (compl_true_false _)), ?_, ?_⟩
  · show (runSrc W (.comp (.tensor (Cat.idPorts ws PR) SL) _) 0).map _ = _
    rw [keep_src_comp0, keep_src_tensor0, keep_all_new, sL,
      show (runSrc W (Cat.idPorts ws PR) 0).length = Cat.portsLen ws PR from length_runSrc_idPorts' Cat ws PR,
      List.replicate_add, List.append_assoc]
  · show (runTgt W (.comp (.tensor (Cat.idPorts ws PR) SL) (.tensor SR (Cat.idPorts ws PLt))) 0).map _ = _
    rw [keep_tgt_comp0, keep_tgt_tensor0, keep_all_new, tR,
      show (runTgt W (Cat.idPorts ws PLt) 0).length = Cat.portsLen ws PLt from length_runTgt_idPorts' Cat ws PLt,
      List.replicate_add, List.append_assoc]
  · show (runSrc W BR 0 ++ runSrc W (Cat.idPorts ws PLt) (0 + _)).length = _
    rw [runSrc_zero_add, List.length_append, List.length_map, lsR, lS, hPR, hPL, hwL]
  · show (runTgt W BR 0 ++ runTgt W (Cat.idPorts ws PLt) (0 + _)).length = _
    rw [runTgt_zero_add, List.length_append, List.length_map, ltR, length_runTgt_idPorts' Cat ws PLt]

end Sides

end SymPlGH.Paper.Section14Record

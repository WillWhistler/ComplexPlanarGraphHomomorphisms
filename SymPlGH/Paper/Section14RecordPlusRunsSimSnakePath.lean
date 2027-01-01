module

public import SymPlGH.Paper.Section14RecordPlusRunsSimSidePath
public import SymPlGH.Paper.Section14RecordPlusRunsSimZigzag
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateShape

/-!
# The snake side of a rotation, with the path of its wire

At a wire of an undualled bank current `(M, false)`, the side of a rotation (`PlusCatalogue.sideCore`) is the snake
(`PlusCatalogue.snakeSide`): the cup of the ports `D` beside the wire, the transport of the current past the dual
  ports
between identities of `D`, and the cap of `D` beside the transported wire. Layer by layer it is simulated by the
zigzag of `D` (`PlusCatalogue.zigzag`), the letters of the current new, and the zigzag by the identity of `D`
(`zigzag_sim`). With the letters of the ports new instead, the current runs straight through, from the wire of the
source to the wire of the target (`snakeSide_simP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Snake

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The snake side of a rotation** at the wire of the current `M`: the cup of `D` beside the wire and `D`, the
transport past the dual ports between identities of `D`, the transported wire and the cap of `D`. -/
def PlusCatalogue.snakeSide (D : List (ℕ × Bool)) (M : ℕ) : CExpr P.R.signature :=
  .comp (.tensor (Cat.cupPorts ws D) (.tensor (.identity (Cat.bentLeafPort ws (M, false))) (Cat.idPorts ws D)))
    (.comp (.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M) (Cat.idPorts ws D)))
      (.tensor (Cat.idPorts ws D) (.tensor (.identity (Cat.bentLeafPort ws (Cat.trF ws (dualPorts D) M, false)))
        (Cat.capPorts ws D))))

variable {Cat ws}

theorem markers_snakeSide (D : List (ℕ × Bool)) (M : ℕ) : markers (Cat.snakeSide ws D M) = [] :=
  markers_comp_nil (markers_tensor_nil (markers_cupPorts D) (markers_tensor_nil rfl (markers_idPorts D)))
    (markers_comp_nil (markers_tensor_nil (markers_idPorts D) (markers_tensor_nil (markers_transF _ M)
      (markers_idPorts D))) (markers_tensor_nil (markers_idPorts D) (markers_tensor_nil rfl (markers_capPorts D))))

theorem length_runSrc_capPorts (D : List (ℕ × Bool)) :
    (runSrc (Cat.plusProgram ws) (Cat.capPorts ws D) 0).length = 2 * Cat.portsLen ws D := by
  have := length_srcLs_capPorts Cat ws D 0
  simp only [srcLs, List.length_map] at this
  rw [this]; rfl

/-- **The snake side at an undualled bank current is a side with the path of its wire.** -/
theorem snakeSide_simP {D : List (ℕ × Bool)} (hD : D ≠ []) (hDa : ∀ a ∈ D, a.1 < Cat.n1 ws) (hcl : Cat.BankClosed)
    {M : ℕ} (hM : Cat.bank M) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws)
    (hpos : ∀ q, (GO q ∨ GB q) → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    Cat.SideSimP ws (Cat.snakeSide ws D M) D 1 1 addr GO GB := by
  have hDv : (dualPorts D) ≠ [] := by simpa [dualPorts] using hD
  have hDva : ∀ a ∈ (dualPorts D), a.1 < Cat.n1 ws := by
    intro a ha
    simp only [dualPorts, List.mem_map, List.mem_reverse] at ha
    obtain ⟨b, hb, rfl⟩ := ha; exact hDa b hb
  have hDvL : Cat.portsLen ws (dualPorts D) = Cat.portsLen ws D := portsLen_dualPorts Cat ws D
  have lMf := letters_of_bank hcl hM false
  have hNb : Cat.bank (Cat.trF ws (dualPorts D) M) := Cat.bank_trF (ws := ws) hcl _ M hM
  have lNf := letters_of_bank hcl hNb false
  have hDl : ∀ k ≤ (dualPorts D).length, ((Cat.trF ws ((dualPorts D).drop k) M, false) : Letter) ∈ Cat.letters :=
    fun k _ => letters_of_bank hcl (Cat.bank_trF (ws := ws) hcl _ M hM) false
  have hc1 : (portWordAt (Cat.plusProgram ws) (Cat.bentLeafPort ws (M, false))).length = 1 := by
    rw [portWordAt_leaf Cat ws _ lMf]; rfl
  have hposB : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length := fun q hq => hpos q (.inr hq)
  obtain ⟨bT, NT, bBT, bFT, bT', NT', rT, oT, pST, pTT, rT', cT⟩ :=
    transF_simP Cat ws haddr hposB hc1 (dualPorts D) M hDv hDva hDl
  have sM : runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, false))) 0 =
      lettersAt 0 1 false := runSrc_identity_leaf Cat ws lMf 0
  have tM : runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, false))) 0 =
      lettersAt 0 1 false := runTgt_identity_leaf Cat ws lMf 0
  have sN : runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws
      (dualPorts D) M), false))) 0 = lettersAt 0 1 false := runSrc_identity_leaf Cat ws lNf 0
  have tN : runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws
      (dualPorts D) M), false))) 0 = lettersAt 0 1 false := runTgt_identity_leaf Cat ws lNf 0
  have tc : runTgt (Cat.plusProgram ws) (Cat.idPorts ws [Cat.bentLeafPort ws (M, false)]) 0 = lettersAt 0 1 false :=
      runTgt_identity_leaf Cat ws lMf 0
  have tcD : (runTgt (Cat.plusProgram ws) (Cat.cupPorts ws D) 0).length = 2 * Cat.portsLen ws D :=
      length_runTgt_cupPorts Cat ws D 0 hD
  have scD : runSrc (Cat.plusProgram ws) (Cat.cupPorts ws D) 0 = [] := runSrc_cupPorts Cat ws D 0
  have skD : (runSrc (Cat.plusProgram ws) (Cat.capPorts ws D) 0).length = 2 * Cat.portsLen ws D :=
      length_runSrc_capPorts D
  have tkD : runTgt (Cat.plusProgram ws) (Cat.capPorts ws D) 0 = [] := runTgt_capPorts Cat ws D 0
  have kS := keep_runSrc_idPorts Cat ws D hD
  have kT := keep_runTgt_idPorts Cat ws D hD
  have lS := length_runSrc_idPorts Cat ws D 0 hD
  have lT : (runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0).length = Cat.portsLen ws D := by
    rw [← runSrc_idPorts_eq_tgt Cat ws D 0 hD]; exact lS
  have hEM := noOcc_identity_leaf (Cat := Cat) (ws := ws) lMf haddr
  have hEN := noOcc_identity_leaf (Cat := Cat) (ws := ws) lNf haddr
  -- the simulation by the zigzag, then by the identity of the ports
  have r₁ := RunSim.tensor (RunSim.refl (W := (Cat.plusProgram ws)) (Cat.cupPorts ws D)) (RunSim.padL (CExpr.identity
      (S := P.R.signature) (Cat.bentLeafPort ws (M, false))) (RunSim.refl (W := (Cat.plusProgram ws)) (Cat.idPorts ws
      D)))
  have o₁ := OccSim.tensor (OccSim.refl (W := (Cat.plusProgram ws)) (Cat.cupPorts ws D) addr GO GB) (OccSim.padL
      (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, false))) (OccSim.refl (W := (Cat.plusProgram ws))
      (Cat.idPorts ws D) addr GO GB) hEM)
    hposB rfl rfl
  have r₂ := RunSim.tensor (RunSim.refl (W := (Cat.plusProgram ws)) (Cat.idPorts ws D)) (RunSim.tensor rT (RunSim.refl
      (W := (Cat.plusProgram ws)) (Cat.idPorts ws D)))
  have o₂ := OccSim.tensor (OccSim.refl (W := (Cat.plusProgram ws)) (Cat.idPorts ws D) addr GO GB) (OccSim.tensor oT
      (OccSim.refl (W := (Cat.plusProgram ws)) (Cat.idPorts ws D) addr GO GB)
    hposB rT.tgtN_length rT.srcN_length) hposB rfl rfl
  have r₃ := RunSim.tensor (RunSim.refl (W := (Cat.plusProgram ws)) (Cat.idPorts ws D)) (RunSim.padL (CExpr.identity
      (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false))) (RunSim.refl (W :=
      (Cat.plusProgram ws)) (Cat.capPorts ws D)))
  have o₃ := OccSim.tensor (OccSim.refl (W := (Cat.plusProgram ws)) (Cat.idPorts ws D) addr GO GB) (OccSim.padL
      (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false))) (OccSim.refl
      (W := (Cat.plusProgram ws)) (Cat.capPorts ws D) addr GO GB) hEN)
    hposB rfl rfl
  have p₂₃ : (runTgt (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M)
      (Cat.idPorts ws D))) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws D)) (fun _ => False) (newC (leafCount (Cat.transF ws (dualPorts D) M))
          NT (fun _ => False)))) =
      (runSrc (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (.tensor (CExpr.identity (S := P.R.signature)
        (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false))) (Cat.capPorts ws D))) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws D)) (fun _ => False) (newC (leafCount (CExpr.identity (S :=
          P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))) (fun _ => True) (fun _ =>
          False)))) := by
    rw [keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0]
    simp only [keep_all_new, keep_all_false, pTT, lT, lS, skD, hDvL]
    simp [sN, lettersAt, two_mul, List.replicate_add, List.append_assoc, -List.replicate_append_replicate]
  have p₂₃B : (runTgt (Cat.plusProgram ws) (Cat.zigB ws D) 0).map (keepP (newC (leafCount (Cat.idPorts ws D)) (fun _
      => False)
        (newC (leafCount (Cat.idPorts ws (dualPorts D))) (fun _ => False) (fun _ => False)))) =
      (runSrc (Cat.plusProgram ws) (Cat.zigC ws D) 0).map (keepP (newC (leafCount (Cat.idPorts ws D)) (fun _ => False)
        (fun _ => False))) := by
    simp only [newC_false_false]
    simp only [keep_all_new, keep_all_false]
    congr 1
    show (runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0 ++ runTgt (Cat.plusProgram ws) (.tensor (Cat.idPorts ws
        (dualPorts D)) (Cat.idPorts ws D)) (0 + _)).length = (runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) 0 ++
        runSrc (Cat.plusProgram ws) (Cat.capPorts ws D) (0 + _)).length
    rw [runTgt_zero_add, runSrc_zero_add]
    show (runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0 ++ (runTgt (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts
        D)) 0 ++ runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) (0 + _)).map _).length = _
    rw [runTgt_zero_add]
    simp only [List.length_append, List.length_map, lT, lS, skD, length_runTgt_idPorts' Cat ws (dualPorts D), hDvL]
    omega
  have r₂₃ := RunSim.comp r₂ r₃ p₂₃ p₂₃B
  have o₂₃ := OccSim.comp o₂ o₃ hposB p₂₃ p₂₃B (fun _ _ _ _ _ _ _ _ _ => by simp only [newC_false_false]; exact id)
  simp only [newC_false_false] at r₂₃ o₂₃
  have p₁ : (runTgt (Cat.plusProgram ws) (.tensor (Cat.cupPorts ws D) (.tensor (CExpr.identity (S := P.R.signature)
      (Cat.bentLeafPort ws (M, false))) (Cat.idPorts ws D))) 0).map
        (keepP (newC (leafCount (Cat.cupPorts ws D)) (fun _ => False) (newC (leafCount (CExpr.identity (S :=
          P.R.signature) (Cat.bentLeafPort ws (M, false)))) (fun _ => True) (fun _ => False)))) =
      (runSrc (Cat.plusProgram ws) (.comp (.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M)
        (Cat.idPorts ws D))) (.tensor (Cat.idPorts ws D) (.tensor (CExpr.identity (S := P.R.signature)
        (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false))) (Cat.capPorts ws D)))) 0).map
        (keepP (newC (leafCount (CExpr.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M) (Cat.idPorts
          ws D))))
          (newC (leafCount (Cat.idPorts ws D)) (fun _ => False) (newC (leafCount (Cat.transF ws (dualPorts D) M)) NT
            (fun _ => False)))
          (newC (leafCount (Cat.idPorts ws D)) (fun _ => False) (newC (leafCount (CExpr.identity (S := P.R.signature)
            (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))) (fun _ => True) (fun _ => False))))) := by
    rw [keep_src_comp0, keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0]
    simp only [keep_all_new, keep_all_false, pST, tcD, lT, lS, hDvL]
    simp [tM, lettersAt, two_mul, List.replicate_add, List.append_assoc, -List.replicate_append_replicate]
  have p₁B : (runTgt (Cat.plusProgram ws) (Cat.zigA ws D) 0).map (keepP (newC (leafCount (Cat.cupPorts ws D)) (fun _
      => False) (fun _ => False))) =
      (runSrc (Cat.plusProgram ws) (.comp (Cat.zigB ws D) (Cat.zigC ws D)) 0).map (keepP (fun _ => False)) := by
    simp only [newC_false_false]
    simp only [keep_all_new, keep_all_false]
    congr 1
    show (runTgt (Cat.plusProgram ws) (Cat.cupPorts ws D) 0 ++ runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) (0 +
        _)).length = (runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) 0 ++ runSrc (Cat.plusProgram ws) (.tensor
        (Cat.idPorts ws (dualPorts D)) (Cat.idPorts ws D)) (0 + _)).length
    rw [runTgt_zero_add, runSrc_zero_add]
    show _ = (runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) 0 ++ (runSrc (Cat.plusProgram ws) (Cat.idPorts ws
        (dualPorts D)) 0 ++ runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) (0 + _)).map _).length
    rw [runSrc_zero_add]
    simp only [List.length_append, List.length_map, lT, lS, tcD, length_runSrc_idPorts' Cat ws (dualPorts D), hDvL]
    omega
  have r₁₂₃ := RunSim.comp r₁ r₂₃ p₁ p₁B
  have o₁₂₃ := OccSim.comp o₁ o₂₃ hposB p₁ p₁B (fun _ _ _ _ _ _ _ _ _ => by simp only [newC_false_false]; exact id)
  simp only [newC_false_false] at r₁₂₃ o₁₂₃
  obtain ⟨zb, zbB, zbF, zR, zL, zO⟩ := zigzag_sim (Cat := Cat) (ws := ws) hD haddr hpos
  -- the path of the current
  have q₁ := RunSim.padL (Cat.cupPorts ws D) (RunSim.padR (Cat.idPorts ws D) (RunSim.refl (W := (Cat.plusProgram ws))
      (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, false)))))
  have q₂ := RunSim.padL (Cat.idPorts ws D) (RunSim.padR (Cat.idPorts ws D) rT')
  have q₃ := RunSim.padL (Cat.idPorts ws D) (RunSim.padR (Cat.capPorts ws D) (RunSim.refl (W := (Cat.plusProgram ws))
      (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))))
  have kTc : (runTgt (Cat.plusProgram ws) (Cat.transF ws (dualPorts D) M) 0).map (keepP NT') =
      true :: List.replicate (Cat.portsLen ws (dualPorts D)) false := by
    rw [keep_compl cT (fun vb hvb => runTgt_letter (ws := (Cat.plusProgram ws)) _ 0 vb hvb),
      show (runTgt (Cat.plusProgram ws) (Cat.transF ws (dualPorts D) M) 0).map (fun vb => !keepP NT vb) =
        ((runTgt (Cat.plusProgram ws) (Cat.transF ws (dualPorts D) M) 0).map (keepP NT)).map (fun x => !x) by
        simp [List.map_map, Function.comp_def], pTT]
    simp
  have kSc : (runSrc (Cat.plusProgram ws) (Cat.transF ws (dualPorts D) M) 0).map (keepP NT') =
      List.replicate (Cat.portsLen ws (dualPorts D)) false ++ [true] := by
    rw [keep_compl cT (fun vb hvb => runSrc_letter (ws := (Cat.plusProgram ws)) _ 0 vb hvb),
      show (runSrc (Cat.plusProgram ws) (Cat.transF ws (dualPorts D) M) 0).map (fun vb => !keepP NT vb) =
        ((runSrc (Cat.plusProgram ws) (Cat.transF ws (dualPorts D) M) 0).map (keepP NT)).map (fun x => !x) by
        simp [List.map_map, Function.comp_def], pST]
    simp
  have q₂₃p : (runTgt (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M)
      (Cat.idPorts ws D))) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws D)) (fun _ => True) (newC (leafCount (Cat.transF ws (dualPorts D) M))
          NT' (fun _ => True)))) =
      (runSrc (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (.tensor (CExpr.identity (S := P.R.signature)
        (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false))) (Cat.capPorts ws D))) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws D)) (fun _ => True) (newC (leafCount (CExpr.identity (S :=
          P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))) (fun _ => False) (fun _ =>
          True)))) := by
    rw [keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0]
    simp only [keep_all_new, keep_all_false, kTc, lT, lS, skD, hDvL]
    simp [sN, lettersAt, two_mul, List.replicate_add, List.append_assoc, -List.replicate_append_replicate]
  have q₂₃pB : (runTgt (Cat.plusProgram ws) (Cat.idPorts ws [Cat.bentLeafPort ws (M, false)]) 0).map (keepP (fun _ =>
      False)) = (runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws
      (dualPorts D) M), false))) 0).map (keepP (fun _ => False)) := by
    rw [tc, sN]
  have q₂₃ := RunSim.comp q₂ q₃ q₂₃p q₂₃pB
  simp only [newC_false_false] at q₂₃
  obtain ⟨qa, qal⟩ := RunSim.absorbId (idLike_idPorts (Cat := Cat) (ws := ws) [Cat.bentLeafPort ws (M, false)])
    (B := (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))) (by rw
      [tc, sN])
  have q₂₃' := RunSim.trans q₂₃ qa qal
  have q₁p : (runTgt (Cat.plusProgram ws) (.tensor (Cat.cupPorts ws D) (.tensor (CExpr.identity (S := P.R.signature)
      (Cat.bentLeafPort ws (M, false))) (Cat.idPorts ws D))) 0).map
        (keepP (newC (leafCount (Cat.cupPorts ws D)) (fun _ => True) (newC (leafCount (CExpr.identity (S :=
          P.R.signature) (Cat.bentLeafPort ws (M, false)))) (fun _ => False) (fun _ => True)))) =
      (runSrc (Cat.plusProgram ws) (.comp (.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M)
        (Cat.idPorts ws D))) (.tensor (Cat.idPorts ws D) (.tensor (CExpr.identity (S := P.R.signature)
        (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false))) (Cat.capPorts ws D)))) 0).map
        (keepP (newC (leafCount (CExpr.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M) (Cat.idPorts
          ws D))))
          (newC (leafCount (Cat.idPorts ws D)) (fun _ => True) (newC (leafCount (Cat.transF ws (dualPorts D) M)) NT'
            (fun _ => True)))
          (newC (leafCount (Cat.idPorts ws D)) (fun _ => True) (newC (leafCount (CExpr.identity (S := P.R.signature)
            (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))) (fun _ => False) (fun _ => True))))) := by
    rw [keep_src_comp0, keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0]
    simp only [keep_all_new, keep_all_false, kSc, tcD, lT, lS, hDvL]
    simp [tM, lettersAt, two_mul, List.replicate_add, List.append_assoc, -List.replicate_append_replicate]
  have q₁pB : (runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, false)))
      0).map (keepP (fun _ => False)) = (runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature)
      (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false))) 0).map (keepP (fun _ => False)) := by
    rw [tM, sN]
  have q₁₂₃ := RunSim.comp q₁ q₂₃' q₁p q₁pB
  simp only [newC_false_false] at q₁₂₃
  obtain ⟨qb, qbl⟩ := RunSim.absorbId (idLike_idPorts (Cat := Cat) (ws := ws) [Cat.bentLeafPort ws (M, false)])
    (B := (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))) (by rw
      [tc, sN])
  refine ⟨_, _, _, _, _, _, (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M),
      false))), RunSim.trans r₁₂₃ zR zL, OccSim.trans o₁₂₃ zO zR, ?_, ?_,
    RunSim.trans q₁₂₃ qb qbl, idLike_idPorts (Cat := Cat) (ws := ws) [Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D)
        M), false)],
    Compl.comp (Compl.tensor (compl_false_true _) (Compl.tensor (compl_true_false _) (compl_false_true _)))
      (Compl.comp (Compl.tensor (compl_false_true _) (Compl.tensor cT (compl_false_true _)))
        (Compl.tensor (compl_false_true _) (Compl.tensor (compl_true_false _) (compl_false_true _)))),
    by rw [sN]; rfl, by rw [tN]; rfl⟩
  · show (runSrc (Cat.plusProgram ws) (.comp (.tensor (Cat.cupPorts ws D) (.tensor (CExpr.identity (S :=
      P.R.signature) (Cat.bentLeafPort ws (M, false))) (Cat.idPorts ws D))) _) 0).map _ = _
    rw [keep_src_comp0, keep_src_tensor0, keep_src_tensor0]
    simp only [keep_all_new, keep_all_false, scD, sM, lS]
    simp [lettersAt]
  · show (runTgt (Cat.plusProgram ws) (.comp (.tensor (Cat.cupPorts ws D) (.tensor (CExpr.identity (S :=
      P.R.signature) (Cat.bentLeafPort ws (M, false))) (Cat.idPorts ws D))) (.comp _ (.tensor (Cat.idPorts ws D)
      (.tensor (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws ((Cat.trF ws (dualPorts D) M), false)))
      (Cat.capPorts ws D))))) 0).map _ = _
    rw [keep_tgt_comp0, keep_tgt_comp0, keep_tgt_tensor0, keep_tgt_tensor0]
    simp only [keep_all_new, keep_all_false, tN, tkD, lT]
    simp [lettersAt]

end Snake

end SymPlGH.Paper.Section14Record

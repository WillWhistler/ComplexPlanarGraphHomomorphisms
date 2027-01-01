module

public import SymPlGH.Paper.Section14RecordPlusRunsSimTransF
public import SymPlGH.Paper.Section14RecordPlusRunsSimNewLetters
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusEntryRailValues
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceOccTrace

/-!
# The bent side of a rotation, simulated by the identity of the ports

At the wire of the dual current `(N, true)` of a bank, the side of a rotation (`PlusCatalogue.sideCore`) is the
transport `F(D, M)` of the current `M` past the ports `D` with its two current legs bent: the cup of `M` beside the
identity of `D`, the transport beside the identities of the two wires, and the cap of `N` beside the identity of `D`
(`PlusCatalogue.bentSide`). Its runs and its occurrences are simulated by those of the identity of the ports
(`bentSide_sim`), the letters of the wires and of the current new: layer by layer, the wires padding the identity of
`D` or the simulation of the transport (`transF_sim`), and the identity layers absorbed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Leaves

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The port of the leaf of a letter. -/
abbrev PlusCatalogue.bentLeafPort (a : Letter) : ℕ × Bool := (Cat.leafAddr ws a, false)

theorem runSrc_identity_leaf {a : Letter} (ha : a ∈ Cat.letters) (o : ℕ) :
    runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) o = lettersAt o 1 false := by
  simp [runSrc, portWordAt_leaf Cat ws a ha]

theorem runTgt_identity_leaf {a : Letter} (ha : a ∈ Cat.letters) (o : ℕ) :
    runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) o = lettersAt o 1 false := by
  simp [runTgt, portWordAt_leaf Cat ws a ha]

theorem runTgt_cup_leaf {a : Letter} (ha : a ∈ Cat.letters) (o : ℕ) :
    runTgt (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) (Cat.bentLeafPort ws a)) o =
      lettersAt o 1 false ++ (lettersAt o 1 true).reverse := by
  simp [runTgt, portWordAt_leaf Cat ws a ha]

theorem runSrc_cap_leaf {a : Letter} (ha : a ∈ Cat.letters) (o : ℕ) :
    runSrc (Cat.plusProgram ws) (CExpr.cap (S := P.R.signature) (Cat.bentLeafPort ws a)) o =
      (lettersAt o 1 true).reverse ++ lettersAt o 1 false := by
  simp [runSrc, portWordAt_leaf Cat ws a ha]

theorem keep_all_new (l : List ((ℕ × ℕ) × Bool)) : l.map (keepP (fun _ => True)) = List.replicate l.length false :=
  keep_map_none (fun _ _ => trivial)

/-- No flattened node of the program occurs at a leaf whose only port is the leaf of a letter. -/
theorem not_occAt_leafPort {d : CExpr P.R.signature} {a : Letter} (ha : a ∈ Cat.letters)
    (hl : leavesFrom d 0 = [(0, d)]) (hp : leafPorts (Cat.plusProgram ws) d = [(0, Cat.bentLeafPort ws a)])
    {X : ℕ} (hX : X < Cat.n0 ws) (β : OccBlock) : ¬ OccAt (Cat.plusProgram ws) d X β := by
  rintro ⟨e, he, -, bp, hbp, -, hk⟩
  rw [hl, List.mem_singleton] at he
  subst he
  rw [hp, List.mem_singleton] at hbp
  subst hbp
  rw [portOccs_leaf (Cat := Cat) ha hX] at hk
  exact List.not_mem_nil hk

variable {Cat ws}

theorem noOcc_identity_leaf {a : Letter} (ha : a ∈ Cat.letters) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws) :
    ∀ q, (GO q ∨ GB q) → ∀ β,
      ¬ OccAt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) (addr q) β :=
  fun q hq β => not_occAt_leafPort Cat ws ha rfl rfl (haddr q hq) β

theorem noOcc_cup_leaf {a : Letter} (ha : a ∈ Cat.letters) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws) :
    ∀ q, (GO q ∨ GB q) → ∀ β,
      ¬ OccAt (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) (Cat.bentLeafPort ws a)) (addr q) β :=
  fun q hq β => not_occAt_leafPort Cat ws ha rfl rfl (haddr q hq) β

theorem noOcc_cap_leaf {a : Letter} (ha : a ∈ Cat.letters) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws) :
    ∀ q, (GO q ∨ GB q) → ∀ β,
      ¬ OccAt (Cat.plusProgram ws) (CExpr.cap (S := P.R.signature) (Cat.bentLeafPort ws a)) (addr q) β :=
  fun q hq β => not_occAt_leafPort Cat ws ha rfl rfl (haddr q hq) β

end Leaves

section Bent

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The bent side of a rotation** at the wire of the dual current `(N, true)`: the transport `F(D, M)` with its two
current legs bent, the cup of `M` before it and the cap of `N` after it. -/
def PlusCatalogue.bentSide (D : List (ℕ × Bool)) (N M : ℕ) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.bentLeafPort ws (N, true))) (.tensor (Cat.idPorts ws D) (.cup (Cat.bentLeafPort ws (M, false)))))
    (.comp (.tensor (.identity (Cat.bentLeafPort ws (N, true)))
        (.tensor (Cat.transF ws D M) (.identity (Cat.bentLeafPort ws (M, true)))))
      (.tensor (.cap (Cat.bentLeafPort ws (N, false))) (.tensor (Cat.idPorts ws D) (.identity (Cat.bentLeafPort ws (M, true))))))

variable {Cat ws}

theorem letters_of_bank (hcl : Cat.BankClosed) {M : ℕ} (hM : Cat.bank M) (b : Bool) : ((M, b) : Letter) ∈ Cat.letters := by
  have h := (hcl [] M hM).2
  cases b
  · exact h
  · exact Cat.letters_dual _ h

/-- **The bent side of a rotation is simulated by the identity of the ports**, for the runs and the occurrences, the
letters of the wires and of the current new: the first letter of its source and the last letter of its target. -/
theorem bentSide_sim {D : List (ℕ × Bool)} (hD : D ≠ []) (hDa : ∀ a ∈ D, a.1 < Cat.n1 ws) (hcl : Cat.BankClosed)
    {M : ℕ} (hM : Cat.bank M) (N : ℕ) (hN : Cat.bank N) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    ∃ (back : ℕ × ℕ → ℕ × ℕ) (New : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock),
      RunSim (Cat.plusProgram ws) (Cat.bentSide ws D N M) (Cat.idPorts ws D) back New (fun _ => False) ∧
      OccSim (Cat.plusProgram ws) (Cat.bentSide ws D N M) (Cat.idPorts ws D) back New (fun _ => False)
        addr GO GB bB bF ∧
      (runSrc (Cat.plusProgram ws) (Cat.bentSide ws D N M) 0).map (keepP New) =
        false :: List.replicate (Cat.portsLen ws D) true ∧
      (runTgt (Cat.plusProgram ws) (Cat.bentSide ws D N M) 0).map (keepP New) =
        List.replicate (Cat.portsLen ws D) true ++ [false] := by
  set W := Cat.plusProgram ws
  have lNt := letters_of_bank hcl hN true
  have lNf := letters_of_bank hcl hN false
  have lMf := letters_of_bank hcl hM false
  have lMt := letters_of_bank hcl hM true
  have hDl : ∀ k ≤ D.length, ((Cat.trF ws (D.drop k) M, false) : Letter) ∈ Cat.letters :=
    fun k _ => letters_of_bank hcl (Cat.bank_trF (ws := ws) hcl _ M hM) false
  obtain ⟨bT, NT, bBT, bFT, rT, oT, pST, pTT, -, -⟩ := transF_sim Cat ws haddr hpos D M hD hDa hDl
  set iNt := CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (N, true))
  set iMt := CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, true))
  set cM := CExpr.cup (S := P.R.signature) (Cat.bentLeafPort ws (M, false))
  set kN := CExpr.cap (S := P.R.signature) (Cat.bentLeafPort ws (N, false))
  set iD := Cat.idPorts ws D
  have sNt : runSrc W iNt 0 = lettersAt 0 1 false := runSrc_identity_leaf Cat ws lNt 0
  have tNt : runTgt W iNt 0 = lettersAt 0 1 false := runTgt_identity_leaf Cat ws lNt 0
  have sMt : runSrc W iMt 0 = lettersAt 0 1 false := runSrc_identity_leaf Cat ws lMt 0
  have tMt : runTgt W iMt 0 = lettersAt 0 1 false := runTgt_identity_leaf Cat ws lMt 0
  have scM : runSrc W cM 0 = [] := rfl
  have tcM : runTgt W cM 0 = lettersAt 0 1 false ++ (lettersAt 0 1 true).reverse := runTgt_cup_leaf Cat ws lMf 0
  have skN : runSrc W kN 0 = (lettersAt 0 1 true).reverse ++ lettersAt 0 1 false := runSrc_cap_leaf Cat ws lNf 0
  have tkN : runTgt W kN 0 = [] := rfl
  -- the three layers
  have r₁ := RunSim.padL iNt (RunSim.padR cM (RunSim.refl (W := W) iD))
  have o₁ := OccSim.padL iNt (OccSim.padR cM (OccSim.refl (W := W) iD addr GO GB) (noOcc_cup_leaf lMf haddr))
    (noOcc_identity_leaf lNt haddr)
  have r₂ := RunSim.padL iNt (RunSim.padR iMt rT)
  have o₂ := OccSim.padL iNt (OccSim.padR iMt oT (noOcc_identity_leaf lMt haddr)) (noOcc_identity_leaf lNt haddr)
  have r₃ := RunSim.padL kN (RunSim.padR iMt (RunSim.refl (W := W) iD))
  have o₃ := OccSim.padL kN (OccSim.padR iMt (OccSim.refl (W := W) iD addr GO GB) (noOcc_identity_leaf lMt haddr))
    (noOcc_cap_leaf lNf haddr)
  -- the patterns at the joins of the layers
  have kS := keep_runSrc_idPorts Cat ws D hD
  have kT := keep_runTgt_idPorts Cat ws D hD
  have p₁₂ : (runTgt W (.tensor iNt (.tensor iD cM)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => True) (newC (leafCount iD) (fun _ => False) (fun _ => True)))) =
      (runSrc W (.tensor iNt (.tensor (Cat.transF ws D M) iMt)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => True) (newC (leafCount (Cat.transF ws D M)) NT (fun _ => True)))) := by
    rw [keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0, keep_all_new, keep_all_new,
      keep_all_new, keep_all_new, kT, pST]
    simp [tNt, sNt, tcM, sMt, lettersAt]
  have p₂₃ : (runTgt W (.tensor iNt (.tensor (Cat.transF ws D M) iMt)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => True) (newC (leafCount (Cat.transF ws D M)) NT (fun _ => True)))) =
      (runSrc W (.tensor kN (.tensor iD iMt)) 0).map
        (keepP (newC (leafCount kN) (fun _ => True) (newC (leafCount iD) (fun _ => False) (fun _ => True)))) := by
    rw [keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0, keep_all_new, keep_all_new,
      keep_all_new, keep_all_new, kS, pTT]
    simp [tNt, skN, tMt, sMt, lettersAt]
  have pI : (runTgt W iD 0).map (keepP (fun _ => False)) = (runSrc W iD 0).map (keepP (fun _ => False)) := by
    rw [kT, kS]
  have hI : ∀ (B : CExpr P.R.signature), (∀ q, GB q → ∀ β, OccAt W iD (addr q) β → ∀ p < (W.word (addr q)).length,
      ∀ (k : ℕ) (a : Bool), (runTgt W iD 0)[k]? = some (blockLetter W (addr q) β p, a) →
        ¬ (fun _ : ℕ × ℕ => False) (blockLetter W (addr q) β p)) := fun _ _ _ _ _ _ _ _ _ _ => id
  -- the absorption of an identity layer
  have habs := RunSim.absorb (W := W) (I := iD) (B := iD) (runSrc_idPorts_eq_tgt Cat ws _ 0 hD)
    (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD) (idPorts_nodup Cat ws _ hD)
    (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have hlift := LiftC.absorb (W := W) (I := iD) (B := iD) (runSrc_idPorts_eq_tgt Cat ws _ 0 hD)
    (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD) (idPorts_nodup Cat ws _ hD)
    (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have oabs := idPorts_absorbOcc Cat ws (addr := addr) (GO := GO) (GB := GB) D hD
  -- the last two layers
  have r₂₃ := RunSim.comp r₂ r₃ p₂₃ pI
  have o₂₃ := OccSim.comp o₂ o₃ hpos p₂₃ pI (hI iD)
  simp only [newC_false_false] at r₂₃ o₂₃
  have r₂₃' := RunSim.trans r₂₃ habs hlift
  have o₂₃' := OccSim.trans o₂₃ oabs habs
  -- all three layers
  have p₁ : (runTgt W (.tensor iNt (.tensor iD cM)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => True) (newC (leafCount iD) (fun _ => False) (fun _ => True)))) =
      (runSrc W (.comp (.tensor iNt (.tensor (Cat.transF ws D M) iMt)) (.tensor kN (.tensor iD iMt))) 0).map
        (keepP (newC (leafCount (CExpr.tensor iNt (.tensor (Cat.transF ws D M) iMt)))
          (newC (leafCount iNt) (fun _ => True) (newC (leafCount (Cat.transF ws D M)) NT (fun _ => True)))
          (newC (leafCount kN) (fun _ => True) (newC (leafCount iD) (fun _ => False) (fun _ => True))))) := by
    rw [keep_src_comp0]; exact p₁₂
  have r₁₂₃ := RunSim.comp r₁ r₂₃' p₁ pI
  have o₁₂₃ := OccSim.comp o₁ o₂₃' hpos p₁ pI (hI iD)
  simp only [newC_false_false] at r₁₂₃ o₁₂₃
  refine ⟨_, _, _, _, RunSim.trans r₁₂₃ habs hlift, OccSim.trans o₁₂₃ oabs habs, ?_, ?_⟩
  · show (runSrc W (.comp (.tensor iNt (.tensor iD cM)) _) 0).map _ = _
    rw [keep_src_comp0, keep_src_tensor0, keep_src_tensor0, keep_all_new, keep_all_new, kS]
    simp [sNt, scM, lettersAt]
  · show (runTgt W (.comp (.tensor iNt (.tensor iD cM)) _) 0).map _ = _
    rw [keep_tgt_comp0, keep_tgt_comp0, keep_tgt_tensor0, keep_tgt_tensor0, keep_all_new, keep_all_new, kT]
    rw [show runTgt W (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, true))) 0 = lettersAt 0 1 false
      from tMt]
    simp [tkN, lettersAt]

end Bent

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsSimTransFPath

/-!
# The bent side of a rotation, with the path of its wire

The wire of the bent side (`PlusCatalogue.bentSide`) runs from the first letter of its source, round the cap of `N`,
back along the current through the transport, round the cup of `M`, to the last letter of its target. With the
letters of the ports new, the bent side is simulated by the identity of one letter: the layers by the wires and the
current, the identity layer absorbed, and the one-letter zigzag `(1 ⊗ ∪) ; (∩ ⊗ 1)` by the identity (`zigzag1_sim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Zigzag

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem letter_leaf_identity {a : Letter} (ha : a ∈ Cat.letters) {y : ℕ × ℕ}
    (h : LetterAt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) 0 y) : y = (0, 0) := by
  have := mem_lts (letterAt_identity Cat ws h)
  rw [portWordAt_leaf Cat ws a ha] at this
  simp only [List.length_singleton] at this
  exact Prod.ext this.1 (by omega)

theorem letter_leaf_cup {a : Letter} (ha : a ∈ Cat.letters) {y : ℕ × ℕ}
    (h : LetterAt (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) (Cat.bentLeafPort ws a)) 0 y) : y = (0, 0) := by
  have := mem_lts (letterAt_cup Cat ws h)
  rw [portWordAt_leaf Cat ws a ha] at this
  simp only [List.length_singleton] at this
  exact Prod.ext this.1 (by omega)

theorem letter_leaf_cap {a : Letter} (ha : a ∈ Cat.letters) {y : ℕ × ℕ}
    (h : LetterAt (Cat.plusProgram ws) (CExpr.cap (S := P.R.signature) (Cat.bentLeafPort ws a)) 0 y) : y = (0, 0) := by
  have := mem_lts (letterAt_cap' Cat ws h)
  rw [portWordAt_leaf Cat ws a ha] at this
  simp only [List.length_singleton] at this
  exact Prod.ext this.1 (by omega)

/-- **The one-letter zigzag** `(1 ⊗ ∪) ; (∩ ⊗ 1)` is simulated by the identity of its first letter. -/
theorem zigzag1_sim {a b c d : Letter} (ha : a ∈ Cat.letters) (hb : b ∈ Cat.letters) (hc : c ∈ Cat.letters)
    (hd : d ∈ Cat.letters) :
    RunSim (Cat.plusProgram ws)
      (.comp (.tensor (.identity (Cat.bentLeafPort ws a)) (.cup (Cat.bentLeafPort ws b)))
        (.tensor (.cap (Cat.bentLeafPort ws c)) (.identity (Cat.bentLeafPort ws d))))
      (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) (fun _ => (0, 0)) (fun _ => False) (fun _ => False) ∧
    LiftC (W := Cat.plusProgram ws)
      (.comp (.tensor (.identity (Cat.bentLeafPort ws a)) (.cup (Cat.bentLeafPort ws b)))
        (.tensor (.cap (Cat.bentLeafPort ws c)) (.identity (Cat.bentLeafPort ws d))))
      (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) (fun _ => (0, 0)) (fun _ => False) (fun _ => False) := by
  have tL : runTgt (Cat.plusProgram ws) (.tensor (.identity (Cat.bentLeafPort ws a))
      (CExpr.cup (S := P.R.signature) (Cat.bentLeafPort ws b))) 0 = [((0, 0), false), ((1, 0), false), ((1, 0), true)] := by
    show runTgt _ (.identity (Cat.bentLeafPort ws a)) 0 ++ runTgt _ (.cup (Cat.bentLeafPort ws b)) (0 + 1) = _
    rw [runTgt_identity_leaf Cat ws ha, runTgt_cup_leaf Cat ws hb]; simp [lettersAt]
  have sR : runSrc (Cat.plusProgram ws) (.tensor (.cap (Cat.bentLeafPort ws c))
      (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws d))) 0 =
      [((0, 0), true), ((0, 0), false), ((1, 0), false)] := by
    show runSrc _ (.cap (Cat.bentLeafPort ws c)) 0 ++ runSrc _ (.identity (Cat.bentLeafPort ws d)) (0 + 1) = _
    rw [runSrc_cap_leaf Cat ws hc, runSrc_identity_leaf Cat ws hd]; simp [lettersAt]
  have z : ∀ (k : ℕ) (x y : ℕ × ℕ) (u v : Bool), [((0, 0), false), ((1, 0), false), ((1, 0), true)][k]? = some (x, u) →
      [((0, 0), true), ((0, 0), false), ((1, 0), false)][k]? = some (y, v) →
      LinkedAt (Cat.plusProgram ws) (.comp (.tensor (.identity (Cat.bentLeafPort ws a)) (.cup (Cat.bentLeafPort ws b)))
        (.tensor (.cap (Cat.bentLeafPort ws c)) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws d)))) 0 x
        (shiftL 2 y) := by
    intro k x y u v hx hy
    rw [← tL] at hx; rw [← sR] at hy
    exact linkedAt_comp_zip0 hx hy
  have l1 := z 0 (0, 0) (0, 0) false true rfl rfl
  have l2 := z 1 (1, 0) (0, 0) false false rfl rfl
  have l3 := z 2 (1, 0) (1, 0) true false rfl rfl
  simp only [shiftL] at l1 l2 l3
  have letters : ∀ x, LetterAt (Cat.plusProgram ws) (.comp (.tensor (.identity (Cat.bentLeafPort ws a))
      (.cup (Cat.bentLeafPort ws b))) (.tensor (.cap (Cat.bentLeafPort ws c))
        (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws d)))) 0 x →
      LinkedAt (Cat.plusProgram ws) (.comp (.tensor (.identity (Cat.bentLeafPort ws a)) (.cup (Cat.bentLeafPort ws b)))
        (.tensor (.cap (Cat.bentLeafPort ws c)) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws d)))) 0 x (0, 0) := by
    intro x hx
    rcases (runLetter_comp0 _ _ _ x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · rcases (runLetter_tensor0 _ _ x).mp hx with ⟨-, hx⟩ | ⟨hl', hx⟩
      · rw [letter_leaf_identity ha hx]; exact Relation.EqvGen.refl _
      · have e := letter_leaf_cup hb hx
        have : x = (1, 0) := by
          obtain ⟨x1, x2⟩ := x; simp only [Prod.mk.injEq] at e; simp only [leafCount] at hl hl'
          simp only [Prod.mk.injEq]; omega
        rw [this]; exact l2.trans' l1.symm'
    · have hx' : RunLetter (Cat.plusProgram ws) (CExpr.tensor (.cap (Cat.bentLeafPort ws c))
          (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws d))) (x.1 - 2, x.2) := by simpa [leafCount] using hx
      rcases (runLetter_tensor0 _ _ _).mp hx' with ⟨hl', hx⟩ | ⟨hl', hx⟩
      · have e := letter_leaf_cap hc hx
        have : x = (2, 0) := by
          obtain ⟨x1, x2⟩ := x; simp only [Prod.mk.injEq] at e; simp only [leafCount] at hl hl'
          simp only [Prod.mk.injEq]; omega
        rw [this]; exact l1.symm'
      · have e := letter_leaf_identity hd hx
        have : x = (3, 0) := by
          have h1 : leafCount (CExpr.cap (S := P.R.signature) (Cat.bentLeafPort ws c)) = 1 := rfl
          obtain ⟨x1, x2⟩ := x; simp only [Prod.mk.injEq] at e; simp only [leafCount] at hl hl'
          simp only [Prod.mk.injEq]; omega
        rw [this]; exact l3.symm'.trans' (l2.trans' l1.symm')
  have hsA : (0, 0) ∈ (runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) 0).map
      Prod.fst := by rw [runSrc_identity_leaf Cat ws ha]; simp [lettersAt]
  obtain ⟨vb0, hvb0, hv0⟩ := List.mem_map.mp hsA
  have hlet : LetterAt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) 0 (0, 0) := by
    have := runSrc_letter (ws := Cat.plusProgram ws) _ 0 vb0 hvb0; rwa [hv0] at this
  have hletE : LetterAt (Cat.plusProgram ws) (.comp (.tensor (.identity (Cat.bentLeafPort ws a))
      (.cup (Cat.bentLeafPort ws b))) (.tensor (.cap (Cat.bentLeafPort ws c))
        (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws d)))) 0 (0, 0) :=
    (runLetter_comp0 _ _ _ _).mpr (.inl ⟨by simp [leafCount], (runLetter_tensor0 _ _ _).mpr (.inl ⟨by simp [leafCount],
      hlet⟩)⟩)
  have noJ : ∀ x y, ¬ JoinsAt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws a)) 0 x y :=
    fun x y ⟨φ, h⟩ => h
  refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => ⟨hlet, id⟩, fun _ _ _ => ⟨.inl hlet, id⟩,
    fun _ _ _ _ => Relation.EqvGen.refl _, ⟨fun _ => (0, 0), fun c d h _ => absurd h (noJ c d),
      fun x hx _ => letters x hx⟩, ?_, ?_⟩,
    ⟨fun _ => (0, 0), fun c d h _ => absurd h (noJ c d), fun x hx _ => letters x hx,
      fun _ _ _ => ⟨.inl hletE, id⟩⟩⟩
  · rw [filt_false, filt_false]
    show (runSrc _ (.identity (Cat.bentLeafPort ws a)) 0 ++ runSrc _ (.cup (Cat.bentLeafPort ws b)) (0 + 1)).map _ = _
    rw [runSrc_identity_leaf Cat ws ha]; simp [lettersAt, runSrc]
  · rw [filt_false, filt_false]
    show (runTgt _ (.cap (Cat.bentLeafPort ws c)) (0 + 2) ++ runTgt _ (.identity (Cat.bentLeafPort ws d)) (0 + 2 + 1)).map _ = _
    rw [runTgt_identity_leaf Cat ws hd, runTgt_identity_leaf Cat ws ha]; simp [lettersAt, runTgt]

end Zigzag

section Bent

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A side of a rotation across the ports `D`, with the paths of its wires**: simulated by the identity of `D`
(`wS` new letters before `D` in its source, `wT` after it in its target), and, with the letters of the ports new
instead, by an expression of identities with `wS` letters in its source and `wT` in its target. -/
def PlusCatalogue.SideSimP (S : CExpr P.R.signature) (D : List (ℕ × Bool)) (wS wT : ℕ) (addr : ℕ → ℕ)
    (GO GB : ℕ → Prop) : Prop :=
  ∃ (back : ℕ × ℕ → ℕ × ℕ) (New : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock) (back' : ℕ × ℕ → ℕ × ℕ)
    (New' : ℕ × ℕ → Prop) (B' : CExpr P.R.signature),
    RunSim (Cat.plusProgram ws) S (Cat.idPorts ws D) back New (fun _ => False) ∧
    OccSim (Cat.plusProgram ws) S (Cat.idPorts ws D) back New (fun _ => False) addr GO GB bB bF ∧
    (runSrc (Cat.plusProgram ws) S 0).map (keepP New) =
      List.replicate wS false ++ List.replicate (Cat.portsLen ws D) true ∧
    (runTgt (Cat.plusProgram ws) S 0).map (keepP New) =
      List.replicate (Cat.portsLen ws D) true ++ List.replicate wT false ∧
    RunSim (Cat.plusProgram ws) S B' back' New' (fun _ => False) ∧ IdLike (Cat.plusProgram ws) B' ∧
    Compl (Cat.plusProgram ws) S New New' ∧ (runSrc (Cat.plusProgram ws) B' 0).length = wS ∧
    (runTgt (Cat.plusProgram ws) B' 0).length = wT

variable {Cat ws}

theorem keep_all_false (l : List ((ℕ × ℕ) × Bool)) :
    l.map (keepP (fun _ => False)) = List.replicate l.length true := keep_map_all (fun _ _ => id)

/-- **The bent side at the dual current of a bank is a side with the path of its wire.** -/
theorem bentSide_simP {D : List (ℕ × Bool)} (hD : D ≠ []) (hDa : ∀ a ∈ D, a.1 < Cat.n1 ws) (hcl : Cat.BankClosed)
    {M : ℕ} (hM : Cat.bank M) {N : ℕ} (hN : Cat.bank N) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    Cat.SideSimP ws (Cat.bentSide ws D N M) D 1 1 addr GO GB := by
  set W := Cat.plusProgram ws
  have lNt := letters_of_bank hcl hN true
  have lNf := letters_of_bank hcl hN false
  have lMf := letters_of_bank hcl hM false
  have lMt := letters_of_bank hcl hM true
  have hDl : ∀ k ≤ D.length, ((Cat.trF ws (D.drop k) M, false) : Letter) ∈ Cat.letters :=
    fun k _ => letters_of_bank hcl (Cat.bank_trF (ws := ws) hcl _ M hM) false
  have hc1 : (portWordAt W (Cat.bentLeafPort ws (M, false))).length = 1 := by
    rw [portWordAt_leaf Cat ws _ lMf]; rfl
  obtain ⟨bT, NT, bBT, bFT, bT', NT', rT, oT, pST, pTT, rT', cT⟩ :=
    transF_simP Cat ws haddr hpos hc1 D M hD hDa hDl
  set iNt := CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (N, true))
  set iMt := CExpr.identity (S := P.R.signature) (Cat.bentLeafPort ws (M, true))
  set cM := CExpr.cup (S := P.R.signature) (Cat.bentLeafPort ws (M, false))
  set kN := CExpr.cap (S := P.R.signature) (Cat.bentLeafPort ws (N, false))
  set iD := Cat.idPorts ws D
  set ic := Cat.idPorts ws [Cat.bentLeafPort ws (M, false)]
  have sNt : runSrc W iNt 0 = lettersAt 0 1 false := runSrc_identity_leaf Cat ws lNt 0
  have tNt : runTgt W iNt 0 = lettersAt 0 1 false := runTgt_identity_leaf Cat ws lNt 0
  have sMt : runSrc W iMt 0 = lettersAt 0 1 false := runSrc_identity_leaf Cat ws lMt 0
  have tMt : runTgt W iMt 0 = lettersAt 0 1 false := runTgt_identity_leaf Cat ws lMt 0
  have scM : runSrc W cM 0 = [] := rfl
  have tcM : runTgt W cM 0 = lettersAt 0 1 false ++ (lettersAt 0 1 true).reverse := runTgt_cup_leaf Cat ws lMf 0
  have skN : runSrc W kN 0 = (lettersAt 0 1 true).reverse ++ lettersAt 0 1 false := runSrc_cap_leaf Cat ws lNf 0
  have tkN : runTgt W kN 0 = [] := rfl
  have tc : runTgt W ic 0 = lettersAt 0 1 false := runTgt_identity_leaf Cat ws lMf 0
  -- the simulation by the identity of the ports
  have r₁ := RunSim.padL iNt (RunSim.padR cM (RunSim.refl (W := W) iD))
  have o₁ := OccSim.padL iNt (OccSim.padR cM (OccSim.refl (W := W) iD addr GO GB) (noOcc_cup_leaf lMf haddr))
    (noOcc_identity_leaf lNt haddr)
  have r₂ := RunSim.padL iNt (RunSim.padR iMt rT)
  have o₂ := OccSim.padL iNt (OccSim.padR iMt oT (noOcc_identity_leaf lMt haddr)) (noOcc_identity_leaf lNt haddr)
  have r₃ := RunSim.padL kN (RunSim.padR iMt (RunSim.refl (W := W) iD))
  have o₃ := OccSim.padL kN (OccSim.padR iMt (OccSim.refl (W := W) iD addr GO GB) (noOcc_identity_leaf lMt haddr))
    (noOcc_cap_leaf lNf haddr)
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
  have habs := RunSim.absorb (W := W) (I := iD) (B := iD) (runSrc_idPorts_eq_tgt Cat ws _ 0 hD)
    (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD) (idPorts_nodup Cat ws _ hD)
    (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have hlift := LiftC.absorb (W := W) (I := iD) (B := iD) (runSrc_idPorts_eq_tgt Cat ws _ 0 hD)
    (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD) (idPorts_nodup Cat ws _ hD)
    (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have oabs := idPorts_absorbOcc Cat ws (addr := addr) (GO := GO) (GB := GB) D hD
  have r₂₃ := RunSim.comp r₂ r₃ p₂₃ pI
  have o₂₃ := OccSim.comp o₂ o₃ hpos p₂₃ pI (fun _ _ _ _ _ _ _ _ _ => id)
  simp only [newC_false_false] at r₂₃ o₂₃
  have r₂₃' := RunSim.trans r₂₃ habs hlift
  have o₂₃' := OccSim.trans o₂₃ oabs habs
  have p₁ : (runTgt W (.tensor iNt (.tensor iD cM)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => True) (newC (leafCount iD) (fun _ => False) (fun _ => True)))) =
      (runSrc W (.comp (.tensor iNt (.tensor (Cat.transF ws D M) iMt)) (.tensor kN (.tensor iD iMt))) 0).map
        (keepP (newC (leafCount (CExpr.tensor iNt (.tensor (Cat.transF ws D M) iMt)))
          (newC (leafCount iNt) (fun _ => True) (newC (leafCount (Cat.transF ws D M)) NT (fun _ => True)))
          (newC (leafCount kN) (fun _ => True) (newC (leafCount iD) (fun _ => False) (fun _ => True))))) := by
    rw [keep_src_comp0]; exact p₁₂
  have r₁₂₃ := RunSim.comp r₁ r₂₃' p₁ pI
  have o₁₂₃ := OccSim.comp o₁ o₂₃' hpos p₁ pI (fun _ _ _ _ _ _ _ _ _ => id)
  simp only [newC_false_false] at r₁₂₃ o₁₂₃
  -- the path of the wire
  have q₁ := RunSim.tensor (RunSim.refl (W := W) iNt) (RunSim.padL iD (RunSim.refl (W := W) cM))
  have q₂ := RunSim.tensor (RunSim.refl (W := W) iNt) (RunSim.tensor rT' (RunSim.refl (W := W) iMt))
  have q₃ := RunSim.tensor (RunSim.refl (W := W) kN) (RunSim.padL iD (RunSim.refl (W := W) iMt))
  have kTc : (runTgt W (Cat.transF ws D M) 0).map (keepP NT') =
      true :: List.replicate (Cat.portsLen ws D) false := by
    rw [keep_compl cT (fun vb hvb => runTgt_letter (ws := W) _ 0 vb hvb),
      show (runTgt W (Cat.transF ws D M) 0).map (fun vb => !keepP NT vb) =
        ((runTgt W (Cat.transF ws D M) 0).map (keepP NT)).map (fun x => !x) by
        simp [List.map_map, Function.comp_def], pTT]
    simp
  have kSc : (runSrc W (Cat.transF ws D M) 0).map (keepP NT') =
      List.replicate (Cat.portsLen ws D) false ++ [true] := by
    rw [keep_compl cT (fun vb hvb => runSrc_letter (ws := W) _ 0 vb hvb),
      show (runSrc W (Cat.transF ws D M) 0).map (fun vb => !keepP NT vb) =
        ((runSrc W (Cat.transF ws D M) 0).map (keepP NT)).map (fun x => !x) by
        simp [List.map_map, Function.comp_def], pST]
    simp
  have lS := length_runSrc_idPorts Cat ws D 0 hD
  have q₂₃p : (runTgt W (.tensor iNt (.tensor (Cat.transF ws D M) iMt)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => False) (newC (leafCount (Cat.transF ws D M)) NT' (fun _ => False)))) =
      (runSrc W (.tensor kN (.tensor iD iMt)) 0).map
        (keepP (newC (leafCount kN) (fun _ => False) (newC (leafCount iD) (fun _ => True) (fun _ => False)))) := by
    rw [keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0, keep_all_new, keep_all_false,
      keep_all_false, keep_all_false, keep_all_false, kTc, lS]
    simp [tNt, skN, tMt, sMt, lettersAt]
  have q₂₃pB : (runTgt W (.tensor iNt (.tensor ic iMt)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => False) (newC (leafCount ic) (fun _ => False) (fun _ => False)))) =
      (runSrc W (.tensor kN iMt) 0).map (keepP (newC (leafCount kN) (fun _ => False) (fun _ => False))) := by
    simp only [newC_false_false]
    rw [keep_all_false, keep_all_false]
    congr 1
    show (runTgt W iNt 0 ++ runTgt W (.tensor ic iMt) (0 + _)).length =
      (runSrc W kN 0 ++ runSrc W iMt (0 + _)).length
    rw [runTgt_zero_add, runSrc_zero_add]
    show (runTgt W iNt 0 ++ (runTgt W ic 0 ++ runTgt W iMt (0 + _)).map _).length = _
    rw [runTgt_zero_add]
    simp [tNt, tc, tMt, skN, sMt, lettersAt]
  have q₂₃ := RunSim.comp q₂ q₃ q₂₃p q₂₃pB
  simp only [newC_false_false] at q₂₃
  have hIc : IdLike W (.tensor iNt (.tensor ic iMt)) :=
    IdLike.tensor (idLike_idPorts (Cat := Cat) (ws := ws) [Cat.bentLeafPort ws (N, true)])
      (IdLike.tensor (idLike_idPorts (Cat := Cat) (ws := ws) [Cat.bentLeafPort ws (M, false)])
        (idLike_idPorts (Cat := Cat) (ws := ws) [Cat.bentLeafPort ws (M, true)]))
  obtain ⟨qa, qal⟩ := RunSim.absorbId hIc (B := .tensor kN iMt) (by
    show (runTgt W iNt 0 ++ runTgt W (.tensor ic iMt) (0 + _)).length =
      (runSrc W kN 0 ++ runSrc W iMt (0 + _)).length
    rw [runTgt_zero_add, runSrc_zero_add]
    show (runTgt W iNt 0 ++ (runTgt W ic 0 ++ runTgt W iMt (0 + _)).map _).length = _
    rw [runTgt_zero_add]
    simp [tNt, tc, tMt, skN, sMt, lettersAt])
  have q₂₃' := RunSim.trans q₂₃ qa qal
  have q₁p : (runTgt W (.tensor iNt (.tensor iD cM)) 0).map
        (keepP (newC (leafCount iNt) (fun _ => False) (newC (leafCount iD) (fun _ => True) (fun _ => False)))) =
      (runSrc W (.comp (.tensor iNt (.tensor (Cat.transF ws D M) iMt)) (.tensor kN (.tensor iD iMt))) 0).map
        (keepP (newC (leafCount (CExpr.tensor iNt (.tensor (Cat.transF ws D M) iMt)))
          (newC (leafCount iNt) (fun _ => False) (newC (leafCount (Cat.transF ws D M)) NT' (fun _ => False)))
          (newC (leafCount kN) (fun _ => False) (newC (leafCount iD) (fun _ => True) (fun _ => False))))) := by
    rw [keep_src_comp0, keep_tgt_tensor0, keep_tgt_tensor0, keep_src_tensor0, keep_src_tensor0, keep_all_new,
      keep_all_false, keep_all_false, keep_all_false, keep_all_false, kSc,
      show (runTgt W iD 0).length = Cat.portsLen ws D by rw [← runSrc_idPorts_eq_tgt Cat ws D 0 hD]; exact lS]
    simp [tNt, sNt, tcM, sMt, lettersAt]
  have q₁pB : (runTgt W (.tensor iNt cM) 0).map
        (keepP (newC (leafCount iNt) (fun _ => False) (fun _ => False))) =
      (runSrc W (.tensor kN iMt) 0).map (keepP (fun _ => False)) := by
    simp only [newC_false_false]
    rw [keep_all_false, keep_all_false]
    congr 1
    show (runTgt W iNt 0 ++ runTgt W cM (0 + _)).length = (runSrc W kN 0 ++ runSrc W iMt (0 + _)).length
    rw [runTgt_zero_add, runSrc_zero_add]
    simp [tNt, tcM, skN, sMt, lettersAt]
  have q₁₂₃ := RunSim.comp q₁ q₂₃' q₁p q₁pB
  simp only [newC_false_false] at q₁₂₃
  obtain ⟨zz, zzl⟩ := zigzag1_sim (Cat := Cat) (ws := ws) lNt lMf lNf lMt
  refine ⟨_, _, _, _, _, _, iNt, RunSim.trans r₁₂₃ habs hlift, OccSim.trans o₁₂₃ oabs habs, ?_, ?_,
    RunSim.trans q₁₂₃ zz zzl, idLike_idPorts (Cat := Cat) (ws := ws) [Cat.bentLeafPort ws (N, true)],
    Compl.comp (Compl.tensor (compl_true_false _) (Compl.tensor (compl_false_true _) (compl_true_false _)))
      (Compl.comp (Compl.tensor (compl_true_false _) (Compl.tensor cT (compl_true_false _)))
        (Compl.tensor (compl_true_false _) (Compl.tensor (compl_false_true _) (compl_true_false _)))),
    by rw [sNt]; rfl, by rw [tNt]; rfl⟩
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

module

public import SymPlGH.Paper.Section14RecordPlusRunsSimTransPath

/-!
# The transport past a list of ports, with the path of its current

The transport `F(D, M)` of a current past a list of ports is simulated by the identity of the ports, the letters of the
current new (`transF_sim`); and, with the letters of the ports new instead, by the identity of one letter, the current
running from the last letter of the source to the first letter of the target (`transF_simP`). The two sets of new
letters are complementary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Fold

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem compl_cross (A : CExpr P.R.signature) (m : ℕ) :
    Compl (Cat.plusProgram ws) A (crossNew m) (fun x => ¬ crossNew m x) := fun _ _ => not_not.symm

/-- **The transport of a current past a nonempty list of ports**, simulated by the identity of the ports (the letters
of the current new) and by the identity of one letter (the letters of the ports new). -/
theorem transF_simP {addr : ℕ → ℕ} {GO GB : ℕ → Prop} (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) {c : ℕ × Bool}
    (hc1 : (portWordAt (Cat.plusProgram ws) c).length = 1) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), D ≠ [] → (∀ a ∈ D, a.1 < Cat.n1 ws) →
    (∀ k ≤ D.length, ((Cat.trF ws (D.drop k) M, false) : Letter) ∈ Cat.letters) →
    ∃ (back : ℕ × ℕ → ℕ × ℕ) (New : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock)
      (back' : ℕ × ℕ → ℕ × ℕ) (New' : ℕ × ℕ → Prop),
      RunSim (Cat.plusProgram ws) (Cat.transF ws D M) (Cat.idPorts ws D) back New (fun _ => False) ∧
      OccSim (Cat.plusProgram ws) (Cat.transF ws D M) (Cat.idPorts ws D) back New (fun _ => False) addr GO GB bB bF ∧
      (runSrc (Cat.plusProgram ws) (Cat.transF ws D M) 0).map (keepP New) =
        List.replicate (Cat.portsLen ws D) true ++ [false] ∧
      (runTgt (Cat.plusProgram ws) (Cat.transF ws D M) 0).map (keepP New) =
        false :: List.replicate (Cat.portsLen ws D) true ∧
      RunSim (Cat.plusProgram ws) (Cat.transF ws D M) (Cat.idPorts ws [c]) back' New' (fun _ => False) ∧
      Compl (Cat.plusProgram ws) (Cat.transF ws D M) New New'
  | [], _, h, _, _ => absurd rfl h
  | [a], M, _, hp, hl => by
    have hM := hl 1 (by simp)
    have hN := hl 0 (by simp)
    simp only [List.drop_succ_cons, List.drop_nil, List.drop_zero, PlusCatalogue.trF] at hM hN
    obtain ⟨h1, h3, h4⟩ := transB_runSim Cat ws (hp a (by simp)) hM hN
    obtain ⟨-, h2, -, -⟩ := transB_sim Cat ws (hp a (by simp)) hM hN haddr
    have e : Cat.portsLen ws [a] = (portWordAt (Cat.plusProgram ws) a).length := by
      simp [PlusCatalogue.portsLen]
    obtain ⟨q, b⟩ := a
    have hs := crossTrans_lens (Cat := Cat) (ws := ws) (hp (q, b) (by simp)) b hM true
    have ht := crossTrans_lens (Cat := Cat) (ws := ws) (hp (q, b) (by simp)) b hN false
    have hc := crossTrans_cont (Cat := Cat) (ws := ws) (hp (q, b) (by simp)) b hM
    have hpath := RunSim.crossPath (S := P.R.signature) (l := Cat.transLabel)
      (s := (Cat.transAddr ws q b (M, false) true, false))
      (t := (Cat.transAddr ws q b (Cat.trW (portWordAt (Cat.plusProgram ws) (q, b)) M, false) false, false))
      (a := (q, b)) (z := P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) (q, b)) M, false)) rfl hs ht hc hc1
    exact ⟨_, _, _, _, _, _, h1, h2, by rw [e]; exact h3, by rw [e]; exact h4, hpath, compl_cross Cat ws _ _⟩
  | a :: b :: L, M, _, hp, hl => by
    obtain ⟨bk, NL, bBL, bFL, bk', NL', hL, oL, pS, pT, hL', cL⟩ := transF_simP haddr hpos hc1 (b :: L) M
      (List.cons_ne_nil _ _) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun k hk => by simpa using hl (k + 1) (by simp only [List.length_cons] at hk ⊢; omega))
    have hR := hl 1 (by simp)
    have hN := hl 0 (by simp)
    simp only [List.drop_succ_cons, List.drop_zero] at hR hN
    obtain ⟨hc, cS, cT⟩ := transB_runSim Cat ws (hp a List.mem_cons_self) (M := Cat.trF ws (b :: L) M) hR hN
    obtain ⟨-, oc, cTl, cSl⟩ := transB_sim Cat ws (hp a List.mem_cons_self) (M := Cat.trF ws (b :: L) M) hR hN
      haddr
    have lT : (tgtN (Cat.plusProgram ws) (Cat.transF ws (b :: L) M) NL).length =
        (tgtN (Cat.plusProgram ws) (Cat.idPorts ws (b :: L)) (fun _ => False)).length := hL.tgtN_length
    have lS : (srcN (Cat.plusProgram ws) (Cat.transF ws (b :: L) M) NL).length =
        (srcN (Cat.plusProgram ws) (Cat.idPorts ws (b :: L)) (fun _ => False)).length := hL.srcN_length
    have h₁ := RunSim.tensor (RunSim.refl (W := Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a)) hL
    have h₂ := RunSim.tensor hc (RunSim.refl (W := Cat.plusProgram ws) (Cat.idPorts ws (b :: L)))
    have o₁ := OccSim.tensor (OccSim.refl (W := Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a)
      addr GO GB) oL hpos rfl rfl
    have o₂ := OccSim.tensor oc (OccSim.refl (W := Cat.plusProgram ws) (Cat.idPorts ws (b :: L)) addr GO GB)
      hpos cTl cSl
    have hne : (b :: L) ≠ [] := List.cons_ne_nil _ _
    have hA := keep_tgt_tensor0 (W := Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a)
      (Cat.transF ws (b :: L) M) (fun _ => False) NL
    have hA' := keep_src_tensor0 (W := Cat.plusProgram ws) (Cat.transB ws a (Cat.trF ws (b :: L) M))
      (Cat.idPorts ws (b :: L)) (crossNew (portWordAt (Cat.plusProgram ws) a).length) (fun _ => False)
    rw [pT, keep_map_all (l := runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a) 0)
      (N := fun _ => False) (fun _ _ => id)] at hA
    rw [cS, keep_runSrc_idPorts Cat ws (b :: L) hne] at hA'
    have hPat := hA.trans (Eq.trans (by simp [runTgt, lettersAt]) hA'.symm)
    have hPatB : (runTgt (Cat.plusProgram ws) (Cat.idPorts ws (a :: b :: L)) 0).map
          (keepP (newC (leafCount (CExpr.identity (S := P.R.signature) a)) (fun _ => False) (fun _ => False))) =
        (runSrc (Cat.plusProgram ws) (Cat.idPorts ws (a :: b :: L)) 0).map
          (keepP (newC (leafCount (CExpr.identity (S := P.R.signature) a)) (fun _ => False) (fun _ => False))) := by
      rw [runSrc_idPorts_eq_tgt Cat ws (a :: b :: L) 0 (List.cons_ne_nil _ _)]
    have hcomp := RunSim.comp h₁ h₂ hPat hPatB
    have ocomp := OccSim.comp o₁ o₂ hpos hPat hPatB (fun _ _ _ _ _ _ _ _ _ => by rw [newC_false_false]; exact id)
    simp only [newC_false_false] at hcomp ocomp
    have hI := List.cons_ne_nil a (b :: L)
    have habs := RunSim.absorb (W := Cat.plusProgram ws) (I := Cat.idPorts ws (a :: b :: L))
      (B := Cat.idPorts ws (a :: b :: L)) (runSrc_idPorts_eq_tgt Cat ws _ 0 hI) (idPorts_noJoins Cat ws _)
      (idPorts_letter Cat ws _ hI) (idPorts_nodup Cat ws _ hI) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hI])
    have hlift := LiftC.absorb (W := Cat.plusProgram ws) (I := Cat.idPorts ws (a :: b :: L))
      (B := Cat.idPorts ws (a :: b :: L)) (runSrc_idPorts_eq_tgt Cat ws _ 0 hI) (idPorts_noJoins Cat ws _)
      (idPorts_letter Cat ws _ hI) (idPorts_nodup Cat ws _ hI) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hI])
    have oabs := idPorts_absorbOcc Cat ws (addr := addr) (GO := GO) (GB := GB) (a :: b :: L) hI
    -- the path of the current
    obtain ⟨q, bq⟩ := a
    have hs := crossTrans_lens (Cat := Cat) (ws := ws) (hp _ List.mem_cons_self) bq hR true
    have ht := crossTrans_lens (Cat := Cat) (ws := ws) (hp _ List.mem_cons_self) bq hN false
    have hc' := crossTrans_cont (Cat := Cat) (ws := ws) (hp _ List.mem_cons_self) bq hR
    have cP := RunSim.crossPath (S := P.R.signature) (l := Cat.transLabel)
      (s := (Cat.transAddr ws q bq (Cat.trF ws (b :: L) M, false) true, false))
      (t := (Cat.transAddr ws q bq (Cat.trW (portWordAt (Cat.plusProgram ws) (q, bq)) (Cat.trF ws (b :: L) M), false)
        false, false))
      (a := (q, bq)) (z := P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) (q, bq)) (Cat.trF ws (b :: L) M), false))
      rfl hs ht hc' hc1
    have p₁ := RunSim.padL (CExpr.identity (S := P.R.signature) (q, bq)) hL'
    have p₂ := RunSim.padR (Cat.idPorts ws (b :: L)) cP
    have kT : (runTgt (Cat.plusProgram ws) (Cat.transF ws (b :: L) M) 0).map (keepP NL') =
        true :: List.replicate (Cat.portsLen ws (b :: L)) false := by
      rw [keep_compl cL (fun vb hvb => runTgt_letter (ws := Cat.plusProgram ws) _ 0 vb hvb),
        show (runTgt (Cat.plusProgram ws) (Cat.transF ws (b :: L) M) 0).map (fun vb => !keepP NL vb) =
          ((runTgt (Cat.plusProgram ws) (Cat.transF ws (b :: L) M) 0).map (keepP NL)).map (fun x => !x) by
          simp [List.map_map, Function.comp_def], pT]
      simp
    have kS : (runSrc (Cat.plusProgram ws) (Cat.transB ws (q, bq) (Cat.trF ws (b :: L) M)) 0).map
        (keepP (fun x => ¬ crossNew (portWordAt (Cat.plusProgram ws) (q, bq)).length x)) =
        List.replicate (portWordAt (Cat.plusProgram ws) (q, bq)).length false ++ [true] := by
      rw [keep_compl (compl_cross Cat ws _ _) (fun vb hvb => runSrc_letter (ws := Cat.plusProgram ws) _ 0 vb hvb),
        show (runSrc (Cat.plusProgram ws) (Cat.transB ws (q, bq) (Cat.trF ws (b :: L) M)) 0).map
            (fun vb => !keepP (crossNew (portWordAt (Cat.plusProgram ws) (q, bq)).length) vb) =
          ((runSrc (Cat.plusProgram ws) (Cat.transB ws (q, bq) (Cat.trF ws (b :: L) M)) 0).map
            (keepP (crossNew (portWordAt (Cat.plusProgram ws) (q, bq)).length))).map (fun x => !x) by
          simp [List.map_map, Function.comp_def], cS]
      simp
    have pp : (runTgt (Cat.plusProgram ws) (.tensor (CExpr.identity (S := P.R.signature) (q, bq))
          (Cat.transF ws (b :: L) M)) 0).map
          (keepP (newC (leafCount (CExpr.identity (S := P.R.signature) (q, bq))) (fun _ => True) NL')) =
        (runSrc (Cat.plusProgram ws) (.tensor (Cat.transB ws (q, bq) (Cat.trF ws (b :: L) M))
          (Cat.idPorts ws (b :: L))) 0).map
          (keepP (newC (leafCount (Cat.transB ws (q, bq) (Cat.trF ws (b :: L) M)))
            (fun x => ¬ crossNew (portWordAt (Cat.plusProgram ws) (q, bq)).length x) (fun _ => True))) := by
      rw [keep_tgt_tensor0, keep_src_tensor0, keep_all_new, keep_all_new, kT, kS]
      simp [runTgt, lettersAt, length_runSrc_idPorts Cat ws _ 0 hne]
    have ppB : (runTgt (Cat.plusProgram ws) (Cat.idPorts ws [c]) 0).map (keepP (fun _ => False)) =
        (runSrc (Cat.plusProgram ws) (Cat.idPorts ws [c]) 0).map (keepP (fun _ => False)) := by
      rw [(idLike_idPorts (Cat := Cat) (ws := ws) [c]).src_eq]
    have pcomp := RunSim.comp p₁ p₂ pp ppB
    simp only [newC_false_false] at pcomp
    obtain ⟨pabs, plift⟩ := RunSim.absorbId (idLike_idPorts (Cat := Cat) (ws := ws) [c])
      (B := Cat.idPorts ws [c]) (by rw [(idLike_idPorts (Cat := Cat) (ws := ws) [c]).src_eq])
    refine ⟨_, _, _, _, _, _, RunSim.trans hcomp habs hlift, OccSim.trans ocomp oabs habs, ?_, ?_,
      RunSim.trans pcomp pabs plift,
      Compl.comp (Compl.tensor (compl_false_true _) cL) (Compl.tensor (compl_cross Cat ws _ _) (compl_false_true _))⟩
    · show (runSrc (Cat.plusProgram ws) (.comp _ _) 0).map _ = _
      rw [keep_src_comp0, keep_src_tensor0, pS, portsLen_cons Cat ws (q, bq) (b :: L)]
      rw [show runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (q, bq)) 0 =
        lettersAt 0 (portWordAt (Cat.plusProgram ws) (q, bq)).length false from rfl, keep_lettersAt_false,
        List.replicate_add, List.append_assoc]
    · show (runTgt (Cat.plusProgram ws) (.comp _ _) 0).map _ = _
      rw [keep_tgt_comp0, keep_tgt_tensor0, cT, keep_runTgt_idPorts Cat ws (b :: L) hne,
        portsLen_cons Cat ws (q, bq) (b :: L), List.replicate_add]
      rfl

end Fold

end SymPlGH.Paper.Section14Record

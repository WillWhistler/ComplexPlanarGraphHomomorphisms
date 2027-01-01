module

public import SymPlGH.Paper.Section14RecordPlusRunsSimTransportCup
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Paper.Section14RecordPlusRunsSimRotate
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelNodes

/-!
# The transport of a current past a list of ports, simulated by the identity of the ports

The transport `F(D, M)` of a current `M` past a list of ports `D` (`PlusCatalogue.transF`, Lemma 14.39,
`A rotation, and the stored forms`) crosses the current over the ports one after the other, the last port first. Its
runs are simulated by those of the identity of the ports (`transF_runSim`): each crossing is simulated by the
identity of its port (`crossTrans_sim`), the letters of the current new, and the identities between the crossings are
absorbed. The letters of the current are the last letter of the source and the first letter of the target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Lists

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem keep_lettersAt_false (o m : ℕ) (b : Bool) :
    (lettersAt o m b).map (keepP (fun _ => False)) = List.replicate m true := by
  rw [List.eq_replicate_iff]; simp [lettersAt, keepP]

theorem newC_false_false (L : ℕ) : newC L (fun _ : ℕ × ℕ => False) (fun _ => False) = fun _ => False := by
  funext x; unfold newC; split <;> rfl

end Lists

section Ports

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The number of letters of a list of ports of the expansion. -/
def PlusCatalogue.portsLen (D : List (ℕ × Bool)) : ℕ :=
  (D.map fun a => (portWordAt (Cat.plusProgram ws) a).length).sum

theorem runSrc_idPorts_cons (a : ℕ × Bool) (L : List (ℕ × Bool)) (hL : L ≠ []) (o : ℕ) :
    runSrc (Cat.plusProgram ws) (Cat.idPorts ws (a :: L)) o =
      lettersAt o (portWordAt (Cat.plusProgram ws) a).length false ++
        runSrc (Cat.plusProgram ws) (Cat.idPorts ws L) (o + 1) := by
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  rfl

theorem runTgt_idPorts_cons (a : ℕ × Bool) (L : List (ℕ × Bool)) (hL : L ≠ []) (o : ℕ) :
    runTgt (Cat.plusProgram ws) (Cat.idPorts ws (a :: L)) o =
      lettersAt o (portWordAt (Cat.plusProgram ws) a).length false ++
        runTgt (Cat.plusProgram ws) (Cat.idPorts ws L) (o + 1) := by
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  rfl

/-- **The source of the identity of a nonempty list of ports** is its target. -/
theorem runSrc_idPorts_eq_tgt : ∀ (D : List (ℕ × Bool)) (o : ℕ), D ≠ [] →
    runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) o = runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) o
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: L, o, _ => by
    rw [runSrc_idPorts_cons Cat ws a (b :: L) (List.cons_ne_nil _ _),
      runTgt_idPorts_cons Cat ws a (b :: L) (List.cons_ne_nil _ _),
      runSrc_idPorts_eq_tgt (b :: L) (o + 1) (List.cons_ne_nil _ _)]

/-- The letters of the identity of a nonempty list of ports number the letters of its ports. -/
theorem length_runSrc_idPorts : ∀ (D : List (ℕ × Bool)) (o : ℕ), D ≠ [] →
    (runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) o).length = Cat.portsLen ws D
  | [], _, h => absurd rfl h
  | [a], o, _ => by simp [PlusCatalogue.idPorts, runSrc, lettersAt, PlusCatalogue.portsLen]
  | a :: b :: L, o, _ => by
    rw [runSrc_idPorts_cons Cat ws a (b :: L) (List.cons_ne_nil _ _), List.length_append,
      length_runSrc_idPorts (b :: L) (o + 1) (List.cons_ne_nil _ _)]
    simp [lettersAt, PlusCatalogue.portsLen]

theorem keep_runSrc_idPorts (D : List (ℕ × Bool)) (hD : D ≠ []) :
    (runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) 0).map (keepP (fun _ => False)) =
      List.replicate (Cat.portsLen ws D) true := by
  rw [keep_map_all (fun _ _ => id), length_runSrc_idPorts Cat ws D 0 hD]

theorem keep_runTgt_idPorts (D : List (ℕ × Bool)) (hD : D ≠ []) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0).map (keepP (fun _ => False)) =
      List.replicate (Cat.portsLen ws D) true := by
  rw [← runSrc_idPorts_eq_tgt Cat ws D 0 hD]; exact keep_runSrc_idPorts Cat ws D hD

end Ports

section Cross

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {l : ℕ} {s t a : ℕ × Bool} {z : Fin n} {m : ℕ}

theorem keep_src_crossRead (hs : (portWordAt W s).length = m + 1) :
    (runSrc W (crossRead (S := S) l s t a z) 0).map (keepP (crossNew m)) = List.replicate m true ++ [false] := by
  simp only [crossRead, runSrc, hs, lettersAt, List.range_succ, List.map_append, List.map_singleton, List.map_map]
  congr 1
  · rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    simp only [List.mem_map, List.mem_range, Function.comp] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    simp only [keepP, crossNew, Prod.mk.injEq, true_and]
    simp; omega
  · simp [keepP, crossNew]

theorem keep_tgt_crossRead (hm : (portWordAt W a).length = m) :
    (runTgt W (crossRead (S := S) l s t a z) 0).map (keepP (crossNew m)) = false :: List.replicate m true := by
  simp only [crossRead, runTgt, leafCount, hm, lettersAt]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_map]
  refine congrArg₂ _ (by simp [keepP, crossNew]) ?_
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  simp only [List.mem_map, List.mem_range, Function.comp] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  simp [keepP, crossNew]

end Cross

section Comp

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem keep_tgt_comp0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    (runTgt W (.comp f g) 0).map (keepP (newC (leafCount f) N₁ N₂)) = (runTgt W g 0).map (keepP N₂) := by
  show (runTgt W g (0 + leafCount f)).map _ = _
  rw [runTgt_zero_add, List.map_map]
  apply List.map_congr_left; intro vb _
  simp only [Function.comp, keepP, shiftLB]
  exact congrArg (fun b => !b) (decide_eq_decide.mpr (newC_shift _ _ _ _))

end Comp

section Ident

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The identity of a list of ports has no joins.** -/
theorem idPorts_noJoins : ∀ (D : List (ℕ × Bool)) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool),
    ¬ RunJoins (Cat.plusProgram ws) (Cat.idPorts ws D) o x y φ
  | [], _, _, _, _ => fun h => h
  | [_], _, _, _, _ => fun h => h
  | a :: b :: L, o, x, y, φ => by
    rintro (h | h)
    · exact h
    · exact idPorts_noJoins (b :: L) _ x y φ h

theorem leafCount_idPorts_cons (a : ℕ × Bool) (L : List (ℕ × Bool)) (hL : L ≠ []) :
    leafCount (S := P.R.signature) (Cat.idPorts ws (a :: L)) = 1 + leafCount (Cat.idPorts ws L) := by
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  rfl

theorem idPorts_letter : ∀ (D : List (ℕ × Bool)), D ≠ [] → ∀ x,
    LetterAt (Cat.plusProgram ws) (Cat.idPorts ws D) 0 x →
      x ∈ (runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0).map Prod.fst
  | [], h, _, _ => absurd rfl h
  | [a], _, x, hx => by
    obtain ⟨e, he, -, h2⟩ := hx
    simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
    subst he
    simp only [runSrc, runTgt] at h2 ⊢
    rcases h2 with h | h <;> exact h
  | a :: b :: L, _, x, hx => by
    rw [← runLetter_eq] at hx
    have e := runLetter_tensor0 (W := Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a)
      (Cat.idPorts ws (b :: L)) x
    have ht : runTgt (Cat.plusProgram ws) (Cat.idPorts ws (a :: b :: L)) 0 =
        runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a) 0 ++
          (runTgt (Cat.plusProgram ws) (Cat.idPorts ws (b :: L)) 0).map (shiftLB 1) := by
      show runTgt _ _ 0 ++ runTgt _ _ (0 + 1) = _
      rw [runTgt_zero_add]
    rw [ht, List.map_append, List.mem_append]
    rcases e.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      obtain ⟨e', he', -, h2'⟩ := h2
      simp only [leavesFrom, List.mem_singleton] at he'
      subst he'
      simp only [runSrc, runTgt] at h2' ⊢
      rcases h2' with h | h <;> exact h
    · right
      rw [runLetter_eq] at h2
      have := idPorts_letter (b :: L) (List.cons_ne_nil _ _) _ h2
      have h1' : 1 ≤ x.1 := h1
      rw [List.map_map]
      obtain ⟨vb, hvb, hv⟩ := List.mem_map.mp this
      refine List.mem_map.mpr ⟨vb, hvb, ?_⟩
      simp only [Function.comp, shiftLB, shiftL, hv]
      ext
      · show x.1 - 1 + 1 = x.1; omega
      · rfl

theorem idPorts_nodup : ∀ (D : List (ℕ × Bool)), D ≠ [] →
    ((runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0).map Prod.fst).Nodup
  | [], h => absurd rfl h
  | [a], _ => by
    simp only [PlusCatalogue.idPorts, runTgt, lettersAt, List.map_map]
    exact List.Nodup.map (fun i j h => by simpa using h) List.nodup_range
  | a :: b :: L, _ => by
    have ht : runTgt (Cat.plusProgram ws) (Cat.idPorts ws (a :: b :: L)) 0 =
        runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a) 0 ++
          (runTgt (Cat.plusProgram ws) (Cat.idPorts ws (b :: L)) 0).map (shiftLB 1) := by
      show runTgt _ _ 0 ++ runTgt _ _ (0 + 1) = _
      rw [runTgt_zero_add]
    rw [ht, List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simp only [runTgt, lettersAt, List.map_map]
      exact List.Nodup.map (fun i j h => by simpa using h) List.nodup_range
    · have h := idPorts_nodup (b :: L) (List.cons_ne_nil _ _)
      have e : ((runTgt (Cat.plusProgram ws) (Cat.idPorts ws (b :: L)) 0).map (shiftLB 1)).map Prod.fst =
          ((runTgt (Cat.plusProgram ws) (Cat.idPorts ws (b :: L)) 0).map Prod.fst).map (shiftL 1) := by
        simp [List.map_map, Function.comp_def, shiftLB]
      rw [e]
      exact h.map fun x y hxy => by
        simp only [shiftL, Prod.mk.injEq] at hxy
        exact Prod.ext (by omega) hxy.2
    · intro x hx y hy hxy
      subst hxy
      simp only [runTgt, lettersAt, List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
      obtain ⟨i, -, rfl⟩ := hx
      rw [List.map_map] at hy
      obtain ⟨vb, -, hv⟩ := List.mem_map.mp hy
      simp only [Function.comp, shiftLB, shiftL] at hv
      have := congrArg Prod.fst hv
      simp at this

end Ident

/-! ## The occurrences -/

section Occ

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}

/-- **Two layers of the identity of a nonempty list of ports are absorbed**, for the occurrences. -/
theorem idPorts_absorbOcc (D : List (ℕ × Bool)) (hD : D ≠ []) :
    OccSim (Cat.plusProgram ws) (.comp (Cat.idPorts ws D) (Cat.idPorts ws D)) (Cat.idPorts ws D)
      (absorbBack (Cat.idPorts ws D) (Cat.idPorts ws D) (Cat.plusProgram ws)) (fun _ => False) (fun _ => False)
      addr GO GB (absorbB (Cat.idPorts ws D) (fun _ => id)) (fun _ => shiftB (leafCount (Cat.idPorts ws D))) := by
  have hst := runSrc_idPorts_eq_tgt Cat ws D 0 hD
  refine OccSim.absorb (idPorts_nodup Cat ws D hD) (by rw [hst]) (fun _ => id) (fun q _ β hβ => ⟨hβ, fun p hp => ?_⟩)
    (fun q _ _ β ks hβ hks => ⟨β, hβ, fun p hp => ?_⟩)
  · have hx : OccLetter (Cat.plusProgram ws) (Cat.idPorts ws D) (addr q) p
        (blockLetter (Cat.plusProgram ws) (addr q) β p) := (occLetter_iff _ _ _ p _).mpr ⟨hp, β, hβ, rfl⟩
    have hl := idPorts_letter Cat ws D hD _
      (runLetter_of_occ (Cat.plusProgram ws) (addr q) _ p _ hx)
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hl
    obtain ⟨a, ha⟩ := getElem?_map_fst_pair hk
    exact ⟨k, a, a, ha, by rw [hst]; exact ha⟩
  · obtain ⟨b, hb⟩ := getElem?_map_fst_pair (hks p hp)
    rw [hst] at hb
    exact ⟨b, b, hb, by rw [hst]; exact hb⟩

end Occ

/-! ## The fold -/

section Fold

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The crossing of a current across one port** is simulated by the identity of the port, with the keep patterns of
its source and target. -/
theorem transB_runSim {a : ℕ × Bool} (ha : a.1 < Cat.n1 ws) {M : ℕ} (hM : ((M, false) : Letter) ∈ Cat.letters)
    (hN : ((Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) : Letter) ∈ Cat.letters) :
    RunSim (Cat.plusProgram ws) (Cat.transB ws a M) (.identity a)
      (crossBack (portWordAt (Cat.plusProgram ws) a).length) (crossNew (portWordAt (Cat.plusProgram ws) a).length)
      (fun _ => False) ∧
    (runSrc (Cat.plusProgram ws) (Cat.transB ws a M) 0).map (keepP (crossNew (portWordAt (Cat.plusProgram ws) a).length))
      = List.replicate (portWordAt (Cat.plusProgram ws) a).length true ++ [false] ∧
    (runTgt (Cat.plusProgram ws) (Cat.transB ws a M) 0).map (keepP (crossNew (portWordAt (Cat.plusProgram ws) a).length))
      = false :: List.replicate (portWordAt (Cat.plusProgram ws) a).length true := by
  obtain ⟨q, b⟩ := a
  have hs := crossTrans_lens (Cat := Cat) (ws := ws) ha b hM true
  have ht := crossTrans_lens (Cat := Cat) (ws := ws) ha b hN false
  have hc := crossTrans_cont (Cat := Cat) (ws := ws) ha b hM
  refine ⟨RunSim.cross rfl hs ht hc, keep_src_crossRead hs, keep_tgt_crossRead rfl⟩

theorem portsLen_cons (a : ℕ × Bool) (L : List (ℕ × Bool)) :
    Cat.portsLen ws (a :: L) = (portWordAt (Cat.plusProgram ws) a).length + Cat.portsLen ws L := by
  simp [PlusCatalogue.portsLen]

/-- **The transport of a current past a nonempty list of ports is simulated by the identity of the ports**, the
letters of the current new: the last letter of its source and the first letter of its target. -/
theorem transF_runSim : ∀ (D : List (ℕ × Bool)) (M : ℕ), D ≠ [] → (∀ a ∈ D, a.1 < Cat.n1 ws) →
    (∀ k ≤ D.length, ((Cat.trF ws (D.drop k) M, false) : Letter) ∈ Cat.letters) →
    ∃ (back : ℕ × ℕ → ℕ × ℕ) (New : ℕ × ℕ → Prop),
      RunSim (Cat.plusProgram ws) (Cat.transF ws D M) (Cat.idPorts ws D) back New (fun _ => False) ∧
      (runSrc (Cat.plusProgram ws) (Cat.transF ws D M) 0).map (keepP New) =
        List.replicate (Cat.portsLen ws D) true ++ [false] ∧
      (runTgt (Cat.plusProgram ws) (Cat.transF ws D M) 0).map (keepP New) =
        false :: List.replicate (Cat.portsLen ws D) true
  | [], _, h, _, _ => absurd rfl h
  | [a], M, _, hp, hl => by
    have hM := hl 1 (by simp)
    have hN := hl 0 (by simp)
    simp only [List.drop_succ_cons, List.drop_nil, List.drop_zero, PlusCatalogue.trF] at hM hN
    obtain ⟨h1, h2, h3⟩ := transB_runSim Cat ws (hp a (by simp)) hM hN
    have e : Cat.portsLen ws [a] = (portWordAt (Cat.plusProgram ws) a).length := by
      simp [PlusCatalogue.portsLen]
    exact ⟨_, _, h1, by rw [e]; exact h2, by rw [e]; exact h3⟩
  | a :: b :: L, M, _, hp, hl => by
    obtain ⟨bk, NL, hL, pS, pT⟩ := transF_runSim (b :: L) M (List.cons_ne_nil _ _)
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun k hk => by simpa using hl (k + 1) (by simp only [List.length_cons] at hk ⊢; omega))
    have hR := hl 1 (by simp)
    have hN := hl 0 (by simp)
    simp only [List.drop_succ_cons, List.drop_zero] at hR hN
    obtain ⟨hc, cS, cT⟩ := transB_runSim Cat ws (hp a List.mem_cons_self) (M := Cat.trF ws (b :: L) M) hR hN
    have h₁ := RunSim.tensor (RunSim.refl (W := Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a)) hL
    have h₂ := RunSim.tensor hc (RunSim.refl (W := Cat.plusProgram ws) (Cat.idPorts ws (b :: L)))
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
    simp only [newC_false_false] at hcomp
    have hI := List.cons_ne_nil a (b :: L)
    have habs := RunSim.absorb (W := Cat.plusProgram ws) (I := Cat.idPorts ws (a :: b :: L))
      (B := Cat.idPorts ws (a :: b :: L)) (runSrc_idPorts_eq_tgt Cat ws _ 0 hI) (idPorts_noJoins Cat ws _)
      (idPorts_letter Cat ws _ hI) (idPorts_nodup Cat ws _ hI) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hI])
    have hlift := LiftC.absorb (W := Cat.plusProgram ws) (I := Cat.idPorts ws (a :: b :: L))
      (B := Cat.idPorts ws (a :: b :: L)) (runSrc_idPorts_eq_tgt Cat ws _ 0 hI) (idPorts_noJoins Cat ws _)
      (idPorts_letter Cat ws _ hI) (idPorts_nodup Cat ws _ hI) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hI])
    refine ⟨_, _, RunSim.trans hcomp habs hlift, ?_, ?_⟩
    · show (runSrc (Cat.plusProgram ws) (.comp _ _) 0).map _ = _
      rw [keep_src_comp0, keep_src_tensor0, pS, portsLen_cons Cat ws a (b :: L)]
      rw [show runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a) 0 =
        lettersAt 0 (portWordAt (Cat.plusProgram ws) a).length false from rfl, keep_lettersAt_false,
        List.replicate_add, List.append_assoc]
    · show (runTgt (Cat.plusProgram ws) (.comp _ _) 0).map _ = _
      rw [keep_tgt_comp0, keep_tgt_tensor0, cT, keep_runTgt_idPorts Cat ws (b :: L) hne,
        portsLen_cons Cat ws a (b :: L), List.replicate_add]
      rfl

/-- **The crossing of a current across one port** is simulated by the identity of the port, for the runs and the
occurrences, with the keep patterns of its source and target. -/
theorem transB_sim {a : ℕ × Bool} (ha : a.1 < Cat.n1 ws) {M : ℕ} (hM : ((M, false) : Letter) ∈ Cat.letters)
    (hN : ((Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) : Letter) ∈ Cat.letters)
    {addr : ℕ → ℕ} {GO GB : ℕ → Prop} (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws) :
    RunSim (Cat.plusProgram ws) (Cat.transB ws a M) (.identity a)
      (crossBack (portWordAt (Cat.plusProgram ws) a).length) (crossNew (portWordAt (Cat.plusProgram ws) a).length)
      (fun _ => False) ∧
    OccSim (Cat.plusProgram ws) (Cat.transB ws a M) (.identity a)
      (crossBack (portWordAt (Cat.plusProgram ws) a).length) (crossNew (portWordAt (Cat.plusProgram ws) a).length)
      (fun _ => False) addr GO GB (fun _ => crossBB) (fun _ => crossBF) ∧
    (tgtN (Cat.plusProgram ws) (Cat.transB ws a M) (crossNew (portWordAt (Cat.plusProgram ws) a).length)).length =
      (tgtN (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a) (fun _ => False)).length ∧
    (srcN (Cat.plusProgram ws) (Cat.transB ws a M) (crossNew (portWordAt (Cat.plusProgram ws) a).length)).length =
      (srcN (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a) (fun _ => False)).length := by
  obtain ⟨q, b⟩ := a
  have hs := crossTrans_lens (Cat := Cat) (ws := ws) ha b hM true
  have ht := crossTrans_lens (Cat := Cat) (ws := ws) ha b hN false
  have hc := crossTrans_cont (Cat := Cat) (ws := ws) ha b hM
  obtain ⟨h1, h2⟩ := crossTrans_sim (Cat := Cat) (ws := ws) ha b hM hN Cat.transLabel
    (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) (q, b)) M, false)) haddr
  exact ⟨h1, h2, h1.tgtN_length, h1.srcN_length⟩

/-- **The transport of a current past a nonempty list of ports is simulated by the identity of the ports**, for the
runs and for the occurrences, the letters of the current new: the last letter of its source and the first letter of
its target. -/
theorem transF_sim {addr : ℕ → ℕ} {GO GB : ℕ → Prop} (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws)
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), D ≠ [] → (∀ a ∈ D, a.1 < Cat.n1 ws) →
    (∀ k ≤ D.length, ((Cat.trF ws (D.drop k) M, false) : Letter) ∈ Cat.letters) →
    ∃ (back : ℕ × ℕ → ℕ × ℕ) (New : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock),
      RunSim (Cat.plusProgram ws) (Cat.transF ws D M) (Cat.idPorts ws D) back New (fun _ => False) ∧
      OccSim (Cat.plusProgram ws) (Cat.transF ws D M) (Cat.idPorts ws D) back New (fun _ => False) addr GO GB bB bF ∧
      (runSrc (Cat.plusProgram ws) (Cat.transF ws D M) 0).map (keepP New) =
        List.replicate (Cat.portsLen ws D) true ++ [false] ∧
      (runTgt (Cat.plusProgram ws) (Cat.transF ws D M) 0).map (keepP New) =
        false :: List.replicate (Cat.portsLen ws D) true ∧
      (tgtN (Cat.plusProgram ws) (Cat.transF ws D M) New).length =
        (tgtN (Cat.plusProgram ws) (Cat.idPorts ws D) (fun _ => False)).length ∧
      (srcN (Cat.plusProgram ws) (Cat.transF ws D M) New).length =
        (srcN (Cat.plusProgram ws) (Cat.idPorts ws D) (fun _ => False)).length
  | [], _, h, _, _ => absurd rfl h
  | [a], M, _, hp, hl => by
    have hM := hl 1 (by simp)
    have hN := hl 0 (by simp)
    simp only [List.drop_succ_cons, List.drop_nil, List.drop_zero, PlusCatalogue.trF] at hM hN
    obtain ⟨h1, -, -⟩ := transB_runSim Cat ws (hp a (by simp)) hM hN
    obtain ⟨-, h2, h5, h6⟩ := transB_sim Cat ws (hp a (by simp)) hM hN haddr
    obtain ⟨-, h3, h4⟩ := transB_runSim Cat ws (hp a (by simp)) hM hN
    have e : Cat.portsLen ws [a] = (portWordAt (Cat.plusProgram ws) a).length := by
      simp [PlusCatalogue.portsLen]
    exact ⟨_, _, _, _, h1, h2, by rw [e]; exact h3, by rw [e]; exact h4, h5, h6⟩
  | a :: b :: L, M, _, hp, hl => by
    obtain ⟨bk, NL, bBL, bFL, hL, oL, pS, pT, lT, lS⟩ := transF_sim haddr hpos (b :: L) M (List.cons_ne_nil _ _)
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun k hk => by simpa using hl (k + 1) (by simp only [List.length_cons] at hk ⊢; omega))
    have hR := hl 1 (by simp)
    have hN := hl 0 (by simp)
    simp only [List.drop_succ_cons, List.drop_zero] at hR hN
    obtain ⟨hc, cS, cT⟩ := transB_runSim Cat ws (hp a List.mem_cons_self) (M := Cat.trF ws (b :: L) M) hR hN
    obtain ⟨-, oc, cTl, cSl⟩ := transB_sim Cat ws (hp a List.mem_cons_self) (M := Cat.trF ws (b :: L) M) hR hN
      haddr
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
    have hR' := RunSim.trans hcomp habs hlift
    refine ⟨_, _, _, _, hR', OccSim.trans ocomp oabs habs, ?_, ?_, ?_, ?_⟩
    · show (runSrc (Cat.plusProgram ws) (.comp _ _) 0).map _ = _
      rw [keep_src_comp0, keep_src_tensor0, pS, portsLen_cons Cat ws a (b :: L)]
      rw [show runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) a) 0 =
        lettersAt 0 (portWordAt (Cat.plusProgram ws) a).length false from rfl, keep_lettersAt_false,
        List.replicate_add, List.append_assoc]
    · show (runTgt (Cat.plusProgram ws) (.comp _ _) 0).map _ = _
      rw [keep_tgt_comp0, keep_tgt_tensor0, cT, keep_runTgt_idPorts Cat ws (b :: L) hne,
        portsLen_cons Cat ws a (b :: L), List.replicate_add]
      rfl
    · exact hR'.tgtN_length
    · exact hR'.srcN_length

end Fold

/-! ## The sides of a rotation without wires -/

section NoWire

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The identity of the empty port, which has no letters. -/
abbrev PlusCatalogue.emptyId : CExpr P.R.signature := .identity (Cat.emptyAddr ws, false)

theorem runSrc_emptyId : runSrc (Cat.plusProgram ws) (Cat.emptyId ws) 0 = [] := by
  simp [PlusCatalogue.emptyId, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]

theorem runTgt_emptyId : runTgt (Cat.plusProgram ws) (Cat.emptyId ws) 0 = [] := by
  simp [PlusCatalogue.emptyId, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws]

/-- **The two sides of a rotation without wires, between the identities of the empty port, are simulated by the
identity of the ports `D`**, for the runs and the occurrences, with no new letter in the source or the target. -/
theorem noWireSides_sim (D : List (ℕ × Bool)) (hD : D ≠ []) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (hpos : ∀ q, GB q → 0 < ((Cat.plusProgram ws).word (addr q)).length)
    (hE : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt (Cat.plusProgram ws) (Cat.emptyId ws) (addr q) β) :
    ∃ (back : ℕ × ℕ → ℕ × ℕ) (New : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock),
      RunSim (Cat.plusProgram ws)
        (.comp (.tensor (Cat.emptyId ws) (Cat.idPorts ws D)) (.tensor (Cat.idPorts ws D) (Cat.emptyId ws)))
        (Cat.idPorts ws D) back New (fun _ => False) ∧
      OccSim (Cat.plusProgram ws)
        (.comp (.tensor (Cat.emptyId ws) (Cat.idPorts ws D)) (.tensor (Cat.idPorts ws D) (Cat.emptyId ws)))
        (Cat.idPorts ws D) back New (fun _ => False) addr GO GB bB bF ∧
      (runSrc (Cat.plusProgram ws)
        (.comp (.tensor (Cat.emptyId ws) (Cat.idPorts ws D)) (.tensor (Cat.idPorts ws D) (Cat.emptyId ws))) 0).map
        (keepP New) = List.replicate (Cat.portsLen ws D) true ∧
      (runTgt (Cat.plusProgram ws)
        (.comp (.tensor (Cat.emptyId ws) (Cat.idPorts ws D)) (.tensor (Cat.idPorts ws D) (Cat.emptyId ws))) 0).map
        (keepP New) = List.replicate (Cat.portsLen ws D) true := by
  have r₁ := RunSim.padL (Cat.emptyId ws) (RunSim.refl (W := Cat.plusProgram ws) (Cat.idPorts ws D))
  have o₁ := OccSim.padL (Cat.emptyId ws) (OccSim.refl (W := Cat.plusProgram ws) (Cat.idPorts ws D) addr GO GB) hE
  have r₂ := RunSim.padR (Cat.emptyId ws) (RunSim.refl (W := Cat.plusProgram ws) (Cat.idPorts ws D))
  have o₂ := OccSim.padR (Cat.emptyId ws) (OccSim.refl (W := Cat.plusProgram ws) (Cat.idPorts ws D) addr GO GB) hE
  have hA : (runTgt (Cat.plusProgram ws) (.tensor (Cat.emptyId ws) (Cat.idPorts ws D)) 0).map
        (keepP (newC (leafCount (Cat.emptyId ws)) (fun _ => True) (fun _ => False))) =
      (runSrc (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.emptyId ws)) 0).map
        (keepP (newC (leafCount (Cat.idPorts ws D)) (fun _ => False) (fun _ => True))) := by
    rw [keep_tgt_tensor0, keep_src_tensor0, runTgt_emptyId, runSrc_emptyId, List.map_nil,
      List.nil_append, List.append_nil, runSrc_idPorts_eq_tgt Cat ws D 0 hD]
  have hB : (runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0).map (keepP (fun _ => False)) =
      (runSrc (Cat.plusProgram ws) (Cat.idPorts ws D) 0).map (keepP (fun _ => False)) := by
    rw [runSrc_idPorts_eq_tgt Cat ws D 0 hD]
  have rc := RunSim.comp r₁ r₂ hA hB
  have oc := OccSim.comp o₁ o₂ hpos hA hB (fun _ _ _ _ _ _ _ _ _ => id)
  simp only [newC_false_false] at rc oc
  have habs := RunSim.absorb (W := Cat.plusProgram ws) (I := Cat.idPorts ws D) (B := Cat.idPorts ws D)
    (runSrc_idPorts_eq_tgt Cat ws _ 0 hD) (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD)
    (idPorts_nodup Cat ws _ hD) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have hlift := LiftC.absorb (W := Cat.plusProgram ws) (I := Cat.idPorts ws D) (B := Cat.idPorts ws D)
    (runSrc_idPorts_eq_tgt Cat ws _ 0 hD) (idPorts_noJoins Cat ws _) (idPorts_letter Cat ws _ hD)
    (idPorts_nodup Cat ws _ hD) (by rw [runSrc_idPorts_eq_tgt Cat ws _ 0 hD])
  have oabs := idPorts_absorbOcc Cat ws (addr := addr) (GO := GO) (GB := GB) D hD
  refine ⟨_, _, _, _, RunSim.trans rc habs hlift, OccSim.trans oc oabs habs, ?_, ?_⟩
  · rw [keep_src_comp0, keep_src_tensor0, runSrc_emptyId, List.map_nil, List.nil_append,
      keep_runSrc_idPorts Cat ws D hD]
  · rw [keep_tgt_comp0, keep_tgt_tensor0, runTgt_emptyId, List.map_nil, List.append_nil,
      keep_runTgt_idPorts Cat ws D hD]

end NoWire

/-! ## Two identity layers side by side -/

section IdTensor

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem idPorts_tgt_fst_lt (D : List (ℕ × Bool)) : ∀ vb ∈ runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0,
    vb.1.1 < leafCount (S := P.R.signature) (Cat.idPorts ws D) := fun vb hvb => by
  have := letterAt_range (runTgt_letter (ws := Cat.plusProgram ws) (Cat.idPorts ws D) 0 vb hvb); simpa using this.2

theorem runSrc_tensor_idPorts (D E : List (ℕ × Bool)) (hD : D ≠ []) (hE : E ≠ []) :
    runSrc (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) 0 =
      runTgt (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) 0 := by
  show runSrc _ _ 0 ++ runSrc _ _ (0 + _) = runTgt _ _ 0 ++ runTgt _ _ (0 + _)
  rw [runSrc_zero_add, runTgt_zero_add, runSrc_idPorts_eq_tgt Cat ws D 0 hD, runSrc_idPorts_eq_tgt Cat ws E 0 hE]

theorem tensor_idPorts_noJoins (D E : List (ℕ × Bool)) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool) :
    ¬ RunJoins (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) o x y φ := by
  rintro (h | h)
  · exact idPorts_noJoins Cat ws D _ x y φ h
  · exact idPorts_noJoins Cat ws E _ x y φ h

theorem tensor_idPorts_letter (D E : List (ℕ × Bool)) (hD : D ≠ []) (hE : E ≠ []) (x : ℕ × ℕ)
    (hx : LetterAt (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) 0 x) :
    x ∈ (runSrc (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) 0).map Prod.fst := by
  rw [runSrc_tensor_idPorts Cat ws D E hD hE]
  rw [← runLetter_eq] at hx
  have ht : runTgt (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) 0 =
      runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0 ++
        (runTgt (Cat.plusProgram ws) (Cat.idPorts ws E) 0).map (shiftLB (leafCount (Cat.idPorts ws D))) := by
    show runTgt _ _ 0 ++ runTgt _ _ (0 + _) = _
    rw [runTgt_zero_add]
  rw [ht, List.map_append, List.mem_append]
  rcases (runLetter_tensor0 (W := Cat.plusProgram ws) _ _ x).mp hx with ⟨-, h⟩ | ⟨h1, h⟩
  · rw [runLetter_eq] at h
    exact .inl (idPorts_letter Cat ws D hD x h)
  · rw [runLetter_eq] at h
    right
    have := idPorts_letter Cat ws E hE _ h
    rw [List.map_map]
    obtain ⟨vb, hvb, hv⟩ := List.mem_map.mp this
    refine List.mem_map.mpr ⟨vb, hvb, ?_⟩
    simp only [Function.comp, shiftLB, shiftL, hv]
    ext
    · show x.1 - leafCount (Cat.idPorts ws D) + leafCount (Cat.idPorts ws D) = x.1; omega
    · rfl

theorem tensor_idPorts_nodup (D E : List (ℕ × Bool)) (hD : D ≠ []) (hE : E ≠ []) :
    ((runSrc (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) 0).map Prod.fst).Nodup := by
  rw [runSrc_tensor_idPorts Cat ws D E hD hE]
  have ht : runTgt (Cat.plusProgram ws) (.tensor (Cat.idPorts ws D) (Cat.idPorts ws E)) 0 =
      runTgt (Cat.plusProgram ws) (Cat.idPorts ws D) 0 ++
        (runTgt (Cat.plusProgram ws) (Cat.idPorts ws E) 0).map (shiftLB (leafCount (Cat.idPorts ws D))) := by
    show runTgt _ _ 0 ++ runTgt _ _ (0 + _) = _
    rw [runTgt_zero_add]
  rw [ht, List.map_append, List.nodup_append]
  refine ⟨idPorts_nodup Cat ws D hD, ?_, ?_⟩
  · have e : ((runTgt (Cat.plusProgram ws) (Cat.idPorts ws E) 0).map
          (shiftLB (leafCount (Cat.idPorts ws D)))).map Prod.fst =
        ((runTgt (Cat.plusProgram ws) (Cat.idPorts ws E) 0).map Prod.fst).map
          (shiftL (leafCount (Cat.idPorts ws D))) := by
      simp [List.map_map, Function.comp_def, shiftLB]
    rw [e]
    exact (idPorts_nodup Cat ws E hE).map fun x y hxy => by
      simp only [shiftL, Prod.mk.injEq] at hxy
      exact Prod.ext (by omega) hxy.2
  · intro x hx y hy hxy
    subst hxy
    have h1 : x.1 < leafCount (Cat.idPorts ws D) := by
      obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hx
      exact idPorts_tgt_fst_lt Cat ws D vb hvb
    rw [List.map_map] at hy
    obtain ⟨vb, -, hv⟩ := List.mem_map.mp hy
    simp only [Function.comp, shiftLB, shiftL] at hv
    have := congrArg Prod.fst hv
    simp only at this
    omega

end IdTensor

/-! ## The target of a cup of ports -/

section CupLen

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem portsLen_dualPorts (D : List (ℕ × Bool)) : Cat.portsLen ws (dualPorts D) = Cat.portsLen ws D := by
  unfold PlusCatalogue.portsLen dualPorts
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro a _
  exact length_portWordAt_not a.1 a.2

/-- **The target of the cup of a nonempty list of ports** has twice the letters of the ports. -/
theorem length_runTgt_cupPorts : ∀ (D : List (ℕ × Bool)) (o : ℕ), D ≠ [] →
    (runTgt (Cat.plusProgram ws) (Cat.cupPorts ws D) o).length = 2 * Cat.portsLen ws D
  | [], _, h => absurd rfl h
  | [a], o, _ => by
    simp [PlusCatalogue.cupPorts, runTgt, lettersAt, PlusCatalogue.portsLen]; omega
  | a :: b :: L, o, _ => by
    show (runTgt _ (.tensor (.identity a) (.tensor (Cat.cupPorts ws (b :: L)) (.identity (a.1, !a.2))))
      (o + leafCount (CExpr.cup (S := P.R.signature) a))).length = _
    simp only [runTgt, List.length_append, lettersAt, List.length_map, List.length_range]
    rw [length_runTgt_cupPorts (b :: L) _ (List.cons_ne_nil _ _), length_portWordAt_not, portsLen_cons Cat ws a (b :: L)]
    simp only [Prod.mk.eta]
    omega

end CupLen

end SymPlGH.Paper.Section14Record

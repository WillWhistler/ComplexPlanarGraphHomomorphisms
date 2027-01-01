module

public import SymPlGH.Paper.Section14PlusSideChainSpec
public import SymPlGH.Paper.Section14PlusRotSideExpand

/-!
# A side of the expansion is the chain of its side (Lemma 14.43 with Lemma 14.36)

Under the hypotheses of the chain of a side (`RotSideHyps`) and the closure of the banks under the transports, for a
side of the map of a rotated form that is a map `β` at the position `isR` of the node `i`, at every lift and every
valuation giving the local tensors of the inclusions and the seams the list `1` or nothing (and nothing to the reader
of the inclusion past no port), the summed terms at the unit of the transport past the ports with its current legs
bent, keyed by `transFKeys`, and of the chain of the side, keyed by `rotChainKeys`, are equal (`rotSideChain_denC_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record.CodedE

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter) {d : ℕ} {Dt : PTData P.R.signature d}

/-- **A compressed expression with a defined summed term codes an expression** (with as many keys as variables). -/
theorem codesA_of_denC {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {X : CompressedExpansion S}
    {pw : WordProgram} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey} {ρ : Dt.H}
    {m : DenMat Dt} (h : Dt.denC X pw ρ c α ks = some m) (hl : ks.length = CExpr.varCount c) :
    ∃ (u v : List (Fin n)) (x : CodedE Dt u v), CodesA (Dt := Dt) (X := X) (ws := pw) c α ks x := by
  unfold PTData.denC at h
  split at h
  · rename_i u v e ps he
    exact ⟨u, v, _, CodesA.of_codesC (codesC_ofKeys he (hl.trans (expandVars_length c he).symm))⟩
  · cases h

theorem chainKeys_length (i : ℕ) (s : Bool) (jA jI : ℕ → ℕ) (ja m : ℕ) (ι : PlusVarKey) (D : List (ℕ × Bool))
    (hD : D ≠ []) : (chainKeys i s jA jI ja m ι D).length = 3 * D.length := by
  rw [chainKeys_flat i s jA jI ja D m ι hD]
  obtain ⟨q, L, rfl⟩ := List.exists_cons_of_ne_nil hD
  simp [seamRun]
  omega

theorem chain_varCount {i ji ja : ℕ} (hlegs : ∀ j o a, leg i j o a =
      if j < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false))
    (hji : ji < 2) (hja : ¬ ja < 2) (s : Bool) (kA : Fin P.R.signature.coupons) (w : Word) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ) (kI : Fin P.R.signature.coupons) (cI : Letter) (x : Letter)
      (ss : List (Option (RotSide P))), D ≠ [] → Cat.wl cI = [x] → SeamsOK Cat ws leg i ji ja s ss D M →
      CExpr.varCount (rotChainE Cat ws s (occPiece Cat ws leg i ji kI (Cat.wl cI) (colourPair Cat s)) ss
        (occPiece Cat ws leg i ja kA (colourPair Cat s) w) D) = 3 * D.length
  | [], _, _, _, _, _, h, _, _ => absurd rfl h
  | [q], M, kI, cI, x, ss, _, hc, _ => by
      simp only [rotChainE]
      rw [block_varCount Cat ws leg hlegs hji hja s kI kA hc]
      rfl
  | q :: q' :: L, M, kI, cI, x, ss, _, hc, hss => by
      rcases ss with _ | ⟨_ | sm, ss'⟩
      · exact hss.elim
      · exact hss.elim
      obtain ⟨c', kI', kA', hc', -, -, hsmI, hsmA⟩ := hss.1
      simp only [rotChainE, hsmI, hsmA]
      show CExpr.varCount _ + CExpr.varCount (Cat.idPorts ws (q' :: L)) +
        (CExpr.varCount (Cat.idPorts ws [q]) + CExpr.varCount _) = _
      rw [block_varCount Cat ws leg hlegs hji hja s kI kA' hc, idPorts_varCount, idPorts_varCount,
        chain_varCount hlegs hji hja s kA w (q' :: L) M kI' c' _ ss' (List.cons_ne_nil _ _) hc' hss.2]
      simp
      omega

theorem rotPorts_eq_dualPorts {c₁ : List Item} (h : Cat.ports ws c₁ ≠ []) :
    rotPorts Cat ws c₁ = dualPorts (Cat.ports ws c₁) := by
  unfold rotPorts
  split
  · rename_i hd
    exfalso
    apply h
    simpa [dualPorts] using hd
  · rfl

/-- **A side of the expansion is the chain of its side** (Lemma 14.43 with Lemma 14.36). -/
theorem rotSideChain_denC_eq {listOne : Fin d} {dimE : ℕ → ℕ} {i : ℕ} (hH : RotSideHyps Cat ws leg Dt listOne dimE i)
    (hcl : Cat.BankClosed) {K : RecordKit} (jA jI : Bool → ℕ → ℕ) (isR : Bool) {c₁ : List Item}
    (hc : c₁.all (itemIsNode ws) = true) {uS uT : Word} {sp : RotSide P} {N M : ℕ} {oO : Option (RotSide P)}
    {sp' : List (Option (RotSide P) × Option (RotSide P))}
    (hS : SideSpec Cat ws leg K i (if isR then 0 else 1) (if isR then 3 else 2)
      (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) uS uT (some sp))
    (hsrc : sp.incl.src = [(N, true)]) (htgt : sp.adj.tgt = [(M, true)])
    (htr : Cat.trF ws (dualPorts (Cat.ports ws c₁)) M = N)
    (hseams : seamsOf Cat ws leg cands i (if isR then some sp else oO) (if isR then oO else some sp)
      (rotPorts Cat ws c₁) 1 ((rotPorts Cat ws c₁).length - 1) = some sp')
    (ρ : Dt.H) (α : PlusVarKey → Option (Fin d))
    (hα : ∀ i' j', α (.rot i' j' none) = none ∨ α (.rot i' j' none) = some listOne)
    (h0 : Cat.ports ws c₁ = [] → α (.rot i (if isR then 0 else 1) (some (0, 0))) = none) :
    Dt.denC P.X (Cat.plusProgram ws) ρ
        (bendE Cat ws (dualPorts (Cat.ports ws c₁)) N M (Cat.transF ws (dualPorts (Cat.ports ws c₁)) M)) α
        (transFKeys i isR 0 (dualPorts (Cat.ports ws c₁)).length) =
      Dt.denC P.X (Cat.plusProgram ws) ρ
        (rotChainE Cat ws sp.side sp.incl (sp'.map (if isR then Prod.fst else Prod.snd)) sp.adj
          (rotPorts Cat ws c₁)) α
        (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI (some sp)) := by
  obtain ⟨xm, hxm⟩ := rotSide_bendE_denC hH hcl hc hS htgt htr ρ α
    (transFKeys i isR 0 (dualPorts (Cat.ports ws c₁)).length)
  obtain ⟨ym, hym⟩ := rotSide_chain_denC cands hH isR hc hS hseams rfl ρ α
    (rotChainKeys leg i isR (Cat.ports ws c₁).length (rotPorts Cat ws c₁).length jA jI (some sp))
  have hM := sideSpec_bank hS htgt
  obtain ⟨a, b, kI, kA, hkI, hkA, hincl, hadj⟩ := sideSpec_pieces Cat ws leg hS
  have hwa : Cat.wl a = [(N, true)] := by rw [← hsrc, hincl]; rfl
  have hwb : Cat.wl b = [(M, true)] := by rw [← htgt, hadj]; rfl
  have hji : (if isR then 0 else 1) < 2 := by cases isR <;> decide
  have hja : ¬ (if isR then 3 else 2) < 2 := by cases isR <;> decide
  have hcur : sideCur sp = M := by simp [sideCur, htgt]
  by_cases hp : Cat.ports ws c₁ = []
  · -- past no port
    have hQ : dualPorts (Cat.ports ws c₁) = [] := by rw [hp]; rfl
    have hrp : rotPorts Cat ws c₁ = [(Cat.emptyAddr ws, false)] := by unfold rotPorts; rw [hQ]
    have hNM : N = M := by rw [← htr, hQ]; rfl
    subst hNM
    rw [hQ] at hxm ⊢
    rw [hrp] at hym ⊢
    have hk0 := h0 hp
    simp only [rotChainE] at hym ⊢
    rw [hincl, hadj] at hym ⊢
    have hkeys : rotChainKeys leg i isR (Cat.ports ws c₁).length [(Cat.emptyAddr ws, false)].length jA jI (some sp) =
        [.rot i (if isR then 0 else 1) (some (0, 0)), .rot i (if isR then 0 else 1) none,
          .rot i (if isR then 3 else 2) none] := by
      have hsrc' : sp.incl.src = [(N, true)] := hsrc
      rw [hincl] at hsrc'
      simp only [rotChainKeys, rotSideInclKeys, rotSideAdjKeys, rotOccKeys, hp, hincl, hadj, occPiece, hwa, hwb]
      cases isR <;> simp [rotLegKeysAt, colourPair, hH.legs, plusVarCount, rotInclKey]
    rw [hkeys] at hym ⊢
    obtain ⟨_, _, x, hx⟩ := codesA_of_denC hxm (by simp [transFKeys, Section14Record.bendE, CExpr.varCount,
      idPorts_varCount, PlusCatalogue.transF])
    obtain ⟨_, _, y, hy⟩ := codesA_of_denC hym
      (by rw [block_varCount Cat ws leg hH.legs hji hja sp.side kI kA hwa]; rfl)
    obtain ⟨eT, ⟨psT, heT⟩, hxT⟩ := codesA_none_free (CodesA.nil_indep hx (fun _ => none))
    obtain ⟨_, _, y₀, hy₀⟩ := CodesA.revalue hy (fun _ => none)
    obtain ⟨eB, ⟨psB, heB⟩, hyB⟩ := codesA_none_free hy₀
    have hoc := (occC_alike_free_wl Cat hH.listOne hwa (Or.inl hkI) (hα i (if isR then 0 else 1))).trans
      (occC_alike_free_wl (Dt := Dt) Cat hH.listOne hwa (Or.inl hkI) (Or.inl rfl)).symm
    have hoc' := (occC_alike_free_wl Cat hH.listOne hwb (Or.inr hkA) (hα i (if isR then 3 else 2))).trans
      (occC_alike_free_wl (Dt := Dt) Cat hH.listOne hwb (Or.inr hkA) (Or.inl rfl)).symm
    obtain ⟨W, V, Zy, hyZ, hZ⟩ := cblock_law Cat ws leg hH.legs hji hja hwa hoc hoc' hy hy₀
    obtain ⟨hu, hv, hval⟩ := hH.port0 sp.side _ _ a b kI kA N hkI hkA hwa hwb hM _ _ _ _ eT eB psT psB heT heB
    subst hu hv
    have hv' := hH.val eT eB (eq_of_heq hval)
    refine denC_eq_of_codesA hx hy ?_ ρ
    refine (hxT.trans ((alike_free eT eB rfl rfl (heq_of_eq hv')).trans (hyB.symm.trans hZ.symm))).trans ?_
    rw [hk0] at hyZ
    refine Alike.trans ?_ hyZ.symm
    refine Alike.trans (alike_comp_idW_left Zy).symm (Alike.comp ?_ (Alike.refl _))
    exact (alike_idW_tensor_idW _ _).symm.trans (Alike.tensor (rdC_none_alike _).symm (Alike.refl _))
  · -- past ports
    have hQ : dualPorts (Cat.ports ws c₁) ≠ [] := by
      intro h; apply hp; simpa [dualPorts] using h
    have hrp := rotPorts_eq_dualPorts Cat ws hp
    subst htr
    rw [hrp] at hym hseams ⊢
    have hss := seamsOf_seamsOK Cat ws leg isR sp oO (dualPorts (Cat.ports ws c₁)) _ 1 sp'
      (dualPorts (Cat.ports ws c₁)) hseams
      (by obtain ⟨q, L, hq⟩ := List.exists_cons_of_ne_nil hQ; rw [hq]; simp) rfl
    rw [hcur] at hss
    rw [hincl, hadj] at hym ⊢
    have hkeys : rotChainKeys leg i isR (Cat.ports ws c₁).length (dualPorts (Cat.ports ws c₁)).length jA jI
        (some sp) = chainKeys i isR (jA isR) (jI isR) (if isR then 3 else 2) 0 (.rot i (if isR then 0 else 1) none)
          (dualPorts (Cat.ports ws c₁)) := by
      rw [chainKeys_flat _ _ _ _ _ _ _ _ hQ]
      refine rotChainKeys_eq Cat ws leg hH.legs isR jA jI hsrc (by rw [hincl]; rfl)
        (by rw [hadj]; rfl) htgt (List.length_pos_of_ne_nil hp)
        (List.length_pos_of_ne_nil hQ)
    rw [hkeys] at hym ⊢
    obtain ⟨_, _, x, hx⟩ := codesA_of_denC hxm (by
      simp [Section14Record.bendE, CExpr.varCount, idPorts_varCount, transF_varCount, transFKeys_length])
    obtain ⟨_, _, y, hy⟩ := codesA_of_denC hym (by
      rw [chainKeys_length _ _ _ _ _ _ _ _ hQ, chain_varCount Cat ws leg hH.legs hji hja sp.side kA (Cat.wl b) _ M kI a
        _ _ hQ hwa hss])
    exact denC_eq_of_codesA hx hy (chain_main Cat ws leg hH hcl sp.side isR hji hja (jA isR) (jI isR) α
      (fun j' => hα i j') _ 0 M a kI _ b kA _ hQ hM hwa hkI (hα i _) hwb hkA hss hx hy) ρ

end SymPlGH.Paper.Section14Composite

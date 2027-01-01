module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddExp
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsDisk

/-!
# The emitted vector of the disk as a head before the map of the disk (Theorem 14.10, proof of Lemma 14.23)

At a record whose expressions hold the nodes of the emitted vector of the disk after `n` nodes, the expansion of the
emitted vector is `β ; ((h ⊗ C) ; (J ⊗ I))` with the right wire (`Record.vacDisk_expand`), resp.
`1 ; (C ; (J ⊗ I))` without it (`Record.vacDisk_expandNone`): `β` the base vector of the right wire and `h` its
gathering map alone (boxes of the kit), `C` the cup of `M`, `J` the map of the disk and `I` the identity of `M^∨`. When
the right wire and `M` spell one letter, the composite has the runs of `A ; (J ⊗ I)` for the head `A = β ; (h ⊗ C)`,
resp. `A = 1 ; C` (`AddHead`), with `J` placed after the leaves of `A` (`Record.vacDisk_head`,
`Record.vacDisk_headNone`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {R : Record}

/-- **The expansion of the emitted vector of the disk with the right wire.** -/
theorem Record.vacDisk_expand (hE : Record.ExpOK Cat K R) {n j t tb pA pAd pB : ℕ}
    (e0 : R.exprs[n]? = some (.fixedMap t [pB] [pB])) (e1 : R.exprs[n + 1]? = some (.cup pA))
    (e2 : R.exprs[n + 2]? = some (.mtensor n (n + 1))) (e3 : R.exprs[n + 3]? = some (.ident pAd))
    (e4 : R.exprs[n + 4]? = some (.mtensor j (n + 3))) (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)))
    (e6 : R.exprs[n + 6]? = some (.fixed tb [] [pB])) (e7 : R.exprs[n + 7]? = some (.apply (n + 5) (n + 6)))
    (hj : j < n) :
    ∃ k k', Cat.fixed t (legWord R.program [pB]) (legWord R.program [pB]) = some k ∧
      Cat.fixed tb (legWord R.program []) (legWord R.program [pB]) = some k' ∧
      Record.nodeTagged Cat K R (n + 7) =
        .comp (Cat.wrapOcc R.program (Cat.legTag R.program (n + 6) 0) k' (Cat.flatW (legWord R.program []))
            (Cat.flatW (legWord R.program [pB])))
          (.comp (.tensor (Cat.wrapOcc R.program (Cat.legTag R.program n 0) k (Cat.flatW (legWord R.program [pB]))
              (Cat.flatW (legWord R.program [pB]))) (.cup (Cat.flatAddr R.program pA, false)))
            (.tensor (Record.nodeTagged Cat K R j) (.identity (Cat.flatAddr R.program pAd, false)))) := by
  have hn7 : n + 7 < R.exprs.length := (List.getElem?_eq_some_iff.mp e7).1
  have typ : ∀ m, m < R.exprs.length → ∃ s t, R.exprLegs K m = some (s, t) := fun m hm => by
    obtain ⟨s, t, h, -⟩ := hE.typed m hm; exact ⟨s, t, h⟩
  obtain ⟨k, hk⟩ := vacFixedMap_some hE.cov e0
  obtain ⟨s0, t0, hl0⟩ := typ n (by omega)
  obtain ⟨sj, tj, hlj⟩ := typ j (by omega)
  have hl6 := vacFixed_legs (K := K) e6
  obtain ⟨k', hk', x6⟩ := plusAt_fixed_shape e6 (hE.plusAt hl6)
  have p0 := plusAt_fixedMap (K := K) e0 hk
  have hX := Record.vacDisk_plusAt Cat K hE.typed e0 e1 e2 e3 e4 e5 e6 e7 hj p0 (hE.plusAt hlj) (hE.plusAt hl6)
    hl0 hlj hl6
  refine ⟨k, k', hk, hk', ?_⟩
  rw [nodeTagged_eq_of_plusAt hX, ← x6]

/-- **The expansion of the emitted vector of the disk without the right wire.** -/
theorem Record.vacDisk_expandNone (hE : Record.ExpOK Cat K R) {n j pA pAd tu : ℕ}
    (e0 : R.exprs[n]? = some (.cup pA)) (e1 : R.exprs[n + 1]? = some (.ident pAd))
    (e2 : R.exprs[n + 2]? = some (.mtensor j (n + 1))) (e3 : R.exprs[n + 3]? = some (.mcomp n (n + 2)))
    (e4 : R.exprs[n + 4]? = some (.fixed tu [] [])) (e5 : R.exprs[n + 5]? = some (.apply (n + 3) (n + 4)))
    (hj : j < n) :
    ∃ k', Cat.fixed tu (legWord R.program []) (legWord R.program []) = some k' ∧
      Record.nodeTagged Cat K R (n + 5) =
        .comp (Cat.wrapOcc R.program (Cat.legTag R.program (n + 4) 0) k' (Cat.flatW (legWord R.program []))
            (Cat.flatW (legWord R.program [])))
          (.comp (.cup (Cat.flatAddr R.program pA, false))
            (.tensor (Record.nodeTagged Cat K R j) (.identity (Cat.flatAddr R.program pAd, false)))) := by
  have hn5 : n + 5 < R.exprs.length := (List.getElem?_eq_some_iff.mp e5).1
  have typ : ∀ m, m < R.exprs.length → ∃ s t, R.exprLegs K m = some (s, t) := fun m hm => by
    obtain ⟨s, t, h, -⟩ := hE.typed m hm; exact ⟨s, t, h⟩
  obtain ⟨s0, t0, hl0⟩ := typ n (by omega)
  obtain ⟨s1, t1, hl1⟩ := typ (n + 1) (by omega)
  obtain ⟨s2, t2, hl2⟩ := typ (n + 2) (by omega)
  obtain ⟨sj, tj, hlj⟩ := typ j (by omega)
  have hl4 := vacFixed_legs (K := K) e4
  obtain ⟨-, p1⟩ := plusAt_ident_sl (Cat := Cat) (K := K) e1
  obtain ⟨-, p2⟩ := plusAt_mtensor_sl (Cat := Cat) (K := K) e2 (by omega) (by omega) (hE.plusAt hlj) p1 hlj hl1
  obtain ⟨hl3, p3⟩ := plusAt_mcomp_sl Cat K hE.typed e3 (by omega) (by omega) (hE.plusAt hl0) (hE.plusAt hl2) hl0 hl2
  obtain ⟨-, p5⟩ := plusAt_apply_sl Cat K hE.typed e5 (by omega) (by omega) (hE.plusAt hl4) (hE.plusAt hl3) hl4 hl3
  have x0 : Record.nodeTagged Cat K R n = .cup (Cat.flatAddr R.program pA, false) := by
    apply nodeTagged_eq_of_plusAt
    obtain ⟨hj0, hej⟩ := List.getElem?_eq_some_iff.mp e0
    rw [plusAt_eq Cat _ K R n hj0, hej]; rfl
  obtain ⟨k', hk', x4⟩ := plusAt_fixed_shape e4 (hE.plusAt hl4)
  refine ⟨k', hk', ?_⟩
  rw [nodeTagged_eq_of_plusAt p5, nodeTagged_eq_of_plusAt p3, x0, nodeTagged_eq_of_plusAt p2, ← x4]

/-! ## The head -/

section Head

variable {W : WordProgram} {xB xH xU xj : CExpr P.R.signature} {oB cB oH cH oU cU : ℕ → ℕ} {wA wI : ℕ × Bool}

theorem embeds_disk (xB T xj I : CExpr P.R.signature) :
    Embeds W xj (leafCount (.comp xB T : CExpr P.R.signature)) (.comp xB (.comp T (.tensor xj I))) := by
  have := ((embeds_tensor_left (W := W) xj I).trans (embeds_comp_right T _)).trans (embeds_comp_right xB _)
  have e : 0 + leafCount T + leafCount xB = leafCount (.comp xB T : CExpr P.R.signature) := by
    simp [leafCount]; omega
  rwa [e] at this

/-- **The emitted vector with the right wire as a head before the map of the disk.** -/
theorem vacDisk_head (hB : GatherShape W xB 0 1 oB cB) (hH : GatherShape W xH 1 1 oH cH)
    (hwA : (portWordAt W wA).length = 1) :
    AddHead W (.comp xB (.tensor xH (.cup wA))) ((runTgt W xH 0).map (shiftLB (leafCount xB)))
        (leafCount xB + leafCount xH, 0) (gatherLab W xB xH) (fun _ => leafCount xB + oH 0) (fun _ => oB 0)
        (fun _ => leafCount xB) ∧
      ExprSame W (.comp xB (.comp (.tensor xH (.cup wA)) (.tensor xj (.identity wI))))
        (.comp (.comp xB (.tensor xH (.cup wA))) (.tensor xj (.identity wI))) ∧
      Embeds W xj (leafCount (.comp xB (.tensor xH (.cup wA)) : CExpr P.R.signature))
        (.comp xB (.comp (.tensor xH (.cup wA)) (.tensor xj (.identity wI)))) :=
  ⟨addHead_gather hB hH hwA, exprSame_comp_assoc W _ _ _, embeds_disk _ _ _ _⟩

/-- **The emitted vector without the right wire as a head before the map of the disk.** -/
theorem vacDisk_headNone (hU : GatherShape W xU 0 0 oU cU) (hwA : (portWordAt W wA).length = 1) :
    AddHead W (.comp xU (.cup wA)) [] (leafCount xU, 0) (fun _ => .inl 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      ExprSame W (.comp xU (.comp (.cup wA) (.tensor xj (.identity wI))))
        (.comp (.comp xU (.cup wA)) (.tensor xj (.identity wI))) ∧
      Embeds W xj (leafCount (.comp xU (.cup wA) : CExpr P.R.signature))
        (.comp xU (.comp (.cup wA) (.tensor xj (.identity wI)))) :=
  ⟨addHead_unit hU hwA, exprSame_comp_assoc W _ _ _, embeds_disk _ _ _ _⟩

end Head

end SymPlGH.Paper.Section14Record

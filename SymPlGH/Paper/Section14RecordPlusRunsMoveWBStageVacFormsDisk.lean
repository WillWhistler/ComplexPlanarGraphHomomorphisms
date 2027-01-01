module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsApplied
public import SymPlGH.Paper.Section14RecordPlusRunsFormPipeSteps
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeSteps
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesBox
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes
public import SymPlGH.Paper.Section14RecordPlusRunsFormJuxtRecord
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox

/-!
# The stored form of the emitted vector of the disk (Theorem 14.10, `The content`; Lemma 14.23)

The disk after the vacuum step reads the emitted vector `G(β_{N'})` of the term (B5), and its form is that node itself,
read as the map `G` applied to the base vector `β_{N'}`. With the right wire `N'`, the map is
`G = ((h ; (1 ⊗ cup of M)) ; (J ⊗ 1_{M^∨}))`, `h` the gathering of the base vector of `N'` alone, a local tensor with a
marker on each leg: the displacement letters of `G` are those of the input runs of `h`, each running from its source
place to its marker, and the runs of `G` follow those of `β_{N'} ; G` (`formAtX_vacDiskRight`). Without the right
wire, `G = cup of M ; (J ⊗ 1_{M^∨})` has no source and no displacement letters, and its runs follow those of `1 ; G`
(`formAtX_vacDiskNone`). In both cases the codes of the markers of `G` are those of `h` and those of `J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem vacFixed_legs {R : Record} {j t : ℕ} {s g : List ℕ} (he : R.exprs[j]? = some (.fixed t s g)) :
    R.exprLegs K j = some (s.map (Item.node · false), g.map (Item.node · false)) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [exprLegs_eq K R j hj, hej]; rfl

theorem vacFixedMap_some {R : Record} (hcov : R.Covered Cat K) {j t : ℕ} {s g : List ℕ}
    (he : R.exprs[j]? = some (.fixedMap t s g)) :
    ∃ k, Cat.fixed t (legWord R.program s) (legWord R.program g) = some k :=
  Option.isSome_iff_exists.mp (hcov _ (List.mem_of_getElem? he))

/-- **The emitted vector of the disk with a right wire keeps the runs of its map against its node**: the gathering
`h` of the right wire at `n`, the cup of `M` at `n + 1`, `h ⊗ cup` at `n + 2`, the identity of `M^∨` at `n + 3`,
`J ⊗ 1` at `n + 4`, the map `G` at `n + 5`, the base vector at `n + 6` and the node `G(β_{N'})` at `n + 7`; the codes of
`G` are those of `h` (legs of the node `n`) and those of `J`. -/
theorem formAtX_vacDiskRight {R : Record} (hE : Record.ExpOKP Cat K R) {n j t pA pAd pB tb : ℕ}
    (e0 : R.exprs[n]? = some (.fixedMap t [pB] [pB])) (e1 : R.exprs[n + 1]? = some (.cup pA))
    (e2 : R.exprs[n + 2]? = some (.mtensor n (n + 1))) (e3 : R.exprs[n + 3]? = some (.ident pAd))
    (e4 : R.exprs[n + 4]? = some (.mtensor j (n + 3))) (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)))
    (e6 : R.exprs[n + 6]? = some (.fixed tb [] [pB])) (e7 : R.exprs[n + 7]? = some (.apply (n + 5) (n + 6)))
    (hj : j < n) (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (n + 7))) :
    Record.FormAtX Cat K R (n + 5) (n + 7) ∧
      ∃ k, codesAt (Record.nodeTagged Cat K R (n + 5)) 0 =
        codesAt (Cat.wrapOcc R.program (Cat.legTag R.program n 0) k (Cat.flatW (legWord R.program [pB]))
          (Cat.flatW (legWord R.program [pB]))) 0 ++ codesAt (Record.nodeTagged Cat K R j) 0 := by
  set W := Cat.plusProgram R.program with hW
  have hn7 : n + 7 < R.exprs.length := (List.getElem?_eq_some_iff.mp e7).1
  have typ : ∀ m, m < R.exprs.length → ∃ s t, R.exprLegs K m = some (s, t) := fun m hm => by
    obtain ⟨s, t, h, -⟩ := hE.typed m hm; exact ⟨s, t, h⟩
  obtain ⟨k, hk⟩ := vacFixedMap_some hE.cov e0
  obtain ⟨s0, t0, hl0⟩ := typ n (by omega)
  obtain ⟨s1, t1, hl1⟩ := typ (n + 1) (by omega)
  obtain ⟨s2, t2, hl2⟩ := typ (n + 2) (by omega)
  obtain ⟨s3, t3, hl3⟩ := typ (n + 3) (by omega)
  obtain ⟨s4, t4, hl4⟩ := typ (n + 4) (by omega)
  obtain ⟨sj, tj, hlj⟩ := typ j (by omega)
  have hl6 := vacFixed_legs (K := K) e6
  -- the expansions
  have x0 : Record.nodeTagged Cat K R n = Cat.wrapOcc R.program (Cat.legTag R.program n 0) k
      (Cat.flatW (legWord R.program [pB])) (Cat.flatW (legWord R.program [pB])) :=
    nodeTagged_eq_of_plusAt (plusAt_fixedMap e0 hk)
  have x1 : Record.nodeTagged Cat K R (n + 1) = .cup (Cat.flatAddr R.program pA, false) := by
    apply nodeTagged_eq_of_plusAt
    obtain ⟨hj1, hej⟩ := List.getElem?_eq_some_iff.mp e1
    rw [plusAt_eq Cat _ K R (n + 1) hj1, hej]; rfl
  obtain ⟨-, p2⟩ := plusAt_mtensor_sl (Cat := Cat) (K := K) e2 (by omega) (by omega) (hE.plusAt hl0)
    (hE.plusAt hl1) hl0 hl1
  obtain ⟨-, p3⟩ := plusAt_ident_sl (Cat := Cat) (K := K) e3
  obtain ⟨-, p4⟩ := plusAt_mtensor_sl (Cat := Cat) (K := K) e4 (by omega) (by omega) (hE.plusAt hlj) p3 hlj hl3
  obtain ⟨hl5, p5⟩ := plusAt_mcomp_sl Cat K hE.typed e5 (by omega) (by omega) (hE.plusAt hl2) (hE.plusAt hl4) hl2 hl4
  obtain ⟨hl7, p7⟩ := plusAt_apply_sl Cat K hE.typed e7 (by omega) (by omega) (hE.plusAt hl6) (hE.plusAt hl5) hl6 hl5
  have x2 := nodeTagged_eq_of_plusAt p2
  have x4 := nodeTagged_eq_of_plusAt p4
  have x5 := nodeTagged_eq_of_plusAt p5
  have x7 := nodeTagged_eq_of_plusAt p7
  obtain ⟨k', -, x6⟩ := plusAt_fixed_shape e6 (hE.plusAt hl6)
  set Wh := Cat.wrapOcc R.program (Cat.legTag R.program n 0) k (Cat.flatW (legWord R.program [pB]))
    (Cat.flatW (legWord R.program [pB])) with hWh
  have eD : Record.nodeTagged Cat K R (n + 5) =
      .comp (.tensor Wh (.cup (Cat.flatAddr R.program pA, false))) (Record.nodeTagged Cat K R (n + 4)) := by
    rw [x5, x2, x0, x1]
  have hG := gatherShape_fixed R.program n t [pB] [pB] hk
  have X := formRunsX_gatherTensorApplied (Cat := Cat) (K := K) (r := R) (Q := Record.nodeTagged Cat K R (n + 4))
    (B := Record.nodeTagged Cat K R (n + 6)) (C := .cup (Cat.flatAddr R.program pA, false)) hG rfl
    (fun q p x hq hx => fixedMap_noOccLetter R.program n [pB] [pB] hq (Nat.lt_of_le_of_lt (Nat.zero_le _) hx.1) p x hx)
    (fun q hq hp β => by
      rw [x6]; exact fixedMap_noOcc R.program (n + 6) [] [pB] hq hp β)
    hE.pos (by rw [← eD, ← x7]; exact hsh)
  rw [← eD] at X
  refine ⟨⟨⟨s2, t4, hl5, by rw [hl7]; rfl⟩, _, _, _, _, _, _, by rw [x7]; exact X⟩, k, ?_⟩
  have hc1 : codesAt (CExpr.cup (S := P.R.signature) (Cat.flatAddr R.program pA, false)) 0 = [] := by
    rw [← markers_codes, markers_cup]; rfl
  have hcI : codesAt (CExpr.identity (S := P.R.signature) (Cat.flatAddr R.program pAd, false)) 0 = [] := by
    rw [← markers_codes, markers_identity]; rfl
  rw [eD, x4, codesAt_comp, codesAt_tensor, codesAt_tensor, hc1, hcI]
  simp [hWh]

/-- **The emitted vector of the disk without a right wire keeps the runs of its map against its node**: the cup of
`M` at `n`, the identity of `M^∨` at `n + 1`, `J ⊗ 1` at `n + 2`, the map `G` at `n + 3`, the number `1` at `n + 4`
and the node `1 ; G` at `n + 5`; the codes of `G` are those of `J`. -/
theorem formAtX_vacDiskNone {R : Record} (hE : Record.ExpOKP Cat K R) {n j pA pAd tu : ℕ}
    (e0 : R.exprs[n]? = some (.cup pA)) (e1 : R.exprs[n + 1]? = some (.ident pAd))
    (e2 : R.exprs[n + 2]? = some (.mtensor j (n + 1))) (e3 : R.exprs[n + 3]? = some (.mcomp n (n + 2)))
    (e4 : R.exprs[n + 4]? = some (.fixed tu [] [])) (e5 : R.exprs[n + 5]? = some (.apply (n + 3) (n + 4)))
    (hj : j < n) (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (n + 5))) :
    Record.FormAtX Cat K R (n + 3) (n + 5) ∧
      codesAt (Record.nodeTagged Cat K R (n + 3)) 0 = codesAt (Record.nodeTagged Cat K R j) 0 := by
  set W := Cat.plusProgram R.program with hW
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
  obtain ⟨hl5, p5⟩ := plusAt_apply_sl Cat K hE.typed e5 (by omega) (by omega) (hE.plusAt hl4) (hE.plusAt hl3) hl4 hl3
  have x2 := nodeTagged_eq_of_plusAt p2
  have x3 := nodeTagged_eq_of_plusAt p3
  have x5 := nodeTagged_eq_of_plusAt p5
  have x0 : Record.nodeTagged Cat K R n = .cup (Cat.flatAddr R.program pA, false) := by
    apply nodeTagged_eq_of_plusAt
    obtain ⟨hj0, hej⟩ := List.getElem?_eq_some_iff.mp e0
    rw [plusAt_eq Cat _ K R n hj0, hej]; rfl
  obtain ⟨k', -, x4⟩ := plusAt_fixed_shape e4 (hE.plusAt hl4)
  have X := formRunsX_applied (Cat := Cat) (K := K) (r := R) (N := fun _ => False)
    (B := Record.nodeTagged Cat K R (n + 4)) (D := Record.nodeTagged Cat K R (n + 3))
    (fun _ _ _ => Iff.rfl)
    (fun vb hvb => by rw [x3, x0] at hvb; simp [runSrc] at hvb)
    (fun _ _ h => h) (RunsShape.none _ _) (fun _ _ _ _ _ h => h)
    (fun q hq hp β => by
      rw [x4]; exact fixedMap_noOcc R.program (n + 4) [] [] hq hp β)
    hE.pos (by rw [← x5]; exact hsh)
  refine ⟨⟨⟨s0, t2, hl3, by rw [hl5]; rfl⟩, _, _, _, _, _, _, by rw [x5]; exact X⟩, ?_⟩
  have hc0 : codesAt (CExpr.cup (S := P.R.signature) (Cat.flatAddr R.program pA, false)) 0 = [] := by
    rw [← markers_codes, markers_cup]; rfl
  have hcI : codesAt (CExpr.identity (S := P.R.signature) (Cat.flatAddr R.program pAd, false)) 0 = [] := by
    rw [← markers_codes, markers_identity]; rfl
  rw [x3, x0, x2, codesAt_comp, codesAt_tensor, hc0, hcI]
  simp

end SymPlGH.Paper.Section14Record

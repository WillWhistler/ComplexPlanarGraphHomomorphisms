module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesRibbonsD

/-!
# The reference occurrences of the flattened nodes of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

The reference occurrence of a flattened node (`Record.refOcc`) is the first end of its ribbon, or, through a slot
without decoration, the reference occurrence of the parent seen through the slot. The correction `t_X`
(`Record.refCorr`) joins the first end of the ribbon to the reference occurrence (`blockChainOK_refCorr`): through a
slot, the value from the first end to the place where the first end of the parent arrives, then the correction of the
parent seen through the slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {RT : RecordDatum P.L} {G : Type}
  [Group G] (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- The piece of a live slot is a piece of the ribbon. -/
theorem slotPieceIdx_some {X i c : ℕ} {C : Chain} (hC : Record.chainOfF Cat K r X = some C)
    (hic : (i, c) ∈ Record.flatSlots Cat K r X) (hi : (Record.chainOfF Cat K r i).isSome) :
    ∃ k p, Record.slotPieceIdx Cat K r X i c = some k ∧ C.1[k]? = some p ∧ p.src = .slot i c := by
  have hm : PieceSrc.slot i c ∈ C.1.map Piece.src := by
    rw [(chainOfF_srcs Cat K r hC).mem_iff]
    simp only [List.mem_append, List.mem_map, List.mem_filter]
    exact Or.inr ⟨(i, c), ⟨hic, hi⟩, rfl⟩
  obtain ⟨p, hp, hps⟩ := List.mem_map.mp hm
  have hfind : (C.1.findIdx? fun q => q.src == .slot i c).isSome := by
    rw [List.findIdx?_isSome]
    exact List.any_eq_true.mpr ⟨p, hp, by simp [hps]⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hfind
  obtain ⟨hlt, hkp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  refine ⟨k, C.1[k], ?_, List.getElem?_eq_getElem hlt, by simpa using hkp⟩
  unfold Record.slotPieceIdx
  rw [hC]
  exact hk

/-- **The correction of a flattened node joins the first end of its ribbon to its reference occurrence** (`t_X`:
`t_X = t_C · e_{X,C}` through a slot without decoration, `1` otherwise). -/
theorem blockChainOK_refCorr [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C) (y : List (Fin d)) :
    ∀ (fuel X : ℕ), Cat.n0 r.program ≤ X + fuel → X < Cat.n0 r.program → ∀ C, Record.chainOfF Cat K r X = some C →
      BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X C.2.1 (Record.refOccF Cat K r fuel X)
        (listHom hτ.act hτ.mul (Record.refCorrF Cat K TL hτ code r y fuel X)) := by
  intro fuel
  induction fuel with
  | zero => intro X hX hX' C hC; omega
  | succ fuel ih =>
  intro X hX hX' C hC
  have hbase : BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X C.2.1 C.2.1 1 := by
    by_cases hL : Record.flen Cat K r X = 0
    · intro p hp
      have : ((Record.tws Cat K r).word X).length = 0 := hL
      omega
    · have spec := hspec X C hX' (by omega) hC
      have hmem : C.2.1 ∈ chainPath (Record.pieceBase Cat K r X) C := List.mem_of_head? spec.path.1
      exact BlockChainOK.refl code act passes 1 y ((occAt_plusD_iff Cat K r htr hcov hX' _).mp ((spec.cover _).mpr hmem))
  simp only [Record.refCorrF, Record.refOccF]
  cases hpp : Record.plainParent Cat K r X with
  | none =>
      simp only [hC, Option.map_some, Option.getD_some, map_one]
      exact hbase
  | some ic =>
      obtain ⟨i, c⟩ := ic
      have hfind := List.find?_some hpp
      have hmem := List.mem_of_find?_eq_some hpp
      simp only [Bool.and_eq_true] at hfind
      obtain ⟨-, hisome⟩ := hfind
      obtain ⟨h1, h2, h3⟩ := mem_flatSlots Cat K r hmem
      obtain ⟨s, hs, hsX⟩ := Option.map_eq_some_iff.mp h3
      obtain ⟨Ci, hCi⟩ := Option.isSome_iff_exists.mp hisome
      simp only [hs]
      have hlen := slotOf_len Cat K r hs (by rw [hsX]; exact h1)
      rw [hsX] at hlen
      have hpar := ih i (by omega) h2 Ci hCi
      have hsub := BlockChainOK.subBlock code act passes (Q := X) (dd := s.2.1) (b := s.2.2) hlen hpar
      obtain ⟨k, pc, hk, hkp, hpsrc⟩ := slotPieceIdx_some Cat K r hC hmem hisome
      have hend : BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X C.2.1
          (subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1)
          (listHom hτ.act hτ.mul (Record.slotEnd Cat K TL hτ code r y X i c)) := by
        by_cases hL : Record.flen Cat K r X = 0
        · intro p hp
          have : ((Record.tws Cat K r).word X).length = 0 := hL
          omega
        have spec := hspec X C hX' (by omega) hC
        have hklt : k < C.1.length := (List.getElem?_eq_some_iff.mp hkp).1
        have hck : C.1.getD k dfltPiece = pc := by
          rw [List.getD_eq_getElem?_getD, hkp]; rfl
        obtain ⟨-, hpieces⟩ := blockChainOK_ribbon Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
          (Cat.n0 r.program - X) X le_rfl hX' C hC
        obtain ⟨hk1, hk2⟩ := hpieces k hklt
        rw [hck] at hk1 hk2
        obtain ⟨e, he, -, -⟩ := spec.ends pc (List.mem_of_getElem? hkp)
        obtain ⟨src, fl⟩ := pc
        simp only at hpsrc
        subst hpsrc
        obtain ⟨Ci', s', hCi', hs', hes⟩ := pieceEnds_slot Cat K r he
        rw [hCi] at hCi'
        rw [hs] at hs'
        cases Option.some.inj hCi'
        cases Option.some.inj hs'
        have hd : Record.pieceEndsD Cat K r X ⟨.slot i c, fl⟩ = e := by
          unfold Record.pieceEndsD; rw [he]; rfl
        rw [hd, hes] at hk1 hk2
        unfold Record.slotEnd Record.endVal
        rw [hk, hC]
        have hck' : C.1.getD k ⟨.root ⟨0, 0, 0, false⟩, false⟩ = ⟨.slot i c, fl⟩ := hck
        simp only [Option.map_some, Option.getD_some, hck']
        cases fl
        · simp only [Bool.false_eq_true, ite_false] at hk1 ⊢
          exact hk1
        · simp only [ite_true] at hk2 ⊢
          exact hk2
      have := BlockChainOK.trans code act passes (fun _ => rfl) (fun _ => rfl) hσ hdualL hds hend hsub
      rw [map_mul]
      exact this

/-- The parent found through a slot without decoration is a later flattened node with a ribbon. -/
theorem plainParent_spec {X i c : ℕ} (h : Record.plainParent Cat K r X = some (i, c)) :
    (i, c) ∈ Record.flatSlots Cat K r X ∧ X < i ∧ i < Cat.n0 r.program ∧ (Record.chainOfF Cat K r i).isSome := by
  have hfind := List.find?_some h
  have hmem := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true] at hfind
  obtain ⟨h1, h2, -⟩ := mem_flatSlots Cat K r hmem
  exact ⟨hmem, h1, h2, hfind.2⟩

/-- **The reference occurrences do not depend on the fuel.** -/
theorem refOccF_fuel : ∀ (k X u v : ℕ), Cat.n0 r.program - X ≤ k → Cat.n0 r.program ≤ X + u →
    Cat.n0 r.program ≤ X + v → 0 < u → 0 < v → Record.refOccF Cat K r u X = Record.refOccF Cat K r v X
  | k, X, u + 1, v + 1, hk, hu, hv, _, _ => by
      simp only [Record.refOccF]
      cases hpp : Record.plainParent Cat K r X with
      | none => rfl
      | some ic =>
          obtain ⟨i, c⟩ := ic
          obtain ⟨-, h1, h2, -⟩ := plainParent_spec Cat K r hpp
          cases k with
          | zero => omega
          | succ k =>
              simp only
              rw [refOccF_fuel k i u v (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- **The corrections do not depend on the fuel.** -/
theorem refCorrF_fuel (y : List (Fin d)) : ∀ (k X u v : ℕ), Cat.n0 r.program - X ≤ k → Cat.n0 r.program ≤ X + u →
    Cat.n0 r.program ≤ X + v → 0 < u → 0 < v →
      Record.refCorrF Cat K TL hτ code r y u X = Record.refCorrF Cat K TL hτ code r y v X
  | k, X, u + 1, v + 1, hk, hu, hv, _, _ => by
      simp only [Record.refCorrF]
      cases hpp : Record.plainParent Cat K r X with
      | none => rfl
      | some ic =>
          obtain ⟨i, c⟩ := ic
          obtain ⟨-, h1, h2, -⟩ := plainParent_spec Cat K r hpp
          cases k with
          | zero => omega
          | succ k =>
              simp only
              rw [refCorrF_fuel y k i u v (by omega) (by omega) (by omega) (by omega) (by omega)]

end SymPlGH.Paper.Section14Record

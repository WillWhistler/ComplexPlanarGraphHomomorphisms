module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesRefs
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStart
public import SymPlGH.Paper.Section14RecordPlusRunsChainProj

/-!
# The names of the letters of the decorated program of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

Lemma 14.47: the name of the letter `p` of a node `Y` at its reference occurrence is the label at the start of
its run moved by the decorations on its path in `Y`. In the decorated program of `D⁺` this says that every letter of a
flattened node (not a leaf of a spelling) at its reference occurrence (`Record.refOcc`) is joined to the reader of the
start of its run by a chain of letters whose transport follows the product of the values of the decorations on its
path (`Record.decoValD`). This file gives the tools: the value from the first end of a ribbon to the place where the
first end of a parent arrives (`blockChainOK_slotEnd`), the reference occurrence through a slot without decoration
(`refOcc_child`), and the membership of the child slots (`mem_flatSlots_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **A child slot of a later flattened parent is one of the slots of the child.** -/
theorem mem_flatSlots_of {X i c : ℕ} (hXi : X < i) (hi : i < Cat.n0 r.program)
    (hs : (Record.slotOf Cat K r i c).map Prod.fst = some X) (hc : c = 0 ∨ c = 1) :
    (i, c) ∈ Record.flatSlots Cat K r X := by
  simp only [Record.flatSlots, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map, decide_eq_true_eq]
  refine ⟨i, ⟨hi, hXi⟩, c, ⟨by rcases hc with rfl | rfl <;> simp, hs⟩, rfl⟩

/-- **The parent found through a slot without decoration** when it is the only parent. -/
theorem plainParent_of_unique {X i c : ℕ} (hu : Record.flatSlots Cat K r X = [(i, c)])
    (hd : Record.isDecoNode Cat K r i = false) (hi : (Record.chainOfF Cat K r i).isSome) :
    Record.plainParent Cat K r X = some (i, c) := by
  unfold Record.plainParent
  rw [hu]
  simp [hd, hi]

/-- **The reference occurrence through a slot without decoration** is the reference occurrence of the parent seen
through the slot. -/
theorem refOcc_child {X i c : ℕ} {s : ℕ × ℕ × Bool} (hp : Record.plainParent Cat K r X = some (i, c))
    (hs : Record.slotOf Cat K r i c = some s) :
    Record.refOcc Cat K r X =
      subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 (Record.refOcc Cat K r i) := by
  obtain ⟨-, h1, h2, -⟩ := plainParent_spec Cat K r hp
  have h : Record.refOccF Cat K r (Cat.n0 r.program + 1) X =
      subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 (Record.refOccF Cat K r (Cat.n0 r.program) i) := by
    rw [Record.refOccF, hp]
    simp only [hs]
  unfold Record.refOcc
  rw [h, refOccF_fuel Cat K r (Cat.n0 r.program) i (Cat.n0 r.program) (Cat.n0 r.program + 1) (by omega) (by omega)
    (by omega) (by omega) (by omega)]

section Values

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The value from the first end of a ribbon to the place where the first end of the ribbon of a parent arrives
through its slot** joins them (`e_{X,i}`). -/
theorem blockChainOK_slotEnd [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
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
      Record.ChainSpec Cat K r X C) (y : List (Fin d)) {X i c : ℕ} {C Ci : Chain} {s : ℕ × ℕ × Bool}
    (hX : X < Cat.n0 r.program) (hC : Record.chainOfF Cat K r X = some C) (hmem : (i, c) ∈ Record.flatSlots Cat K r X)
    (hCi : Record.chainOfF Cat K r i = some Ci) (hs : Record.slotOf Cat K r i c = some s) :
    BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X C.2.1
      (subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1)
      (listHom hτ.act hτ.mul (Record.slotEnd Cat K TL hτ code r y X i c)) := by
  by_cases hL : Record.flen Cat K r X = 0
  · intro p hp
    have : ((Record.tws Cat K r).word X).length = 0 := hL
    omega
  have spec := hspec X C hX (by omega) hC
  obtain ⟨k, pc, hk, hkp, hpsrc⟩ := slotPieceIdx_some Cat K r hC hmem (by rw [hCi]; rfl)
  have hklt : k < C.1.length := (List.getElem?_eq_some_iff.mp hkp).1
  have hck : C.1.getD k dfltPiece = pc := by
    rw [List.getD_eq_getElem?_getD, hkp]; rfl
  obtain ⟨-, hpieces⟩ := blockChainOK_ribbon Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
    (Cat.n0 r.program - X) X le_rfl hX C hC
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

/-- **The member of a direct root joins the reference occurrence to it** (`a_o = prefix(o) · t_X⁻¹`). -/
theorem blockChainOK_member [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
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
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d))
    {X : ℕ} (hX : X < Cat.n0 r.program) {C : Chain} (hC : Record.chainOfF Cat K r X = some C) {B : OccBlock}
    (hB : B ∈ Record.directRoots Cat K r X) :
    BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X (Record.refOcc Cat K r X) B
      (listHom hτ.act hτ.mul (Record.memberValD Cat K TL hτ code r y X B)) := by
  have hm : PieceSrc.root B ∈ C.1.map Piece.src := by
    rw [(chainOfF_srcs Cat K r hC).mem_iff]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl ⟨B, hB, rfl⟩
  obtain ⟨pc, hpc, hps⟩ := List.mem_map.mp hm
  have hfind : (C.1.findIdx? fun q => q.src == .root B).isSome := by
    rw [List.findIdx?_isSome]
    exact List.any_eq_true.mpr ⟨pc, hpc, by simp [hps]⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hfind
  obtain ⟨hlt, hkp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  have hroot : C.1[k].src = .root B := by simpa using hkp
  have hidx : Record.rootPieceIdx Cat K r X B = some k := by
    unfold Record.rootPieceIdx; rw [hC]; exact hk
  obtain ⟨-, hpieces⟩ := blockChainOK_ribbon Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
    (Cat.n0 r.program - X) X le_rfl hX C hC
  obtain ⟨hk1, -⟩ := hpieces k hlt
  have hck : C.1.getD k dfltPiece = C.1[k] := List.getD_eq_getElem _ _ hlt
  have hends : Record.pieceEndsD Cat K r X C.1[k] = (B, B) := by
    revert hroot
    generalize C.1[k] = pc'
    intro hroot
    obtain ⟨src, fl⟩ := pc'
    simp only at hroot
    subst hroot
    unfold Record.pieceEndsD Record.pieceEnds
    cases fl <;> rfl
  rw [hck, hends] at hk1
  have hrc := blockChainOK_refCorr Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
    (Cat.n0 r.program + 1) X (by omega) hX C hC
  have := BlockChainOK.trans code act passes (fun _ => rfl) (fun _ => rfl) hσ hdualL hds hrc.symm hk1
  unfold Record.memberValD Record.prefixVal
  rw [hidx]
  simp only [map_mul, map_inv]
  exact this

end Values

end SymPlGH.Paper.Section14Record

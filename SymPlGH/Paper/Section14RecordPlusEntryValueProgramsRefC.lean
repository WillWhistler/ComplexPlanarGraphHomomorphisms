module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRibbonL

/-!
# The corrections, the ends and the prefixes of the ribbons from the tuples (Section 14.10, Lemma 14.47;
Lemma 14.37)

The parent of a node through a slot without decoration (`plainParentC`), the places of a slot and of an occurrence in
the ribbon of a node (`slotPieceIdxC`, `rootPieceIdxC`), the values from the first end of a ribbon to the ends of its
pieces (`endValC`, `prefixValC`, read off `scanC` at the table of the ribbons at fuel `n0 + 1`), the value `e_{X,i}`
(`slotEndC`) and the corrections (`refAtC'`) are read off the contexts of the values; at a record they are those of
`D⁺` (`plainParentC_eq`, `slotEndC_eq`, `prefixValC_eq`, `refAtC'_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (wordLens)

theorem findIdx?_mapIdx {α : Type} (p : α → Bool) : ∀ (l : List α) (k0 : ℕ),
    (((l.mapIdx fun k a => (k + k0, a)).filter fun z => p z.2).head?).map Prod.fst = (l.findIdx? p).map (· + k0)
  | [], _ => rfl
  | a :: l, k0 => by
      rw [List.mapIdx_cons, List.findIdx?_cons]
      by_cases h : p a
      · simp [h]
      · simp only [h, List.filter_cons, Bool.false_eq_true, ite_false, Zero.zero, Nat.zero_add]
        have := findIdx?_mapIdx p l (k0 + 1)
        have e : (fun i (a : α) => (i + 1 + k0, a)) = (fun k (a : α) => (k + (k0 + 1), a)) := by
          funext k a; congr 1; omega
        rw [e, this, Option.map_map]
        congr 1
        funext x
        simp only [Function.comp_apply]
        omega

section RefC

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- Whether the node `i` of a word program is a decoration node, from its code. -/
def isDecoC (ws : WordProgram) (i : ℕ) : Bool :=
  decide ((SymPlGH.Record.Direct.wordNodeCode (ws.getD i .empty)).1 = 3) &&
    decide ((SymPlGH.Record.Direct.wordNodeCode (ws.getD i .empty)).2.2 = i)

theorem isDecoC_eq (r : Record) (i : ℕ) : isDecoC (Record.tws Cat K r) i = Record.isDecoNode Cat K r i := by
  unfold isDecoC Record.isDecoNode
  cases (Record.tws Cat K r).getD i .empty with
  | empty => rfl
  | letter a o => cases o <;> rfl
  | cat x y => by_cases h : y = i <;> simp [SymPlGH.Record.Direct.wordNodeCode, h]
  | dual x => rfl

/-- **The parent through a slot without decoration**, from the context of the chains. -/
def plainParentC (cc : CCtx) (X : ℕ) : Option (ℕ × ℕ) :=
  (flatSlotsP.run (X, cc)).find? fun ic => !isDecoC cc.1 ic.1 && ((chainOfFP P.R.signature).run (ic.1, cc)).isSome

theorem plainParentC_eq (r : Record) (X : ℕ) :
    plainParentC (P := P) (Record.cctx Cat K r) X = Record.plainParent Cat K r X := by
  unfold plainParentC Record.plainParent Record.cctx cctxOf
  rw [flatSlotsP_run _ _ _ _ (n0_le_tws Cat K r), ← flatSlots_eq]
  congr 1
  funext ic
  rw [isDecoC_eq]
  have h := chainOfFP_record Cat K r ic.1
  unfold Record.cctx cctxOf at h
  rw [h]
  cases Record.chainOfF Cat K r ic.1 <;> rfl

/-- The place of the piece of the slot `c` of the parent `i` in the ribbon of `X`, from the tuples. -/
def slotPieceIdxC (cc : CCtx) (X i c : ℕ) : Option ℕ :=
  (pcsC (P := P) cc X).findIdx? fun pc => pc.1.1 && decide (pc.1.2.2.1 = i) && decide (pc.1.2.2.2 = c)

/-- The place of the piece of the occurrence tuple `Bc` in the ribbon of `X`. -/
def rootPieceIdxC (cc : CCtx) (X : ℕ) (Bc : OB) : Option ℕ :=
  (pcsC (P := P) cc X).findIdx? fun pc => !pc.1.1 && decide (pc.1.2.1.1 = Bc.1) && decide (pc.1.2.1.2.1 = Bc.2.1) &&
    decide (pc.1.2.1.2.2.1 = Bc.2.2.1) && (pc.1.2.1.2.2.2 == Bc.2.2.2)

theorem slotPieceIdxC_eq (r : Record) (X i c : ℕ) :
    slotPieceIdxC (P := P) (Record.cctx Cat K r) X i c = Record.slotPieceIdx Cat K r X i c := by
  unfold slotPieceIdxC Record.slotPieceIdx
  rw [pcsC_record, List.findIdx?_map]
  congr 1
  funext p
  rcases p with ⟨src, fl⟩
  cases src with
  | root B => simp [Piece.code, PieceSrc.code]
  | slot i' c' =>
      by_cases h : i' = i ∧ c' = c
      · obtain ⟨rfl, rfl⟩ := h; simp [Piece.code, PieceSrc.code]
      · have hne : PieceSrc.slot i' c' ≠ PieceSrc.slot i c := by intro e; cases e; exact h ⟨rfl, rfl⟩
        have hb : (PieceSrc.slot i' c' == PieceSrc.slot i c) = false := by simpa using hne
        rw [hb]
        by_cases h1 : i' = i <;> simp_all [Piece.code, PieceSrc.code]

theorem rootPieceIdxC_eq (r : Record) (X : ℕ) (B : OccBlock) :
    rootPieceIdxC (P := P) (Record.cctx Cat K r) X B.code = Record.rootPieceIdx Cat K r X B := by
  unfold rootPieceIdxC Record.rootPieceIdx
  rw [pcsC_record, List.findIdx?_map]
  congr 1
  funext p
  rcases p with ⟨src, fl⟩
  cases src with
  | root B' =>
      by_cases h : B' = B
      · subst h; simp [Piece.code, PieceSrc.code]
      · have h' : B'.code ≠ B.code := fun e => h (OccBlock.code_injective e)
        have hb : (PieceSrc.root B' == PieceSrc.root B) = false := by simpa using h
        rw [hb]
        obtain ⟨l1, p1, o1, r1⟩ := B'
        obtain ⟨l2, p2, o2, r2⟩ := B
        simp only [OccBlock.code, ne_eq, Prod.mk.injEq, not_and] at h'
        simp only [Piece.code, PieceSrc.code, OccBlock.code]
        by_cases e1 : l1 = l2 <;> by_cases e2 : p1 = p2 <;> by_cases e3 : o1 = o2 <;> cases r1 <;> cases r2 <;>
          simp_all [Piece.code, PieceSrc.code, OccBlock.code]
  | slot i c => simp [Piece.code, PieceSrc.code]

/-- **The value from the first end of the ribbon of `X` to the first end of its piece `k`.** -/
def prefixValC (cx : SVC G VG) (cc : CCtx) (rv : List VG) (X k : ℕ) : VG :=
  ((scanC TL hτ cx cc rv X).getD k (1, 1)).1

/-- **The value from the first end of the ribbon of `X` to the end of its piece `k` where the parent arrives.** -/
def endValC (cx : SVC G VG) (cc : CCtx) (rv : List VG) (X k : ℕ) : VG :=
  let v := (scanC TL hτ cx cc rv X).getD k (1, 1)
  if ((pcsC (P := P) cc X).getD k ((false, ob0, (0, 0)), false)).2 then v.2 else v.1

/-- **The value `e_{X,i}`** from the tuples. -/
def slotEndC (cx : SVC G VG) (cc : CCtx) (rv : List VG) (X i c : ℕ) : VG :=
  match slotPieceIdxC (P := P) cc X i c with
  | some k => endValC TL hτ cx cc rv X k
  | none => 1

theorem scanC_pieceVals (r : Record) (y : List (Fin d)) (X : ℕ) :
    scanC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1)) X =
      Record.pieceVals Cat K (Record.stepVal Cat K TL hτ code r y) r X := by
  rw [scanC_eq, pieceVals_eq]

theorem prefixValC_eq (r : Record) (y : List (Fin d)) (X k : ℕ) :
    prefixValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1)) X k =
      Record.prefixVal Cat K (Record.stepVal Cat K TL hτ code r y) r X k := by
  unfold prefixValC Record.prefixVal
  rw [scanC_pieceVals]

theorem endValC_eq (r : Record) (y : List (Fin d)) (X k : ℕ) :
    endValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1)) X k =
      Record.endVal Cat K (Record.stepVal Cat K TL hτ code r y) r X k := by
  unfold endValC Record.endVal
  rw [scanC_pieceVals, pcsC_record]
  simp only []
  have hg : ((Record.ribPieces Cat K r X).map Piece.code).getD k ((false, ob0, (0, 0)), false) =
      (((Record.chainOfF Cat K r X).map Prod.fst |>.getD []).getD k ⟨.root ⟨0, 0, 0, false⟩, false⟩).code := by
    unfold Record.ribPieces
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ((Record.chainOfF Cat K r X).map Prod.fst |>.getD [])[k]? <;> rfl
  rw [hg]
  rfl

theorem slotEndC_eq (r : Record) (y : List (Fin d)) (X i c : ℕ) :
    slotEndC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1)) X i c =
      Record.slotEnd Cat K TL hτ code r y X i c := by
  unfold slotEndC Record.slotEnd
  rw [slotPieceIdxC_eq]
  cases Record.slotPieceIdx Cat K r X i c with
  | none => rfl
  | some k => exact endValC_eq Cat K TL hτ code r y X k

/-- **The correction of a node**, the corrections of the parents read off a table, from the tuples. -/
def refAtC' (cx : SVC G VG) (cc : CCtx) (rv tab : List VG) (X : ℕ) : VG :=
  match plainParentC (P := P) cc X with
  | some (i, c) => tab.getD i 1 * slotEndC TL hτ cx cc rv X i c
  | none => 1

theorem refAtC'_eq (r : Record) (y : List (Fin d)) (tab : List VG) (X : ℕ) :
    refAtC' TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1)) tab X =
      refAt Cat K TL hτ code r y tab X := by
  unfold refAtC' refAt
  rw [plainParentC_eq]
  cases Record.plainParent Cat K r X with
  | none => rfl
  | some ic =>
      obtain ⟨i, c⟩ := ic
      simp only []
      rw [slotEndC_eq]

end RefC

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesNames
public import SymPlGH.Paper.Section14RecordPlusEntryValuesFacts

/-!
# The decorated program of `D⁺` on the flattened nodes (Section 14.10, Lemma 14.47; Lemma 14.37)

On the flattened nodes (addresses below `n0`), the decorated program of the expansion of a closed record
(`Record.plusDecoProgram`) erases to the program of the tagged expansion (`tws_getD_eq_erase`), its words have the
lengths of the words of that program (`length_word_plusDeco`), a decoration node carries its own address
(`plusDeco_node_deco`) and the second part of a concatenation is earlier (`plusDeco_node_cat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)

include hflat in
theorem n0_eq_decoFlat : Cat.n0 r.program = (decoFlat wl (Record.plusLab Cat wl K r) r.program).length := by
  unfold PlusCatalogue.n0
  rw [hflat, ← eraseDecorated_decoFlat wl (Record.plusLab Cat wl K r) r.program]
  simp [eraseDecorated]

include hflat in
theorem plusDeco_node_flat {X : ℕ} (hX : X < Cat.n0 r.program) :
    (Record.plusDecoProgram Cat wl K r).node X = (decoFlat wl (Record.plusLab Cat wl K r) r.program).getD X .empty := by
  rw [n0_eq_decoFlat Cat wl K r hflat] at hX
  unfold DecoProgram.node Record.plusDecoProgram plusDeco
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hX, ← List.getD_eq_getElem?_getD]

include hflat in
/-- **The program of the tagged expansion is the erasure of the decorated program.** -/
theorem tws_getD_eq_erase {X : ℕ} (hX : X < Cat.n0 r.program) :
    (Record.tws Cat K r).getD X .empty = ((Record.plusDecoProgram Cat wl K r).node X).eraseAt X := by
  have hl : X < (Record.plusDecoProgram Cat wl K r).length := by
    rw [n0_eq_decoFlat Cat wl K r hflat] at hX
    unfold Record.plusDecoProgram plusDeco
    simp only [List.length_append]; omega
  have he := eraseDecorated_recordPlusDeco Cat wl K r hflat
  show (Cat.plusProgram r.program).getD X .empty = _
  rw [← he]
  unfold eraseDecorated DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hl, List.getD_eq_getElem _ _ hl]
  rfl

include hflat in
/-- **The words of the decorated program have the lengths of the words of the tagged expansion.** -/
theorem length_word_plusDeco (X : ℕ) :
    ((Record.plusDecoProgram Cat wl K r).word X).length = Record.flen Cat K r X := by
  unfold Record.flen
  rw [← List.length_map (f := Prod.fst), word_eraseDecorated, eraseDecorated_recordPlusDeco Cat wl K r hflat]
  rfl

theorem plusDeco_node_deco {X h a : ℕ}
    (hn : (Record.plusDecoProgram Cat wl K r).node X = .deco h a) : h = X := by
  unfold DecoProgram.node at hn
  rw [List.getD_eq_getElem?_getD] at hn
  cases hg : (Record.plusDecoProgram Cat wl K r)[X]? with
  | none => rw [hg] at hn; cases hn
  | some n =>
      rw [hg] at hn
      simp only [Option.getD_some] at hn
      subst hn
      exact (plusDeco_deco wl Cat _ _ hg).1

include hflat in
theorem plusDeco_node_cat {X a b : ℕ} (hX : X < Cat.n0 r.program)
    (hn : (Record.plusDecoProgram Cat wl K r).node X = .cat a b) : b < X := by
  rw [plusDeco_node_flat Cat wl K r hflat hX] at hn
  rw [n0_eq_decoFlat Cat wl K r hflat] at hX
  rw [List.getD_eq_getElem _ _ hX] at hn
  exact decoFlat_cat wl _ _ (by rw [List.getElem?_eq_getElem hX, hn])

/-! ## The names -/

section Names

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The product of the values of a list of decorations**, outermost first. -/
def Record.decoProd (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (l : List ℕ) :
    RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  (l.map (Record.decoValD Cat K TL hτ code r y startVal)).prod

/-- The default decorated letter. -/
def dfltDecoLetter : DecoLetter := ((0, false), (0, 0), [])

omit hflat in
/-- **A chain to a letter of a child at its reference occurrence is a chain to the letter of the parent** at the
place of the child, when the child is attached to the parent through a slot without decoration. -/
theorem chain_child {X i c : ℕ} {s : ℕ × ℕ × Bool} (hp : Record.plainParent Cat K r X = some (i, c))
    (hs : Record.slotOf Cat K r i c = some s) (hlen : s.2.1 + Record.flen Cat K r X ≤ Record.flen Cat K r i) {q : ℕ}
    (hq : q < Record.flen Cat K r X) (y : List (Fin d)) {x₀ : ℕ × ℕ} {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h : PairChainOK TL code act (EvenProg.inPC TL P.X (Record.tws Cat K r)) (EvenProg.outPC TL P.X (Record.tws Cat K r))
      P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀
      (blockLetter (Record.tws Cat K r) X (Record.refOcc Cat K r X) q) Φ) :
    PairChainOK TL code act (EvenProg.inPC TL P.X (Record.tws Cat K r)) (EvenProg.outPC TL P.X (Record.tws Cat K r))
      P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀
      (blockLetter (Record.tws Cat K r) i (Record.refOcc Cat K r i)
        (s.2.1 + if s.2.2 then Record.flen Cat K r X - 1 - q else q)) Φ := by
  rw [refOcc_child Cat K r hp hs, blockLetter_subBlockV s.2.1 s.2.2 _ hq hlen] at h
  exact h

/-- **The names of the letters of a flattened node at its reference occurrence**: every letter is joined to the
reader of the start of its run by a chain of letters whose transport follows the product of the values of the
decorations on its path. -/
def NamesAt (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (X : ℕ) : Prop :=
  ∀ p < Record.flen Cat K r X, ∃ x₀, (x₀, ((Record.plusDecoProgram Cat wl K r).word X |>.getD p dfltDecoLetter).2.1.1) ∈
      varLetters (Record.plusD Cat K r) 0 0 ∧
    PairChainOK TL code act (EvenProg.inPC TL P.X (Record.tws Cat K r)) (EvenProg.outPC TL P.X (Record.tws Cat K r))
      P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀
      (blockLetter (Record.tws Cat K r) X (Record.refOcc Cat K r X) p)
      (listHom hτ.act hτ.mul (Record.decoProd Cat K r TL hτ code y startVal
        ((Record.plusDecoProgram Cat wl K r).word X |>.getD p dfltDecoLetter).2.2))


include hflat in
/-- **The names at a decoration node** (Lemma 14.47, `ν_X = b · ν_Y`): from the names of its child at its
reference occurrence (or, at a leaf of a spelling, from the start of its run), through the value of the
decoration. -/
theorem namesAt_deco [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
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
    (hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome))
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (hstart : ∀ ℓ, ℓ < Cat.n0 r.program → Record.isLetterNode Cat K r ℓ = true → ∀ C,
      Record.chainOfF Cat K r ℓ = some C → ∃ x₀,
        (x₀, ((Record.plusDecoProgram Cat wl K r).word ℓ |>.getD 0 dfltDecoLetter).2.1.1) ∈
          varLetters (Record.plusD Cat K r) 0 0 ∧
        PairChainOK TL code act (EvenProg.inPC TL P.X (Record.tws Cat K r)) (EvenProg.outPC TL P.X (Record.tws Cat K r))
          P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀
          (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) (listHom hτ.act hτ.mul (startVal ℓ)))
    {X h a : ℕ} (hX : X < Cat.n0 r.program) (hn : (Record.plusDecoProgram Cat wl K r).node X = .deco h a)
    {C : Chain} (hC : Record.chainOfF Cat K r X = some C)
    (ih : ∀ a' < X, Record.isLetterNode Cat K r a' = false → ∀ C', Record.chainOfF Cat K r a' = some C' →
      NamesAt Cat wl K r TL hτ code passes y startVal a') :
    NamesAt Cat wl K r TL hτ code passes y startVal X := by
  intro p hp
  have hh := plusDeco_node_deco Cat wl K r hn
  subst hh
  set Pd := Record.plusDecoProgram Cat wl K r with hPd
  set ws := Record.tws Cat K r with hws
  have hin : ∀ s, EvenProg.inPC TL P.X ws s = wordPerm TL.σ (inLettersC P.X ws s) := fun _ => rfl
  have hout : ∀ s, EvenProg.outPC TL P.X ws s = wordPerm TL.σ (outLettersC P.X ws s) := fun _ => rfl
  have hword : Pd.word h = (if a < h then Pd.word a else []).map (DecoLetter.decorate h) := by
    rw [DecoProgram.word_eq_node, hn]; rfl
  have hlenX := length_word_plusDeco Cat wl K r hflat h
  by_cases ha : a < h
  swap
  · rw [hword, if_neg ha] at hlenX; simp at hlenX; omega
  rw [if_pos ha] at hword
  have htws : ws.getD h .empty = .cat a h := by rw [tws_getD_eq_erase Cat wl K r hflat hX, hn]; rfl
  have hslot : Record.slotOf Cat K r h 0 = some (a, 0, false) := by
    unfold Record.slotOf; rw [htws]; rfl
  have hmem : (h, 0) ∈ Record.flatSlots Cat K r a :=
    mem_flatSlots_of Cat K r ha hX (by rw [hslot]; rfl) (Or.inl rfl)
  have hflenX : Record.flen Cat K r h = Record.flen Cat K r a := by
    unfold Record.flen; rw [cat_facts htws, if_pos ha, if_neg (lt_irrefl h), List.append_nil]
  have hpa : p < Record.flen Cat K r a := by omega
  -- the occurrences of the child
  have spec := hspec h C hX (by omega) hC
  have hoccX : OccAt ws (Record.plusTagged Cat K r).2 h C.2.1 :=
    (spec.cover _).mpr (List.mem_of_head? spec.path.1)
  have hSlot : SlotAt ws h a 0 false := Or.inl ⟨a, h, htws, Or.inl ⟨rfl, ha, rfl, rfl⟩⟩
  have hoccA := occAt_subBlock ws hSlot hoccX
  obtain ⟨Ca, hCa⟩ := Option.isSome_iff_exists.mp ((hiff a (by omega) (by omega)).mp ⟨_, hoccA⟩)
  have hlen0 : 0 + Record.flen Cat K r a ≤ Record.flen Cat K r h := by omega
  -- the three blocks of the value of the decoration
  have hse := blockChainOK_slotEnd Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y (by omega) hCa
    hmem hC hslot
  have hrc := blockChainOK_refCorr Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
    (Cat.n0 r.program + 1) h (by omega) hX C hC
  have hrcp := BlockChainOK.subBlock code act passes (Q := a) (dd := 0) (b := false) hlen0 hrc
  have hpl : ∀ q, q < Record.flen Cat K r a → blockLetter ws a (subBlock (ws.word h).length 0 (ws.word a).length
      false (Record.refOccF Cat K r (Cat.n0 r.program + 1) h)) q = blockLetter ws h (Record.refOcc Cat K r h) q := by
    intro q hq
    rw [blockLetter_subBlockV 0 false _ hq hlen0]
    simp only [Record.refOcc, Bool.false_eq_true, ite_false, Nat.zero_add]
    rfl
  have hletter : (Pd.word h).getD p dfltDecoLetter = DecoLetter.decorate h ((Pd.word a).getD p dfltDecoLetter) := by
    rw [hword, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by
      rw [length_word_plusDeco Cat wl K r hflat]; exact hpa)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p < (Pd.word a).length by
      rw [length_word_plusDeco Cat wl K r hflat]; exact hpa)]
  rw [hletter]
  simp only [DecoLetter.decorate]
  have hdv : Record.decoValD Cat K TL hτ code r y startVal h = Record.refCorr Cat K TL hτ code r y h *
      Record.slotEnd Cat K TL hτ code r y a h 0 *
      (if Record.isLetterNode Cat K r a then startVal a else (Record.refCorr Cat K TL hτ code r y a)⁻¹) := by
    unfold Record.decoValD; rw [htws]
  by_cases hla : Record.isLetterNode Cat K r a = true
  · -- a leaf of a spelling: the start of the run
    have hla' := hla
    unfold Record.isLetterNode at hla'
    split at hla'
    swap
    · cases hla'
    rename_i x o hx
    have hta : ws.getD a .empty = ((Pd.node a).eraseAt a) := tws_getD_eq_erase Cat wl K r hflat (by omega)
    rw [hx] at hta
    obtain ⟨q, hq⟩ : ∃ q, Pd.node a = .letter q := by
      cases hpn : Pd.node a with
      | letter q => exact ⟨q, rfl⟩
      | _ => rw [hpn] at hta; simp [DecoNode.eraseAt] at hta
    have hwa : Pd.word a = [(q.1, q.2, [])] := by rw [DecoProgram.word_eq_node, hq]; rfl
    have hfa : Record.flen Cat K r a = 1 := by
      rw [← length_word_plusDeco Cat wl K r hflat, hwa]; rfl
    have hp0 : p = 0 := by omega
    subst hp0
    obtain ⟨x₀, hv, hch⟩ := hstart a (by omega) hla Ca hCa
    refine ⟨x₀, hv, ?_⟩
    have h1 := hch.trans code act passes hin hout hσ hdualL hds (hse 0 (by omega))
    have h2 := h1.trans code act passes hin hout hσ hdualL hds (hrcp 0 (by omega))
    rw [hpl 0 (by omega)] at h2
    rw [hwa]
    simp only [List.getD_cons_zero, Record.decoProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hdv, hla, ite_true, map_mul]
    simpa only [map_mul, mul_assoc, Record.refCorr] using h2
  · -- an inner node: its names, back to the first end of its ribbon
    have hla' : Record.isLetterNode Cat K r a = false := by simpa using hla
    obtain ⟨x₀, hv, hch⟩ := ih a ha hla' Ca hCa p hpa
    refine ⟨x₀, hv, ?_⟩
    have hrca := blockChainOK_refCorr Cat K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
      (Cat.n0 r.program + 1) a (by omega) (by omega) Ca hCa
    have h0 := (hrca p hpa).symm
    have h1 := hch.trans code act passes hin hout hσ hdualL hds h0
    have h2 := h1.trans code act passes hin hout hσ hdualL hds (hse p hpa)
    have h3 := h2.trans code act passes hin hout hσ hdualL hds (hrcp p hpa)
    rw [hpl p hpa] at h3
    simp only [Record.decoProd, List.map_cons, List.prod_cons, hdv, hla', Bool.false_eq_true, ite_false,
      map_mul, map_inv]
    simpa only [map_mul, map_inv, mul_assoc, Record.refOcc, Record.refCorr, Record.decoProd] using h3

include hflat in
/-- **The names through a slot without decoration**: a child attached to a node through a slot without decoration,
with a chain, inherits the names of the node at its reference occurrence. -/
theorem namesAt_child [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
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
    (hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome))
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (hblk : ∀ X i c, (i, c) ∈ Record.flatSlots Cat K r X → Record.isDecoNode Cat K r i = false →
      Record.flatSlots Cat K r X = [(i, c)])
    (hletter : ∀ a i c, Record.isLetterNode Cat K r a = true → (i, c) ∈ Record.flatSlots Cat K r a →
      Record.isDecoNode Cat K r i = true)
    {X a c d : ℕ} {b : Bool} (hX : X < Cat.n0 r.program) {C : Chain} (hC : Record.chainOfF Cat K r X = some C)
    (hdX : Record.isDecoNode Cat K r X = false) (haX : a < X) (hs : Record.slotOf Cat K r X c = some (a, d, b))
    (hc : c = 0 ∨ c = 1) (hSlot : SlotAt (Record.tws Cat K r) X a d b) {q : ℕ} (hq : q < Record.flen Cat K r a)
    (ih : ∀ a' < X, Record.isLetterNode Cat K r a' = false → ∀ C', Record.chainOfF Cat K r a' = some C' →
      NamesAt Cat wl K r TL hτ code passes y startVal a') :
    ∃ x₀, (x₀, ((Record.plusDecoProgram Cat wl K r).word a |>.getD q dfltDecoLetter).2.1.1) ∈
        varLetters (Record.plusD Cat K r) 0 0 ∧
      PairChainOK TL code act (EvenProg.inPC TL P.X (Record.tws Cat K r)) (EvenProg.outPC TL P.X (Record.tws Cat K r))
        P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀
        (blockLetter (Record.tws Cat K r) X (Record.refOcc Cat K r X)
          (d + if b then Record.flen Cat K r a - 1 - q else q))
        (listHom hτ.act hτ.mul (Record.decoProd Cat K r TL hτ code y startVal
          ((Record.plusDecoProgram Cat wl K r).word a |>.getD q dfltDecoLetter).2.2)) := by
  have hmem : (X, c) ∈ Record.flatSlots Cat K r a := mem_flatSlots_of Cat K r haX hX (by rw [hs]; rfl) hc
  have hu := hblk a X c hmem hdX
  have hpp := plainParent_of_unique Cat K r hu hdX (by rw [hC]; rfl)
  have hla : Record.isLetterNode Cat K r a = false := by
    cases h : Record.isLetterNode Cat K r a
    · rfl
    · have := hletter a X c h hmem; rw [hdX] at this; cases this
  have hlen := slotOf_len Cat K r hs haX
  have hflX : 0 < Record.flen Cat K r X := by simp only at hlen; omega
  have spec := hspec X C hX hflX hC
  have hoccX : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X C.2.1 :=
    (spec.cover _).mpr (List.mem_of_head? spec.path.1)
  have hoccA := occAt_subBlock (Record.tws Cat K r) hSlot hoccX
  obtain ⟨Ca, hCa⟩ := Option.isSome_iff_exists.mp ((hiff a (by omega) (by omega)).mp ⟨_, hoccA⟩)
  obtain ⟨x₀, hv, hch⟩ := ih a haX hla Ca hCa q hq
  exact ⟨x₀, hv, chain_child Cat K r TL code passes hpp hs hlen hq y hch⟩

include hflat in
/-- **The names of the letters of the decorated program of `D⁺`** (Lemma 14.47): every flattened node with
a chain that is not a leaf of a spelling has, at its reference occurrence, every letter joined to the reader of the
start of its run by a chain of letters whose transport follows the product of the values of the decorations on its
path. -/
theorem namesAt_all [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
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
    (hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome))
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (hblk : ∀ X i c, (i, c) ∈ Record.flatSlots Cat K r X → Record.isDecoNode Cat K r i = false →
      Record.flatSlots Cat K r X = [(i, c)])
    (hletter : ∀ a i c, Record.isLetterNode Cat K r a = true → (i, c) ∈ Record.flatSlots Cat K r a →
      Record.isDecoNode Cat K r i = true)
    (hstart : ∀ ℓ, ℓ < Cat.n0 r.program → Record.isLetterNode Cat K r ℓ = true → ∀ C,
      Record.chainOfF Cat K r ℓ = some C → ∃ x₀,
        (x₀, ((Record.plusDecoProgram Cat wl K r).word ℓ |>.getD 0 dfltDecoLetter).2.1.1) ∈
          varLetters (Record.plusD Cat K r) 0 0 ∧
        PairChainOK TL code act (EvenProg.inPC TL P.X (Record.tws Cat K r)) (EvenProg.outPC TL P.X (Record.tws Cat K r))
          P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀
          (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) (listHom hτ.act hτ.mul (startVal ℓ))) :
    ∀ X, X < Cat.n0 r.program → Record.isLetterNode Cat K r X = false → ∀ C, Record.chainOfF Cat K r X = some C →
      NamesAt Cat wl K r TL hτ code passes y startVal X := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
  intro hX hlX C hC p hp
  set Pd := Record.plusDecoProgram Cat wl K r with hPd
  set ws := Record.tws Cat K r with hws
  have ih' : ∀ a' < X, Record.isLetterNode Cat K r a' = false → ∀ C', Record.chainOfF Cat K r a' = some C' →
      NamesAt Cat wl K r TL hτ code passes y startVal a' := fun a' ha' hl C' hC' => ih a' ha' (by omega) hl C' hC'
  have hlenX := length_word_plusDeco Cat wl K r hflat X
  have htw := tws_getD_eq_erase Cat wl K r hflat hX
  cases hn : Pd.node X with
  | empty =>
      have : Pd.word X = [] := by rw [DecoProgram.word_eq_node, hn]; rfl
      rw [this] at hlenX; simp at hlenX; omega
  | letter q =>
      exfalso
      rw [hn] at htw
      unfold Record.isLetterNode at hlX
      rw [htw] at hlX
      cases hlX
  | deco h a =>
      exact namesAt_deco Cat wl K r hflat TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec hiff y startVal
        hstart hX hn hC ih' p hp
  | cat a b =>
      have hb := plusDeco_node_cat Cat wl K r hflat hX hn
      rw [hn] at htw
      have htws : ws.getD X .empty = .cat a b := htw
      have hdX : Record.isDecoNode Cat K r X = false := by
        unfold Record.isDecoNode; rw [htws]; simp; omega
      have hword : Pd.word X = (if a < X then Pd.word a else []) ++ Pd.word b := by
        rw [DecoProgram.word_eq_node, hn]; simp [DecoNode.read, hb]
      set la := if a < X then Record.flen Cat K r a else 0 with hla
      have hla' : (if a < X then Pd.word a else []).length = la := by
        rw [hla]
        split
        · exact length_word_plusDeco Cat wl K r hflat a
        · rfl
      by_cases hpa : p < la
      · have haX : a < X := by by_contra h; rw [hla, if_neg h] at hpa; omega
        have hpa' : p < Record.flen Cat K r a := by rw [hla, if_pos haX] at hpa; exact hpa
        have hs : Record.slotOf Cat K r X 0 = some (a, 0, false) := by unfold Record.slotOf; rw [htws]; rfl
        obtain ⟨x₀, hv, hch⟩ := namesAt_child Cat wl K r hflat TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec
          hiff y startVal hblk hletter hX hC hdX haX hs (Or.inl rfl)
          (Or.inl ⟨a, b, htws, Or.inl ⟨rfl, haX, rfl, rfl⟩⟩) hpa' ih'
        have hl : (Pd.word X).getD p dfltDecoLetter = (Pd.word a).getD p dfltDecoLetter := by
          rw [hword, if_pos haX, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
            rw [length_word_plusDeco Cat wl K r hflat]; exact hpa'), ← List.getD_eq_getElem?_getD]
        rw [hl]
        refine ⟨x₀, hv, ?_⟩
        simpa using hch
      · have hpb : p - la < Record.flen Cat K r b := by
          rw [hword, List.length_append, hla', length_word_plusDeco Cat wl K r hflat] at hlenX; omega
        have hs : Record.slotOf Cat K r X 1 = some (b, la, false) := by unfold Record.slotOf; rw [htws]; rfl
        obtain ⟨x₀, hv, hch⟩ := namesAt_child Cat wl K r hflat TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec
          hiff y startVal hblk hletter hX hC hdX hb hs (Or.inr rfl)
          (Or.inl ⟨a, b, htws, Or.inr ⟨rfl, hb, by rw [hla], rfl⟩⟩) hpb ih'
        have hl : (Pd.word X).getD p dfltDecoLetter = (Pd.word b).getD (p - la) dfltDecoLetter := by
          rw [hword, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hla']; omega), hla',
            ← List.getD_eq_getElem?_getD]
        rw [hl]
        refine ⟨x₀, hv, ?_⟩
        have : la + (p - la) = p := by omega
        simpa [this] using hch
  | dual a =>
      rw [hn] at htw
      have htws : ws.getD X .empty = .dual a := htw
      have hdX : Record.isDecoNode Cat K r X = false := by unfold Record.isDecoNode; rw [htws]
      have hword : Pd.word X = ((if a < X then Pd.word a else []).reverse).map DecoLetter.dual := by
        rw [DecoProgram.word_eq_node, hn]; rfl
      by_cases haX : a < X
      swap
      · rw [hword, if_neg haX] at hlenX; simp at hlenX; omega
      have hfa : Record.flen Cat K r a = Record.flen Cat K r X := by
        rw [← length_word_plusDeco Cat wl K r hflat, ← length_word_plusDeco Cat wl K r hflat, hword, if_pos haX]
        simp only [List.length_map, List.length_reverse]
        rfl
      have hq : Record.flen Cat K r a - 1 - p < Record.flen Cat K r a := by omega
      have hs : Record.slotOf Cat K r X 0 = some (a, 0, true) := by unfold Record.slotOf; rw [htws]; rfl
      obtain ⟨x₀, hv, hch⟩ := namesAt_child Cat wl K r hflat TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec
        hiff y startVal hblk hletter hX hC hdX haX hs (Or.inl rfl) (Or.inr ⟨htws, haX, rfl, rfl⟩) hq ih'
      have hl : (Pd.word X).getD p dfltDecoLetter =
          DecoLetter.dual ((Pd.word a).getD (Record.flen Cat K r a - 1 - p) dfltDecoLetter) := by
        have hwl : (Pd.word a).length = Record.flen Cat K r a := length_word_plusDeco Cat wl K r hflat a
        rw [hword, if_pos haX, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse (by omega),
          List.getD_eq_getElem?_getD, hwl]
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hl]
      refine ⟨x₀, by simpa [DecoLetter.dual] using hv, ?_⟩
      have : Record.flen Cat K r a - 1 - (Record.flen Cat K r a - 1 - p) = p := by omega
      simpa [DecoLetter.dual, this] using hch

end Names

end SymPlGH.Paper.Section14Record

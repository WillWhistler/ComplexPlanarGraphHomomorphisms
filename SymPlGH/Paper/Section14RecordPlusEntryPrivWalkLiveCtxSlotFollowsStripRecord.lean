module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsLeaf

/-!
# The datum of a turn slot of a strip at a closed record (Section 14.10, Lemma 14.47;
Lemma 14.37)

A reference datum carries the letter of the port read, typed from the lift of the reference
(`slotLetter_selDataL_ref`); the value of a strip reads its node forwards from the lift of its first slot and backwards
from the lift of the slot after its length (`slotLetter_selDataL_stripSelN`). At a closed record, a turn coordinate
carried by the far letter `j` of a strip, at a word node off the site map, has a datum referring to the strip node,
labelled by the label of the letter `j` of the strip, with those typed letters and the value of the turn slot `j` of the
cup of `D⁺` the strip stands for (`privHsv_strip_datum`, as `privHsv_strip_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typed letters of a strip reference -/

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)
  (loT : Letter → Fin RT.letters)

/-- **The typed letter of the datum `i` of a reference** is the letter `i` of the port read, typed from the lift of
the reference. -/
theorem slotLetter_selDataL_ref (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (j a : ℕ) (b : Bool) (ls : List H) {i a' : ℕ} {t : DecoLetter}
    (h : (selDataL T lo tl hreaders₀ P (.ref j a b) ls)[i]? = some (.inl (a', t))) :
    (T.word (((decoWordAt P j b).map Prod.fst).map lo) (ls.headD 1))[i]? = some (loT t.1) := by
  simp only [selDataL, List.getElem?_map] at h
  obtain ⟨t', ht', he⟩ := Option.map_eq_some_iff.mp h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  have hf := map_fst_typedDecoPortWord (T := T) (lo := lo) (tl := tl) hmate hdual P j b (ls.headD 1)
  rw [← map_typedWordAt T lo tl loT hlo, ← hf, List.map_map, List.getElem?_map, ht']
  rfl

/-- **The typed letter of the datum `i` of the value of a strip**: at a slot below the length `K` of the node read,
the letter of the node read forwards at the lift of the first slot; at a slot `K + p'` the letter `p'` of the node read
backwards at the lift of the slot `K`. -/
theorem slotLetter_selDataL_stripSelN (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) {j : ℕ} (hK : P.len j ≠ 0) (M : ℕ) (ls : List H) {i a : ℕ}
    {t : DecoLetter} (h : (selDataL T lo tl hreaders₀ P (stripSelN (P.len j) j M) ls)[i]? = some (.inl (a, t))) :
    (i < P.len j → (T.word (((decoWordAt P j true).map Prod.fst).map lo) (ls.headD 1))[i]? = some (loT t.1)) ∧
      (P.len j ≤ i → (T.word (((decoWordAt P j false).map Prod.fst).map lo) ((ls.drop (P.len j)).headD 1))[
        i - P.len j]? = some (loT t.1)) := by
  have hl1 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P j M true ls
  have hdl : (decoSelLetters lo P (DecoSel.cat (DecoSel.ref j M true) (DecoSel.lit []) : DecoSel R₀ ℕ)).length =
      P.len j := by
    simp [decoSelLetters, length_decoWordAt]
  have hS : (stripSelN (P.len j) j M : DecoSel R₀ ℕ) =
      .cat (.cat (.ref j M true) (.lit [])) (.cat (.ref j M false) (.lit [])) := by
    unfold stripSelN; rw [if_neg hK]
  rw [hS] at h
  change ((selDataL T lo tl hreaders₀ P (.ref j M true) ls ++
      selDataL T lo tl hreaders₀ P (.lit [])
        (ls.drop (decoSelLetters lo P (DecoSel.ref j M true : DecoSel R₀ ℕ)).length)) ++
    (selDataL T lo tl hreaders₀ P (.ref j M false)
        (ls.drop (decoSelLetters lo P (DecoSel.cat (DecoSel.ref j M true) (DecoSel.lit []) : DecoSel R₀ ℕ)).length) ++
      selDataL T lo tl hreaders₀ P (.lit [])
        ((ls.drop (decoSelLetters lo P (DecoSel.cat (DecoSel.ref j M true) (DecoSel.lit []) : DecoSel R₀ ℕ)).length).drop
          (decoSelLetters lo P (DecoSel.ref j M false : DecoSel R₀ ℕ)).length)))[i]? = _ at h
  rw [hdl] at h
  have hlit : ∀ ls' : List H, (selDataL T lo tl hreaders₀ P (.lit []) ls').length = 0 := fun ls' => by
    simp [selDataL, LiftedLetters.selWordL]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [List.getElem?_append_left (by simp only [List.length_append, hl1, hlit]; omega),
      List.getElem?_append_left (by omega)] at h
    exact slotLetter_selDataL_ref T lo tl hreaders₀ P loT hmate hdual hlo j M true ls h
  · rw [List.getElem?_append_right (by simp only [List.length_append, hl1, hlit]; omega)] at h
    simp only [List.length_append, hl1, hlit, Nat.add_zero] at h
    have hl2 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P j M false (ls.drop (P.len j))
    by_cases hlt : i - P.len j < P.len j
    · rw [List.getElem?_append_left (by omega)] at h
      exact slotLetter_selDataL_ref T lo tl hreaders₀ P loT hmate hdual hlo j M false _ h
    · rw [List.getElem?_append_right (by omega)] at h
      have := (List.getElem?_eq_some_iff.mp h).1
      rw [hlit] at this
      omega

end Letters

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (slL dlL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ) (tl : Letter → G → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
  (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) (U : ℕ × ℕ → Prop) (rail : Letter → Bool) (base : ℕ)
  (lifts : List (List G)) (r : Record) (yP : List (Fin d))

set_option hygiene false in
local notation "𝐰𝐬" => Record.evalProgram Cat Ev K r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith Cat Ev K starts r).2
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I Cat Ev wl K starts slL dlL varOf r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r yP
set_option hygiene false in
local notation "𝐭𝐪" => renameMembers (· + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length)
  (privTurns (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL
    (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r) base (Record.evalWith Cat Ev K starts r).2)
set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL TL X.letterOf tl hreaders₀ (𝐭𝐪) lifts (𝐏𝐪) (𝐞𝐯) 0
set_option hygiene false in
local notation "𝐜𝐛" => Record.privCopyBase Cat Ev wl K starts slL dlL varOf r

include hmate hdual in
/-- **The datum of a turn coordinate carried by the far letter `j` of a strip**, at a word node off the site map: a
reference to the strip node at the slot `j` or `2 n - 1 - j` of the strip, labelled by the label of the letter `j` of the
strip, its typed letter the letter of the node read forwards or backwards at the lift of the first slot of that
reading, its value the value of the turn slot `j` of the cup of `D⁺` that the strip stands for. -/
theorem privHsv_strip_datum (loT : Letter → Fin RT.letters)
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hfit : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, (nodeData TL X.letterOf tl hreaders₀ (𝐭𝐪) lifts (𝐏𝐪) e).length =
      nTurns X (𝐰𝐬) letterCup e.2.2)
    (hTI : TurnsIn X (𝐰𝐬) letterCup tabTurns U (𝐞𝐯) 0 0)
    {off o l : ℕ} {s t : ℕ × Bool} (hoff : (off, o, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0)
    (hl : l ≠ Cat.transLabel) (hsl : slL l = true) (htab : tabTurns l s t = privStripTurns (𝐰𝐬) s t)
    (hns : Record.privSiteMap Cat Ev K starts r (off, o, CExpr.table l s t) = none)
    {hh o' : ℕ} {q : ℕ × Bool} (hsite : Record.privStripSite Cat Ev K starts slL r off = some (hh, o', .cup q))
    (hq : q.1 < (Record.plusDecoProgram Cat wl K r).length)
    (hYw : portWordAt (eraseDecorated (Record.plusDecoProgram Cat wl K r)) q = stripWord (portWordAt (𝐰𝐬) t))
    (hs3 : (portWordAt (𝐰𝐬) s).length = 3)
    {j m : ℕ} (hj : j < ((portWordAt (𝐰𝐬) t).length - (portWordAt (𝐰𝐬) s).length) / 2)
    (hm : ((o, (portWordAt (𝐰𝐬) s).length + j), m) ∈ turnLetters X (𝐰𝐬) letterCup tabTurns (𝐞𝐯) 0 0)
    (hu : U (o, (portWordAt (𝐰𝐬) s).length + j)) :
    ∃ (i : ℕ) (t₀ : DecoLetter),
      (i = j ∨ i = 2 * (((portWordAt (𝐰𝐬) t).length - (portWordAt (𝐰𝐬) s).length) / 2) - 1 - j) ∧
      (𝐝𝐚𝐭𝐚)[m]? = some (.inl (off + (𝐏𝐪).length, t₀)) ∧
      t₀.2.1 = Record.privStripLab Cat Ev wl K starts slL varOf r off j ∧
      (𝐏𝐪).word ((𝐜𝐛) off) = stripRefWord (((Record.plusDecoProgram Cat wl K r).word q.1).map
        (relabelLetterD fun p => (varOf p.1, p.2))) ((𝐜𝐛) off) q.2 ∧
      (𝐏𝐪).len ((𝐜𝐛) off) = ((portWordAt (𝐰𝐬) t).length - (portWordAt (𝐰𝐬) s).length) / 2 ∧
      (i < (𝐏𝐪).len ((𝐜𝐛) off) → (TL.word (((decoWordAt (𝐏𝐪) ((𝐜𝐛) off) true).map Prod.fst).map X.letterOf)
        ((lifts.getD off []).headD 1))[i]? = some (loT t₀.1)) ∧
      ((𝐏𝐪).len ((𝐜𝐛) off) ≤ i → (TL.word (((decoWordAt (𝐏𝐪) ((𝐜𝐛) off) false).map Prod.fst).map X.letterOf)
        (((lifts.getD off []).drop ((𝐏𝐪).len ((𝐜𝐛) off))).headD 1))[i - (𝐏𝐪).len ((𝐜𝐛) off)]? = some (loT t₀.1)) ∧
      turnValue G τ (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (leafOfList hτ.act hτ.mul (𝐕𝐪)) m =
        listHom hτ.act hτ.mul (Record.privStripVal Cat Ev wl K starts slL TL hτ code r yP
          (Record.startValOf Cat K TL hτ code r yP) off j) := by
  obtain ⟨i, -, hd, hLT⟩ := turnDataL_at_node TL X.letterOf tl hreaders₀ X (𝐰𝐬) letterCup tabTurns (𝐭𝐪) lifts (𝐏𝐪)
    U (𝐞𝐯) hfit hTI hoff hm hu
  set mm := ((portWordAt (𝐰𝐬) t).length - (portWordAt (𝐰𝐬) s).length) / 2 with hmm
  -- the slot
  have hi : i = j ∨ i = 2 * mm - 1 - j := by
    rcases hLT with ⟨q, hq, -⟩ | ⟨q, hq, -⟩ | ⟨l', s', t', p, hq, hp, hx, rfl⟩
    · cases hq
    · cases hq
    · simp only [CExpr.table.injEq] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      rw [htab] at hp
      simp only [Prod.mk.injEq] at hx
      simp only [privStripTurns, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> simp only at hx ⊢ <;> omega
  have hi₀ := hi
  -- the word of the strip node
  set w0 := (Record.plusDecoProgram Cat wl K r).word q.1 with hw0
  have hst : islStripE Cat.transLabel slL (CExpr.table l s t : CExpr P.R.signature) = true := by
    simp [islStripE, hl, hsl]
  have hword : (𝐏𝐪).word ((𝐜𝐛) off) =
      stripRefWord (w0.map (relabelLetterD fun p => (varOf p.1, p.2))) ((𝐜𝐛) off) q.2 := by
    rw [word_privP0I_strip Cat Ev wl K starts slL dlL varOf r hoff hst hsite hq, word_privPlusDeco]
  have hK : w0.length = (stripWord (portWordAt (𝐰𝐬) t)).length := by
    rw [← hYw, length_portWordAt_eq, ← word_eraseDecorated, List.length_map]
  have hKm : w0.length = mm := by
    rw [hK, length_stripWord_word, hmm, hs3]
  have hlenw : (𝐏𝐪).len ((𝐜𝐛) off) = w0.length := by
    show ((𝐏𝐪).word ((𝐜𝐛) off)).length = _
    rw [hword]
    unfold stripRefWord
    split <;> simp
  have hjw : j < w0.length := by omega
  have hK0 : (𝐏𝐪).len ((𝐜𝐛) off) ≠ 0 := by omega
  set M := off + (𝐏𝐪).length with hM
  have hlook : ((𝐭𝐪).lookup off).getD (.lit []) = stripSelN ((𝐏𝐪).len ((𝐜𝐛) off)) ((𝐜𝐛) off) M := by
    rw [lookup_renameMembers, lookup_privTurns _ _ _ _ _ _ _ _ hoff]
    simp only [Option.map_some, Option.getD_some, privTurnAt, if_neg hl, hsl, ↓reduceIte]
    rw [decoSel_map_stripSelN, hlenw, hK]
  -- the datum
  obtain ⟨t₀, hdata, hlab, hdec, hlet⟩ : ∃ t₀, (𝐝𝐚𝐭𝐚)[m]? = some (.inl (M, t₀)) ∧
      t₀.2.1 = (((𝐏𝐪).word ((𝐜𝐛) off)).getD j portDflt).2.1 ∧
      t₀.2.2.map (decoOfAddr G (𝐏𝐪)) = (((𝐏𝐪).word ((𝐜𝐛) off)).getD j portDflt).2.2 ∧
      (i < (𝐏𝐪).len ((𝐜𝐛) off) → (TL.word (((decoWordAt (𝐏𝐪) ((𝐜𝐛) off) true).map Prod.fst).map X.letterOf)
        ((lifts.getD off []).headD 1))[i]? = some (loT t₀.1)) ∧
      ((𝐏𝐪).len ((𝐜𝐛) off) ≤ i → (TL.word (((decoWordAt (𝐏𝐪) ((𝐜𝐛) off) false).map Prod.fst).map X.letterOf)
        (((lifts.getD off []).drop ((𝐏𝐪).len ((𝐜𝐛) off))).headD 1))[i - (𝐏𝐪).len ((𝐜𝐛) off)]? = some (loT t₀.1)) := by
    have hsplace := decoWordAt_snd_place (𝐏𝐪) (j := (𝐜𝐛) off) (p := j) (by omega)
    obtain ⟨t₀, ht₀, h1, h2⟩ := selDataL_stripSelN TL X.letterOf tl hreaders₀ (𝐏𝐪) hmate hdual hK0 M
      (lifts.getD off []) (i := i) (by omega)
    have hdat : (𝐝𝐚𝐭𝐚)[m]? = some (.inl (M, t₀)) := by
      rw [hd]
      show (selDataL TL X.letterOf tl hreaders₀ (𝐏𝐪) (((𝐭𝐪).lookup off).getD (.lit [])) (lifts.getD off []))[_]? = _
      rw [hlook]
      exact ht₀
    have hL := slotLetter_selDataL_stripSelN TL X.letterOf tl hreaders₀ (𝐏𝐪) loT hmate hdual hlo hK0 M
      (lifts.getD off []) ht₀
    rcases hi with rfl | rfl
    · simp only [show i < (𝐏𝐪).len ((𝐜𝐛) off) by omega, decide_true, ↓reduceIte] at h1 h2
      exact ⟨t₀, hdat, by rw [h1, hsplace.1], by rw [h2, hsplace.1], hL.1, hL.2⟩
    · have hn : ¬ 2 * mm - 1 - j < (𝐏𝐪).len ((𝐜𝐛) off) := by omega
      simp only [hn, decide_false, ↓reduceIte] at h1 h2
      rw [show 2 * mm - 1 - j - (𝐏𝐪).len ((𝐜𝐛) off) = (𝐏𝐪).len ((𝐜𝐛) off) - 1 - j by omega] at h1 h2
      exact ⟨t₀, hdat, by rw [h1, hsplace.2], by rw [h2, hsplace.2], hL.1, hL.2⟩
  rw [hword, stripRefWord_getD_snd _ w0 _ q.2 hjw] at hlab hdec
  set u := w0.getD (if q.2 then w0.length - 1 - j else j) portDflt with hu'
  have hpub : Record.pubCupLetter Cat wl K r q j = u := rfl
  -- bounds
  obtain ⟨hloff, -⟩ := getElem_wordNodesFrom _ hoff
  have hlenV := length_privValues_eq Cat Ev wl K starts X slL dlL TL hτ code varOf r yP
  have hcbP : (𝐜𝐛) off < (𝐏𝐪).length := by
    by_contra hc
    have h0 := DecoProgram.word_of_length_le (𝐏𝐪) (Nat.le_of_not_lt hc)
    have : (𝐏𝐪).len ((𝐜𝐛) off) = 0 := by
      show ((𝐏𝐪).word ((𝐜𝐛) off)).length = 0
      rw [h0]; rfl
    omega
  have hcbC : (𝐜𝐛) off < (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length := by
    by_contra hc
    have h0 := DecoProgram.word_of_length_le (Record.privP0C Cat Ev wl K starts slL dlL varOf r) (Nat.le_of_not_lt hc)
    rw [word_privP0C_strip Cat Ev wl K starts slL dlL varOf r hoff hst hsite hq, word_privPlusDeco] at h0
    have : (𝐏𝐪).len ((𝐜𝐛) off) = 0 := by
      show ((𝐏𝐪).word ((𝐜𝐛) off)).length = 0
      rw [hword]
      exact congrArg List.length h0
    omega
  have hmem : off ∈ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst :=
    List.mem_map_of_mem (mem_privStripCores Cat Ev K starts slL r hoff hst)
  have hcbD : ¬ (𝐜𝐛) off < (Record.privPlusDeco Cat wl K varOf r).length := by
    have hb : (𝐜𝐛) off = stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
        (Record.privStripCores Cat Ev K starts slL r) off := by
      show Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off = _
      unfold Record.privCopyBase; rw [if_pos hmem]
    have h1 := le_stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
      (Record.privStripCores Cat Ev K starts slL r) off
    have h2 := length_privPlusDeco_le Cat Ev wl K starts varOf r
    have h3 : (Record.privP0 Cat Ev wl K starts varOf r).length ≤
        Record.privStripBase Cat Ev wl K starts slL dlL varOf r := by
      simp [Record.privStripBase]
    omega
  have hlP := length_plusDeco_le_privP0I Cat Ev wl K starts slL dlL varOf r
  have hlPD := length_privPlusDeco Cat wl K varOf r
  have hudec : ∀ h ∈ u.2.2, 0 < h ∧ h < (Record.plusDecoProgram Cat wl K r).length := by
    intro h hh
    have hidx : (if q.2 then w0.length - 1 - j else j) < w0.length := by split <;> omega
    have hu0 : u ∈ decoWordAt (Record.plusP0R Cat wl K r) q.1 true := by
      obtain ⟨rest, hrest⟩ := plusP0R_eq_append Cat wl K r
      show u ∈ (Record.plusP0R Cat wl K r).word q.1
      rw [hrest, DecoProgram.word_append _ _ hq, hu', List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    exact Record.decos_plusP0R (mem_decos_of_decoWordAt _ q.1 true u hu0 h hh)
  have hdecs : t₀.2.2.map (decoOfAddr G (𝐏𝐪)) = (𝐜𝐛) off :: u.2.2 := hdec
  refine ⟨i, t₀, hi₀, hdata, ?_, hword, by rw [hlenw, hKm], hlet.1, hlet.2, ?_⟩
  · rw [hlab]
    unfold Record.privStripLab
    rw [hsite]
    show (varOf u.2.1.1, u.2.1.2) = (varOf (Record.pubCupLetter Cat wl K r q j).2.1.1,
      (Record.pubCupLetter Cat wl K r q j).2.1.2)
    rw [hpub]
  · rw [turnValue_inl hτ.act hτ.mul (𝐕𝐪).length (leafOfList hτ.act hτ.mul (𝐕𝐪)) (by simp [leafOfList]) (𝐏𝐪)
      (𝐝𝐚𝐭𝐚) hdata (by omega) (fun h hh => by
        have : decoOfAddr G (𝐏𝐪) h ∈ t₀.2.2.map (decoOfAddr G (𝐏𝐪)) := List.mem_map_of_mem hh
        rw [hdecs, List.mem_cons] at this
        rcases this with h' | h'
        · omega
        · have := (hudec _ h').2; omega)]
    rw [hdecs, privStripVal_eq_member Cat Ev wl K starts slL TL hτ code r yP _ hsite j, hpub]
    simp only [List.map_cons, List.prod_cons]
    congr 1
    have hv1 := privValues_member_none Cat Ev wl K starts X slL dlL TL hτ code varOf r yP hoff hns
    simp only at hv1
    have hv2 : (𝐕𝐪).getD ((𝐜𝐛) off) 1 = Record.privStripMember Cat Ev K starts slL TL hτ code r yP off := by
      rw [privValues_deco Cat Ev wl K starts X slL dlL TL hτ code varOf r yP hcbC, if_neg hcbD]
      exact privCopyVal_strip Cat Ev wl K starts X slL dlL TL hτ code varOf r yP _ hmem
    have hv3 : (u.2.2.map fun j => (⟨(leafOfList hτ.act hτ.mul (𝐕𝐪) j).1, (leafOfList hτ.act hτ.mul (𝐕𝐪) j).2⟩ :
        RT.Perms ⋊[actHom hτ.act hτ.mul] G)).prod =
        Record.decoProd Cat K r TL hτ code yP (Record.startValOf Cat K TL hτ code r yP) u.2.2 := by
      unfold Record.decoProd
      refine congrArg List.prod (List.map_congr_left fun h hh => ?_)
      obtain ⟨h0, hlt⟩ := hudec h hh
      rw [leafOfList_pair hτ.act hτ.mul _ (by omega), privValues_plusDeco Cat Ev wl K starts X slL dlL TL hτ code varOf r yP (by omega)]
      simp [Record.decoVals, List.getD_eq_getElem?_getD, hlt]
    rw [hv3, leafOfList_pair hτ.act hτ.mul _ (show M ≠ 0 by omega),
      leafOfList_pair hτ.act hτ.mul _ (show (𝐜𝐛) off ≠ 0 by omega), hM, hv1, hv2, one_mul]

end Record

end SymPlGH.Paper.Section14Record

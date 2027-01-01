module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHsvData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripValues
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnValue

/-!
# The start variable and the value of a turn coordinate of an island entry (Section 14.10, Lemma 14.47;
Lemma 14.37)

The private oracle of a record reads its turn slots over the decorated program with the input references
(`Record.privP0I`), its oracle table with the members renamed past that program (`privTurns`), and its values off
the list of the private values (`Record.privValues`). At a word node of the evaluation expression off the site map,
the member reads the unit. So:

* at the letter `k` of the target of a leaf of an island core, every turn coordinate carried by the letter is a
  reference to the letter `k` of the copy of the leaf: its start variable is that of the label of the copy
  (`Record.privCopyLab`) and its value the value of the copy (`Record.privIslVal`, `privHsv_leaf_record`);
* at the far letter `j` of a strip, every turn coordinate carried by the letter is a reference to the strip node,
  forwards or backwards, at the letter `j`: its start variable is that of the label of the letter `j` of the strip
  (`Record.privStripLab`) and its value the value of the turn slot `j` of the cup of `D⁺` that the strip stands for
  (`Record.privStripVal`, `privHsv_strip_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Small facts -/

theorem decoSel_map_stripSelN {L : ExactFieldPresentation} {R₀ : RecordDatum L} (f : ℕ → ℕ) (k j m : ℕ) :
    (stripSelN k j m : DecoSel R₀ ℕ).map f = stripSelN k j (f m) := by
  unfold stripSelN
  split_ifs <;> rfl

/-- **The letter `j` of the word read by a strip node** carries the relabelled label of the letter of the port at its
place and one more decoration. -/
theorem stripRefWord_getD_snd (fl : ℕ × ℕ → ℕ × ℕ) (W : DecoWord) (top : ℕ) (b : Bool) {j : ℕ} (hj : j < W.length) :
    ((stripRefWord (W.map (relabelLetterD fl)) top b).getD j portDflt).2 =
      (fl (W.getD (if b then W.length - 1 - j else j) portDflt).2.1,
        top :: (W.getD (if b then W.length - 1 - j else j) portDflt).2.2) := by
  have hj' : W.length - 1 - j < W.length := by omega
  cases b
  · simp only [stripRefWord, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
    simp [relabelLetterD, DecoLetter.decorate]
  · simp only [stripRefWord, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj']
    simp [relabelLetterD, DecoLetter.decorate, DecoLetter.dual, List.getElem_reverse]

theorem leafOfList_pair {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H]
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (Lv : List (RT.Perms ⋊[actHom hact hmul] H)) {j : ℕ} (hj : j ≠ 0) :
    (⟨(leafOfList hact hmul Lv j).1, (leafOfList hact hmul Lv j).2⟩ : RT.Perms ⋊[actHom hact hmul] H) = Lv.getD j 1 := by
  unfold leafOfList
  rw [if_neg hj]

theorem semidirect_mk_left_right {N G : Type} [Group N] [Group G] {φ : G →* MulAut N} (v : N ⋊[φ] G) :
    (⟨v.left, v.right⟩ : N ⋊[φ] G) = v := rfl

/-! ## At a record -/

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

/-- The private values are as long as the decorated program and the word nodes. -/
theorem length_privValues_eq :
    (𝐕𝐪).length = (𝐏𝐪).length + (wordNodesFrom (𝐞𝐯) 0 0).length := by
  simp [Record.privValues, valList, Record.privMembers]

/-- **The member of a word node off the site map reads the unit.** -/
theorem privValues_member_none {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (𝐞𝐯) 0 0)
    (hns : Record.privSiteMap Cat Ev K starts r e = none) :
    (𝐕𝐪).getD (e.1 + (𝐏𝐪).length) 1 = 1 := by
  rw [privValues_member]
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he
  unfold Record.privMembers
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
  simp only [hg, hns]

/-- The private decorated program begins with the decorated program of `D⁺`. -/
theorem length_plusDeco_le_privP0I :
    (Record.plusDecoProgram Cat wl K r).length ≤ (𝐏𝐪).length := by
  obtain ⟨rq, hq⟩ := privP0I_eq_append Cat Ev wl K starts slL dlL varOf r
  rw [hq, List.length_append, length_privPlusDeco]
  omega

include hmate hdual in
/-- **A turn coordinate carried by the letter `k` of the target of a leaf of an island core** has the start variable of
the label of the letter `k` of the copy of the leaf and the value of that copy, at a word node off the site map. -/
theorem privHsv_leaf_record
    (hfit : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, (nodeData TL X.letterOf tl hreaders₀ (𝐭𝐪) lifts (𝐏𝐪) e).length =
      nTurns X (𝐰𝐬) letterCup e.2.2)
    (hTI : TurnsIn X (𝐰𝐬) letterCup tabTurns U (𝐞𝐯) 0 0)
    {off o l : ℕ} {s t : ℕ × Bool} (hoff : (off, o, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0)
    (hl : l ≠ Cat.transLabel) (hsl : slL l = false) (hdl : dlL l = true)
    (htab : tabTurns l s t = privLeafTurns (𝐰𝐬) t)
    (hns : Record.privSiteMap Cat Ev K starts r (off, o, CExpr.table l s t) = none)
    {k m : ℕ} (hm : ((o, (portWordAt (𝐰𝐬) s).length + k), m) ∈ turnLetters X (𝐰𝐬) letterCup tabTurns (𝐞𝐯) 0 0)
    (hu : U (o, (portWordAt (𝐰𝐬) s).length + k)) :
    svOf (𝐝𝐚𝐭𝐚) m = (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r off k).1 ∧
      turnValue G τ (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (leafOfList hτ.act hτ.mul (𝐕𝐪)) m =
        listHom hτ.act hτ.mul (Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ code r yP
          (Record.startValOf Cat K TL hτ code r yP) off k) := by
  obtain ⟨i, -, hd, hLT⟩ := turnDataL_at_node TL X.letterOf tl hreaders₀ X (𝐰𝐬) letterCup tabTurns (𝐭𝐪) lifts (𝐏𝐪)
    U (𝐞𝐯) hfit hTI hoff hm hu
  -- the slot
  obtain ⟨k', hk', i', hi', hkk, rfl⟩ : ∃ k', k' < (portWordAt (𝐰𝐬) t).length ∧ ∃ i', i' < 4 ∧ k' = k ∧
      i = 4 * k' + i' := by
    rcases hLT with ⟨q, hq, -⟩ | ⟨q, hq, -⟩ | ⟨l', s', t', p, hq, hp, hx, rfl⟩
    · cases hq
    · cases hq
    · simp only [CExpr.table.injEq] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      rw [htab] at hp
      simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range] at hp
      obtain ⟨k', hk', i', hi', rfl⟩ := hp
      simp only [Prod.mk.injEq] at hx
      exact ⟨k', hk', i', hi', by omega, rfl⟩
  subst hkk
  set W := portWordAt (𝐰𝐬) t with hW
  have hWc : (off, W) ∈ Record.privCores Cat Ev K starts slL dlL r :=
    mem_privCores Cat Ev K starts slL dlL r hoff (by simp [islWord, hl, hsl, hdl, hW])
  set M := off + (𝐏𝐪).length with hM
  -- the value of the oracle table at the leaf
  set g : ℕ → List (ℕ × ℕ × Bool) := fun a => [(copyLetter ((𝐜𝐛) off) a, M, true),
    (copyLetter ((𝐜𝐛) off) a, M, false), (copyLetter ((𝐜𝐛) off) a, M, false), (copyLetter ((𝐜𝐛) off) a, M, true)]
    with hg
  set rs := (List.range W.length).flatMap g with hrs
  have hlook : ((𝐭𝐪).lookup off).getD (.lit []) = DecoSel.catAll (rs.map fun r => .ref r.1 r.2.1 r.2.2) := by
    rw [lookup_renameMembers, lookup_privTurns _ _ _ _ _ _ _ _ hoff]
    simp only [Option.map_some, Option.getD_some, privTurnAt, if_neg hl, hsl, hdl, Bool.false_eq_true,
      ↓reduceIte]
    unfold leafSelC
    rw [decoSel_map_catAll]
    simp only [hrs, hg, List.map_flatMap, List.map_cons, List.map_nil, DecoSel.map, hM, ← hW]
  -- the copy letters have one letter
  have hword : ∀ a < W.length, (𝐏𝐪).word (copyLetter ((𝐜𝐛) off) a) =
      [copyDL (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r off) ((𝐜𝐛) off) W a] :=
    fun a ha => word_privP0I_letter Cat Ev wl K starts slL dlL varOf r hWc ha
  have hone : ∀ r' ∈ rs, (𝐏𝐪).len r'.1 = 1 := by
    intro r' hr'
    obtain ⟨a, ha, hr'⟩ := List.mem_flatMap.mp hr'
    have ha' := List.mem_range.mp ha
    have h1 : r'.1 = copyLetter ((𝐜𝐛) off) a := by
      simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl <;> rfl
    show ((𝐏𝐪).word r'.1).length = 1
    rw [h1, hword a ha']
    rfl
  have hrsi : rs[4 * k' + i']? = (g k')[i']? := by
    rw [hrs, getElem?_flatMap_range_four g (fun _ => rfl) W.length _ (by omega)]
    congr 2 <;> omega
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, rs[4 * k' + i']? = some r₀ := by
    rw [hrsi]
    exact ⟨_, List.getElem?_eq_getElem (by simp [hg]; omega)⟩
  have hlt : 4 * k' + i' < rs.length := (List.getElem?_eq_some_iff.mp hr₀).1
  have hr₀e : rs[4 * k' + i'] = r₀ := (List.getElem?_eq_some_iff.mp hr₀).2
  have hr₀m : r₀ ∈ g k' := by
    rw [hrsi] at hr₀
    exact List.mem_of_getElem? hr₀
  have hr₀1 : r₀.1 = copyLetter ((𝐜𝐛) off) k' ∧ r₀.2.1 = M := by
    simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at hr₀m
    rcases hr₀m with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨t₀, ht₀, hlab, hdec⟩ := selDataL_catAll_refs TL X.letterOf tl hreaders₀ (𝐏𝐪) hmate hdual rs
    (lifts.getD off []) _ hlt hone
  rw [hr₀e] at ht₀ hlab hdec
  rw [hr₀1.2] at ht₀
  rw [hr₀1.1] at hlab hdec
  have hsnd := decoWordAt_single_snd (𝐏𝐪) (hword k' hk') r₀.2.2
  rw [hsnd] at hlab hdec
  have hdata : (𝐝𝐚𝐭𝐚)[m]? = some (.inl (M, t₀)) := by
    rw [hd]
    show (selDataL TL X.letterOf tl hreaders₀ (𝐏𝐪) (((𝐭𝐪).lookup off).getD (.lit [])) (lifts.getD off []))[_]? = _
    rw [hlook]
    exact ht₀
  -- bounds
  obtain ⟨hloff, -⟩ := getElem_wordNodesFrom _ hoff
  have hlenV := length_privValues_eq Cat Ev wl K starts X slL dlL TL hτ code varOf r yP
  have hclP : copyLetter ((𝐜𝐛) off) k' < (𝐏𝐪).length := by
    by_contra hc
    have := DecoProgram.word_of_length_le (𝐏𝐪) (Nat.le_of_not_lt hc)
    rw [hword k' hk'] at this
    cases this
  have hclC : copyLetter ((𝐜𝐛) off) k' < (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length := by
    by_contra hc
    have := DecoProgram.word_of_length_le (Record.privP0C Cat Ev wl K starts slL dlL varOf r) (Nat.le_of_not_lt hc)
    rw [word_privP0C_letter Cat Ev wl K starts slL dlL varOf r hWc hk'] at this
    cases this
  have hclD : ¬ copyLetter ((𝐜𝐛) off) k' < (Record.privPlusDeco Cat wl K varOf r).length := by
    rw [privCopyBase_leaf Cat Ev wl K starts slL dlL varOf r hWc]
    have h1 := le_copyBase (Record.privP0 Cat Ev wl K starts varOf r).length
      (Record.privCores Cat Ev K starts slL dlL r) off
    have h2 := length_privPlusDeco_le Cat Ev wl K starts varOf r
    unfold copyLetter
    omega
  have hdecs : (t₀.2.2.map (decoOfAddr G (𝐏𝐪))) = [copyLetter ((𝐜𝐛) off) k'] := hdec
  refine ⟨?_, ?_⟩
  · unfold svOf
    rw [hdata]
    exact congrArg Prod.fst hlab
  · rw [turnValue_inl hτ.act hτ.mul (𝐕𝐪).length (leafOfList hτ.act hτ.mul (𝐕𝐪)) (by simp [leafOfList]) (𝐏𝐪)
      (𝐝𝐚𝐭𝐚) hdata (by omega) (fun h hh => by
        have : decoOfAddr G (𝐏𝐪) h ∈ t₀.2.2.map (decoOfAddr G (𝐏𝐪)) := List.mem_map_of_mem hh
        rw [hdecs, List.mem_singleton] at this
        omega)]
    rw [hdecs]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    congr 1
    have hv1 := privValues_member_none Cat Ev wl K starts X slL dlL TL hτ code varOf r yP hoff hns
    simp only at hv1
    have hv2 : (𝐕𝐪).getD (copyLetter ((𝐜𝐛) off) k') 1 = Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ code
        r yP (Record.startValOf Cat K TL hτ code r yP) off k' := by
      rw [privValues_deco Cat Ev wl K starts X slL dlL TL hτ code varOf r yP hclC, if_neg hclD]
      exact privCopyVal_copyLetter Cat Ev wl K starts X slL dlL TL hτ code varOf r yP _ hWc hk'
    unfold leafOfList
    rw [if_neg (by omega), if_neg (by unfold copyLetter; omega)]
    simp only [semidirect_mk_left_right]
    rw [hM, hv1, hv2, one_mul]

theorem length_portWordAt_eq (ws : WordProgram) (q : ℕ × Bool) : (portWordAt ws q).length = (ws.word q.1).length := by
  unfold portWordAt
  split <;> simp [WordNode.dualWord]

theorem length_stripWord_word (w : Word) : (stripWord w).length = (w.length - 3) / 2 := by
  unfold stripWord
  rw [List.length_take]
  omega

include hmate hdual in
/-- **A turn coordinate carried by the far letter `j` of a strip** has the start variable of the label of the letter
`j` of the strip and the value of the turn slot `j` of the cup of `D⁺` that the strip stands for, at a word node off
the site map. -/
theorem privHsv_strip_record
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
    svOf (𝐝𝐚𝐭𝐚) m = (Record.privStripLab Cat Ev wl K starts slL varOf r off j).1 ∧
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
  obtain ⟨t₀, hdata, hlab, hdec⟩ : ∃ t₀, (𝐝𝐚𝐭𝐚)[m]? = some (.inl (M, t₀)) ∧
      t₀.2.1 = (((𝐏𝐪).word ((𝐜𝐛) off)).getD j portDflt).2.1 ∧
      t₀.2.2.map (decoOfAddr G (𝐏𝐪)) = (((𝐏𝐪).word ((𝐜𝐛) off)).getD j portDflt).2.2 := by
    have hsplace := decoWordAt_snd_place (𝐏𝐪) (j := (𝐜𝐛) off) (p := j) (by omega)
    obtain ⟨t₀, ht₀, h1, h2⟩ := selDataL_stripSelN TL X.letterOf tl hreaders₀ (𝐏𝐪) hmate hdual hK0 M
      (lifts.getD off []) (i := i) (by omega)
    have hdat : (𝐝𝐚𝐭𝐚)[m]? = some (.inl (M, t₀)) := by
      rw [hd]
      show (selDataL TL X.letterOf tl hreaders₀ (𝐏𝐪) (((𝐭𝐪).lookup off).getD (.lit [])) (lifts.getD off []))[_]? = _
      rw [hlook]
      exact ht₀
    rcases hi with rfl | rfl
    · simp only [show i < (𝐏𝐪).len ((𝐜𝐛) off) by omega, decide_true, ↓reduceIte] at h1 h2
      exact ⟨t₀, hdat, by rw [h1, hsplace.1], by rw [h2, hsplace.1]⟩
    · have hn : ¬ 2 * mm - 1 - j < (𝐏𝐪).len ((𝐜𝐛) off) := by omega
      simp only [hn, decide_false, ↓reduceIte] at h1 h2
      rw [show 2 * mm - 1 - j - (𝐏𝐪).len ((𝐜𝐛) off) = (𝐏𝐪).len ((𝐜𝐛) off) - 1 - j by omega] at h1 h2
      exact ⟨t₀, hdat, by rw [h1, hsplace.2], by rw [h2, hsplace.2]⟩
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
  refine ⟨?_, ?_⟩
  · unfold svOf
    rw [hdata]
    show t₀.2.1.1 = _
    rw [hlab]
    unfold Record.privStripLab
    rw [hsite]
    show varOf u.2.1.1 = varOf (Record.pubCupLetter Cat wl K r q j).2.1.1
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

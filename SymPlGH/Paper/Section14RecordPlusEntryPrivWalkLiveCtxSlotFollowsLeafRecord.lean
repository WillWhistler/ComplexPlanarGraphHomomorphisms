module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsLeaf

/-!
# The datum of a turn slot of a leaf of an island core at a closed record (Section 14.10, Lemma 14.47; Lemma 14.37)

At a closed record, a turn coordinate carried by the letter `k` of the target of a leaf of an island core, at a word node
off the site map, has a datum referring to the copy of the leaf at the slot `4 k + i` of the leaf: its label is the label
of the letter `k` of the copy, its typed letter is the letter `k` of the target or its dual at the lift of its slot, and
its value is the value of the copy (`privHsv_leaf_datum`, as `privHsv_leaf_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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
/-- **The datum of a turn coordinate carried by the letter `k` of the target of a leaf of an island core**, at a word
node off the site map: a reference to the copy of the leaf at the slot `4 k + i` of the leaf, labelled by the label of
the letter `k` of the copy, its typed letter the letter `k` of the target (at `i = 0, 3`) or its dual (at `i = 1, 2`) at
the lift of its slot, and its value the value of the copy. -/
theorem privHsv_leaf_datum (loT : Letter → Fin RT.letters)
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hfit : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, (nodeData TL X.letterOf tl hreaders₀ (𝐭𝐪) lifts (𝐏𝐪) e).length =
      nTurns X (𝐰𝐬) letterCup e.2.2)
    (hTI : TurnsIn X (𝐰𝐬) letterCup tabTurns U (𝐞𝐯) 0 0)
    {off o l : ℕ} {s t : ℕ × Bool} (hoff : (off, o, CExpr.table l s t) ∈ wordNodesFrom (𝐞𝐯) 0 0)
    (hl : l ≠ Cat.transLabel) (hsl : slL l = false) (hdl : dlL l = true)
    (htab : tabTurns l s t = privLeafTurns (𝐰𝐬) t)
    (hns : Record.privSiteMap Cat Ev K starts r (off, o, CExpr.table l s t) = none)
    {k m : ℕ} (hm : ((o, (portWordAt (𝐰𝐬) s).length + k), m) ∈ turnLetters X (𝐰𝐬) letterCup tabTurns (𝐞𝐯) 0 0)
    (hu : U (o, (portWordAt (𝐰𝐬) s).length + k)) :
    ∃ (i : ℕ) (t₀ : DecoLetter), k < (portWordAt (𝐰𝐬) t).length ∧ i < 4 ∧
      (𝐝𝐚𝐭𝐚)[m]? = some (.inl (off + (𝐏𝐪).length, t₀)) ∧
      t₀.2.1 = Record.privCopyLab Cat Ev wl K starts slL dlL varOf r off k ∧
      loT t₀.1 = TL.lo ((lifts.getD off []).getD (4 * k + i) 1)
        (X.letterOf (if i = 1 ∨ i = 2 then dualLetter ((portWordAt (𝐰𝐬) t).getD k (0, false))
          else (portWordAt (𝐰𝐬) t).getD k (0, false))) ∧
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
  have hlet := slotLetter_selDataL_catAll_refs TL X.letterOf tl hreaders₀ (𝐏𝐪) loT hmate hdual hlo rs
    (lifts.getD off []) _ hlt hone _ t₀ ht₀
  rw [hr₀e] at ht₀ hlab hdec hlet
  rw [hr₀1.2] at ht₀
  rw [hr₀1.1] at hlab hdec hlet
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
  have hletter : loT t₀.1 = TL.lo ((lifts.getD off []).getD (4 * k' + i') 1)
      (X.letterOf (if i' = 1 ∨ i' = 2 then dualLetter (W.getD k' (0, false)) else W.getD k' (0, false))) := by
    rw [hlet]
    unfold decoWordAt
    rw [hword k' hk']
    rw [hrsi] at hr₀
    interval_cases i' <;>
      simp only [hg, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hr₀ <;> subst hr₀ <;>
      simp [copyDL, DecoLetter.dual]
  refine ⟨i', t₀, hk', hi', hdata, hlab, hletter, ?_⟩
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

end Record

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbonJoins
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpellTops
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbons
public import SymPlGH.Paper.Section14RecordPlusRunsChainResidual
public import SymPlGH.Paper.Section14RecordPlusEntryValuesDefs
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs

/-!
# The start of the ribbon of a letter node of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.23)

For a flattened letter node `ℓ` with the chain `C`, the ribbon of `ℓ` runs from the letter `t₁` of its first end to
the letter `t₂` of its last. The **search for the start of the ribbon** (`Record.startWalk`) runs the search from the
public starts of `D⁺` (`seedWalk`), stopping at `t₁`, or at `t₂` followed by the traversal of the ribbon backwards,
with the number of residual letters of `D⁺` and two as fuel (`Record.startFuel`). It is computable: the chain, the
seeds, the neighbours and the tests are all executable.

**The specification** (`Record.startWalk_spec`): when the run of `t₁` has an auxiliary end, the search finds a public
start and a chain from it to `t₁`. From `t₁` good joins lead to a first reader, selection or cut start
(`Record.seedPathD_exists`); read backwards up to its first letter on the ribbon, which is an end of the ribbon (the
inner letters of the ribbon have both their neighbours on it, and a cut start is no inner letter), the path meets no
occurrence letter of a letter node: such a letter lies on the run of `t₁`, so by the spellings (`Record.spellOcc_top`)
and `Record.LeafWires` it is an occurrence letter of `ℓ` itself, on the ribbon. So the letters of the path after the
public start are residual letters, without repetitions, and the fuel suffices (`seedWalk_complete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

variable {Cat K r}

/-! ## Lists -/

theorem isChain_imp_mem {α : Type} {R R' : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → (∀ a ∈ l, ∀ b ∈ l, R a b → R' a b) → l.IsChain R'
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h, hR => by
      rw [List.isChain_cons_cons] at h ⊢
      exact ⟨hR a (by simp) b (by simp) h.1,
        isChain_imp_mem h.2 fun x hx y hy => hR x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

/-! ## Soundness -/

theorem Record.flen_letter {ℓ : ℕ} (hlet : Record.isLetterNode Cat K r ℓ = true) : Record.flen Cat K r ℓ = 1 := by
  unfold Record.isLetterNode at hlet
  split at hlet
  · rename_i a e h; exact word_letter_len _ h
  · cases hlet

/-- **What the search returns is a public start with a chain to the first end of the ribbon.** -/
theorem Record.startWalk_sound {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {C : Chain} (hC : Record.chainOfF Cat K r ℓ = some C) {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.startWalk Cat K r ℓ = some (x₀, steps)) :
    Record.StartSeedAt Cat r (Record.plusD Cat K r) x₀ ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps
        (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) := by
  unfold Record.startWalk at h
  rw [hC, Option.bind_some] at h
  refine seedWalk_sound (fun v tail hv => ?_) h
  unfold Record.startStop at hv
  by_cases h1 : v = blockLetter (Record.tws Cat K r) ℓ C.2.1 0
  · rw [if_pos h1] at hv; cases hv; exact h1
  · rw [if_neg h1] at hv
    by_cases h2 : v = blockLetter (Record.tws Cat K r) ℓ C.2.2 0
    · rw [if_pos h2] at hv; cases hv
      exact ⟨C, hℓ, by rw [Record.flen_letter hlet]; exact Nat.one_pos, hC, h2, rfl⟩
    · rw [if_neg h2] at hv; cases hv

/-! ## Completeness -/

section Complete

variable {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include htr hcov in
/-- **The leaf of an occurrence of a flattened node in `D⁺`** is the leaf of the expansion with markers, a leaf with a
port. -/
theorem occAt_leaf_plusD {X : ℕ} (hX : X < Cat.n0 r.program) {B : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) {d : CExpr P.R.signature}
    (hd : (B.leaf, d) ∈ leavesFrom (Record.plusD Cat K r) 0) : leafPorts (Record.tws Cat K r) d ≠ [] := by
  have hpl := plain_of_occAt Cat K r htr hcov hX hB
  obtain ⟨e, he, hel, bp, hbp, -, -⟩ := hB
  have hp := hpl e he hel
  have heD := mem_plusD_of_plain Cat K r htr hcov he hp
  have hee := leaf_unique_of heD hd hel
  have hd2 : d = e.2 := by rw [hee]
  rw [hd2]
  exact List.ne_nil_of_mem hbp

include hcov hLW hLC hf ha in
/-- **An occurrence letter of a letter node on the run of an occurrence letter of `ℓ` is an occurrence letter of
`ℓ`** (the spellings and `Record.LeafWires`). -/
theorem Record.letterNode_eq_of_run {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {B₁ : OccBlock} (hB₁ : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 ℓ B₁)
    {L : ℕ} (hL : L < Cat.n0 r.program) (hletL : Record.isLetterNode Cat K r L = true)
    {B : OccBlock} (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B)
    (hlink : RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (blockLetter (Record.tws Cat K r) ℓ B₁ 0)
      (blockLetter (Record.tws Cat K r) L B 0)) : L = ℓ := by
  obtain ⟨i, hi, c, o, hgi, m, hm, rfl⟩ := Record.letterNode_spell hf hℓ hlet
  obtain ⟨i', hi', c', o', hgi', m', hm', rfl⟩ := Record.letterNode_spell hf hL hletL
  have h1 := Record.spellOcc_top hf ha hcov hi hgi hm hB₁
  have h2 := Record.spellOcc_top hf ha hcov hi' hgi' hm' hB
  have hsh : ¬ Record.SharedLeaf K r i := fun hs => hLC i hi hs _ _ h1
  have hsh' : ¬ Record.SharedLeaf K r i' := fun hs => hLC i' hi' hs _ _ h2
  obtain ⟨rfl, hk⟩ := hLW i hi i' hi' ⟨c, o, hgi⟩ ⟨c', o', hgi'⟩ hsh hsh' _ _ _ _ h1 h2 hlink
  rw [hgi] at hgi'
  simp only [WordNode.letter.injEq] at hgi'
  obtain ⟨rfl, rfl⟩ := hgi'
  have : m = m' := by omega
  rw [this]

set_option maxHeartbeats 1600000 in
include hinj htr hl hold hwt hcov hroot hwords hLW hLC hc hinv hflatT hf ha in
/-- **The search for the start of the ribbon of a letter node succeeds** when the run of the first end of the ribbon
has an auxiliary end. -/
theorem Record.startWalk_isSome {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {C : Chain} (hC : Record.chainOfF Cat K r ℓ = some C)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
      (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) a) :
    (Record.startWalk Cat K r ℓ).isSome := by
  classical
  have hw1 := Record.flen_letter hlet
  have hL0 : 0 < Record.flen Cat K r ℓ := by omega
  have hspec := (Record.chainOfF_spec htr hcov hc hinv hflatT hℓ hL0).1 C hC
  obtain ⟨hhead, hlast, hadjc⟩ := hspec.path
  set Bs := chainPath (Record.pieceBase Cat K r ℓ) C with hBs
  have hBocc : ∀ B ∈ Bs, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 ℓ B :=
    fun B hB => (hspec.cover B).mpr hB
  set f : OccBlock → ℕ × ℕ := fun B => blockLetter (Record.tws Cat K r) ℓ B 0 with hfdef
  have hRnd : (Bs.map f).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => blockLetter_zero_inj hL0 (hBocc a ha) (hBocc b hb) h) hspec.nodup
  have hJs : ∀ x y, JoinAdjD Cat K r x y → JoinAdjD Cat K r y x := fun x y ⟨φ, h⟩ => ⟨φ, h.symm⟩
  have hstepJ : ∀ a ∈ Bs, ∀ b ∈ Bs, Record.occAdj Cat K r ℓ a b = true →
      ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 ℓ a b ∨
        ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 ℓ b a :=
    fun a ha b hb h => (Record.occAdj_iff Cat K r hL0 (hBocc a ha) (hBocc b hb)).mp h
  have hRch : Bs.IsChain fun a b => JoinAdjD Cat K r (f a) (f b) ∧ JoinAdjD Cat K r (f b) (f a) := by
    refine isChain_imp_mem hadjc fun a ha b hb h => ?_
    rcases hstepJ a ha b hb h with h' | h'
    · have := ribbonJoinD htr hcov hℓ hL0 (hBocc a ha) (hBocc b hb) h'
      exact ⟨this, hJs _ _ this⟩
    · have := ribbonJoinD htr hcov hℓ hL0 (hBocc b hb) (hBocc a ha) h'
      exact ⟨hJs _ _ this, this⟩
  have hBne : Bs ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  have hh : Bs.head hBne = C.2.1 := Option.some.inj ((List.head?_eq_some_head hBne).symm.trans hhead)
  have hlt : Bs.getLast hBne = C.2.2 := Option.some.inj ((List.getLast?_eq_some_getLast hBne).symm.trans hlast)
  have hm1 : C.2.1 ∈ Bs := by rw [← hh]; exact List.head_mem hBne
  have hm2 : C.2.2 ∈ Bs := by rw [← hlt]; exact List.getLast_mem hBne
  have hB1 := hBocc _ hm1
  -- the path from a first public start to the first end of the ribbon
  have hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) (f C.2.1) := by
    have hD1 := (occAt_plusD_iff Cat K r htr hcov hℓ C.2.1).mp hB1
    exact runLetter_of_occ (Record.tws Cat K r) ℓ _ 0 _ ((occLetter_iff _ _ _ _ _).mpr ⟨by omega, C.2.1, hD1, rfl⟩)
  have hports := fun d hd => occAt_leaf_plusD htr hcov hℓ hB1 (d := d) hd
  have hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      f C.2.1 ≠ (o, 0) ∧ ((¬ ∃ k, ((f C.2.1).1, CExpr.occ k) ∈ leavesFrom (Record.plusD Cat K r) 0) ∨
        ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 (f C.2.1) (o, 0) φ) := by
    intro o ls hs
    refine ⟨fun he => ?_, Or.inl fun ⟨k, hk⟩ => hports _ hk (by simp [leafPorts])⟩
    have : (f C.2.1).1 = o := by rw [he]
    rw [← this] at hs
    exact hports _ hs (by simp [leafPorts])
  obtain ⟨z, path, hz, hnd, hch, hnon, hlastP, hzR, hnf⟩ :=
    Record.seedPathD_exists hinj htr hl hold hwt hcov hroot hwords hx haux hsel
  -- the first letter of the path on the ribbon
  have hex : ∃ i, ∃ h : i < (z :: path).length, (z :: path)[i] ∈ Bs.map f := by
    refine ⟨path.length, by simp, ?_⟩
    have := List.getLast_eq_getElem (List.cons_ne_nil z path)
    simp only [List.length_cons, Nat.add_sub_cancel] at this
    rw [← this, hlastP]
    exact List.mem_map_of_mem hm1
  obtain ⟨hiN, hPi⟩ := Nat.find_spec hex
  set i := Nat.find hex with hidef
  have hmin : ∀ j (hj : j < (z :: path).length), j < i → (z :: path)[j] ∉ Bs.map f :=
    fun j hj hji hm => Nat.find_min hex hji ⟨hj, hm⟩
  -- it is an end of the ribbon
  have hend : (z :: path)[i] = f C.2.1 ∨ (z :: path)[i] = f C.2.2 := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · have hz0 : (z :: path)[i] = z := by simp [h0]
      rw [hz0] at hPi ⊢
      obtain ⟨B, hB, hzB⟩ := List.mem_map.mp hPi
      have hzl : z.1 = B.leaf := by rw [← hzB]; rfl
      rcases hz with ⟨a, ha⟩ | ⟨ls, hls⟩ | hcut
      · rw [hzl] at ha
        exact absurd (by simp [leafPorts]) (occAt_leaf_plusD htr hcov hℓ (hBocc B hB) ha)
      · rw [hzl] at hls
        exact absurd (by simp [leafPorts]) (occAt_leaf_plusD htr hcov hℓ (hBocc B hB) hls)
      · obtain ⟨k, hk, hkB⟩ := List.getElem_of_mem hB
        have hnodB : Bs.Nodup := hspec.nodup
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · left
          have hB0 : B = C.2.1 := by rw [← hkB, ← hh, List.head_eq_getElem]; simp [hk0]
          rw [← hzB, hB0]
        · rcases Nat.lt_or_ge (k + 1) Bs.length with hk1 | hk1
          · exfalso
            have c1 := List.isChain_iff_getElem.mp hadjc (k - 1) (by omega)
            have c2 := List.isChain_iff_getElem.mp hadjc k hk1
            have e1 : k - 1 + 1 = k := by omega
            simp only [e1] at c1
            have s1 := hstepJ _ (List.getElem_mem _) _ (List.getElem_mem _) c1
            have s2 := hstepJ _ (List.getElem_mem _) _ (List.getElem_mem _) c2
            have hne : Bs[k - 1] ≠ Bs[k + 1] := by
              intro h
              have := (hnodB.getElem_inj_iff).mp h
              omega
            have hcut' : CutStartAt Cat r (Record.plusD Cat K r) (blockLetter (Record.tws Cat K r) ℓ Bs[k] 0) := by
              have : blockLetter (Record.tws Cat K r) ℓ Bs[k] 0 = z := by rw [hkB]; exact hzB
              rw [this]; exact hcut
            exact cutStart_not_inner htr hcov hℓ hw1 (hBocc _ (List.getElem_mem _)) (hBocc _ (List.getElem_mem _))
              (hBocc _ (List.getElem_mem _)) s1.symm s2 hne hcut'
          · right
            have hB0 : B = C.2.2 := by
              rw [← hkB, ← hlt, List.getLast_eq_getElem]; congr 1; omega
            rw [← hzB, hB0]
    · have hprev := hmin (i - 1) (by omega) (by omega)
      have hc := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
      have e1 : i - 1 + 1 = i := by omega
      simp only [e1] at hc
      have hJ : JoinAdjD Cat K r (z :: path)[i - 1] (z :: path)[i] := by
        rcases hc with ⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩
        · exact ⟨φ, Or.inl h⟩
        · exact ⟨φ, Or.inr h⟩
      obtain ⟨hne, h | h⟩ := first_on_path f (JoinAdjD Cat K r) hJs (joinAdjD_deg htr hcov) hRnd hRch hJ hprev hPi
      · left; rw [h, hh]
      · right; rw [h, hlt]
  -- the path up to that letter
  have hiP : i ≤ path.length := by simp at hiN; omega
  have hPl : (z :: path).take (i + 1) = z :: path.take i := rfl
  have hnd' : (z :: path.take i).Nodup := by rw [← hPl]; exact hnd.sublist (List.take_sublist _ _)
  have hch' : (z :: path.take i).IsChain (Record.GoodAdjD Cat K r) := by rw [← hPl]; exact hch.take _
  have hnon' : ∀ v ∈ path.take i, ¬ Record.SeedPtD Cat K r v := fun v hv => hnon v (List.mem_of_mem_take hv)
  have hdl : (z :: path.take i).dropLast = (z :: path).take i := by
    rw [List.dropLast_eq_take]
    simp only [List.length_cons, List.length_take, Nat.add_sub_cancel]
    rw [← hPl, List.take_take]
    congr 1; omega
  have hoffR : ∀ v ∈ (z :: path).take i, v ∉ Bs.map f := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    exact hmin j (by omega) (by omega)
  have hsil : ∀ v ∈ (z :: path.take i).dropLast, Record.startStop Cat K r ℓ C v = none := by
    rw [hdl]
    intro v hv
    have h1 : v ≠ f C.2.1 := fun h => hoffR v hv (h ▸ List.mem_map_of_mem hm1)
    have h2 : v ≠ f C.2.2 := fun h => hoffR v hv (h ▸ List.mem_map_of_mem hm2)
    unfold Record.startStop
    rw [if_neg h1, if_neg h2]
  have hlast' : (z :: path.take i).getLast (List.cons_ne_nil _ _) = (z :: path)[i] := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_cons, List.length_take, Nat.add_sub_cancel]
    have : min i path.length = i := by omega
    simp only [this]
    show ((z :: path).take (i + 1))[i]'(by simp; omega) = _
    exact List.getElem_take ..
  obtain ⟨tail, htail⟩ : ∃ tail, Record.startStop Cat K r ℓ C
      ((z :: path.take i).getLast (List.cons_ne_nil _ _)) = some tail := by
    rw [hlast']
    unfold Record.startStop
    rcases hend with h | h <;> rw [h] <;> split_ifs <;> first | exact ⟨_, rfl⟩ | simp_all
  -- the letters of the path after the public start are residual letters
  have hres : ∀ v ∈ path.take (i - 1), v ∈ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    have hjp : j + 2 < (z :: path).length := by simp; omega
    have hvj : path[j] = (z :: path)[j + 1] := rfl
    rw [hvj]
    have hga := List.isChain_iff_getElem.mp hch j (by omega)
    have hgb := List.isChain_iff_getElem.mp hch (j + 1) (by omega)
    have hnodj : ∀ a b (ha : a < (z :: path).length) (hb : b < (z :: path).length),
        (z :: path)[a] = (z :: path)[b] → a = b := fun a b ha hb h => (hnd.getElem_inj_iff).mp h
    have hoff : (z :: path)[j + 1] ∉ Bs.map f := hmin (j + 1) (by omega) (by omega)
    have hRL : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) (z :: path)[j + 1] := by
      rcases hga with ⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩
      · exact (runLetter_of_joinsD htr hcov h).2
      · exact (runLetter_of_joinsD htr hcov h).1
    obtain ⟨e, he, he1, hxm⟩ := hRL
    have mem : ∀ y, Record.GoodAdjD Cat K r (z :: path)[j + 1] y ∨ Record.GoodAdjD Cat K r y (z :: path)[j + 1] →
        ((z :: path)[j + 1], y) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 ∨
          (y, (z :: path)[j + 1]) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 := by
      rintro y ((⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩) | (⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩))
      · exact Or.inl (runJoins_mem _ _ 0 h)
      · exact Or.inr (runJoins_mem _ _ 0 h)
      · exact Or.inr (runJoins_mem _ _ 0 h)
      · exact Or.inl (runJoins_mem _ _ 0 h)
    have hocc : ∀ k, e.2 ≠ .occ k := by
      intro k hk
      have hkm : ((z :: path)[j + 1].1, CExpr.occ k) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
        rw [← he1, ← hk]; exact he
      have := occ_nbrs_le_one (Record.tws Cat K r) ⟨k, hkm⟩ (mem _ (Or.inr hga)) (mem _ (Or.inl hgb))
        (fun h => by have := hnodj _ _ (by omega) (by omega) h; omega)
        (fun h => by have := hnodj _ _ (by omega) (by omega) h; omega)
      have := hnodj _ _ (by omega) (by omega) this
      omega
    refine mem_resLetters (Record.tws Cat K r) (Cat.n0 r.program) he hocc hxm ?_
    intro L hL hletL bp hbp kd hkd heq
    have hletL' : Record.isLetterNode Cat K r L = true := by
      obtain ⟨c, o, hco⟩ := hletL
      unfold Record.isLetterNode; rw [hco]
    have hwL := Record.flen_letter hletL'
    obtain ⟨c', hc', hcase⟩ := leaf_tagged_of_plusD htr hcov (show (e.1, e.2) ∈ leavesFrom (Record.plusD Cat K r) 0 from he)
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨i', j', o', a, ha', -, hd⟩, -⟩
    · -- an occurrence of the letter node `L`, on the run of `t₁`
      set Bv : OccBlock := ⟨e.1, bp.1, kd.1, kd.2⟩ with hBv
      have hBvo : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L Bv := ⟨_, hc', rfl, bp, hbp, rfl, hkd⟩
      have hvB : (z :: path)[j + 1] = blockLetter (Record.tws Cat K r) L Bv 0 := by
        rw [heq]
        have hw : ((Record.tws Cat K r).word L).length = 1 := hwL
        unfold blockLetter
        rw [hw]
        cases hk2 : kd.2 <;> simp [hBv, hk2]
      have hreach : Relation.ReflTransGen (Record.GoodAdjD Cat K r) (z :: path)[j + 1]
          (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) := by
        have hd : (z :: path).drop (j + 1) = (z :: path)[j + 1] :: (z :: path).drop (j + 2) :=
          List.drop_eq_getElem_cons (by omega)
        have hchd : ((z :: path)[j + 1] :: (z :: path).drop (j + 2)).IsChain (Record.GoodAdjD Cat K r) := by
          rw [← hd]; exact hch.drop _
        have := reach_of_cons (R := Record.GoodAdjD Cat K r) (Q := fun _ => True) (fun u v h _ => h) _ _ hchd
          (fun _ _ => trivial)
        have hl2 : ((z :: path)[j + 1] :: (z :: path).drop (j + 2)).getLast (List.cons_ne_nil _ _) =
            (z :: path).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_congr _ (by rw [hd]; exact List.cons_ne_nil _ _) hd.symm, List.getLast_drop]
        rw [hl2, hlastP] at this
        exact this
      have hlink := Relation.EqvGen.symm _ _ (runLinked_of_goodD htr hcov hreach)
      rw [hvB] at hlink
      have hLl := Record.letterNode_eq_of_run hcov hLW hLC hf ha hℓ hlet hB1 hL hletL' hBvo hlink
      subst hLl
      exact hoff (by rw [hvB]; exact List.mem_map_of_mem ((hspec.cover Bv).mp hBvo))
    · -- a leg of `D⁺`: a reader, a selection or the identity of a leaf letter of the catalogue
      rw [hd] at hbp
      rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i') (j := j') (o := o') (a := a) with h | h | h <;>
        rw [h] at hbp
      · simp [leafPorts] at hbp
      · simp [leafPorts] at hbp
      · simp only [leafPorts, List.mem_singleton] at hbp
        subst hbp
        rw [portOccs_leafAddr hL ha' false] at hkd
        simp at hkd
  have hfuel : (path.take i).length < Record.startFuel Cat K r := by
    have hndr : (path.take (i - 1)).Nodup := (List.nodup_cons.mp hnd).2.sublist (List.take_sublist _ _)
    have := length_le_resLetters (Record.tws Cat K r) (Cat.n0 r.program) hndr hres
    simp only [List.length_take] at this ⊢
    unfold Record.startFuel
    omega
  have hsome := seedWalk_complete htr hcov hz hnd' hch' hnon' hzR hnf hsil htail hfuel
  unfold Record.startWalk
  rw [hC, Option.bind_some]
  exact hsome

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hc hinv hflatT hf ha in
/-- **The start of the ribbon of a letter node** (Lemma 14.23, Lemma 14.47): for a flattened letter node `ℓ`
of `D⁺` with the chain `C`, when the run of the letter `t₁` of the first end of its ribbon has an auxiliary end, the
search finds a public start of `D⁺` (a letter carrying a variable, or a cut start) and a chain from it to `t₁`. -/
theorem Record.startWalk_spec {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {C : Chain} (hC : Record.chainOfF Cat K r ℓ = some C)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
      (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) a) :
    ∃ x₀ steps, Record.startWalk Cat K r ℓ = some (x₀, steps) ∧ Record.StartSeedAt Cat r (Record.plusD Cat K r) x₀ ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps
        (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) := by
  obtain ⟨⟨x₀, steps⟩, h⟩ := Option.isSome_iff_exists.mp
    (Record.startWalk_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hc hinv hflatT hf ha hℓ hlet hC haux)
  obtain ⟨h1, h2⟩ := Record.startWalk_sound hℓ hlet hC h
  exact ⟨x₀, steps, h, h1, h2⟩

end Complete

end SymPlGH.Paper.Section14Record

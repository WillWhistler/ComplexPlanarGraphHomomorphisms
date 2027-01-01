module

public import SymPlGH.Paper.Section14RibbonEndsGraph
public import SymPlGH.Paper.Section14RecordPlusRunsChainDeg
public import SymPlGH.Paper.Section14RecordPlusRunsChainDegT
public import SymPlGH.Paper.Section14RecordPlusRunsFlowSum
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14RecordPlusCloseFold

/-!
# Every letter of `D⁺` that is no letter of a local tensor has two incidences (Section 14.10, Lemma 14.40)

When the two arms of every composite of an expression meet in as many letters (`LenOK`), a composite joins every
letter of the target of its first arm to the letter at its place in the source of its second, so the incidences of a
letter (its joins and its places at the source and the target, `incid`) are those in its own leaf
(`incid_eq_leaves`). A letter of an identity, a bend, a reader or a crossing that continues its source one to one onto
it (`LeafTwoInc`) has no incidence or two (`incid_leaf`); so has every letter of the expression that is no letter of a
local tensor (`incid_zero_or_two`).
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Exact

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The two arms of every composite meet in as many letters.** -/
def LenOK : CExpr S → Prop
  | .comp f g => LenOK f ∧ LenOK g ∧ ∀ o o', (runTgt ws f o).length = (runSrc ws g o').length
  | .tensor f g => LenOK f ∧ LenOK g
  | _ => True

/-- **A leaf whose letters have two incidences each**: no selection, and a crossing whose two sides have as many
letters and whose continuation is one to one. -/
def LeafTwoInc : CExpr S → Prop
  | .table _ s t => (portWordAt ws s).length = (portWordAt ws t).length ∧ TableDeg ws s t
  | .select _ => False
  | _ => True

theorem countP_zip_fst_eq : ∀ {l₁ l₂ : List (ℕ × ℕ)}, l₁.length = l₂.length → ∀ x : ℕ × ℕ,
    (List.zip l₁ l₂).countP (fun pr => decide (pr.1 = x)) = l₁.count x
  | [], [], _, _ => by simp
  | a :: l₁, b :: l₂, h, x => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.countP_cons, List.count_cons, countP_zip_fst_eq h x]
      by_cases hx : a = x <;> simp [hx]

theorem countP_zip_snd_eq : ∀ {l₁ l₂ : List (ℕ × ℕ)}, l₁.length = l₂.length → ∀ x : ℕ × ℕ,
    (List.zip l₁ l₂).countP (fun pr => decide (pr.2 = x)) = l₂.count x
  | [], [], _, _ => by simp
  | a :: l₁, b :: l₂, h, x => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.countP_cons, List.count_cons, countP_zip_snd_eq h x]
      by_cases hx : b = x <;> simp [hx]

/-- **A composite whose arms meet in as many letters adds the incidences of its arms.** -/
theorem incid_comp {f g : CExpr S} {o : ℕ} (h : (runTgt ws f o).length = (runSrc ws g (o + leafCount f)).length)
    (x : ℕ × ℕ) : incid ws (.comp f g) o x = incid ws f o x + incid ws g (o + leafCount f) x := by
  unfold incid
  simp only [joinsL, runSrc, runTgt, List.countP_append]
  rw [countP_zip_fst_eq (by simpa using h) x, countP_zip_snd_eq (by simpa using h) x]
  omega

theorem incid_tensor (f g : CExpr S) (o : ℕ) (x : ℕ × ℕ) :
    incid ws (.tensor f g) o x = incid ws f o x + incid ws g (o + leafCount f) x := by
  unfold incid
  simp only [joinsL, runSrc, runTgt, List.countP_append, List.map_append, List.count_append]
  omega

/-- **A letter outside the leaves of an expression has no incidence.** -/
theorem incid_zero_of_range (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) (hx : x.1 < o ∨ o + leafCount c ≤ x.1) :
    incid ws c o x = 0 := by
  unfold incid
  have e1 : (joinsL ws c o).countP (fun pr => decide (pr.1 = x)) = 0 :=
    List.countP_eq_zero.mpr fun pr hpr h => by
      have := joins_range ws c o pr hpr; simp at h; subst h; omega
  have e2 : (joinsL ws c o).countP (fun pr => decide (pr.2 = x)) = 0 :=
    List.countP_eq_zero.mpr fun pr hpr h => by
      have := joins_range ws c o pr hpr; simp at h; subst h; omega
  have e3 : ((runSrc ws c o).map Prod.fst).count x = 0 :=
    List.count_eq_zero.mpr fun h => by have := src_range ws c o x h; omega
  have e4 : ((runTgt ws c o).map Prod.fst).count x = 0 :=
    List.count_eq_zero.mpr fun h => by have := tgt_range ws c o x h; omega
  omega

theorem count_lettersAt_eq (o m : ℕ) (b : Bool) (x : ℕ × ℕ) :
    ((lettersAt o m b).map Prod.fst).count x = if x.1 = o ∧ x.2 < m then 1 else 0 := by
  rw [lettersAt_fst']
  split_ifs with h
  · obtain ⟨x1, x2⟩ := x
    simp only at h
    obtain ⟨rfl, h2⟩ := h
    rw [List.count_eq_one_of_mem ((List.nodup_range).map fun i j h => by simpa using h)
      (List.mem_map.mpr ⟨x2, List.mem_range.mpr h2, rfl⟩)]
  · refine List.count_eq_zero.mpr fun hm => h ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl, List.mem_range.mp hi⟩

/-- **A crossing that continues its source one to one onto it** reaches every letter of its source. -/
theorem tableCont_surj {s t : ℕ × Bool} (hlen : (portWordAt ws s).length = (portWordAt ws t).length)
    (hd : TableDeg ws s t) {i : ℕ} (hi : i < (portWordAt ws s).length) :
    ∃ j < (portWordAt ws t).length, tableCont ws s (portWordAt ws s).length j = i := by
  classical
  have hsub : (Finset.range (portWordAt ws t).length).image (tableCont ws s (portWordAt ws s).length) ⊆
      Finset.range (portWordAt ws t).length := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have := (hd j (Finset.mem_range.mp hj)).1
    exact Finset.mem_range.mpr (by omega)
  have hcard : ((Finset.range (portWordAt ws t).length).image (tableCont ws s (portWordAt ws s).length)).card =
      (portWordAt ws t).length := by
    rw [Finset.card_image_of_injOn fun j hj j' hj' h =>
      (hd j (Finset.mem_range.mp hj)).2 j' (Finset.mem_range.mp hj') h]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; simp)
  have : i ∈ (Finset.range (portWordAt ws t).length).image (tableCont ws s (portWordAt ws s).length) := by
    rw [heq]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨j, hj, h⟩ := Finset.mem_image.mp this
  exact ⟨j, Finset.mem_range.mp hj, h⟩

/-- **A letter of a good leaf has no incidence or two.** -/
theorem incid_leaf (c : CExpr S) (hc : LeafTwoInc ws c) (hcl : ∀ f g, c ≠ .comp f g) (hct : ∀ f g, c ≠ .tensor f g)
    (hco : ∀ k, c ≠ .occ k) (o : ℕ) (x : ℕ × ℕ) : incid ws c o x = 0 ∨ incid ws c o x = 2 := by
  obtain ⟨x1, x2⟩ := x
  cases c with
  | comp f g => exact absurd rfl (hcl f g)
  | tensor f g => exact absurd rfl (hct f g)
  | occ k => exact absurd rfl (hco k)
  | select ls => exact hc.elim
  | identity w =>
      unfold incid
      simp only [joinsL, List.countP_nil, runSrc, runTgt, count_lettersAt_eq]
      split_ifs <;> simp
  | cup w =>
      unfold incid
      simp only [joinsL, List.countP_nil, runSrc, runTgt, List.map_nil, List.count_nil, List.map_append,
        List.count_append, List.map_reverse, List.count_reverse, count_lettersAt_eq]
      split_ifs <;> simp
  | cap w =>
      unfold incid
      simp only [joinsL, List.countP_nil, runSrc, runTgt, List.map_nil, List.count_nil, List.map_append,
        List.count_append, List.map_reverse, List.count_reverse, count_lettersAt_eq]
      split_ifs <;> simp
  | read a =>
      by_cases h1 : x1 = o
      swap
      · left
        exact incid_zero_of_range ws (.read a) o (x1, x2) (by simp only [leafCount]; omega)
      subst h1
      unfold incid
      simp only [joinsL, runSrc, runTgt, lettersAt, List.range_one, List.map_cons, List.map_nil, List.countP_cons,
        List.countP_nil, List.count_cons, List.count_nil]
      rcases x2 with _ | _ | x2 <;> simp
  | table l s t =>
      obtain ⟨hlen, hd⟩ := hc
      by_cases h1 : x1 = o
      swap
      · left
        exact incid_zero_of_range ws (.table l s t) o (x1, x2) (by simp only [leafCount]; omega)
      unfold incid
      simp only [joinsL, runSrc, runTgt, List.map_map, count_lettersAt_eq]
      set ms := (portWordAt ws s).length
      set mt := (portWordAt ws t).length
      have hsame : ∀ (j : ℕ), (j < mt) → tableCont ws s ms j < ms := fun j hj => (hd j hj).1
      · subst h1
        by_cases h2 : x2 < ms
        · -- a letter of the source: its place and the one letter of the target that continues it
          obtain ⟨j, hj, hjc⟩ := tableCont_surj ws hlen hd h2
          have a1 : ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
              (fun pr => decide (pr.1 = (x1, x2))) = 0 :=
            List.countP_eq_zero.mpr fun pr hpr h => by
              obtain ⟨j', -, rfl⟩ := List.mem_map.mp hpr; simp at h; omega
          have a2 : ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
              (fun pr => decide (pr.2 = (x1, x2))) = 1 := by
            have hle := countP_map_range_le mt (fun j => ((x1, ms + j), (x1, tableCont ws s ms j)))
              (fun pr => decide (pr.2 = (x1, x2))) (fun i hi j' hj' h h' => by
                simp at h h'; exact (hd i hi).2 j' hj' (h.trans h'.symm))
            have hpos : 0 < ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
                (fun pr => decide (pr.2 = (x1, x2))) :=
              List.countP_pos_iff.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by simpa using hjc⟩
            omega
          have a4 : ((List.range mt).map fun j => (x1, ms + j)).count (x1, x2) = 0 :=
            count_map_range_eq_zero _ _ _ fun i _ h => by simp at h; omega
          simp only [Function.comp_def] at a4 ⊢
          rw [a1, a2, a4]
          simp [h2]
        · by_cases h3 : x2 < ms + mt
          · have a1 : ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
                (fun pr => decide (pr.1 = (x1, x2))) = 1 := by
              have hle := countP_map_range_le mt (fun j => ((x1, ms + j), (x1, tableCont ws s ms j)))
                (fun pr => decide (pr.1 = (x1, x2))) (fun i _ j' _ h h' => by simp at h h'; omega)
              have hpos : 0 < ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
                  (fun pr => decide (pr.1 = (x1, x2))) :=
                List.countP_pos_iff.mpr ⟨_, List.mem_map.mpr ⟨x2 - ms, List.mem_range.mpr (by omega), rfl⟩,
                  by simp; omega⟩
              omega
            have a2 : ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
                (fun pr => decide (pr.2 = (x1, x2))) = 0 :=
              List.countP_eq_zero.mpr fun pr hpr h => by
                obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hpr
                simp at h
                have := hsame j' (List.mem_range.mp hj'); omega
            have a4 : ((List.range mt).map fun j => (x1, ms + j)).count (x1, x2) = 1 := by
              rw [List.count_eq_one_of_mem ((List.nodup_range).map fun i j h => by simpa using h)
                (List.mem_map.mpr ⟨x2 - ms, List.mem_range.mpr (by omega), by simp; omega⟩)]
            simp only [Function.comp_def] at a4 ⊢
            rw [a1, a2, a4]
            simp [h2]
          · have a1 : ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
                (fun pr => decide (pr.1 = (x1, x2))) = 0 :=
              List.countP_eq_zero.mpr fun pr hpr h => by
                obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hpr; simp at h; have := List.mem_range.mp hj'; omega
            have a2 : ((List.range mt).map fun j => ((x1, ms + j), (x1, tableCont ws s ms j))).countP
                (fun pr => decide (pr.2 = (x1, x2))) = 0 :=
              List.countP_eq_zero.mpr fun pr hpr h => by
                obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hpr
                simp at h
                have := hsame j' (List.mem_range.mp hj'); omega
            have a4 : ((List.range mt).map fun j => (x1, ms + j)).count (x1, x2) = 0 :=
              count_map_range_eq_zero _ _ _ fun i hi h => by simp at h; omega
            simp only [Function.comp_def] at a4 ⊢
            rw [a1, a2, a4]
            simp [h2]

/-- **Every letter that is no letter of a local tensor has no incidence or two**, when the arms of the composites meet
in as many letters and the leaves are good. -/
theorem incid_zero_or_two : ∀ (c : CExpr S) (o : ℕ), LenOK ws c → (∀ e ∈ leavesFrom c o, LeafTwoInc ws e.2) →
    ∀ x : ℕ × ℕ, (∀ k, (x.1, CExpr.occ k) ∉ leavesFrom c o) → incid ws c o x = 0 ∨ incid ws c o x = 2
  | .comp f g, o, hc, hl, x, hx => by
      rw [incid_comp ws (hc.2.2 o _) x]
      by_cases h : x.1 < o + leafCount f
      · rw [incid_zero_of_range ws g _ x (Or.inl h), Nat.add_zero]
        exact incid_zero_or_two f o hc.1 (fun e he => hl e (by simp [leavesFrom, he])) x
          (fun k hk => hx k (by simp [leavesFrom, hk]))
      · rw [incid_zero_of_range ws f o x (Or.inr (by omega)), Nat.zero_add]
        exact incid_zero_or_two g _ hc.2.1 (fun e he => hl e (by simp [leavesFrom, he])) x
          (fun k hk => hx k (by simp [leavesFrom, hk]))
  | .tensor f g, o, hc, hl, x, hx => by
      rw [incid_tensor ws f g o x]
      by_cases h : x.1 < o + leafCount f
      · rw [incid_zero_of_range ws g _ x (Or.inl h), Nat.add_zero]
        exact incid_zero_or_two f o hc.1 (fun e he => hl e (by simp [leavesFrom, he])) x
          (fun k hk => hx k (by simp [leavesFrom, hk]))
      · rw [incid_zero_of_range ws f o x (Or.inr (by omega)), Nat.zero_add]
        exact incid_zero_or_two g _ hc.2 (fun e he => hl e (by simp [leavesFrom, he])) x
          (fun k hk => hx k (by simp [leavesFrom, hk]))
  | .occ k, o, _, _, x, hx => by
      left
      refine incid_zero_of_range ws _ o x ?_
      simp only [leafCount]
      by_contra h
      exact hx k (by simp [leavesFrom]; omega)
  | .identity w, o, _, hl, x, _ => incid_leaf ws (.identity w) (hl (o, (.identity w)) (by simp [leavesFrom])) (by simp) (by simp) (by simp) o x
  | .cup w, o, _, hl, x, _ => incid_leaf ws (.cup w) (hl (o, (.cup w)) (by simp [leavesFrom])) (by simp) (by simp) (by simp) o x
  | .cap w, o, _, hl, x, _ => incid_leaf ws (.cap w) (hl (o, (.cap w)) (by simp [leavesFrom])) (by simp) (by simp) (by simp) o x
  | .read a, o, _, hl, x, _ => incid_leaf ws (.read a) (hl (o, (.read a)) (by simp [leavesFrom])) (by simp) (by simp) (by simp) o x
  | .select ls, o, _, hl, x, _ => incid_leaf ws (.select ls) (hl (o, (.select ls)) (by simp [leavesFrom])) (by simp) (by simp) (by simp) o x
  | .table l s t, o, _, hl, x, _ => incid_leaf ws (.table l s t) (hl (o, (.table l s t)) (by simp [leavesFrom])) (by simp) (by simp) (by simp) o x

end Exact

/-! ## The expansion with markers -/

section Plus

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

theorem lenOK_readsAt (i j : ℕ) : ∀ (off : ℕ) (w : Word),
    LenOK (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w)
  | _, [] => trivial
  | off, _ :: w => ⟨trivial, lenOK_readsAt i j (off + 1) w⟩

theorem length_runTgt_readsAt' (i j : ℕ) : ∀ (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → ∀ (off o : ℕ),
    (runTgt (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o).length = w.length
  | [], _, _, _ => by simp [PlusCatalogue.readsAt, runTgt, lettersAt, portWordAt_empty]
  | a :: w, hw, off, o => by
      simp only [PlusCatalogue.readsAt, runTgt, List.length_append, PlusCatalogue.legTag, List.length_map,
        List.length_range, List.length_cons]
      rw [length_runTgt_readsAt' i j w (fun b hb => hw b (by simp [hb])) (off + 1)]
      simp [portWordAt, Cat.word_leafAddr r.program a (hw a (by simp)), WordNode.dualWord]
      omega

theorem length_runSrc_readsAt' (i j : ℕ) : ∀ (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → ∀ (off o : ℕ),
    (runSrc (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o).length = w.length
  | [], _, _, _ => by simp [PlusCatalogue.readsAt, runSrc, lettersAt, portWordAt_empty]
  | a :: w, hw, off, o => by
      simp only [PlusCatalogue.readsAt, runSrc, List.length_append, PlusCatalogue.legTag, lettersAt, List.length_map,
        List.length_range, List.length_cons]
      rw [length_runSrc_readsAt' i j w (fun b hb => hw b (by simp [hb])) (off + 1)]
      simp [portWordAt, Cat.word_leafAddr r.program a (hw a (by simp)), WordNode.dualWord]
      omega

theorem weightOK_zero : WeightOK Cat (fun _ => (0 : ℤ)) := ⟨fun _ _ => by simp, fun _ _ _ _ _ _ => rfl⟩

/-- **The arms of every composite of the expansion with markers meet in as many letters.** -/
theorem lenOK_blk (hl : Cat.WordsListed r.program) : ∀ {c : CExpr P.R.signature}, Blk Cat r.program (recQ Cat K r) c →
    ∀ {c' : CExpr P.R.signature} {U V : List (Fin P.R.letters)},
    LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) c c' →
    CExpr.Typed P.X (Cat.plusProgram r.program) c' U V → LenOK (Cat.plusProgram r.program) c := by
  intro c hB
  induction hB with
  | plain h =>
      rename_i c
      intro _ _ _ _ _
      cases c <;> simp_all [PlusCatalogue.FlowLeaf, LenOK]
  | occ hQ hu hv =>
      rename_i i j k u v
      intro c' U V hL hT
      simp only [PlusCatalogue.wrapOcc] at hL ⊢
      obtain ⟨R1, X1, rfl, h1, h2⟩ := legRel_comp_inv (comp_not_legPair (r := r)) hL
      obtain ⟨O1, R2, rfl, h3, h4⟩ := legRel_comp_inv (comp_not_legPair (r := r)) h2
      obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) h3
      obtain ⟨V1, T1, T2⟩ := typed_comp_inv hT
      obtain ⟨V2, T3, T4⟩ := typed_comp_inv T2
      obtain ⟨-, e1⟩ := legs_typed Cat r i j u 0 hu h1 T1
      obtain ⟨e2, -⟩ := legs_typed Cat r i j v u.length hv h4 T4
      obtain ⟨e3, e4⟩ := typed_occ_inv T3
      have hin : (P.R.signature.input k).length = u.length := by rw [← e3, e1, List.length_map]
      have hout : (P.R.signature.output k).length = v.length := by rw [← e4, e2, List.length_map]
      refine ⟨lenOK_readsAt i j 0 u, ⟨trivial, lenOK_readsAt i j _ v, fun o o' => ?_⟩, fun o o' => ?_⟩
      · rw [length_runSrc_readsAt' i j v hv]
        simp [runTgt, hout]
      · rw [length_runTgt_readsAt' i j u hu]
        simp [runSrc, lettersAt, hin]
  | comp hf hg ihf ihg =>
      intro c' U V hL hT
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_comp_inv (comp_not_legPair (r := r)) hL
      obtain ⟨V1, Tf, Tg⟩ := typed_comp_inv hT
      refine ⟨ihf hLf Tf, ihg hLg Tg, fun o o' => ?_⟩
      have a := flow_balance (C := fun _ => True) weightOK_zero hl hf hLf Tf (o := o) (fun _ _ _ _ => Iff.rfl)
      have b := flow_balance (C := fun _ => True) weightOK_zero hl hg hLg Tg (o := o') (fun _ _ _ _ => Iff.rfl)
      rw [a.2.1, b.1]
  | tensor hf hg ihf ihg =>
      intro c' U V hL hT
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_tensor_inv (tensor_not_legPair (r := r)) hL
      obtain ⟨U1, U2, V1, V2, rfl, rfl, Tf, Tg⟩ := typed_tensor_inv hT
      exact ⟨ihf hLf Tf, ihg hLg Tg⟩

theorem goodTable_len {ws : WordProgram} {s t : ℕ × Bool} (h : Cat.GoodTable ws s t) :
    (portWordAt (Cat.plusProgram ws) s).length = (portWordAt (Cat.plusProgram ws) t).length := by
  obtain ⟨hs, ht, q, hq, b, ⟨sc, cc, h1, h2⟩ | ⟨M, N, hM, hN, -, -, -, h1, h2⟩⟩ := h
  · obtain ⟨s1, s2⟩ := s; obtain ⟨t1, t2⟩ := t
    simp only at hs ht h1 h2; subst hs ht h1 h2
    simp [portWordAt, Cat.word_catAddr ws q hq]
  · obtain ⟨s1, s2⟩ := s; obtain ⟨t1, t2⟩ := t
    simp only at hs ht h1 h2; subst hs ht h1 h2
    simp [portWordAt, Cat.word_transAddr ws q hq b _ hM, Cat.word_transAddr ws q hq b _ hN]

/-- **The leaves of the expansion with markers are good.** -/
theorem leafTwoInc_plusTagged (htr : Cat.TransColour) (hcov : r.Covered Cat K) :
    ∀ e ∈ leavesFrom (Record.plusTagged Cat K r).2 0, LeafTwoInc (Cat.plusProgram r.program) e.2 := by
  intro e he
  rcases blk_leaf (Record.plusTagged_blk htr r hcov) 0 e he with h | ⟨k, h⟩ | ⟨i, j, off, a, u, v, -, -, -, h⟩
  · obtain ⟨o, d⟩ := e
    simp only at h ⊢
    cases d <;> simp_all [PlusCatalogue.FlowLeaf, LeafTwoInc]
    exact ⟨goodTable_len h, goodTable_deg h⟩
  · rw [h]; trivial
  · rw [h]; exact ⟨rfl, tableDeg_of_le _ le_rfl⟩

theorem leavesFrom_bounds {n : ℕ} {S : CouponSignature n} (c : CExpr S) (o : ℕ) {e : ℕ × CExpr S}
    (he : e ∈ leavesFrom c o) : o ≤ e.1 ∧ e.1 < o + leafCount c := by
  have : e.1 ∈ (leavesFrom c o).map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
  rw [leavesFrom_fst, List.mem_range'_1] at this
  exact this

/-! ## The legs of a local tensor -/

theorem readsAt_leaves (i j : ℕ) : ∀ (w : Word) (off o : ℕ),
    ∀ e ∈ leavesFrom (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o,
      (∃ off' a, a ∈ w ∧ e.2 = Cat.legTag r.program i j off' a) ∨ e.2 = .identity (Cat.emptyAddr r.program, false)
  | [], off, o, e, he => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he; subst he; exact Or.inr rfl
  | a :: w, off, o, e, he => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append, PlusCatalogue.legTag] at he
      rcases he with he | he
      · simp only [List.mem_singleton] at he; subst he; exact Or.inl ⟨off, a, by simp, rfl⟩
      · rcases readsAt_leaves i j w (off + 1) _ e he with ⟨off', b, hb, h⟩ | h
        · exact Or.inl ⟨off', b, by simp [hb], h⟩
        · exact Or.inr h

theorem readsAt_tgt (i j : ℕ) : ∀ (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → ∀ (off o : ℕ),
    ∀ x ∈ (runTgt (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o).map Prod.fst,
      ∃ off' a, a ∈ w ∧ (x.1, Cat.legTag r.program i j off' a) ∈
        leavesFrom (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o ∧ x.2 = 1
  | [], _, off, o, x, hx => by simp [PlusCatalogue.readsAt, runTgt, lettersAt, portWordAt_empty] at hx
  | a :: w, hw, off, o, x, hx => by
      simp only [PlusCatalogue.readsAt, runTgt, List.map_append, List.mem_append, PlusCatalogue.legTag] at hx
      rcases hx with hx | hx
      · simp [portWordAt, Cat.word_leafAddr r.program a (hw a (by simp)), WordNode.dualWord] at hx
        subst hx
        exact ⟨off, a, by simp, by simp [PlusCatalogue.readsAt, leavesFrom, PlusCatalogue.legTag], rfl⟩
      · obtain ⟨off', b, hb, h1, h2⟩ := readsAt_tgt i j w (fun b hb => hw b (by simp [hb])) (off + 1) _ x hx
        refine ⟨off', b, by simp [hb], ?_, h2⟩
        simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append]
        exact Or.inr (by simpa [leafCount, PlusCatalogue.legTag] using h1)

theorem readsAt_src (i j : ℕ) : ∀ (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → ∀ (off o : ℕ),
    ∀ x ∈ (runSrc (Cat.plusProgram r.program) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o).map Prod.fst,
      ∃ off' a, a ∈ w ∧ (x.1, Cat.legTag r.program i j off' a) ∈
        leavesFrom (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o ∧ x.2 = 0
  | [], _, off, o, x, hx => by simp [PlusCatalogue.readsAt, runSrc, lettersAt, portWordAt_empty] at hx
  | a :: w, hw, off, o, x, hx => by
      simp only [PlusCatalogue.readsAt, runSrc, List.map_append, List.mem_append, PlusCatalogue.legTag] at hx
      rcases hx with hx | hx
      · simp [lettersAt, portWordAt, Cat.word_leafAddr r.program a (hw a (by simp)), WordNode.dualWord] at hx
        subst hx
        exact ⟨off, a, by simp, by simp [PlusCatalogue.readsAt, leavesFrom, PlusCatalogue.legTag], rfl⟩
      · obtain ⟨off', b, hb, h1, h2⟩ := readsAt_src i j w (fun b hb => hw b (by simp [hb])) (off + 1) _ x hx
        refine ⟨off', b, by simp [hb], ?_, h2⟩
        simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append]
        exact Or.inr (by simpa [leafCount, PlusCatalogue.legTag] using h1)

/-! ## The neighbours of a letter of a local tensor -/

/-- **A letter of a marker leaf**: a letter of the source (`0`) or the target (`1`) of a marker on a leg. -/
def MkLeafAt (c : CExpr P.R.signature) (o : ℕ) (u : ℕ × ℕ) : Prop :=
  ∃ i j off a, a ∈ Cat.letters ∧ (u.1, Cat.legTag r.program i j off a) ∈ leavesFrom c o ∧ (u.2 = 0 ∨ u.2 = 1)

/-- **A letter of a local tensor.** -/
def OccIdx {n : ℕ} {S : CouponSignature n} (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom c o

theorem occIdx_comp {n : ℕ} {S : CouponSignature n} {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ}
    (h : OccIdx (.comp f g) o x) : OccIdx f o x ∨ OccIdx g (o + leafCount f) x := by
  obtain ⟨k, hk⟩ := h
  simp only [leavesFrom, List.mem_append] at hk
  rcases hk with hk | hk
  exacts [Or.inl ⟨k, hk⟩, Or.inr ⟨k, hk⟩]

theorem occIdx_tensor {n : ℕ} {S : CouponSignature n} {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ}
    (h : OccIdx (.tensor f g) o x) : OccIdx f o x ∨ OccIdx g (o + leafCount f) x := by
  obtain ⟨k, hk⟩ := h
  simp only [leavesFrom, List.mem_append] at hk
  rcases hk with hk | hk
  exacts [Or.inl ⟨k, hk⟩, Or.inr ⟨k, hk⟩]

theorem occIdx_bounds {n : ℕ} {S : CouponSignature n} {c : CExpr S} {o : ℕ} {x : ℕ × ℕ} (h : OccIdx c o x) :
    o ≤ x.1 ∧ x.1 < o + leafCount c := by
  obtain ⟨k, hk⟩ := h
  exact leavesFrom_bounds c o hk

theorem mkLeafAt_left {f g : CExpr P.R.signature} {o : ℕ} {u : ℕ × ℕ}
    (h : MkLeafAt (r := r) (Cat := Cat) f o u) : MkLeafAt (r := r) (Cat := Cat) (.comp f g) o u ∧
      MkLeafAt (r := r) (Cat := Cat) (.tensor f g) o u := by
  obtain ⟨i, j, off, a, ha, hl, h2⟩ := h
  exact ⟨⟨i, j, off, a, ha, by simp [leavesFrom, hl], h2⟩, ⟨i, j, off, a, ha, by simp [leavesFrom, hl], h2⟩⟩

theorem mkLeafAt_right {f g : CExpr P.R.signature} {o : ℕ} {u : ℕ × ℕ}
    (h : MkLeafAt (r := r) (Cat := Cat) g (o + leafCount f) u) : MkLeafAt (r := r) (Cat := Cat) (.comp f g) o u ∧
      MkLeafAt (r := r) (Cat := Cat) (.tensor f g) o u := by
  obtain ⟨i, j, off, a, ha, hl, h2⟩ := h
  exact ⟨⟨i, j, off, a, ha, by simp [leavesFrom, hl], h2⟩, ⟨i, j, off, a, ha, by simp [leavesFrom, hl], h2⟩⟩

theorem readsAt_not_occ (i j : ℕ) (w : Word) (off o : ℕ) (x : ℕ × ℕ) :
    ¬ OccIdx (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o x := by
  rintro ⟨k, hk⟩
  rcases readsAt_leaves i j w off o _ hk with ⟨off', a, -, h⟩ | h
  · simp [PlusCatalogue.legTag] at h
  · simp at h

/-- **The letters of a local tensor of the expansion with markers** are no letters of its source or its target, and
every join at such a letter joins it to a letter of a marker on one of its legs. -/
theorem occ_joins_blk : ∀ {c : CExpr P.R.signature}, Blk Cat r.program (recQ Cat K r) c → ∀ o : ℕ,
    (∀ x ∈ (runSrc (Cat.plusProgram r.program) c o).map Prod.fst, ¬ OccIdx c o x) ∧
    (∀ x ∈ (runTgt (Cat.plusProgram r.program) c o).map Prod.fst, ¬ OccIdx c o x) ∧
    ∀ pr ∈ joinsL (Cat.plusProgram r.program) c o,
      (OccIdx c o pr.1 → MkLeafAt (r := r) (Cat := Cat) c o pr.2) ∧
      (OccIdx c o pr.2 → MkLeafAt (r := r) (Cat := Cat) c o pr.1) := by
  intro c hB
  induction hB with
  | plain h =>
      rename_i c
      intro o
      have hno : ∀ x, ¬ OccIdx c o x := by
        rintro x ⟨k, hk⟩
        have hl : IsLeaf c := by cases c <;> simp_all [PlusCatalogue.FlowLeaf, IsLeaf]
        rw [(leavesFrom_leaf hl o).1, List.mem_singleton] at hk
        cases hk
        simp [PlusCatalogue.FlowLeaf] at h
      exact ⟨fun x _ => hno x, fun x _ => hno x, fun pr _ => ⟨fun h => absurd h (hno _), fun h => absurd h (hno _)⟩⟩
  | occ hQ hu hv =>
      rename_i i j k u v
      intro o
      set A := Cat.readsAt r.program (Cat.legTag r.program i j) 0 u with hA
      set B := Cat.readsAt r.program (Cat.legTag r.program i j) u.length v with hBdef
      have hW : Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v = .comp A (.comp (.occ k) B) := rfl
      rw [hW]
      -- the only local tensor is at `o + leafCount A`
      have hidx : ∀ x, OccIdx (.comp A (.comp (.occ k) B)) o x → x.1 = o + leafCount A := by
        intro x hx
        rcases occIdx_comp hx with h | h
        · exact absurd h (readsAt_not_occ i j u 0 o x)
        rcases occIdx_comp h with h | h
        · obtain ⟨k', hk'⟩ := h; simp [leavesFrom] at hk'; exact hk'.1
        · exact absurd h (readsAt_not_occ i j v u.length _ x)
      have hoccA : OccIdx (.comp A (.comp (.occ k) B)) o (o + leafCount A, 0) :=
        ⟨k, by simp [leavesFrom]⟩
      have hlo : leafCount (CExpr.occ (S := P.R.signature) k) = 1 := rfl
      have huL : ∀ a ∈ u, a ∈ Cat.letters := hu
      have hvL : ∀ a ∈ v, a ∈ Cat.letters := hv
      refine ⟨fun x hx hocc => ?_, fun x hx hocc => ?_, fun pr hpr => ?_⟩
      · have := src_range (Cat.plusProgram r.program) A o x hx
        have := hidx x hocc; omega
      · simp only [runTgt] at hx
        have := tgt_range (Cat.plusProgram r.program) B _ x hx
        have := hidx x hocc; omega
      · simp only [joinsL, List.mem_append, runSrc] at hpr
        rcases hpr with (hpr | ((hpr | hpr) | hpr)) | hpr
        · have := joins_range (Cat.plusProgram r.program) A o pr hpr
          exact ⟨fun h => by have := hidx _ h; omega, fun h => by have := hidx _ h; omega⟩
        · simp [joinsL] at hpr
        · have := joins_range (Cat.plusProgram r.program) B _ pr hpr
          exact ⟨fun h => by have := hidx _ h; omega, fun h => by have := hidx _ h; omega⟩
        · -- the outputs of the local tensor and the legs of its target
          have h12 := List.of_mem_zip hpr
          have h1 : pr.1.1 = o + leafCount A := by
            obtain ⟨y, hy, he⟩ := List.mem_map.mp h12.1
            simp only [runTgt, List.mem_map, List.mem_range] at hy
            obtain ⟨j', -, rfl⟩ := hy
            rw [← he]
          obtain ⟨off', a, ha, hl, h2⟩ := readsAt_src i j v hvL u.length _ pr.2 h12.2
          have hmk : MkLeafAt (r := r) (Cat := Cat) (.comp A (.comp (.occ k) B)) o pr.2 :=
            ⟨i, j, off', a, hvL a ha, by
              simp only [leavesFrom, List.mem_append]; exact Or.inr (Or.inr hl), Or.inl h2⟩
          refine ⟨fun _ => hmk, fun h => ?_⟩
          have := hidx _ h
          have := src_range (Cat.plusProgram r.program) B _ pr.2 h12.2
          omega
        · -- the legs of the source and the inputs of the local tensor
          have h12 := List.of_mem_zip hpr
          have h2 : pr.2.1 = o + leafCount A := by
            obtain ⟨y, hy, he⟩ := List.mem_map.mp h12.2
            simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at hy
            obtain ⟨j', -, rfl⟩ := hy
            rw [← he]
          obtain ⟨off', a, ha, hl, h1⟩ := readsAt_tgt i j u huL 0 o pr.1 h12.1
          have hmk : MkLeafAt (r := r) (Cat := Cat) (.comp A (.comp (.occ k) B)) o pr.1 :=
            ⟨i, j, off', a, huL a ha, by
              simp only [leavesFrom, List.mem_append]; exact Or.inl hl, Or.inr h1⟩
          refine ⟨fun h => ?_, fun _ => hmk⟩
          have := hidx _ h
          have := tgt_range (Cat.plusProgram r.program) A o pr.1 h12.1
          omega
  | comp hf hg ihf ihg =>
      rename_i f g
      intro o
      obtain ⟨f1, f2, f3⟩ := ihf o
      obtain ⟨g1, g2, g3⟩ := ihg (o + leafCount f)
      refine ⟨fun x hx hocc => ?_, fun x hx hocc => ?_, fun pr hpr => ?_⟩
      · have := src_range (Cat.plusProgram r.program) f o x hx
        rcases occIdx_comp hocc with h | h
        · exact f1 x hx h
        · have := occIdx_bounds h; omega
      · simp only [runTgt] at hx
        have := tgt_range (Cat.plusProgram r.program) g _ x hx
        rcases occIdx_comp hocc with h | h
        · have := occIdx_bounds h; omega
        · exact g2 x hx h
      · simp only [joinsL, List.mem_append] at hpr
        rcases hpr with (hpr | hpr) | hpr
        · have hr := joins_range (Cat.plusProgram r.program) f o pr hpr
          refine ⟨fun h => (mkLeafAt_left ((f3 pr hpr).1 ?_)).1, fun h => (mkLeafAt_left ((f3 pr hpr).2 ?_)).1⟩
          · rcases occIdx_comp h with h | h
            · exact h
            · have := occIdx_bounds h; omega
          · rcases occIdx_comp h with h | h
            · exact h
            · have := occIdx_bounds h; omega
        · have hr := joins_range (Cat.plusProgram r.program) g _ pr hpr
          refine ⟨fun h => (mkLeafAt_right ((g3 pr hpr).1 ?_)).1, fun h => (mkLeafAt_right ((g3 pr hpr).2 ?_)).1⟩
          · rcases occIdx_comp h with h | h
            · have := occIdx_bounds h; omega
            · exact h
          · rcases occIdx_comp h with h | h
            · have := occIdx_bounds h; omega
            · exact h
        · have h12 := List.of_mem_zip hpr
          have r1 := tgt_range (Cat.plusProgram r.program) f o _ h12.1
          have r2 := src_range (Cat.plusProgram r.program) g _ _ h12.2
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases occIdx_comp h with h | h
            · exact absurd h (f2 _ h12.1)
            · have := occIdx_bounds h; omega
          · rcases occIdx_comp h with h | h
            · have := occIdx_bounds h; omega
            · exact absurd h (g1 _ h12.2)
  | tensor hf hg ihf ihg =>
      rename_i f g
      intro o
      obtain ⟨f1, f2, f3⟩ := ihf o
      obtain ⟨g1, g2, g3⟩ := ihg (o + leafCount f)
      refine ⟨fun x hx hocc => ?_, fun x hx hocc => ?_, fun pr hpr => ?_⟩
      · simp only [runSrc, List.map_append, List.mem_append] at hx
        rcases hx with hx | hx
        · have := src_range (Cat.plusProgram r.program) f o x hx
          rcases occIdx_tensor hocc with h | h
          · exact f1 x hx h
          · have := occIdx_bounds h; omega
        · have := src_range (Cat.plusProgram r.program) g _ x hx
          rcases occIdx_tensor hocc with h | h
          · have := occIdx_bounds h; omega
          · exact g1 x hx h
      · simp only [runTgt, List.map_append, List.mem_append] at hx
        rcases hx with hx | hx
        · have := tgt_range (Cat.plusProgram r.program) f o x hx
          rcases occIdx_tensor hocc with h | h
          · exact f2 x hx h
          · have := occIdx_bounds h; omega
        · have := tgt_range (Cat.plusProgram r.program) g _ x hx
          rcases occIdx_tensor hocc with h | h
          · have := occIdx_bounds h; omega
          · exact g2 x hx h
      · simp only [joinsL, List.mem_append] at hpr
        rcases hpr with hpr | hpr
        · have hr := joins_range (Cat.plusProgram r.program) f o pr hpr
          refine ⟨fun h => (mkLeafAt_left ((f3 pr hpr).1 ?_)).2, fun h => (mkLeafAt_left ((f3 pr hpr).2 ?_)).2⟩
          · rcases occIdx_tensor h with h | h
            · exact h
            · have := occIdx_bounds h; omega
          · rcases occIdx_tensor h with h | h
            · exact h
            · have := occIdx_bounds h; omega
        · have hr := joins_range (Cat.plusProgram r.program) g _ pr hpr
          refine ⟨fun h => (mkLeafAt_right ((g3 pr hpr).1 ?_)).2, fun h => (mkLeafAt_right ((g3 pr hpr).2 ?_)).2⟩
          · rcases occIdx_tensor h with h | h
            · have := occIdx_bounds h; omega
            · exact h
          · rcases occIdx_tensor h with h | h
            · have := occIdx_bounds h; omega
            · exact h

/-- **The joins of the closed expansion with markers**: a letter with a join that is no letter of a local tensor has
exactly two incidences, and every join at a letter of a local tensor ends at a letter of a marker on one of its legs. -/
theorem Record.plusTagged_joins (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = []) :
    (∀ v u, JoinAdj (joinsL (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0) v u →
      ¬ OccIdx (Record.plusTagged Cat K r).2 0 v →
      incAll (joinsL (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0) v = 2) ∧
    (∀ v u, OccIdx (Record.plusTagged Cat K r).2 0 v →
      JoinAdj (joinsL (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0) v u →
      MkLeafAt (r := r) (Cat := Cat) (Record.plusTagged Cat K r).2 0 u) := by
  have hB := Record.plusTagged_blk htr r hcov
  have hL : LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (Record.plusTagged Cat K r).2
      (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 := plusWithG_legRel Cat K r
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program) (Cat.idLeg r.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨E, ps, hE⟩ := Record.plusWithG_closes Cat K r (Cat.idLeg r.program) hleg hl hold hwt hcov hroot hwords
  have hT : CExpr.Typed P.X (Cat.plusProgram r.program) (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 [] [] :=
    ⟨E, ps, hE⟩
  have hlen := lenOK_blk hl hB hL hT
  have hfb := flow_balance (C := fun _ => True) weightOK_zero hl hB hL hT (o := 0) (fun _ _ _ _ => Iff.rfl)
  have hsrc : runSrc (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0 = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using hfb.1)
  have htgt : runTgt (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0 = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using hfb.2.1)
  refine ⟨fun v u h hv => ?_, fun v u hv h => ?_⟩
  · have h02 := incid_zero_or_two (Cat.plusProgram r.program) _ 0 hlen (leafTwoInc_plusTagged htr hcov) v
      (fun k hk => hv ⟨k, hk⟩)
    have heq : incAll (joinsL (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0) v =
        incid (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0 v := by
      unfold incAll incTo incid
      rw [hsrc, htgt]
      simp only [Bool.and_true, List.map_nil, List.count_nil, Nat.add_zero]
      congr 1 <;> exact List.countP_congr fun pr _ => by simp
    have hpos : 1 ≤ incAll (joinsL (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0) v :=
      one_le_incTo h rfl
    omega
  · have hj := (occ_joins_blk hB 0).2.2
    rcases h with h | h
    · exact (hj _ h).1 hv
    · exact (hj _ h).2 hv

end Plus

end SymPlGH.Paper.Section14Record

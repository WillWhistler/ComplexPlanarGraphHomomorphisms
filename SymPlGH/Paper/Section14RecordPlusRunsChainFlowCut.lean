module

public import SymPlGH.Paper.Section14RecordPlusRunsFlowSum
public import SymPlGH.Paper.Section14RecordPlusRunsChainLegFaces

/-!
# The balance of the runs cut at the through currents (Lemma 14.40; Section 14.10, Lemma 14.47)

A run of the expansion stops where a map takes up or delivers its displacement wire: at a crossing or a transport of
the expansion, `Y A → B Y`, the continuation of the last letter `A` of its source into the first letter `B` of its
target is cut (`CutPair`). The two letters of the cut become ends (`cutEnds`): `A` with the value `-wt A`, `B` with the
value `wt B`. For a set `C` of letters closed under the joins that are not cut, the balance of `flow_balance` holds with
these ends added (`flow_balance_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wt : Fin P.R.letters → ℤ}
  {C : ℕ × ℕ → Prop}

variable (Cat K r wt) in
/-- **The ends at a cut crossing**: the last letter of its source with the value `-wt A`, the first letter of its
target with the value `wt B`. -/
def cutEntries (e : ℕ × CExpr P.R.signature) : List ((ℕ × ℕ) × ℤ) :=
  match e.2 with
  | .table _ s t => if s.2 = false then
        [((e.1, (portWordAt (Cat.plusProgram r.program) s).length - 1),
            -wt (P.X.letterOf ((portWordAt (Cat.plusProgram r.program) s).getLastD (0, false)))),
          ((e.1, (portWordAt (Cat.plusProgram r.program) s).length),
            wt (P.X.letterOf ((portWordAt (Cat.plusProgram r.program) t).headD (0, false))))]
      else []
  | _ => []

variable (Cat K r wt) in
/-- **The ends at the cuts of an expression** whose first leaf is `o`. -/
def cutEnds (c : CExpr P.R.signature) (o : ℕ) : List ((ℕ × ℕ) × ℤ) := (leavesFrom c o).flatMap (cutEntries Cat r wt)

variable (Cat r) in
/-- **A cut join**: the continuation of the last letter of the source of a crossing of the expansion into the first
letter of its target, at a leaf of `L`. -/
def CutPair (L : List (ℕ × CExpr P.R.signature)) (x y : ℕ × ℕ) : Prop :=
  ∃ e ∈ L, ∃ l s t, e.2 = CExpr.table l s t ∧ s.2 = false ∧
    x = (e.1, (portWordAt (Cat.plusProgram r.program) s).length) ∧
    y = (e.1, tableCont (Cat.plusProgram r.program) s (portWordAt (Cat.plusProgram r.program) s).length 0)

/-- **A crossing `Y A → B Y` cut at its through current** reads at its target, less what it reads at its source, the
weight of `B` less that of `A`, as far as they lie in `C`. -/
theorem table_balance_cut {l : ℕ} {s t : ℕ × Bool} {o : ℕ} {Y : Word} {A B : Letter}
    (hs : portWordAt (Cat.plusProgram r.program) s = Y ++ [A]) (ht : portWordAt (Cat.plusProgram r.program) t = B :: Y)
    (hcont : ∀ j, tableCont (Cat.plusProgram r.program) s (Y.length + 1) j = (j + Y.length) % (Y.length + 1))
    (hC : ∀ j, 0 < j → j < Y.length + 1 → (C (o, Y.length + 1 + j) ↔ C (o, (j + Y.length) % (Y.length + 1)))) :
    slotSum C wt (runTgt (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o)
        ((portWordAt (Cat.plusProgram r.program) t).map P.X.letterOf) -
      slotSum C wt (runSrc (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o)
        ((portWordAt (Cat.plusProgram r.program) s).map P.X.letterOf) =
      (if C (o, Y.length + 1) then wt (P.X.letterOf B) else 0) - (if C (o, Y.length) then wt (P.X.letterOf A) else 0) := by
  simp only [runTgt, runSrc, lettersAt, hs, ht, List.length_append, List.length_singleton, List.length_cons,
    List.length_nil, Nat.zero_add]
  have ht' : (List.range (Y.length + 1)).map (fun j => ((o, Y.length + 1 + j), false)) =
      ((o, Y.length + 1), false) :: (List.range Y.length).map (fun i => ((o, Y.length + 1 + (i + 1)), false)) := by
    rw [List.range_succ_eq_map]; simp [Function.comp_def]
  have hs' : (List.range (Y.length + 1)).map (fun i => ((o, i), false)) =
      (List.range Y.length).map (fun i => ((o, i), false)) ++ [((o, Y.length), false)] := by
    rw [List.range_succ]; simp
  rw [ht', hs']
  simp only [List.map_cons, List.map_append, List.map_singleton]
  rw [slotSum_cons, slotSum_append (by simp)]
  rw [slotSum_congr _ (L' := (List.range Y.length).map fun i => ((o, i), false)) (by simp) (fun k hk hk' => by
    simp only [List.getElem_map, List.getElem_range]
    have := hC (k + 1) (by omega) (by simp at hk; omega)
    rw [show (k + 1 + Y.length) % (Y.length + 1) = k by
      rw [show k + 1 + Y.length = k + (Y.length + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by simp at hk; omega)] at this
    exact this)]
  rw [slotSum_cons]
  simp only [slotSum_nil_left, add_zero]
  ring

theorem cutEnds_comp (f g : CExpr P.R.signature) (o : ℕ) :
    cutEnds Cat r wt (.comp f g) o = cutEnds Cat r wt f o ++ cutEnds Cat r wt g (o + leafCount f) := by
  simp [cutEnds, leavesFrom]

theorem cutEnds_tensor (f g : CExpr P.R.signature) (o : ℕ) :
    cutEnds Cat r wt (.tensor f g) o = cutEnds Cat r wt f o ++ cutEnds Cat r wt g (o + leafCount f) := by
  simp [cutEnds, leavesFrom]

/-- The cut of a crossing `Y A → B Y` at the leaf `o` of `L`. -/
theorem table_cut_step {L : List (ℕ × CExpr P.R.signature)} (hnd : (L.map Prod.fst).Nodup) {l : ℕ} {s t : ℕ × Bool}
    {o : ℕ} (hmem : (o, CExpr.table l s t) ∈ L) (hs2 : s.2 = false) {Y : Word} {A B : Letter}
    (hs : portWordAt (Cat.plusProgram r.program) s = Y ++ [A]) (ht : portWordAt (Cat.plusProgram r.program) t = B :: Y)
    (hcont : ∀ j, tableCont (Cat.plusProgram r.program) s (Y.length + 1) j = (j + Y.length) % (Y.length + 1))
    (hC : ∀ x y φ, RunJoins (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o x y φ →
      ¬ CutPair Cat r L x y → (C x ↔ C y)) :
    slotSum C wt (runTgt (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o)
        ((portWordAt (Cat.plusProgram r.program) t).map P.X.letterOf) -
      slotSum C wt (runSrc (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o)
        ((portWordAt (Cat.plusProgram r.program) s).map P.X.letterOf) =
      endSum C (tagEnds Cat K r wt (.table l s t) o) + endSum C (cutEnds Cat r wt (.table l s t) o) := by
  rw [table_balance_cut hs ht hcont (fun j hj0 hj => ?_)]
  · have hends : tagEnds Cat K r wt (.table l s t) o = [] := by simp [tagEnds, leavesFrom, endEntries, hs2]
    rw [hends, endSum_nil, zero_add]
    simp only [cutEnds, leavesFrom, List.flatMap_cons, List.flatMap_nil, List.append_nil, cutEntries, hs2,
      ↓reduceIte, hs, ht, List.length_append, List.length_singleton, Nat.add_sub_cancel, endSum_cons, endSum_nil,
      List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton, List.headD_cons]
    simp only [Option.some_or, Option.getD_some]
    split_ifs <;> ring
  · refine hC _ _ false ⟨j, by rw [ht]; simpa using hj, ?_, ?_, rfl⟩ ?_
    · rw [hs]; simp
    · rw [hs, List.length_append, List.length_singleton, hcont]
    · rintro ⟨e, he, l', s', t', he2, -, hx, -⟩
      have hee : e = (o, CExpr.table l s t) := List.inj_on_of_nodup_map hnd he hmem (by
        have := congrArg Prod.fst hx; simpa using this.symm)
      subst hee
      simp only [CExpr.table.injEq] at he2
      obtain ⟨-, rfl, -⟩ := he2
      simp only [hs, List.length_append, List.length_singleton, Prod.mk.injEq] at hx
      omega

/-- The crossings of a local tensor with its legs are its markers. -/
theorem wrapOcc_tables (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (o : ℕ) :
    ∀ e ∈ leavesFrom (Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v) o, ∀ l s t,
      e.2 = CExpr.table l s t → s.2 = true := by
  intro e he l s t h
  simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append] at he
  rcases he with he | he | he
  · rcases readsAt_legTag_leaves Cat r.program i j u 0 o e he with ⟨_, _, _, a, h2⟩ | ⟨_, h2⟩
    · rw [h2] at h; simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h; rw [← h.2.1]
    · rw [h2] at h; cases h
  · simp only [leavesFrom, List.mem_singleton] at he; subst he; cases h
  · rcases readsAt_legTag_leaves Cat r.program i j v u.length _ e he with ⟨_, _, _, a, h2⟩ | ⟨_, h2⟩
    · rw [h2] at h; simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h; rw [← h.2.1]
    · rw [h2] at h; cases h

theorem cutEnds_wrapOcc (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (o : ℕ) :
    cutEnds Cat r wt (Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v) o = [] := by
  unfold cutEnds
  rw [List.flatMap_eq_nil_iff]
  intro e he
  unfold cutEntries
  split
  · rename_i l s t h
    rw [if_neg (by rw [wrapOcc_tables i j k u v o e he l s t h]; simp)]
  · rfl

/-- **The balance of the runs cut at the through currents**: for a set `C` of letters closed under the joins that are
not cut, the weight read at the target, less the weight read at the source, is the sum of the values of the ends and
of the cut ends in `C`. -/
theorem flow_balance_cut (hw : WeightOK Cat wt) (hl : Cat.WordsListed r.program) {L : List (ℕ × CExpr P.R.signature)}
    (hnd : (L.map Prod.fst).Nodup) : ∀ {c : CExpr P.R.signature}, Blk Cat r.program (recQ Cat K r) c →
    ∀ {c' : CExpr P.R.signature} {U V : List (Fin P.R.letters)} {o : ℕ},
    LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) c c' →
    CExpr.Typed P.X (Cat.plusProgram r.program) c' U V → (∀ e ∈ leavesFrom c o, e ∈ L) →
    (∀ x y φ, RunJoins (Cat.plusProgram r.program) c o x y φ → ¬ CutPair Cat r L x y → (C x ↔ C y)) →
    (runSrc (Cat.plusProgram r.program) c o).length = U.length ∧
      (runTgt (Cat.plusProgram r.program) c o).length = V.length ∧
      slotSum C wt (runTgt (Cat.plusProgram r.program) c o) V - slotSum C wt (runSrc (Cat.plusProgram r.program) c o) U =
        endSum C (tagEnds Cat K r wt c o) + endSum C (cutEnds Cat r wt c o) := by
  intro c hB
  induction hB with
  | plain hc =>
      rename_i c
      intro c' U V o hL hT hsub hC
      cases c with
      | identity p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_identity_inv hT
          simp [runSrc, runTgt, tagEnds, cutEnds, cutEntries, leavesFrom, endEntries, lettersAt, portW]
      | cup p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_cup_inv hT
          refine ⟨by simp [runSrc], by simp [runTgt, lettersAt, WordNode.dualWord], ?_⟩
          have hb := cup_balance (C := C) hw hl o p
          simp only [runTgt, runSrc]
          rw [hb]
          simp [tagEnds, cutEnds, cutEntries, leavesFrom, endEntries]
      | cap p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_cap_inv hT
          refine ⟨by simp [runSrc, lettersAt, WordNode.dualWord], by simp [runTgt], ?_⟩
          have hb := cap_balance (C := C) hw hl o p
          simp only [runTgt, runSrc]
          rw [hb]
          simp [tagEnds, cutEnds, cutEntries, leavesFrom, endEntries]
      | table l s t =>
          have hmem : (o, CExpr.table l s t) ∈ L := hsub _ (by simp [leavesFrom])
          obtain ⟨hs2, ht2, q, hq, b, hst⟩ := hc
          have hR : ∀ d, ¬ LegPair (Cat.legTag r.program) (Cat.idLeg r.program) (.table l s t) d := by
            rintro d ⟨i, j, o', a, h, -⟩
            simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h
            rw [h.2.1] at hs2
            cases hs2
          obtain rfl := legRel_plain_inv hR (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_table_inv hT
          refine ⟨by simp [runSrc, lettersAt], by simp [runTgt], ?_⟩
          obtain ⟨s1, s2⟩ := s
          obtain ⟨t1, t2⟩ := t
          simp only at hs2 ht2
          subst hs2 ht2
          set Y := (Cat.plusProgram r.program).word (Cat.portNode r.program q b) with hY
          rcases hst with ⟨sc, cc, hs1, ht1⟩ | ⟨M, N, hM, hN, hM2, hN2, hcol, hs1, ht1⟩
          · simp only at hs1 ht1
            subst hs1 ht1
            refine table_cut_step hnd hmem rfl (Y := Y) (A := Cat.colourLetter sc cc) (B := Cat.colourLetter sc cc)
              ?_ ?_ ?_ hC
            · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
            · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
            · intro j
              simp only [tableCont, Bool.false_eq_true, ite_false]
              rw [PlusCatalogue.node_catAddr r.program q hq b sc cc]
              simp only [Cat.word_leafAddr r.program _ (Cat.colourLetter_mem sc cc), List.length_singleton, ite_true]
              congr 1
          · simp only at hs1 ht1
            subst hs1 ht1
            refine table_cut_step hnd hmem rfl (Y := Y) (A := M) (B := N) ?_ ?_ ?_ hC
            · simp [portWordAt, Cat.word_transAddr r.program q hq b M hM, hY]
            · simp [portWordAt, Cat.word_transAddr r.program q hq b N hN, hY]
            · intro j
              simp only [tableCont, Bool.false_eq_true, ite_false]
              rw [PlusCatalogue.node_transAddr r.program q hq b M hM]
              simp only [Cat.word_leafAddr r.program _ hM, List.length_singleton, ite_true]
              congr 1
      | read a =>
          have hmem : (o, CExpr.read a) ∈ L := hsub _ (by simp [leavesFrom])
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_read_inv hT
          have hnc : ¬ CutPair Cat r L (o, 1) (o, 0) := by
            rintro ⟨e, he, l', s', t', he2, -, hx, -⟩
            have hee : e = (o, CExpr.read a) := List.inj_on_of_nodup_map hnd he hmem (by
              have := congrArg Prod.fst hx; simpa using this.symm)
            subst hee
            cases he2
          have h01 : C (o, 1) ↔ C (o, 0) := hC (o, 1) (o, 0) false ⟨rfl, rfl, rfl⟩ hnc
          simp [runSrc, runTgt, lettersAt, tagEnds, cutEnds, cutEntries, leavesFrom, endEntries, slotSum, h01]
      | _ => exact absurd hc id
  | occ hQ hu hv =>
      rename_i i j k u v
      intro c' U V o hL hT hsub hC
      -- no join inside a local tensor with its legs is cut
      have hC' : ∀ x y φ, RunJoins (Cat.plusProgram r.program) (Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v)
          o x y φ → (C x ↔ C y) := by
        intro x y φ h
        refine hC x y φ h ?_
        rintro ⟨e, he, l', s', t', he2, hs', hx, -⟩
        obtain ⟨⟨hxr, hxr'⟩, -⟩ : (o ≤ x.1 ∧ x.1 < o + leafCount (Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v)) ∧
            True := ⟨by
              have := (joins_range (Cat.plusProgram r.program) _ o _ (runJoins_mem _ _ o h)).1
              exact this, trivial⟩
        obtain ⟨e', he', he'1⟩ : ∃ e' ∈ leavesFrom (Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v) o,
            e'.1 = x.1 := by
          have hmap := leavesFrom_fst (Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v) o
          have : x.1 ∈ (leavesFrom (Cat.wrapOcc r.program (Cat.legTag r.program i j) k u v) o).map Prod.fst := by
            rw [hmap, List.mem_range']; exact ⟨x.1 - o, by omega, by omega⟩
          obtain ⟨e', h1, h2⟩ := List.mem_map.mp this
          exact ⟨e', h1, h2⟩
        have hee : e' = e := List.inj_on_of_nodup_map hnd (hsub e' he') he (by rw [he'1, hx])
        subst hee
        have := wrapOcc_tables (r := r) i j k u v o e' he' l' s' t' he2
        rw [hs'] at this; cases this
      obtain ⟨a1, a2, a3⟩ := flow_balance (C := C) hw hl (Blk.occ hQ hu hv) hL hT hC'
      refine ⟨a1, a2, ?_⟩
      rw [a3, cutEnds_wrapOcc (r := r) i j k u v o, endSum_nil, add_zero]
  | comp hf hg ihf ihg =>
      rename_i f g
      intro c' U V o hL hT hsub hC
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_comp_inv (comp_not_legPair (r := r)) hL
      obtain ⟨V1, Tf, Tg⟩ := typed_comp_inv hT
      obtain ⟨a1, a2, a3⟩ := ihf hLf Tf (fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inl he))
        (fun x y φ h => hC x y φ (Or.inl h))
      obtain ⟨b1, b2, b3⟩ := ihg hLg Tg (o := o + leafCount f)
        (fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he))
        (fun x y φ h => hC x y φ (Or.inr (Or.inl h)))
      have hcancel : slotSum C wt (runTgt (Cat.plusProgram r.program) f o) V1 =
          slotSum C wt (runSrc (Cat.plusProgram r.program) g (o + leafCount f)) V1 := by
        refine slotSum_congr V1 (by rw [a2, b1]) (fun k hk hk' => ?_)
        refine hC _ _ _ (Or.inr (Or.inr ⟨k, (runTgt (Cat.plusProgram r.program) f o)[k].2,
          (runSrc (Cat.plusProgram r.program) g (o + leafCount f))[k].2, ?_, ?_, rfl⟩)) ?_
        · rw [List.getElem?_eq_getElem hk]
        · rw [List.getElem?_eq_getElem hk']
        · rintro ⟨e, -, l', s', t', -, -, hx, hy⟩
          have h1 := tgt_range (Cat.plusProgram r.program) f o _ (List.mem_map_of_mem (List.getElem_mem hk))
          have h2 := src_range (Cat.plusProgram r.program) g _ _ (List.mem_map_of_mem (List.getElem_mem hk'))
          rw [hx] at h1; rw [hy] at h2
          simp only at h1 h2
          omega
      simp only [runSrc, runTgt, ends_comp, cutEnds_comp, endSum_append]
      refine ⟨a1, b2, ?_⟩
      have : slotSum C wt (runTgt (Cat.plusProgram r.program) g (o + leafCount f)) V -
          slotSum C wt (runSrc (Cat.plusProgram r.program) f o) U =
          (slotSum C wt (runTgt (Cat.plusProgram r.program) f o) V1 -
            slotSum C wt (runSrc (Cat.plusProgram r.program) f o) U) +
          (slotSum C wt (runTgt (Cat.plusProgram r.program) g (o + leafCount f)) V -
            slotSum C wt (runSrc (Cat.plusProgram r.program) g (o + leafCount f)) V1) := by rw [hcancel]; ring
      rw [this, a3, b3]
      ring
  | tensor hf hg ihf ihg =>
      rename_i f g
      intro c' U V o hL hT hsub hC
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_tensor_inv (tensor_not_legPair (r := r)) hL
      obtain ⟨U1, U2, V1, V2, rfl, rfl, Tf, Tg⟩ := typed_tensor_inv hT
      obtain ⟨a1, a2, a3⟩ := ihf hLf Tf (fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inl he))
        (fun x y φ h => hC x y φ (Or.inl h))
      obtain ⟨b1, b2, b3⟩ := ihg hLg Tg (o := o + leafCount f)
        (fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he))
        (fun x y φ h => hC x y φ (Or.inr h))
      simp only [runSrc, runTgt, ends_tensor, cutEnds_tensor, endSum_append]
      refine ⟨by simp [a1, b1], by simp [a2, b2], ?_⟩
      rw [slotSum_append a2, slotSum_append a1]
      have : slotSum C wt (runTgt (Cat.plusProgram r.program) f o) V1 +
          slotSum C wt (runTgt (Cat.plusProgram r.program) g (o + leafCount f)) V2 -
          (slotSum C wt (runSrc (Cat.plusProgram r.program) f o) U1 +
            slotSum C wt (runSrc (Cat.plusProgram r.program) g (o + leafCount f)) U2) =
          (slotSum C wt (runTgt (Cat.plusProgram r.program) f o) V1 -
            slotSum C wt (runSrc (Cat.plusProgram r.program) f o) U1) +
          (slotSum C wt (runTgt (Cat.plusProgram r.program) g (o + leafCount f)) V2 -
            slotSum C wt (runSrc (Cat.plusProgram r.program) g (o + leafCount f)) U2) := by ring
      rw [this, a3, b3]
      ring

end SymPlGH.Paper.Section14Record

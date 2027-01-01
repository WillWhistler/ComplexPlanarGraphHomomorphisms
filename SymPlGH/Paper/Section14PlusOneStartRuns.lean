module

public import SymPlGH.Paper.Section14PlusOneStartEnds
public import SymPlGH.Paper.Section14PlusOneStartReaders
public import SymPlGH.Paper.Section14RecordPlusRunsChainTransferBack
public import SymPlGH.Paper.Section14RecordPlusRunsChainPublicStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbonJoins
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns
public import SymPlGH.Paper.Section14RecordPlusEntryLiveChainsShareWalks

/-!
# One reader in every cut component of `D⁺` (Lemma 14.36)

Every reader of a variable of `D⁺` gives an end of positive orientation of the expansion with markers on its cut
component (`plusD_var_end`): a reader or a selection at a leg stands where the wire leaves its local tensor, at a
marker of value `1`; any other reader reads a transport (`ReadTrans.read_before`), whose cut start carries the current
read forwards, of value `1`. The good joins of `D⁺` lie on good joins of the expansion with markers
(`Record.goodReachD_tagged`), so two readers joined by good joins of `D⁺` give two ends of positive orientation on one
cut component, which are one end (`Record.posEnd_unique`): the two readers are one (`Record.oneReader_plusD`). The
steps of the chains of letters are good joins (`stepJoins_goodAdjD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

set_option quotPrecheck false
set_option hygiene false

/-- The expansion with markers. -/
local notation "𝐓" => (Record.plusTagged Cat K r).2
/-- The expansion `D⁺`. -/
local notation "𝐃" => Record.plusD Cat K r
/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram r.program

/-- **A leg whose label is selected is a leg where the wire leaves its local tensor.** -/
theorem fwdOut_leaving {i j o : ℕ} (h : Record.fwdOut Cat K r i j o = true) : Record.legLeaving Cat K r i j o = true := by
  unfold Record.fwdOut at h
  unfold Record.legLeaving
  cases hw : Record.legWords Cat K r i j with
  | none => rw [hw] at h; simp at h
  | some uv =>
      rw [hw] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      simp only [fwdOutLeg, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨h1, -⟩, h2⟩ := h
      simp only [show ¬ o < uv.1.length by omega, ↓reduceIte, h2]
      rfl

variable (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hcov : r.Covered Cat K)

include hinj htr hcov in
/-- **A reader of a variable of `D⁺` gives an end of positive orientation on its cut component**: the marker of its
leg, or the cut start of the transport that it reads. -/
theorem plusD_var_end {x₀ : ℕ × ℕ} {v : ℕ} (hv : (x₀, v) ∈ varLetters 𝐃 0 0) :
    ∃ e ∈ Record.orientEnds Cat K r, 0 < e.2 ∧ Relation.ReflTransGen (Record.GoodAdj Cat K r) x₀ e.1 ∧
      x₀ = (x₀.1, 1) ∧
      ((e.1 = (x₀.1, 0) ∧ ∃ i j off a, (x₀.1, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0) ∨
        (∃ ot l s t, x₀.1 = ot + 1 ∧ e.1.1 = ot ∧ (ot, CExpr.table l s t) ∈ leavesFrom 𝐓 0 ∧ s.2 = false)) := by
  -- the leaf of the reader
  obtain ⟨d, hd, hx, hdk⟩ : ∃ d, (x₀.1, d) ∈ leavesFrom 𝐃 0 ∧ x₀ = (x₀.1, 1) ∧
      ((∃ a, d = CExpr.read a) ∨ ∃ a, d = CExpr.select [a]) := by
    rcases varLetters_leaf 𝐃 0 0 x₀ v hv with ⟨a, hl, h2⟩ | ⟨ls, j, hl, hj, h2⟩
    · exact ⟨_, hl, by ext <;> simp [h2], Or.inl ⟨a, rfl⟩⟩
    · obtain ⟨a, rfl⟩ := select_plusD htr hcov hl
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      exact ⟨_, hl, by ext <;> simp [h2], Or.inr ⟨a, rfl⟩⟩
  obtain ⟨c, hc, hcd⟩ := leaf_tagged_of_plusD htr hcov hd
  rcases hcd with ⟨rfl, hplain⟩ | hpair
  · -- a reader that is no leg reads a transport
    obtain ⟨a, rfl⟩ : ∃ a, c = CExpr.read a := by
      rcases hdk with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨a, rfl⟩
      · exfalso
        rcases tagged_leaf htr hcov hc with h | ⟨k, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩
        · exact h
        · cases h
        · simp [PlusCatalogue.legTag] at h
    obtain ⟨ot, l, s, t, ho, hm, hs2, hse, hj⟩ :=
      ReadTrans.read_before 𝐖 0 (Record.plusTagged_readTrans Cat K r) hc
    have hg := tagged_table_good htr hcov hm hs2
    obtain ⟨-, ht2, q, hq, b, ⟨sc, cc, h1, -⟩ | ⟨M, N, hM, hN, -, hN2, -, -, h2⟩⟩ := hg
    · exfalso
      rw [h1, PlusCatalogue.catAddr_odd] at hse
      cases hse
    · have htw : portWordAt 𝐖 t = N :: (Cat.plusProgram r.program).word (Cat.portNode r.program q b) := by
        obtain ⟨t1, t2⟩ := t
        simp only at h2 ht2
        subst h2 ht2
        simp [portWordAt, Cat.word_transAddr r.program q hq b N hN]
      have hjoin := hj (by rw [htw]; simp)
      refine ⟨((ot, (portWordAt 𝐖 s).length), orientW Cat (P.X.letterOf ((portWordAt 𝐖 t).headD (0, false)))),
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hm, by simp [cutEntries, hs2]⟩), ?_, ?_, hx,
        Or.inr ⟨ot, l, s, t, ho, rfl, hm, hs2⟩⟩
      · rw [htw]
        simp only [List.headD_cons]
        rw [orientW_letter hinj hN, hN2]
        simp
      · -- the reader, then the transport before it
        have hr : RunJoins 𝐖 𝐓 0 (x₀.1, 1) (x₀.1, 0) false :=
          runJoins_of_mem_leaf _ _ 0 hc ⟨rfl, rfl, rfl⟩
        have hnc : ∀ y z, y.1 = x₀.1 → ¬ CutPair Cat r (leavesFrom 𝐓 0) y z := by
          rintro y z hy ⟨e, he, l', s', t', he2, -, hy', -⟩
          have := leaf_unique_of he hc (by rw [← hy, hy'])
          rw [this] at he2
          cases he2
        rw [hx]
        refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inl ⟨⟨false, hr⟩, hnc _ _ rfl⟩))
          (Or.inr ⟨⟨false, hjoin⟩, ?_⟩)
        rintro ⟨e, he, l', s', t', he2, -, h1', h2'⟩
        simp only [Prod.mk.injEq] at h1' h2'
        omega
  · -- a reader or a selection at a leg: the wire leaves its local tensor there
    obtain ⟨⟨i, j, off, a, ha, rfl, hdd⟩, -⟩ := hpair
    have hleave : Record.legLeaving Cat K r i j off = true := by
      have hdd' := hdd
      unfold Record.legD PlusCatalogue.stdLegS PlusCatalogue.stdLeg at hdd'
      split_ifs at hdd' with hf hs
      · exact fwdOut_leaving hf
      · unfold Record.runStarts at hs
        exact (Bool.and_eq_true _ _).mp hs |>.1
      · rcases hdk with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> cases hdd'
    rcases tagged_leaf htr hcov hc with hfl | ⟨k, hk⟩ | ⟨i', j', off', a', u, w, hQ, hlw, ha', hc'⟩
    · exfalso
      simp only [PlusCatalogue.legTag, PlusCatalogue.FlowLeaf, PlusCatalogue.GoodTable] at hfl
      exact absurd hfl.1 (by simp)
    · simp [PlusCatalogue.legTag] at hk
    · have hcode : legCode i j off = legCode i' j' off' := by
        simp only [PlusCatalogue.legTag, CExpr.table.injEq] at hc'
        exact hc'.1
      have e3 : (i, j, off) = (i', j', off') := by
        rw [← legOfCode_legCode i j off, ← legOfCode_legCode i' j' off', hcode]
      simp only [Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl, rfl⟩ := e3
      refine ⟨((x₀.1, 0), markerVal Cat K r (orientW Cat) (legCode i j off)),
        List.mem_append_left _ (ends_of_leaf (orientW Cat) hc rfl), ?_, ?_, hx,
        Or.inl ⟨rfl, i, j, off, a, hc⟩⟩
      · rw [markerVal_orient hinj hQ hlw ha', hleave]
        simp
      · rw [hx]
        exact Relation.ReflTransGen.single (marker_goodAdj ha hc).2

/-! ## The good joins of `D⁺` on the expansion with markers -/

variable (Cat K r) in
/-- **A letter of a join** of the expansion with markers. -/
def Record.JoinLetter (z : ℕ × ℕ) : Prop :=
  ∃ y φ, RunJoins 𝐖 𝐓 0 z y φ ∨ RunJoins 𝐖 𝐓 0 y z φ

include htr hcov in
/-- **A letter of a join at a leg that is an identity in `D⁺`** is a letter of its marker. -/
theorem idLeg_joinLetter {z : ℕ × ℕ} (hq : Record.IdLegD Cat K r z.1) (hz : Record.JoinLetter Cat K r z) :
    (z = (z.1, 0) ∨ z = (z.1, 1)) ∧ ∃ i j off a, a ∈ Cat.letters ∧
      (z.1, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0 := by
  obtain ⟨c, d, hc, hd, hnp, w, rfl⟩ := hq
  obtain ⟨i, j, off, a, ha, rfl, -⟩ : ∃ i j off a, a ∈ Cat.letters ∧ c = Cat.legTag r.program i j off a ∧ True := by
    rcases leafPair_plusD htr hcov hc hd with ⟨-, hp⟩ | ⟨⟨i, j, off, a, ha, h1, -⟩, -⟩
    · exact absurd hp hnp
    · exact ⟨i, j, off, a, ha, h1, trivial⟩
  refine ⟨?_, i, j, off, a, ha, hc⟩
  have hp : (portWordAt 𝐖 (Cat.leafAddr r.program a, true)).length = 1 := by
    simp [portWordAt, Cat.word_leafAddr r.program a ha, WordNode.dualWord]
  have hat : ∀ {e : ℕ × CExpr P.R.signature}, e ∈ leavesFrom 𝐓 0 → e.1 = z.1 →
      e = (z.1, Cat.legTag r.program i j off a) := fun he h => leaf_unique_of he hc h
  obtain ⟨y, φ, hj | hj⟩ := hz
  · rcases runJoins_sides 𝐖 𝐓 0 hj with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, -⟩
    · have hf := leaf_join_fst 𝐖 (leavesFrom_isLeaf _ 0 e he) h'
      obtain rfl := hat he hf.1.symm
      obtain ⟨j', hj', h1, -, -⟩ := h'
      simp only [PlusCatalogue.legTag, hp, Nat.lt_one_iff] at hj' h1
      subst hj'
      right; rw [h1]
    · obtain rfl := hat he h1
      simp only [PlusCatalogue.legTag, runTgt, hp, List.map_map, List.mem_map, List.mem_range, Nat.lt_one_iff,
        Function.comp_def] at h2
      obtain ⟨k, rfl, hk⟩ := h2
      right; rw [← hk]
  · rcases runJoins_sides 𝐖 𝐓 0 hj with ⟨e, he, h'⟩ | ⟨-, ⟨e, he, h1, h2⟩⟩
    · have hf := leaf_join_fst 𝐖 (leavesFrom_isLeaf _ 0 e he) h'
      obtain rfl := hat he hf.2.symm
      obtain ⟨j', hj', -, h2, -⟩ := h'
      simp only [PlusCatalogue.legTag, hp, Nat.lt_one_iff] at hj' h2
      subst hj'
      left; rw [h2]; simp [tableCont]
    · obtain rfl := hat he h1
      simp only [PlusCatalogue.legTag, runSrc, lettersAt, hp, List.map_map, List.mem_map, List.mem_range,
        Nat.lt_one_iff, Function.comp_def] at h2
      obtain ⟨k, rfl, hk⟩ := h2
      left; rw [← hk]

include htr hcov in
/-- **Two letters of joins with one image in `D⁺` are on one cut component.** -/
theorem joinLetter_img_reach {z z' : ℕ × ℕ} (hz : Record.JoinLetter Cat K r z) (hz' : Record.JoinLetter Cat K r z')
    (h : legLetterMap (Record.IdLegD Cat K r) z = legLetterMap (Record.IdLegD Cat K r) z') :
    Relation.ReflTransGen (Record.GoodAdj Cat K r) z z' := by
  by_cases hq : Record.IdLegD Cat K r z.1 <;> by_cases hq' : Record.IdLegD Cat K r z'.1
  · rw [legMap_of_pos hq, legMap_of_pos hq'] at h
    obtain ⟨hm, i, j, off, a, ha, hc⟩ := idLeg_joinLetter htr hcov hq hz
    obtain ⟨hm', -⟩ := idLeg_joinLetter htr hcov hq' hz'
    have e1 : z'.1 = z.1 := (congrArg Prod.fst h).symm
    rw [e1] at hm'
    have hg := (marker_goodAdj (K := K) ha hc).2
    have hall : ∀ a b : ℕ × ℕ, (a = (z.1, 0) ∨ a = (z.1, 1)) → (b = (z.1, 0) ∨ b = (z.1, 1)) →
        Relation.ReflTransGen (Record.GoodAdj Cat K r) a b := by
      rintro a b (rfl | rfl) (rfl | rfl)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.symm hg)
      · exact Relation.ReflTransGen.single hg
      · exact Relation.ReflTransGen.refl
    exact hall z z' hm hm'
  · rw [legMap_of_pos hq, legMap_of_not hq'] at h
    exact absurd (by rw [← h]; exact hq) hq'
  · rw [legMap_of_not hq, legMap_of_pos hq'] at h
    exact absurd (by rw [h]; exact hq') hq
  · rw [legMap_of_not hq, legMap_of_not hq'] at h
    rw [h]

include htr hcov in
/-- **A good join of `D⁺` is the image of a good join of the expansion with markers.** -/
theorem goodJoinD_lift {u v : ℕ × ℕ} (h : Record.GoodJoinD Cat K r u v) :
    ∃ x' y', Record.GoodJoin Cat K r x' y' ∧ legLetterMap (Record.IdLegD Cat K r) x' = u ∧
      legLetterMap (Record.IdLegD Cat K r) y' = v := by
  obtain ⟨⟨φ, hj⟩, hn⟩ := h
  obtain ⟨x', y', φ', hj', rfl, rfl⟩ := runJoins_legMap_rev (Record.tws Cat K r) legShapes_plusD
    (legRel_plusD Cat K r htr hcov) 0 legsQ_plusD hj
  refine ⟨x', y', ⟨⟨φ', hj'⟩, ?_⟩, rfl, rfl⟩
  rintro ⟨e, he, l, s, t, he2, hs, hx, hy⟩
  obtain ⟨e', he', h1, h2⟩ := forall₂_mem_left_r1 (leaves_plusD Cat K r htr hcov) he
  have hee : e' = (e.1, CExpr.table l s t) := by
    rcases h2 with ⟨h3, -⟩ | ⟨⟨i, j, o, a, -, h3, -⟩, -⟩
    · obtain ⟨e1, e2⟩ := e'; simp only at h1 h3 ⊢; rw [← h1, ← h3, he2]
    · rw [he2] at h3
      simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h3
      rw [h3.2.1] at hs; cases hs
  subst hee
  have hnq : ¬ Record.IdLegD Cat K r e.1 := by
    rintro ⟨c, d, -, hd, -, w, rfl⟩
    have := leaf_unique_of hd he' rfl
    simp at this
  have hx1 : legLetterMap (Record.IdLegD Cat K r) x' = x' := legMap_of_not (by rw [hx]; exact hnq)
  have hy1 : legLetterMap (Record.IdLegD Cat K r) y' = y' := legMap_of_not (by rw [hy]; exact hnq)
  rw [hx1, hy1] at hn
  exact hn ⟨_, he', l, s, t, rfl, hs, hx, hy⟩

include htr hcov in
/-- **Letters on one cut component of `D⁺` are on one cut component of the expansion with markers**, at leaves that
are no identity legs of `D⁺`. -/
theorem Record.goodReachD_tagged {x₀ x : ℕ × ℕ} (h : Relation.ReflTransGen (Record.GoodAdjD Cat K r) x₀ x)
    (h0 : ¬ Record.IdLegD Cat K r x₀.1) (h1 : ¬ Record.IdLegD Cat K r x.1) :
    Relation.ReflTransGen (Record.GoodAdj Cat K r) x₀ x := by
  have key : ∀ u, Relation.ReflTransGen (Record.GoodAdjD Cat K r) x₀ u →
      ∃ z, legLetterMap (Record.IdLegD Cat K r) z = u ∧ Relation.ReflTransGen (Record.GoodAdj Cat K r) x₀ z ∧
        (z = x₀ ∨ Record.JoinLetter Cat K r z) := by
    intro u hu
    induction hu with
    | refl => exact ⟨x₀, legMap_of_not h0, Relation.ReflTransGen.refl, Or.inl rfl⟩
    | @tail u v _ huv ih =>
        obtain ⟨z, hzu, hz, hzl⟩ := ih
        -- the lift of the join
        obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, Record.GoodAdj Cat K r p q ∧
            legLetterMap (Record.IdLegD Cat K r) p = u ∧ legLetterMap (Record.IdLegD Cat K r) q = v := by
          rcases huv with h' | h'
          · obtain ⟨x', y', hg, e1, e2⟩ := goodJoinD_lift htr hcov h'
            exact ⟨x', y', Or.inl hg, e1, e2⟩
          · obtain ⟨x', y', hg, e1, e2⟩ := goodJoinD_lift htr hcov h'
            exact ⟨y', x', Or.inr hg, e2, e1⟩
        have hpl : Record.JoinLetter Cat K r p := by
          rcases hpq with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
          · exact ⟨q, φ, Or.inl hj⟩
          · exact ⟨q, φ, Or.inr hj⟩
        have hql : Record.JoinLetter Cat K r q := by
          rcases hpq with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
          · exact ⟨p, φ, Or.inr hj⟩
          · exact ⟨p, φ, Or.inl hj⟩
        have hzp : Relation.ReflTransGen (Record.GoodAdj Cat K r) z p := by
          rcases hzl with rfl | hzl
          · rw [legMap_of_not h0] at hzu
            by_cases hq' : Record.IdLegD Cat K r p.1
            · rw [legMap_of_pos hq'] at hp
              exact absurd (by rw [hzu, ← hp]; exact hq') h0
            · rw [legMap_of_not hq'] at hp
              rw [hzu, ← hp]
          · exact joinLetter_img_reach htr hcov hzl hpl (hzu.trans hp.symm)
        exact ⟨q, hq, (hz.trans hzp).tail hpq, Or.inr hql⟩
  obtain ⟨z, hzx, hz, hzl⟩ := key x h
  rcases hzl with rfl | hzl
  · rw [legMap_of_not h0] at hzx
    rw [← hzx]
  · by_cases hq : Record.IdLegD Cat K r z.1
    · rw [legMap_of_pos hq] at hzx
      exact absurd (by rw [← hzx]; exact hq) h1
    · rw [legMap_of_not hq] at hzx
      rw [← hzx]; exact hz

/-! ## The steps of the chains, and one reader per cut component -/

include htr hcov in
/-- **A step of a chain of letters of `D⁺` is a good join.** -/
theorem stepJoins_goodAdjD {st : FlowStep} {a b : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 𝐃 st a b) : Record.GoodAdjD Cat K r a b := by
  have hnc : ¬ CutPair Cat r (leavesFrom 𝐃 0) a b ∧ ¬ CutPair Cat r (leavesFrom 𝐃 0) b a := by
    cases st with
    | band i k =>
        obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs
        have := compPairs_lt (Record.tws Cat K r) 𝐃 0 i k Tl Sr a b hi hT hS
        refine ⟨?_, ?_⟩ <;> rintro ⟨e, -, l, s, t, -, -, h1, h2⟩ <;> rw [h1, h2] at this <;> simp at this
    | cross o j =>
        obtain ⟨l, s, t, he, hj, ⟨hp0, hpc⟩, rfl, rfl⟩ := hs
        obtain ⟨Y, A, B, hsY, htY, -, -⟩ := goodTable_cutShape (table_plusD_good htr hcov he)
        have hsl : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by
          show (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1
          rw [hsY]; simp
        have htl : (portWordAt (Record.tws Cat K r) t).length = Y.length + 1 := by
          show (portWordAt (Cat.plusProgram r.program) t).length = Y.length + 1
          rw [htY]; simp
        have hat : ∀ {e : ℕ × CExpr P.R.signature} {l' : ℕ} {s' t' : ℕ × Bool}, e ∈ leavesFrom 𝐃 0 → e.1 = o →
            e.2 = CExpr.table l' s' t' → s' = s := by
          intro e l' s' t' he' h1 h2
          have := leaf_unique_of he' he h1
          rw [this] at h2
          simp only [CExpr.table.injEq] at h2
          exact h2.2.1.symm
        have hsl' : (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1 := hsl
        refine ⟨?_, ?_⟩
        · rintro ⟨e, he', l', s', t', he2, -, h1, -⟩
          simp only [Prod.mk.injEq] at h1
          have hss := hat he' h1.1.symm he2
          rw [hss, hsl', ← hsl, hpc] at h1
          rw [htl] at hj
          omega
        · rintro ⟨e, he', l', s', t', he2, -, h1, -⟩
          simp only [Prod.mk.injEq] at h1
          have hss := hat he' h1.1.symm he2
          rw [hss, hsl', ← hsl] at h1
          omega
    | read o =>
        obtain ⟨⟨a', ha⟩, rfl, rfl⟩ := hs
        have hm : ∃ d, (o, d) ∈ leavesFrom 𝐃 0 ∧ ∀ l s t, d ≠ CExpr.table l s t := by
          rcases ha with ha | ha
          · exact ⟨_, ha, fun _ _ _ h => by cases h⟩
          · exact ⟨_, freeSelects_sub _ 0 _ ha, fun _ _ _ h => by cases h⟩
        obtain ⟨d, hd, hnt⟩ := hm
        have key : ∀ y z, y.1 = o → ¬ CutPair Cat r (leavesFrom 𝐃 0) y z := by
          rintro y z hy ⟨e, he, l, s, t, he2, -, h1, -⟩
          have := leaf_unique_of he hd (by rw [← hy, h1])
          rw [this] at he2
          exact hnt l s t he2
        exact ⟨key _ _ rfl, key _ _ rfl⟩
  obtain ⟨φ, h | h⟩ := stepJoins_adjD hs
  · exact Or.inl ⟨⟨φ, h⟩, hnc.1⟩
  · exact Or.inr ⟨⟨φ, h⟩, hnc.2⟩

include htr hcov in
/-- **A chain of letters of `D⁺` stays on one cut component.** -/
theorem letterChain_goodReachD : ∀ {x y : ℕ × ℕ} {s : List (FlowStep × Bool)},
    LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 𝐃 x s y →
      Relation.ReflTransGen (Record.GoodAdjD Cat K r) x y
  | x, y, [], h => by
      have h' : x = y := h
      subst h'; exact Relation.ReflTransGen.refl
  | x, y, (st, true) :: rest, ⟨z, hs, hr⟩ =>
      (Relation.ReflTransGen.single (stepJoins_goodAdjD htr hcov hs)).trans (letterChain_goodReachD hr)
  | x, y, (st, false) :: rest, ⟨z, hs, hr⟩ =>
      (Relation.ReflTransGen.single (Record.goodAdjD_symm (stepJoins_goodAdjD htr hcov hs))).trans
        (letterChain_goodReachD hr)

omit hinj htr hcov in
/-- **The leaf of a reader of a variable is no identity leg.** -/
theorem varLetter_not_idLeg {x₀ : ℕ × ℕ} {v : ℕ} (hv : (x₀, v) ∈ varLetters 𝐃 0 0) :
    ¬ Record.IdLegD Cat K r x₀.1 := by
  rintro ⟨c, d, -, hd, -, w, rfl⟩
  rcases varLetters_leaf 𝐃 0 0 x₀ v hv with ⟨a, hl, -⟩ | ⟨ls, j, hl, -, -⟩
  · have := leaf_unique_of hd hl rfl; simp at this
  · have := leaf_unique_of hd hl rfl; simp at this

variable (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])

include hinj htr hcov hl hold hwt hroot hwords in
/-- **One reader per cut component of `D⁺`** (Lemma 14.36: a run has one label, at its start): two letters of readers
of variables joined by good joins are one letter. -/
theorem Record.oneReader_plusD {x₀ x₀' : ℕ × ℕ} {v v' : ℕ} (hv : (x₀, v) ∈ varLetters 𝐃 0 0)
    (hv' : (x₀', v') ∈ varLetters 𝐃 0 0) (h : Relation.ReflTransGen (Record.GoodAdjD Cat K r) x₀ x₀') :
    x₀ = x₀' := by
  have hT := Record.goodReachD_tagged htr hcov h (varLetter_not_idLeg hv) (varLetter_not_idLeg hv')
  obtain ⟨e, he, hp, hr, hx, hk⟩ := plusD_var_end hinj htr hcov hv
  obtain ⟨e', he', hp', hr', hx', hk'⟩ := plusD_var_end hinj htr hcov hv'
  have hee := Record.posEnd_unique htr hcov hinj hl hold hwt hroot hwords he he' hp hp' hr (hT.trans hr')
  subst hee
  rw [hx, hx']
  have mk_tab : ∀ {o i j off : ℕ} {a : Letter} {l : ℕ} {s t : ℕ × Bool},
      (o, Cat.legTag r.program i j off a) ∈ leavesFrom 𝐓 0 → (o, CExpr.table l s t) ∈ leavesFrom 𝐓 0 →
        s.2 = false → False := by
    intro o i j off a l s t h1 h2 hs
    have := leaf_unique_of h1 h2 rfl
    simp only [Prod.mk.injEq, PlusCatalogue.legTag, CExpr.table.injEq] at this
    rw [← this.2.2.1] at hs; cases hs
  rcases hk with ⟨h1, i, j, off, a, hm⟩ | ⟨ot, l, s, t, ho, h2, hm, hs⟩ <;>
    rcases hk' with ⟨h1', i', j', off', a', hm'⟩ | ⟨ot', l', s', t', ho', h2', hm', hs'⟩
  · rw [h1] at h1'
    simp only [Prod.mk.injEq] at h1'
    rw [h1'.1]
  · rw [h1] at h2'
    simp only at h2'
    rw [h2'] at hm
    exact (mk_tab hm hm' hs').elim
  · rw [h1'] at h2
    simp only at h2
    rw [h2] at hm'
    exact (mk_tab hm' hm hs).elim
  · rw [h2] at h2'
    rw [ho, ho', h2']

end SymPlGH.Paper.Section14Record

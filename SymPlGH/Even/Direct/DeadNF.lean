module

public import SymPlGH.Even.Direct.DeadUnglue
public import SymPlGH.Even.Direct.RecipeAnchorsNFRun

/-!
# The dead ends along the steps of the fusion

Lemmas 14.20 and 14.23 (the node of the fusion, its rotation, the cap
of two ports and the juxtaposition of two nodes), Lemmas 14.24 and 14.34.

The transports of the fusion continue every input letter but their current argument, and its splittings are
occurrences, so its normalizations and transports have no dead input end (`Expr.deadRail_vnormE`,
`Expr.deadRail_pairTransE`). The map of a node of the fusion keeps feeding its dead ends along its steps:

* an owner starts the fusion with its vacuum coupons replaced by the identities of their words
  (`Expr.deadFedRecipe_replace`): an end inside the output of a vacuum becomes a place of the source;
* the rotation of the first port (`Expr.deadFedRecipe_rotSpell`): a dead strand of the map reaching a place of its
  source faces a place of the target of the transport of the factors after the port word, so it ends at the current
  argument of that transport;
* the cap of two ports and the juxtaposition of two nodes (`Expr.deadFedRecipe_capAtE`,
  `Expr.deadFedRecipe_normTensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## An owner at the start of the fusion -/

section Replace

variable {l x y : ℕ} {W J : SymPlGH.Record.Direct.Expr}

/-- **An owner with a vacuum coupon on the empty word replaced by the identity of its output word feeds its dead ends
when the owner does**: the strands are the same, and an end inside the output of the vacuum becomes a place of the
source. -/
theorem deadFed_replace (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : DeadFed ws listOne tsrc rail tl (.comp (.tensor (.coupon l x y) W) J)) :
    DeadFed ws listOne tsrc rail tl (.comp (.tensor (.identity y) W) J) := by
  intro e he hoff e' he' hlk hne
  have hsub : ∀ c ∈ recipeTriples (Expr.comp (.tensor (.identity y) W) J),
      c ∈ recipeTriples (Expr.comp (.tensor (.coupon l x y) W) J) := by
    intro c hc
    simp only [recipeTriples, List.nil_append, List.mem_append] at hc ⊢
    tauto
  have hoff2 : OffRails ws listOne tsrc rail (.comp (.tensor (.coupon l x y) W) J) e :=
    fun e'' h => hoff e'' ((endLinked_replace hl).mpr h)
  have he'2 : joinPartner ws listOne tsrc (.comp (.tensor (.coupon l x y) W) J) e' = none := by
    rw [← joinPartner_replace hl]
    exact he'
  have hsrc : srcEnds ws (Expr.comp (.tensor (.coupon l x y) W) J) ⊆
      srcEnds ws (.comp (.tensor (.identity y) W) J) := by
    intro s hs
    simp only [srcEnds_comp, srcEnds_tensor, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · rw [mem_srcEnds_coupon, hx] at hs
      exact absurd hs.2.1 (Nat.not_lt_zero _)
    · exact Or.inr hs
  rcases h e (deadIn_of_sub hsub he) hoff2 e' he'2 ((endLinked_replace hl).mp hlk) hne with ha | hs
  · have key : ∀ c ∈ recipeTriples (Expr.comp (.tensor (.coupon l x y) W) J), c = (l, x, y) ∨
        c ∈ recipeTriples (Expr.comp (.tensor (.identity y) W) J) := by
      intro c hc
      simp only [recipeTriples, List.nil_append, List.mem_append, List.cons_append, List.mem_cons] at hc ⊢
      tauto
    rcases ha with ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩
    · rcases key c hc with rfl | hc'
      · obtain ⟨-, h2, h3, h4⟩ := h1
        simp only at h2 h3
        refine Or.inr ?_
        simp only [srcEnds_comp, srcEnds_tensor, List.mem_append]
        exact Or.inl (mem_srcEnds_identity.mpr ⟨h2, h3, h4⟩)
      · exact Or.inl (Or.inl ⟨c, hc', h1⟩)
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inl ⟨c, hc', h1⟩))
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inr ⟨c, hc', h1⟩))
  · exact Or.inr (hsrc hs)

/-- Replacing an empty coupon in the left vacuum keeps a recipe dead fed. -/
theorem deadFedRecipe_replace (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : DeadFedRecipe ws listOne tsrc rail tl (.comp (.tensor (.coupon l x y) W) J)) :
    DeadFedRecipe ws listOne tsrc rail tl (.comp (.tensor (.identity y) W) J) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', J', rfl, hF', hJ'⟩ := wordsRel_comp hr
  obtain ⟨I', W', rfl, hI', hW'⟩ := wordsRel_tensor hF'
  obtain ⟨y', rfl, hy'⟩ := wordsRel_identity hI'
  obtain ⟨x₀, hx₀n, hx₀⟩ := exists_fresh ws' (Expr.comp (.tensor (.identity y') W') J').addresses
  have hr'' : WordsRel ws ws' (.comp (.tensor (.coupon l x y) W) J) (.comp (.tensor (.coupon l x₀ y') W') J') :=
    ⟨⟨⟨rfl, by rw [hx₀, hx], hy'⟩, hW'⟩, hJ'⟩
  have hnd'' : (Expr.comp (.tensor (.coupon l x₀ y') W') J').addresses.Nodup := by
    simp only [addresses] at hnd hx₀n ⊢
    exact List.nodup_cons.mpr ⟨by simpa using hx₀n, hnd⟩
  have hT'' : (Expr.comp (.tensor (.coupon l x₀ y') W') J').TablesOnce ws' listOne tsrc :=
    ⟨⟨fun h' => absurd h' (by rw [hl]; decide), hT.1.2⟩, hT.2⟩
  have hTy'' : (Expr.comp (.tensor (.coupon l x₀ y') W') J').Typed ws' :=
    ⟨⟨trivial, hTy.1.2⟩, hTy.2.1, by rw [← hTy.2.2]; rfl⟩
  have hC'' : TablesContinue ws' listOne tsrc (.comp (.tensor (.coupon l x₀ y') W') J') :=
    ⟨⟨fun h' => absurd h' (by rw [hl]; decide), hC.1.2⟩, hC.2⟩
  exact deadFed_replace hl hltl hx₀ (h ws' _ hr'' hnd'' hT'' hTy'' hC'')

/-- **The replacement of the second factor.** -/
theorem deadFed_replace_right (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : DeadFed ws listOne tsrc rail tl (.comp (.tensor W (.coupon l x y)) J)) :
    DeadFed ws listOne tsrc rail tl (.comp (.tensor W (.identity y)) J) := by
  intro e he hoff e' he' hlk hne
  have hsub : ∀ c ∈ recipeTriples (Expr.comp (.tensor W (.identity y)) J),
      c ∈ recipeTriples (Expr.comp (.tensor W (.coupon l x y)) J) := by
    intro c hc
    simp only [recipeTriples, List.append_nil, List.mem_append, List.mem_cons] at hc ⊢
    tauto
  have hoff2 : OffRails ws listOne tsrc rail (.comp (.tensor W (.coupon l x y)) J) e :=
    fun e'' h => hoff e'' ((endLinked_replace_right hl).mpr h)
  have he'2 : joinPartner ws listOne tsrc (.comp (.tensor W (.coupon l x y)) J) e' = none := by
    rw [← joinPartner_replace_right hl]
    exact he'
  have hsrc : srcEnds ws (Expr.comp (.tensor W (.coupon l x y)) J) ⊆
      srcEnds ws (.comp (.tensor W (.identity y)) J) := by
    intro s hs
    simp only [srcEnds_comp, srcEnds_tensor, List.mem_append] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inl hs
    · rw [mem_srcEnds_coupon, hx] at hs
      exact absurd hs.2.1 (Nat.not_lt_zero _)
  rcases h e (deadIn_of_sub hsub he) hoff2 e' he'2 ((endLinked_replace_right hl).mp hlk) hne with ha | hs
  · have key : ∀ c ∈ recipeTriples (Expr.comp (.tensor W (.coupon l x y)) J), c = (l, x, y) ∨
        c ∈ recipeTriples (Expr.comp (.tensor W (.identity y)) J) := by
      intro c hc
      simp only [recipeTriples, List.append_nil, List.mem_append, List.mem_cons] at hc ⊢
      tauto
    rcases ha with ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩
    · rcases key c hc with rfl | hc'
      · obtain ⟨-, h2, h3, h4⟩ := h1
        simp only at h2 h3
        refine Or.inr ?_
        simp only [srcEnds_comp, srcEnds_tensor, List.mem_append]
        exact Or.inr (mem_srcEnds_identity.mpr ⟨h2, h3, h4⟩)
      · exact Or.inl (Or.inl ⟨c, hc', h1⟩)
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inl ⟨c, hc', h1⟩))
    · rcases key c hc with rfl | hc'
      · exact absurd h1.1 hltl
      · exact Or.inl (Or.inr (Or.inr ⟨c, hc', h1⟩))
  · exact Or.inr (hsrc hs)

/-- Replacing an empty coupon in the right vacuum keeps a recipe dead fed. -/
theorem deadFedRecipe_replace_right (hl : listOne l = false) (hltl : l ≠ tl) (hx : ws.word x = [])
    (h : DeadFedRecipe ws listOne tsrc rail tl (.comp (.tensor W (.coupon l x y)) J)) :
    DeadFedRecipe ws listOne tsrc rail tl (.comp (.tensor W (.identity y)) J) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', J', rfl, hF', hJ'⟩ := wordsRel_comp hr
  obtain ⟨W', I', rfl, hW', hI'⟩ := wordsRel_tensor hF'
  obtain ⟨y', rfl, hy'⟩ := wordsRel_identity hI'
  obtain ⟨x₀, hx₀n, hx₀⟩ := exists_fresh ws' (Expr.comp (.tensor W' (.identity y')) J').addresses
  have hr'' : WordsRel ws ws' (.comp (.tensor W (.coupon l x y)) J) (.comp (.tensor W' (.coupon l x₀ y')) J') :=
    ⟨⟨hW', ⟨rfl, by rw [hx₀, hx], hy'⟩⟩, hJ'⟩
  have hnd'' : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').addresses.Nodup := by
    have hperm : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').addresses.Perm
        (x₀ :: (Expr.comp (.tensor W' (.identity y')) J').addresses) := by
      simp only [addresses, List.append_assoc, List.cons_append]
      exact List.perm_middle
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx₀n, hnd⟩)
  have hT'' : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').TablesOnce ws' listOne tsrc :=
    ⟨⟨hT.1.1, fun h' => absurd h' (by rw [hl]; decide)⟩, hT.2⟩
  have hTy'' : (Expr.comp (.tensor W' (.coupon l x₀ y')) J').Typed ws' :=
    ⟨⟨hTy.1.1, trivial⟩, hTy.2.1, by rw [← hTy.2.2]; rfl⟩
  have hC'' : TablesContinue ws' listOne tsrc (.comp (.tensor W' (.coupon l x₀ y')) J') :=
    ⟨⟨hC.1.1, fun h' => absurd h' (by rw [hl]; decide)⟩, hC.2⟩
  exact deadFed_replace_right hl hltl hx₀ (h ws' _ hr'' hnd'' hT'' hTy'' hC'')

end Replace

/-! ## Transports -/

/-- **A transport has no dead input end** (Lemma 14.24): every input letter but its current argument is continued by
the output letter after it, the transport writing at least as many output letters as it reads. -/
theorem tableDeadRail_transport (htr : ∀ n k j, tsrc tl n k j = if j = 0 then none else some (j - 1)) {s t : ℕ}
    (hlen : (ws.word s).length ≤ (ws.word t).length) : TableDeadRail ws listOne tsrc rail tl tl s t := by
  intro _ i hi hno hnot
  exfalso
  have hi' : i + 1 < (ws.word s).length := by
    rcases Nat.lt_or_ge (i + 1) (ws.word s).length with h | h
    · exact h
    · exact absurd ⟨rfl, by omega⟩ hnot
  refine hno (i + 1) (by omega) ?_
  rw [htr]
  simp

/-- Identity expressions are dead railed. -/
theorem deadRail_idsE (e₀ : ℕ) (as : List ℕ) : DeadRail ws listOne tsrc rail tl (idsE e₀ as) :=
  deadRail_of_nil (triples_idsE e₀ as)

/-! ## The rotation of a port -/

section Rot

variable {Ius T' J' Irs : SymPlGH.Record.Direct.Expr} {A1 A2 A3 A4 A5 A6 n : ℕ}
  (hnd : (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6).addresses.Nodup)
  (hT : (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6).TablesOnce ws listOne tsrc)
  (hTy : (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6).Typed ws)
  (hC : TablesContinue ws listOne tsrc (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6))

include hnd hT hTy hC in
/-- **The rotation of a port keeps a map feeding its dead ends** (Section 14): a dead strand of the map
reaching a place of its source, an old factor, faces a place of the target of the transport of the factors after the
port word, and so ends at the current argument of that transport. -/
theorem deadFed_rotSpell (hIus : DeadRail ws listOne tsrc rail tl Ius) (hIrs : DeadRail ws listOne tsrc rail tl Irs)
    (hTr : DeadRail ws listOne tsrc rail tl T') (hTa : ArgTargets ws listOne tsrc tl T' n)
    (hJ : DeadFed ws listOne tsrc rail tl J') (hA3 : (ws.word A3).length = n)
    (hA24 : (ws.word A2).length = (ws.word A4).length) :
    DeadFed ws listOne tsrc rail tl (rotSpell Ius T' J' Irs A1 A2 A3 A4 A5 A6) := by
  have hF := (List.nodup_append.mp hnd).1
  have hnG := (List.nodup_append.mp hF).1
  have hnB := (List.nodup_append.mp hF).2.1
  have hn₂ := (List.nodup_append.mp hnG).2.1
  have hnT := (List.nodup_append.mp hn₂).1
  have hnJ4 := (List.nodup_append.mp hnB).2.1
  have hRG : DeadRail ws listOne tsrc rail tl (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) :=
    (hIus.tensor (deadRail_of_nil rfl)).comp (hTr.tensor (deadRail_of_nil rfl))
  have hDB : DeadFed ws listOne tsrc rail tl (.tensor (.identity A3) (.tensor J' (.identity A4))) :=
    deadFed_tensor hnB hT.1.2 hC.1.2 (deadRail_of_nil rfl).dead_fed
      (deadFed_tensor hnJ4 hT.1.2.2 hC.1.2.2 hJ (deadRail_of_nil rfl).dead_fed)
  have hRC : DeadRail ws listOne tsrc rail tl (.tensor (.cap A5) (.tensor Irs (.identity A6))) :=
    (deadRail_of_nil rfl).tensor (hIrs.tensor (deadRail_of_nil rfl))
  refine deadFed_comp_rail hnd hT hC ?_ hRC
  refine deadFed_comp_of_mid hF hT.1 hC.1 hRG.dead_fed hDB fun e s he hl hs hoff => ?_
  have hsB : srcEnds ws (Expr.tensor (.identity A3) (.tensor J' (.identity A4))) =
      srcEnds ws (.identity A3) ++ (srcEnds ws J' ++ srcEnds ws (.identity A4)) := rfl
  have htB : ∀ y, y ∈ tgtEnds ws (.identity A3) ∨ y ∈ tgtEnds ws (.identity A4) →
      y ∈ tgtEnds ws (.tensor (.identity A3) (.tensor J' (.identity A4))) := by
    intro y hy
    simp only [tgtEnds_tensor, List.mem_append]
    tauto
  have hes : e ≠ s := fun h => (deadIn_not_boundary hnB he).1 (h ▸ hs)
  have hidS : ∀ {w : ℕ}, s ∈ srcEnds ws (.identity w) →
      (s.1, !s.2) ∈ tgtEnds ws (.tensor (.identity A3) (.tensor J' (.identity A4))) → False := by
    intro w _ hflip
    exact (deadIn_not_boundary hnB he).2 (tgt_of_identity_src hnB hT.1.2 hC.1.2 hs hflip
      (joinPartner_of_deadIn hnB he) hl.symm' hes)
  rcases List.mem_append.mp (hsB ▸ hs) with hs3 | hs'
  · obtain ⟨h1, h2, h3⟩ := mem_srcEnds_identity.mp hs3
    exact (hidS hs3 (htB _ (Or.inl (mem_tgtEnds_identity.mpr ⟨h1, h2, by simp [h3]⟩)))).elim
  rcases List.mem_append.mp hs' with hsJ | hs4
  swap
  · obtain ⟨h1, h2, h3⟩ := mem_srcEnds_identity.mp hs4
    exact (hidS hs4 (htB _ (Or.inr (mem_tgtEnds_identity.mpr ⟨h1, h2, by simp [h3]⟩)))).elim
  obtain ⟨t, ht, hjt₀⟩ := exists_mid_of_src (listOne := listOne) (tsrc := tsrc) hF hTy.1 hs
  -- the index of the facing place
  have hjt' : joinPartner ws listOne tsrc (.comp (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2)))
      (.tensor (.identity A3) (.tensor J' (.identity A4)))) t =
      (srcEnds ws (.tensor (.identity A3) (.tensor J' (.identity A4))))[(tgtEnds ws (.comp (.tensor Ius (.cup A1))
        (.tensor T' (.identity A2)))).idxOf t]? := by
    rw [joinPartner_comp, joinPartner_boundary ws listOne tsrc _ hnG t (Or.inr ht), Option.orElse_none,
      joinPartner_eq_none_of_not_mem ws listOne tsrc
        (fun h => disjoint_positions_append ws hF (mem_positions_of_tgtEnds ws ht) h),
      Option.orElse_none]
    simp only [ht, ↓reduceIte]
  have hjt := hjt₀
  rw [hjt'] at hjt
  have hklt := List.idxOf_lt_length_of_mem ht
  set k := (tgtEnds ws (Expr.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2)))).idxOf t with hkdef
  have htk : (tgtEnds ws (Expr.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))))[k]? = some t := by
    rw [List.getElem?_eq_getElem hklt, List.getElem_idxOf hklt]
  -- the facing place lies in the transport, after the port word
  have hlen3 : (srcEnds ws (.identity A3)).length = n := by rw [length_srcEnds]; simpa [Expr.src] using hA3
  have hkge : n ≤ k := by
    by_contra hlt
    rw [Nat.not_le] at hlt
    rw [hsB, List.getElem?_append_left (by omega), srcEnds_identity_get (by omega), Option.some.injEq] at hjt
    subst hjt
    have hp : (A3, k) ∈ positions ws (.tensor J' (.identity A4)) := by
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp (mem_positions_of_srcEnds ws hsJ)
      exact List.mem_flatMap.mpr ⟨a, by simp only [addresses, List.mem_append]; exact Or.inl ha, hxa⟩
    have hk3 : k < (ws.word A3).length := by omega
    exact disjoint_positions_append ws hnB (List.mem_flatMap.mpr ⟨A3, by simp [addresses],
      (mem_posWord ws).mpr ⟨rfl, hk3⟩⟩) hp
  have hklt' : k < n + (srcEnds ws J').length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    have hk4 : k - (n + (srcEnds ws J').length) < (ws.word A4).length := by
      have := (List.getElem?_eq_some_iff.mp hjt).1
      rw [hsB, List.length_append, List.length_append, hlen3, length_srcEnds (.identity A4)] at this
      simp only [Expr.src] at this
      omega
    rw [hsB, List.getElem?_append_right (by omega), hlen3, List.getElem?_append_right (by omega),
      show k - n - (srcEnds ws J').length = k - (n + (srcEnds ws J').length) by omega, srcEnds_identity_get hk4,
      Option.some.injEq] at hjt
    subst hjt
    have hpJ := mem_positions_of_srcEnds ws hsJ
    exact disjoint_positions_append ws hnJ4 hpJ (List.mem_flatMap.mpr ⟨A4, by simp [addresses],
      (mem_posWord ws).mpr ⟨rfl, hk4⟩⟩)
  have hmid := length_mid (ws := ws) hTy.1
  have hkT : k < (tgtEnds ws T').length := by
    rw [tgtEnds_comp, tgtEnds_tensor, List.length_append, length_tgtEnds (.identity A2), hsB, List.length_append,
      List.length_append, hlen3, length_srcEnds (.identity A4)] at hmid
    simp only [Expr.tgt, Expr.src, hA24] at hmid
    omega
  have htT : (tgtEnds ws T')[k]? = some t := by
    rw [tgtEnds_comp, tgtEnds_tensor_get_left hkT] at htk
    exact htk
  obtain ⟨m, hmA, hmfree, hml⟩ := hTa k t hkge htT
  have hsub : ∀ c ∈ recipeTriples T',
      c ∈ recipeTriples (Expr.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) :=
    fun c hc => sub_comp_right _ _ c (sub_tensor_left _ _ c hc)
  have hml' := hml.tensor_left (g := .identity A2) |>.comp_right (f := .tensor Ius (.cup A1)) hnG
  have hmG : joinPartner ws listOne tsrc (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) m = none := by
    rw [joinPartner_lift_transportArg hnT hnG hsub hmA]
    exact hmfree
  have hmt : m ∉ tgtEnds ws (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) := by
    obtain ⟨c, hc, -, h1, -, h3⟩ := hmA
    exact (insideEnd_not_boundary ws _ hnG c (hsub c hc) m (Or.inr ⟨h1, h3⟩)).2
  have hpm : m.1 ∈ positions ws (.comp (.tensor Ius (.cup A1)) (.tensor T' (.identity A2))) :=
    mem_positions_of_endLinked hml' (mem_positions_of_tgtEnds ws ht)
  refine ⟨m, free_comp_left hF hpm hmt hmG,
    ((hl.comp_right hF).trans' (endLinked_of_joinPartner hjt₀).symm').trans' hml'.comp_left, ?_,
    Or.inl (Or.inr (Or.inr (transportArg_of_sub (fun c hc => sub_comp_left _ _ c (hsub c hc)) hmA)))⟩
  · intro h
    have hpe : e.1 ∈ positions ws (.tensor (.identity A3) (.tensor J' (.identity A4))) := positions_of_deadIn he
    rw [h] at hpm
    exact disjoint_positions_append ws hF hpm hpe

end Rot

/-- **Every spelling of the rotation of a port of a map feeding its dead ends feeds them** (Section 14). -/
theorem deadFedRecipe_rotSpell {Ius T J Irs : SymPlGH.Record.Direct.Expr} {A1 A2 A3 A4 A5 A6 : ℕ}
    (hIus : DeadRail ws listOne tsrc rail tl Ius) (hIrs : DeadRail ws listOne tsrc rail tl Irs)
    (hTr : DeadRail ws listOne tsrc rail tl T) (hTa : ArgTargetsRecipe ws listOne tsrc tl T (ws.word A3).length)
    (hJ : DeadFedRecipe ws listOne tsrc rail tl J) (hA24 : (ws.word A2).length = (ws.word A4).length) :
    DeadFedRecipe ws listOne tsrc rail tl (rotSpell Ius T J Irs A1 A2 A3 A4 A5 A6) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', C', rfl, hF', hC'⟩ := wordsRel_comp hr
  obtain ⟨G', B', rfl, hG', hB'⟩ := wordsRel_comp hF'
  obtain ⟨f₁', f₂', rfl, hf₁', hf₂'⟩ := wordsRel_comp hG'
  obtain ⟨Ius', cup', rfl, hIus', hcup'⟩ := wordsRel_tensor hf₁'
  obtain ⟨A1', rfl, -⟩ := wordsRel_cup hcup'
  obtain ⟨T', id₂, rfl, hT', hid₂⟩ := wordsRel_tensor hf₂'
  obtain ⟨A2', rfl, hA2'⟩ := wordsRel_identity hid₂
  obtain ⟨id₃, JI, rfl, hid₃, hJI⟩ := wordsRel_tensor hB'
  obtain ⟨A3', rfl, hA3'⟩ := wordsRel_identity hid₃
  obtain ⟨J', id₄, rfl, hJ', hid₄⟩ := wordsRel_tensor hJI
  obtain ⟨A4', rfl, hA4'⟩ := wordsRel_identity hid₄
  obtain ⟨cap', IR, rfl, hcap', hIR⟩ := wordsRel_tensor hC'
  obtain ⟨A5', rfl, -⟩ := wordsRel_cap hcap'
  obtain ⟨Irs', id₆, rfl, hIrs', hid₆⟩ := wordsRel_tensor hIR
  obtain ⟨A6', rfl, -⟩ := wordsRel_identity hid₆
  have hF := (List.nodup_append.mp hnd).1
  have hnG := (List.nodup_append.mp hF).1
  have hnB := (List.nodup_append.mp hF).2.1
  have hn₂ := (List.nodup_append.mp hnG).2.1
  have hnJ4 := (List.nodup_append.mp hnB).2.1
  exact deadFed_rotSpell (n := (ws.word A3).length) hnd hT hTy hC (hIus.of_wordsRel hIus') (hIrs.of_wordsRel hIrs')
    (hTr.of_wordsRel hT') (hTa ws' T' hT' (List.nodup_append.mp hn₂).1 hT.1.1.2.1 hTy.1.1.2.1.1 hC.1.1.2.1)
    (hJ ws' J' hJ' (List.nodup_append.mp hnJ4).1 hT.1.2.2.1 hTy.1.2.1.2.1 hC.1.2.2.1) (by rw [hA3'])
    (by rw [hA2', hA4', hA24])

/-- **The rotation past a port on the empty word keeps a map feeding its dead ends**: the fed transport of the factors
passes every dead strand of the map reaching a factor on to the source. -/
theorem deadFedRecipe_rotSpell_nil {Ius T' J Irs : SymPlGH.Record.Direct.Expr} {A1 A2 A3 A4 A5 A6 : ℕ}
    (hIus : FedRecipe ws listOne tsrc rail tl Ius) (hTf : FedRecipe ws listOne tsrc rail tl T')
    (hIusR : DeadRail ws listOne tsrc rail tl Ius) (hIrsR : DeadRail ws listOne tsrc rail tl Irs)
    (hTr : DeadRail ws listOne tsrc rail tl T') (hJ : DeadFedRecipe ws listOne tsrc rail tl J)
    (hA1 : ws.word A1 = []) :
    DeadFedRecipe ws listOne tsrc rail tl (rotSpell Ius T' J Irs A1 A2 A3 A4 A5 A6) :=
  deadFedRecipe_comp_rail
    (deadFedRecipe_comp (fedRecipe_comp (fedRecipe_tensor hIus (fedRecipe_cup_nil hA1))
        (fedRecipe_tensor hTf (fedRecipe_identity A2)))
      ((hIusR.tensor (deadRail_of_nil rfl)).comp (hTr.tensor (deadRail_of_nil rfl))).dead_fed_recipe
      (deadFedRecipe_tensor (deadRail_of_nil rfl).dead_fed_recipe
        (deadFedRecipe_tensor hJ (deadRail_of_nil rfl).dead_fed_recipe)))
    ((deadRail_of_nil rfl).tensor (hIrsR.tensor (deadRail_of_nil rfl)))

/-! ## The cap of two ports and the juxtaposition of two nodes -/

/-- **The cap of two adjacent ports keeps a map feeding its dead ends**: the cap has no coupon. -/
theorem deadFedRecipe_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr}
    (hJ : DeadFedRecipe ws listOne tsrc rail tl J) : DeadFedRecipe ws listOne tsrc rail tl (capAtE e₀ a' ls rs J) :=
  deadFedRecipe_comp_rail hJ ((deadRail_idsE e₀ ls).tensor ((deadRail_of_nil rfl).tensor (deadRail_idsE e₀ rs)))

/-- **The juxtaposition of two maps feeding their dead ends, fed by a normalization without dead ends, feeds them.** -/
theorem deadFedRecipe_normTensor {N J₁ J₂ : SymPlGH.Record.Direct.Expr} (hN : FedRecipe ws listOne tsrc rail tl N)
    (hNR : DeadRail ws listOne tsrc rail tl N) (h₁ : DeadFedRecipe ws listOne tsrc rail tl J₁)
    (h₂ : DeadFedRecipe ws listOne tsrc rail tl J₂) : DeadFedRecipe ws listOne tsrc rail tl (.comp N (.tensor J₁ J₂)) :=
  deadFedRecipe_comp hN hNR.dead_fed_recipe (deadFedRecipe_tensor h₁ h₂)

/-! ## The transports and normalizations of the fusion -/

section Fuse

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {cross : List ℕ}

variable (htr : ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))

/-- The optional identity has no triples. -/
theorem triples_idOpt_nil (o : Option ℕ) : recipeTriples (X.idOpt F o) = [] := by
  cases o <;> rfl

include htr in
/-- The optional transition at a crossing is dead railed. -/
theorem deadRail_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : DeadRail ws listOne tsrc rail T.transportLabel (X.tauOpt F ws x o) := by
  cases o with
  | none => exact deadRail_of_nil rfl
  | some ω =>
    have hω := h ω rfl
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      exact deadRail_of_nil rfl
    rw [tauOpt_some X x ω hE]
    intro c hc
    simp only [tauSpell, recipeTriples, List.nil_append, List.append_nil, List.mem_singleton] at hc
    subst hc
    exact tableDeadRail_transport htr (by rw [fits.transCut x hx s ω hω, fits.transWord x hx s ω hω]; simp)

include htr in
/-- **The transport of the two factors has no dead input end.** -/
theorem deadRail_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    DeadRail ws listOne tsrc rail T.transportLabel (X.pairTransE F ws x fb fa) := by
  unfold ReplayTable.FoldedExtraction.pairTransE
  exact ((deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) _)).tensor (deadRail_tauOpt htr fits hx ha)).comp
    ((deadRail_tauOpt htr fits hx hb).tensor (deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) fa)))

/-- Joining a vacuum is dead railed when product adjoints are not of list one. -/
theorem deadRail_vjoinE (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) (ω : ℕ) (o : Option ℕ) :
    DeadRail ws listOne tsrc rail tl (X.vjoinE F ω o) := by
  cases o with
  | none => exact deadRail_of_nil (triples_idOpt_nil (some ω))
  | some ω₂ =>
    refine deadRail_of_occ fun c hc => ?_
    simp only [ReplayTable.FoldedExtraction.vjoinE, ReplayTable.currentSplitE, bendE, recipeTriples,
      triples_idsE, List.nil_append, List.append_nil, List.mem_singleton] at hc
    rw [hc]
    exact hpa _ _

include htr in
/-- Prepending a vacuum is dead railed when product adjoints are not of list one. -/
theorem deadRail_vprependE (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false)
    {o : Option ℕ} {s : Bool} {fb fa : Option ℕ} (ho : T.FactorOK s o) (hb : T.FactorOK true fb) :
    DeadRail ws listOne tsrc rail T.transportLabel (X.vprependE F ws o s fb fa) := by
  cases o with
  | none =>
    exact (deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) fb)).tensor
      (deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) fa))
  | some ω =>
    cases s with
    | true =>
      simp only [ReplayTable.FoldedExtraction.vprependE, ↓reduceIte]
      exact (deadRail_vjoinE hpa ω fb).tensor (deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) _))
    | false =>
      simp only [ReplayTable.FoldedExtraction.vprependE, Bool.false_eq_true, ↓reduceIte]
      exact ((deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) _)).tensor (deadRail_vjoinE hpa ω fa)).comp
        ((deadRail_tauOpt htr fits (fits.crossLetter false ω (ho ω rfl)) hb).tensor
          (deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) _)))

include htr in
/-- **The normalization of a list of factors has no dead input end** (Section 14): its splittings are occurrences and
its transports continue every input letter but their current arguments. -/
theorem deadRail_vnormE (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) :
    ∀ fs : List (Option ℕ × Bool), ReplayTable.FoldedExtraction.FactorsOK T fs →
      DeadRail ws listOne tsrc rail T.transportLabel (X.vnormE F ws fs)
  | [], _ => deadRail_of_nil rfl
  | (o, s) :: fs, h => by
    have hfs := X.factorOK_vnormF fits fs fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact (deadRail_vprependE htr fits hpa (h (o, s) List.mem_cons_self) hfs.1).comp
      ((deadRail_of_nil (triples_idOpt_nil (X := X) (F := F) _)).tensor
        (deadRail_vnormE fits hpa fs fun p hp => h p (List.mem_cons_of_mem _ hp)))

end Fuse

end Expr

end SymPlGH.Record.Direct

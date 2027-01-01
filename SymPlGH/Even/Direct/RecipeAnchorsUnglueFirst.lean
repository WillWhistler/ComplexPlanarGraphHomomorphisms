module

public import SymPlGH.Even.Direct.RecipeAnchorsUnglue
public import SymPlGH.Even.Direct.RecipeAnchorsCongr
public import SymPlGH.Even.Direct.WordCaps

/-!
# The anchored owner with its first factor unglued

See Section 14.

The owner with its first factor unglued (`unglueFirst`) reads the word of the factor as the dual half of the genuine
cup of its dual word; the first half enters the leg through the current cup. The letters of the factor become the
letters of the cup, in reverse order and with their two ends exchanged (`Expr.unglueFirstEnd`); this map of the ends
keeps the partners, so the strands of the owner with the vacuum are strands of the unglued owner, those that ended
inside the vacuum continuing through the leg to the second output of the current cup
(`Expr.anchoredRecipe_unglueFirst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-- **The ends of the factor read as ends of the cup**: the letter `j` of the word at `y` is the letter `n - 1 - j` of
the cup at `z`, its two ends exchanged; every other end is kept. -/
def unglueFirstEnd (y z n : ℕ) (a : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool :=
  if a.1.1 = y then ((z, n - 1 - a.1.2), !a.2) else a

/-- The unglued end of a flipped end is the flipped unglued end. -/
theorem unglueFirstEnd_flip (y z n : ℕ) (a : (ℕ × ℕ) × Bool) :
    unglueFirstEnd y z n (a.1, !a.2) = ((unglueFirstEnd y z n a).1, !(unglueFirstEnd y z n a).2) := by
  unfold unglueFirstEnd
  split_ifs <;> rfl

/-- The unglued end of an end away from `y` is the end. -/
theorem unglueFirstEnd_of_ne {y z n : ℕ} {a : (ℕ × ℕ) × Bool} (h : a.1.1 ≠ y) : unglueFirstEnd y z n a = a := by
  simp [unglueFirstEnd, h]

section First

variable {va J : SymPlGH.Record.Direct.Expr} {l x y κ e w z z₁ z₂ z₃ n : ℕ}

/-- **The owner with its first factor unglued is anchored, on spellings** (Section 14). -/
theorem anchoredOn_unglueFirst
    (hnd : (Expr.comp (.tensor (.cup z) va) (.tensor (cupSnakeSpell κ e w z₁ z₂ z₃) J)).addresses.Nodup)
    (hT : (Expr.comp (.tensor (.cup z) va) (.tensor (cupSnakeSpell κ e w z₁ z₂ z₃) J)).TablesOnce ws listOne tsrc)
    (hC : TablesContinue ws listOne tsrc (.comp (.tensor (.cup z) va) (.tensor (cupSnakeSpell κ e w z₁ z₂ z₃) J)))
    (hnd₀ : (Expr.comp (.tensor (.coupon l x y) va) J).addresses.Nodup)
    (hT₀ : (Expr.comp (.tensor (.coupon l x y) va) J).TablesOnce ws listOne tsrc)
    (hTy₀ : (Expr.comp (.tensor (.coupon l x y) va) J).Typed ws)
    (hC₀ : TablesContinue ws listOne tsrc (.comp (.tensor (.coupon l x y) va) J))
    (hA₀ : AnchoredOn ws listOne tsrc rail tl (.comp (.tensor (.coupon l x y) va) J))
    (hxr : x ∉ (Expr.comp (.tensor (.cup z) va) (.tensor (cupSnakeSpell κ e w z₁ z₂ z₃) J)).addresses)
    (hyr : y ∉ (Expr.comp (.tensor (.cup z) va) (.tensor (cupSnakeSpell κ e w z₁ z₂ z₃) J)).addresses)
    (hl : listOne l = false) (hκ : listOne κ = false) (hx : (ws.word x).length = 0) (he : (ws.word e).length = 0)
    (hw : (ws.word w).length = 2 * n) (h₁ : (ws.word z₁).length = n) (h₂ : (ws.word z₂).length = n)
    (h₃ : (ws.word z₃).length = n) (hz : (ws.word z).length = n) (hy : (ws.word y).length = n)
    (hzy : ws.word z = WordNode.dualWord (ws.word y)) (hdual : ∀ a, rail (dualLetter a) = rail a) :
    AnchoredOn ws listOne tsrc rail tl (.comp (.tensor (.cup z) va) (.tensor (cupSnakeSpell κ e w z₁ z₂ z₃) J)) := by
  set S := cupSnakeSpell κ e w z₁ z₂ z₃ with hSdef
  set r := Expr.comp (.tensor (.cup z) va) (.tensor S J) with hrdef
  set r₀ := Expr.comp (.tensor (.coupon l x y) va) J with hr₀def
  set φ := unglueFirstEnd y z n with hφdef
  have hndF : (Expr.tensor (.cup z) va).addresses.Nodup := (List.nodup_append.mp hnd).1
  have hndG : (Expr.tensor S J).addresses.Nodup := (List.nodup_append.mp hnd).2.1
  have hndF₀ : (Expr.tensor (.coupon l x y) va).addresses.Nodup := (List.nodup_append.mp hnd₀).1
  have hndS : S.addresses.Nodup := (List.nodup_append.mp hndG).1
  have hyva : y ∉ va.addresses := fun h => (List.nodup_append.mp hndF₀).2.2 y (by simp [addresses]) y h rfl
  have hyJ : y ∉ J.addresses := fun h => (List.nodup_append.mp hnd₀).2.2 y (by simp [addresses]) y h rfl
  have hzva : z ∉ va.addresses := fun h => (List.nodup_append.mp hndF).2.2 z (by simp [addresses]) z h rfl
  have hSJ : ∀ a ∈ J.addresses, a ∉ S.addresses := fun a ha hb => (List.nodup_append.mp hndG).2.2 a hb a ha rfl
  have hφva : ∀ a : (ℕ × ℕ) × Bool, a.1 ∈ positions ws va → φ a = a := fun a ha =>
    unglueFirstEnd_of_ne fun h => hyva (h ▸ addr_of_mem_positions ws ha)
  have hφJ : ∀ a : (ℕ × ℕ) × Bool, a.1 ∈ positions ws J → φ a = a := fun a ha =>
    unglueFirstEnd_of_ne fun h => hyJ (h ▸ addr_of_mem_positions ws ha)
  -- the places of the middle words
  have hlenV : (tgtEnds ws (.coupon l x y)).length = n := by rw [length_tgtEnds_coupon, hy]
  have hlenCup : (tgtEnds ws (.cup z)).length = 2 * n := by
    rw [length_tgtEnds, Expr.tgt]; simp [WordNode.dualWord, hz]; omega
  have hlenS : (srcEnds ws S).length = n := by
    simp only [hSdef, cupSnakeSpell, srcEnds_comp, srcEnds_tensor, List.length_append, length_srcEnds_coupon,
      length_srcEnds_identity, he, h₁]
    omega
  have hlen₀ : (tgtEnds ws (.tensor (.coupon l x y) va)).length = (srcEnds ws J).length := length_mid hTy₀
  have hidx : ∀ K (hK : K < (tgtEnds ws (.tensor (.coupon l x y) va)).length),
      (tgtEnds ws (.tensor (.cup z) va))[n + K]? = some (φ (tgtEnds ws (.tensor (.coupon l x y) va))[K]) := by
    intro K hK
    rcases Nat.lt_or_ge K n with hKn | hKn
    · have h1 : (tgtEnds ws (.tensor (.coupon l x y) va))[K] = ((y, K), true) := by
        have := tgtEnds_tensor_get_left (ws := ws) (f := .coupon l x y) (g := va) (k := K) (by rw [hlenV]; exact hKn)
        rw [tgtEnds_coupon_get (by rw [hy]; exact hKn)] at this
        exact (List.getElem?_eq_some_iff.mp this).2
      rw [h1, tgtEnds_tensor_get_left (by rw [hlenCup]; omega), tgtEnds_cup_get_snd (by rw [hz]; omega)
        (by rw [hz]; omega), hz]
      simp only [hφdef, unglueFirstEnd, ↓reduceIte, Bool.not_true]
      congr 3
      omega
    · have hK' : K - n < (tgtEnds ws va).length := by
        rw [tgtEnds_tensor, List.length_append, hlenV] at hK
        omega
      have h1 : (tgtEnds ws (.tensor (.coupon l x y) va))[K]? = (tgtEnds ws va)[K - n]? := by
        rw [tgtEnds_tensor_get_right (by rw [hlenV]; exact hKn), hlenV]
      have h2 : (tgtEnds ws (.tensor (.cup z) va))[n + K]? = (tgtEnds ws va)[K - n]? := by
        rw [tgtEnds_tensor_get_right (by rw [hlenCup]; omega), hlenCup, show n + K - 2 * n = K - n by omega]
      rw [h2, List.getElem?_eq_getElem hK']
      have h3 : (tgtEnds ws (.tensor (.coupon l x y) va))[K] = (tgtEnds ws va)[K - n] := by
        rw [List.getElem?_eq_getElem hK, List.getElem?_eq_getElem hK'] at h1
        exact Option.some.inj h1
      rw [h3, hφva _ (mem_positions_of_tgtEnds ws (List.getElem_mem hK'))]
  have hidxS : ∀ K < (srcEnds ws J).length, (srcEnds ws (.tensor S J))[n + K]? = (srcEnds ws J)[K]? := by
    intro K _
    rw [srcEnds_tensor_get_right (by rw [hlenS]; omega), hlenS, Nat.add_sub_cancel_left]
  -- the partners of the owner with the vacuum, read through the map of the ends, are partners of the unglued owner
  have transfer : ∀ a b, joinPartner ws listOne tsrc r₀ a = some b →
      joinPartner ws listOne tsrc r (φ a) = some (φ b) := by
    intro a b h
    have ha1 := (joinPartner_mem ws listOne tsrc r₀ h).1
    rcases positions_comp ha1 with haF | haJ
    · by_cases hat : a ∈ tgtEnds ws (.tensor (.coupon l x y) va)
      · obtain ⟨K, hK, rfl⟩ := List.getElem_of_mem hat
        have hKJ : K < (srcEnds ws J).length := hlen₀ ▸ hK
        rw [joinPartner_comp_get hnd₀ hK hKJ, Option.some.injEq] at h
        subst h
        rw [hφJ _ (mem_positions_of_srcEnds ws (List.getElem_mem hKJ))]
        have hs : (srcEnds ws (.tensor S J))[n + K]? = some (srcEnds ws J)[K] := by
          rw [hidxS K hKJ]
          exact List.getElem?_eq_getElem hKJ
        exact joinPartner_comp_get' hnd (k := n + K) (hidx K hK) hs
      · rw [joinPartner_comp_of_left hnd₀ haF hat] at h
        rcases positions_tensor haF with haV | hava
        · rw [joinPartner_tensor_of_left hndF₀ haV, joinPartner_coupon_occ hl] at h
          exact absurd h (by simp)
        · rw [joinPartner_tensor_of_right hndF₀ hava] at h
          have hbva := (joinPartner_mem ws listOne tsrc va h).2
          rw [hφva a hava, hφva b hbva]
          have hatF : a ∉ tgtEnds ws (.tensor (.cup z) va) := by
            intro hm
            rw [tgtEnds_tensor] at hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hzva ((mem_tgtEnds_cup.mp hm).1 ▸ addr_of_mem_positions ws hava)
            · exact hat (by rw [tgtEnds_tensor]; exact List.mem_append_right _ hm)
          rw [joinPartner_comp_of_left hnd (positions_tensor_right ws hava) hatF,
            joinPartner_tensor_of_right hndF hava]
          exact h
    · rw [hφJ a haJ]
      by_cases has : a ∈ srcEnds ws J
      · obtain ⟨K, hK, rfl⟩ := List.getElem_of_mem has
        have hKF : K < (tgtEnds ws (.tensor (.coupon l x y) va)).length := hlen₀.symm ▸ hK
        have hb' := joinPartner_comp_get (listOne := listOne) (tsrc := tsrc) hnd₀ hKF hK
        rw [joinPartner_inv ws listOne tsrc r₀ hnd₀ hT₀ hb', Option.some.injEq] at h
        subst h
        have hs : (srcEnds ws (.tensor S J))[n + K]? = some (srcEnds ws J)[K] := by
          rw [hidxS K hK]
          exact List.getElem?_eq_getElem hK
        exact joinPartner_inv ws listOne tsrc r hnd hT (joinPartner_comp_get' hnd (k := n + K) (hidx K hKF) hs)
      · rw [joinPartner_comp_of_right hnd₀ haJ has] at h
        have hbJ := (joinPartner_mem ws listOne tsrc J h).2
        rw [hφJ b hbJ]
        have hasG : a ∉ srcEnds ws (.tensor S J) := by
          rw [srcEnds_tensor]
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hSJ _ (addr_of_mem_positions ws haJ) (addr_of_mem_positions ws (mem_positions_of_srcEnds ws hm))
          · exact has hm
        rw [joinPartner_comp_of_right hnd (positions_tensor_right ws haJ) hasG, joinPartner_tensor_of_right hndG haJ]
        exact h
  have lift : ∀ a b, EndLinked ws listOne tsrc r₀ a b → EndLinked ws listOne tsrc r (φ a) (φ b) := fun a b hab =>
    hab.map φ (unglueFirstEnd_flip y z n) transfer
  -- the letters carried by the map of the ends: the dual letters of the cup
  have hletter : ∀ a : (ℕ × ℕ) × Bool, a.1 ∈ positions ws r₀ → rail (letterOf ws (φ a).1) = rail (letterOf ws a.1) := by
    intro a ha
    by_cases hay : a.1.1 = y
    · have hlt : a.1.2 < n := by
        obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp ha
        obtain ⟨hda, hdi⟩ := (mem_posWord ws).mp hd
        rw [← hy, ← hay, hda]
        exact hdi
      simp only [hφdef, unglueFirstEnd, hay, ↓reduceIte]
      unfold letterOf
      rw [hay, hzy]
      simp only [WordNode.dualWord]
      rw [List.getD_eq_getElem _ _ (by simp [hy]; omega), List.getD_eq_getElem _ _ (by rw [hy]; exact hlt)]
      rw [List.getElem_map, List.getElem_reverse]
      simp only [hy, show n - 1 - (n - 1 - a.1.2) = a.1.2 by omega]
      exact hdual _
    · simp only [hφdef, unglueFirstEnd, hay, ↓reduceIte]
  have hnotTgtF : ∀ a : (ℕ × ℕ) × Bool, a.1 ∈ positions ws va → a ∉ tgtEnds ws (.tensor (.coupon l x y) va) →
      a ∉ tgtEnds ws (.tensor (.cup z) va) := by
    intro a hava hat hm
    rw [tgtEnds_tensor] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hzva ((mem_tgtEnds_cup.mp hm).1 ▸ addr_of_mem_positions ws hava)
    · exact hat (by rw [tgtEnds_tensor]; exact List.mem_append_right _ hm)
  have hnotSrcG : ∀ a : (ℕ × ℕ) × Bool, a.1 ∈ positions ws J → a ∉ srcEnds ws J → a ∉ srcEnds ws (.tensor S J) := by
    intro a haJ has hm
    rw [srcEnds_tensor] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hSJ _ (addr_of_mem_positions ws haJ) (addr_of_mem_positions ws (mem_positions_of_srcEnds ws hm))
    · exact has hm
  -- the ends without a partner of the owner with the vacuum, off the vacuum, keep no partner
  have free : ∀ a, a.1 ∈ positions ws r₀ → joinPartner ws listOne tsrc r₀ a = none → ¬ (a.1.1 = y ∧ a.2 = false) →
      φ a = a ∧ joinPartner ws listOne tsrc r a = none := by
    intro a ha hfree hnot
    rcases positions_comp ha with haF | haJ
    · have hat : a ∉ tgtEnds ws (.tensor (.coupon l x y) va) := fun h =>
        not_free_of_tgt (listOne := listOne) (tsrc := tsrc) hnd₀ hTy₀ h hfree
      rw [joinPartner_comp_of_left hnd₀ haF hat] at hfree
      rcases positions_tensor haF with haV | hava
      · exfalso
        obtain ⟨c, hc, hac⟩ := List.mem_flatMap.mp haV
        obtain ⟨hca, hci⟩ := (mem_posWord ws).mp hac
        simp only [addresses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · omega
        · cases hb : a.2
          · exact hnot ⟨hca, hb⟩
          · exact hat (by rw [tgtEnds_tensor]; exact List.mem_append_left _ (mem_tgtEnds_coupon.mpr ⟨hca, hci, hb⟩))
      · rw [joinPartner_tensor_of_right hndF₀ hava] at hfree
        refine ⟨hφva a hava, ?_⟩
        rw [joinPartner_comp_of_left hnd (positions_tensor_right ws hava) (hnotTgtF a hava hat),
          joinPartner_tensor_of_right hndF hava]
        exact hfree
    · have has : a ∉ srcEnds ws J := fun h =>
        not_free_of_src (listOne := listOne) (tsrc := tsrc) hnd₀ hT₀ hTy₀ h hfree
      rw [joinPartner_comp_of_right hnd₀ haJ has] at hfree
      refine ⟨hφJ a haJ, ?_⟩
      rw [joinPartner_comp_of_right hnd (positions_tensor_right ws haJ) (hnotSrcG a haJ has),
        joinPartner_tensor_of_right hndG haJ]
      exact hfree
  -- the outputs of the current cup, starts of the unglued owner
  have hκr : (κ, e, w) ∈ recipeTriples r := by simp [hrdef, hSdef, cupSnakeSpell, recipeTriples]
  have startOut : ∀ j < 2 * n, joinPartner ws listOne tsrc r ((w, j), false) = none ∧
      AnchorEnd ws listOne tl r ((w, j), false) := by
    intro j hj
    have hocc : OccOut ws listOne r ((w, j), false) := ⟨(κ, e, w), hκr, hκ, rfl, by rw [hw]; exact hj, rfl⟩
    exact ⟨joinPartner_of_occOut hnd hocc, Or.inl hocc⟩
  -- the first half of the cup reaches the second output of the current cup through the leg
  have dualLink : ∀ j < n, EndLinked ws listOne tsrc r ((z, n - 1 - j), true) ((w, n + j), false) := by
    intro j hj
    have hmid : EndLinked ws listOne tsrc r ((z, n - 1 - j), true) ((z₁, n - 1 - j), false) := by
      refine endLinked_comp_mid' hnd (k := n - 1 - j) ?_ ?_
      · rw [tgtEnds_tensor_get_left (by rw [hlenCup]; omega)]
        exact tgtEnds_cup_get_fst (by rw [hz]; omega)
      · rw [srcEnds_tensor_get_left (by rw [hlenS]; omega)]
        simp only [hSdef, cupSnakeSpell, srcEnds_comp]
        rw [srcEnds_tensor_get_right (by rw [length_srcEnds_coupon]; omega), length_srcEnds_coupon, he,
          Nat.sub_zero]
        exact srcEnds_identity_get (by omega)
    have hsnake := snake_src_link (listOne := listOne) (tsrc := tsrc) hndS hw h₁ h₂ h₃ (m := n - 1 - j) (by omega)
    rw [show 2 * n - 1 - (n - 1 - j) = n + j by omega] at hsnake
    exact hmid.trans' (hsnake.tensor_left.comp_right hnd)
  -- the positions of the owner with the vacuum avoid the current cup
  have hwr₀ : ∀ a : (ℕ × ℕ) × Bool, a.1 ∈ positions ws r₀ → a.1.1 ≠ w := by
    intro a ha hw'
    have hwS : w ∈ S.addresses := by simp [hSdef, cupSnakeSpell, addresses]
    have hwr : w ∈ r.addresses := by simp [hrdef, addresses, hwS]
    have haddr := addr_of_mem_positions ws ha
    rw [hw'] at haddr
    simp only [hr₀def, addresses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haddr
    rcases haddr with ((rfl | rfl) | h) | h
    · exact hxr hwr
    · exact hyr hwr
    · exact (List.nodup_append.mp hnd).2.2 w (List.mem_append_right _ h) w (List.mem_append_left _ hwS) rfl
    · exact hSJ w h hwS
  have hcases : ∀ c ∈ recipeTriples r₀, c ∈ recipeTriples r ∨ c = (l, x, y) := by
    intro c hc
    simp only [hr₀def, recipeTriples, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact Or.inr hc
    · exact Or.inl (by simp [hrdef, recipeTriples, hc])
    · exact Or.inl (by simp [hrdef, recipeTriples, hc])
  refine anchoredOn_of_other hnd hT hC fun e' he' hoff => ?_
  have caseR₀ : (OccIn ws listOne r₀ e' ∨ e' ∈ tgtEnds ws r₀) → e'.1.1 ≠ y →
      ∃ x', joinPartner ws listOne tsrc r x' = none ∧
      EndLinked ws listOne tsrc r e' x' ∧ x' ≠ e' ∧ (AnchorEnd ws listOne tl r x' ∨ x' ∈ srcEnds ws r ∨
        (e' ∈ tgtEnds ws r ∧ x' ∈ tgtEnds ws r)) := by
    intro hne₀ hey
    have hφe : φ e' = e' := unglueFirstEnd_of_ne hey
    have hpe := positions_of_needy hne₀
    have hoff₀ : OffRails ws listOne tsrc rail r₀ e' := by
      intro e'' hl
      have hp := mem_positions_of_endLinked hl hpe
      have := hoff (φ e'') (by rw [← hφe]; exact lift _ _ hl)
      rw [hletter e'' hp] at this
      exact this
    obtain ⟨b, hb, hbl, hbe, hba⟩ := AnchoredOn.other hA₀ hnd₀ hT₀ hC₀ hne₀ hoff₀
    have hpb := mem_positions_of_endLinked hbl hpe
    have hbl' : EndLinked ws listOne tsrc r e' (φ b) := by
      rw [← hφe]
      exact lift _ _ hbl
    by_cases hdu : b.1.1 = y ∧ b.2 = false
    · -- inside the vacuum: through the first half of the cup and the leg to the second output of the current cup
      obtain ⟨⟨a, j⟩, c⟩ := b
      simp only at hdu
      obtain ⟨rfl, rfl⟩ := hdu
      have hj : j < n := by
        obtain ⟨d, -, hdi⟩ := List.mem_flatMap.mp hpb
        obtain ⟨hda, hdi'⟩ := (mem_posWord ws).mp hdi
        simp only at hda hdi'
        rw [← hy, hda]
        exact hdi'
      have hφb : φ ((a, j), false) = ((z, n - 1 - j), true) := by simp [hφdef, unglueFirstEnd]
      rw [hφb] at hbl'
      obtain ⟨hfr, hanc⟩ := startOut (n + j) (by omega)
      exact ⟨((w, n + j), false), hfr, hbl'.trans' (dualLink j hj), fun h => hwr₀ e' hpe (by rw [← h]), Or.inl hanc⟩
    · obtain ⟨hφb, hbfree⟩ := free b hpb hb hdu
      rw [hφb] at hbl'
      refine ⟨b, hbfree, hbl', hbe, ?_⟩
      rcases hba with (⟨c, hc, h1⟩ | ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩) | hbs | ⟨het, hbt⟩
      · rcases hcases c hc with hc' | rfl
        · exact Or.inl (Or.inl ⟨c, hc', h1⟩)
        · exact absurd ⟨h1.2.1, h1.2.2.2⟩ hdu
      · rcases hcases c hc with hc' | rfl
        · exact Or.inl (Or.inr (Or.inl ⟨c, hc', h1⟩))
        · exact absurd ⟨h1.2.1, h1.2.2.2.2⟩ hdu
      · rcases hcases c hc with hc' | rfl
        · exact Or.inl (Or.inr (Or.inr ⟨c, hc', h1⟩))
        · exfalso
          have := h1.2.2.1
          simp only at this
          omega
      · refine Or.inr (Or.inl ?_)
        have hbva : b ∈ srcEnds ws va := by
          rw [hr₀def, srcEnds_comp, srcEnds_tensor, srcEnds_coupon_nil hx, List.nil_append] at hbs
          exact hbs
        rw [hrdef, srcEnds_comp, srcEnds_tensor]
        exact List.mem_append_right _ hbva
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hrdef, tgtEnds_comp, tgtEnds_tensor]
          exact List.mem_append_right _ het
        · rw [hrdef, tgtEnds_comp, tgtEnds_tensor]
          exact List.mem_append_right _ hbt
  rcases he' with he' | he'
  · -- an occurrence of an input letter: not the current cup, which reads the empty word
    obtain ⟨c, hc, hc1, hc2, hc3, hc4⟩ := he'
    have hc' : (c ∈ recipeTriples va ∨ c ∈ recipeTriples J) ∨ c = (κ, e, w) := by
      simp only [hrdef, hSdef, cupSnakeSpell, recipeTriples, List.mem_append, List.mem_singleton,
        List.append_nil] at hc
      rcases hc with (hc | hc) | (hc | hc)
      · simp at hc
      · exact Or.inl (Or.inl hc)
      · exact Or.inr hc
      · exact Or.inl (Or.inr hc)
    rcases hc' with hc' | rfl
    · have hc₀ : c ∈ recipeTriples r₀ := by
        rcases hc' with hc' | hc'
        · simp [hr₀def, recipeTriples, hc']
        · simp [hr₀def, recipeTriples, hc']
      refine caseR₀ (Or.inl ⟨c, hc₀, hc1, hc2, hc3, hc4⟩) fun hey => ?_
      rcases hc' with hc' | hc'
      · exact hyva (hey ▸ hc2 ▸ (recipeTriples_addresses va c hc').1)
      · exact hyJ (hey ▸ hc2 ▸ (recipeTriples_addresses J c hc').1)
    · exfalso
      simp only at hc3
      omega
  · rw [hrdef, tgtEnds_comp, tgtEnds_tensor] at he'
    rcases List.mem_append.mp he' with hS | hJ
    · -- a letter of the new port: it starts at the first output of the current cup
      have hS' : e' ∈ tgtEnds ws (.identity z₂) := by
        simpa [hSdef, cupSnakeSpell, tgtEnds_comp, tgtEnds_tensor, tgtEnds_cap] using hS
      obtain ⟨h1, h2', h3⟩ := mem_tgtEnds_identity.mp hS'
      obtain ⟨⟨a, m⟩, b⟩ := e'
      simp only at h1 h2' h3
      subst h1 h3
      have hm : m < n := by rw [← h₂]; exact h2'
      obtain ⟨hfr, hanc⟩ := startOut m (by omega)
      refine ⟨((w, m), false), hfr, (snake_tgt_link hndS hw h₂ hm).tensor_left.comp_right hnd, ?_, Or.inl hanc⟩
      intro h
      simp only [Prod.mk.injEq] at h
      exact Bool.false_ne_true h.2
    · exact caseR₀ (Or.inr hJ) fun hey => hyJ (hey ▸ addr_of_mem_positions ws (mem_positions_of_tgtEnds ws hJ))

end First

/-- **The owner with its first factor unglued is anchored** (Section 14): the factor a vacuum, an
occurrence reading the empty word, on the dual of the word of the cup; the current cup an old coupon reading the empty
word, its target the word of the cup followed by its dual; the rails closed under duals. -/
theorem anchoredRecipe_unglueFirst {κ e₀ w : ℕ} {va J : SymPlGH.Record.Direct.Expr} {l x y z : ℕ}
    (hold : AnchoredRecipe ws listOne tsrc rail tl (.comp (.tensor (.coupon l x y) va) J))
    (hl : listOne l = false) (hκ : listOne κ = false) (hx : ws.word x = []) (he₀ : ws.word e₀ = [])
    (hw : (ws.word w).length = 2 * (ws.word z).length) (hzy : ws.word z = WordNode.dualWord (ws.word y))
    (hdual : ∀ a, rail (dualLetter a) = rail a) :
    AnchoredRecipe ws listOne tsrc rail tl (unglueFirst κ e₀ w va J z) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', G', rfl, hF', hG'⟩ := wordsRel_comp hr
  obtain ⟨c', va', rfl, hc', hva⟩ := wordsRel_tensor hF'
  obtain ⟨z', rfl, hz'⟩ := wordsRel_cup hc'
  obtain ⟨S', J', rfl, hS, hJ⟩ := wordsRel_tensor hG'
  obtain ⟨e', w', z₁, z₂, z₃, rfl, he', hw', h₁, h₂, h₃⟩ := wordsRel_cupSnake hS
  set r' := Expr.comp (.tensor (.cup z') va') (.tensor (cupSnakeSpell κ e' w' z₁ z₂ z₃) J') with hr'def
  set n := (ws.word z).length with hndef
  have hyz : (ws.word y).length = n := by rw [hndef, hzy, length_dualWord]
  -- the program extended by the word of the factor at a fresh address
  set M := ws'.length + r'.addresses.sum + 1 with hMdef
  set ws'' := ws' ++ List.replicate (M - ws'.length) WordNode.empty ++ [WordNode.dual z'] with hws''
  obtain ⟨hyw, hother⟩ := word_extend ws' (M - ws'.length) (WordNode.dual z')
  rw [show ws'.length + (M - ws'.length) = M by omega] at hyw hother
  have hlt : ∀ a ∈ r'.addresses, a < M := fun a ha => by have := List.le_sum_of_mem ha; omega
  have hagree : WordsAgree ws' ws'' r' := fun a ha => hother a (Nat.ne_of_lt (hlt a ha))
  have hyM : ws''.word M = ws.word y := by
    rw [hyw]
    show WordNode.dualWord (ws'.word z') = _
    rw [hz', hzy, dualWord_dualWord]
  have hxM : ws''.word (M + 1) = [] := by
    refine WordProgram.word_of_le _ ?_
    rw [hws'']
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hMr : M ∉ r'.addresses := fun h => lt_irrefl _ (hlt M h)
  have hM1r : M + 1 ∉ r'.addresses := fun h => by have := hlt _ h; omega
  have hagva : WordsAgree ws' ws'' va' := fun a ha => hagree a (by simp [hr'def, addresses, ha])
  have hagJ : WordsAgree ws' ws'' J' := fun a ha => hagree a (by simp [hr'def, addresses, ha])
  -- the spelling of the owner with the vacuum in the extended program
  have hrel : WordsRel ws ws'' (.comp (.tensor (.coupon l x y) va) J) (.comp (.tensor (.coupon l (M + 1) M) va') J') :=
    ⟨⟨⟨rfl, by rw [hxM, hx], hyM⟩, hva.trans (wordsRel_of_agree va' hagva)⟩,
      hJ.trans (wordsRel_of_agree J' hagJ)⟩
  have hnd₀ : (Expr.comp (.tensor (.coupon l (M + 1) M) va') J').addresses.Nodup := by
    have hsub : (va'.addresses ++ J'.addresses).Sublist r'.addresses := by
      simp only [hr'def, addresses]
      exact ((List.sublist_append_right _ _).append (List.sublist_append_right _ _))
    have hL := hsub.nodup hnd
    have hM : M ∉ va'.addresses ++ J'.addresses := fun h => hMr (hsub.subset h)
    have hM1 : M + 1 ∉ va'.addresses ++ J'.addresses := fun h => hM1r (hsub.subset h)
    have : (Expr.comp (.tensor (.coupon l (M + 1) M) va') J').addresses = (M + 1) :: M :: (va'.addresses ++
        J'.addresses) := by simp [addresses]
    rw [this, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, hM, hL⟩
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, hM1⟩
  have hT₀ : (Expr.comp (.tensor (.coupon l (M + 1) M) va') J').TablesOnce ws'' listOne tsrc :=
    ⟨⟨fun h => absurd h (by simp [hl]), (tablesOnce_congr va' hagva).mpr hT.1.2⟩, (tablesOnce_congr J' hagJ).mpr hT.2.2⟩
  have hC₀ : TablesContinue ws'' listOne tsrc (.comp (.tensor (.coupon l (M + 1) M) va') J') :=
    ⟨⟨fun h => absurd h (by simp [hl]), (tablesContinue_congr va' hagva).mpr hC.1.2⟩,
      (tablesContinue_congr J' hagJ).mpr hC.2.2⟩
  have hTy₀ : (Expr.comp (.tensor (.coupon l (M + 1) M) va') J').Typed ws'' := by
    refine ⟨⟨trivial, (typed_congr va' hagva).mpr hTy.1.2⟩, (typed_congr J' hagJ).mpr hTy.2.1.2, ?_⟩
    have h := hTy.2.2
    simp only [Expr.tgt, Expr.src, cupSnakeSpell, he', he₀, List.nil_append] at h
    have hlen : (ws'.word z').length = (ws'.word z₁).length := by rw [hz', h₁]
    rw [List.append_assoc] at h
    obtain ⟨-, h2⟩ := List.append_inj h hlen
    show ws''.word M ++ va'.tgt ws'' = J'.src ws''
    rw [hyM, (src_tgt_congr va' hagva).2, (src_tgt_congr J' hagJ).1, ← h2, hz', hzy, dualWord_dualWord]
  have hA₀ := hold ws'' _ hrel hnd₀ hT₀ hTy₀ hC₀
  have hA := anchoredOn_unglueFirst (ws := ws'') hnd ((tablesOnce_congr r' hagree).mpr hT)
    ((tablesContinue_congr r' hagree).mpr hC) hnd₀ hT₀ hTy₀ hC₀ hA₀ hM1r hMr hl hκ (by rw [hxM]; rfl)
    (by rw [hagree e' (by simp [hr'def, cupSnakeSpell, addresses]), he', he₀]; rfl)
    (by rw [hagree w' (by simp [hr'def, cupSnakeSpell, addresses]), hw', hw])
    (by rw [hagree z₁ (by simp [hr'def, cupSnakeSpell, addresses]), h₁])
    (by rw [hagree z₂ (by simp [hr'def, cupSnakeSpell, addresses]), h₂])
    (by rw [hagree z₃ (by simp [hr'def, cupSnakeSpell, addresses]), h₃])
    (by rw [hagree z' (by simp [hr'def, addresses]), hz'])
    (by rw [hyM, hyz])
    (by rw [hagree z' (by simp [hr'def, addresses]), hz', hyM, hzy]) hdual
  exact anchoredOn_congr (fun a ha => (hagree a ha).symm) hA

end Expr

end SymPlGH.Record.Direct

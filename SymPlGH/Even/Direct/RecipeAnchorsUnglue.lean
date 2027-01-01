module

public import SymPlGH.Even.Direct.RecipeAnchorsRecipe
public import SymPlGH.Even.Direct.White.WhitePetalUnglueEval

/-!
# The anchored unglued owners

Lemmas 14.20 and 14.23 (the folded body `J(ω_B ⊗ cup_N)` with the dual leg of `N` on a new
port) and Lemma 14.34 (a strand ends at a current cup of Lemma 14.11 or Lemmas 14.20 and 14.23, a bounded coupon).

The owner with a vacuum factor unglued (`unglueLast`, `unglueFirst`) reads the word of the factor through the genuine
cup; the dual leg of the cup enters the leg through the current cup `κ` (`cupSnake`), whose cap closes it against the
second output of `κ`, an old coupon. So the strands of the owner that ended at the vacuum now end at the second output
of the current cup, and the new port starts at its first output (`Expr.anchoredRecipe_unglueLast`,
`Expr.anchoredRecipe_unglueFirst`). The strands are compared through a map of the ends that keeps the partners
(`Expr.EndLinked.map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## Strands carried by a map of the ends -/

/-- **A map of the ends keeping the partners carries the strands.** -/
theorem EndLinked.map {r₁ r₂ : SymPlGH.Record.Direct.Expr} (φ : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool)
    (hflip : ∀ a, φ (a.1, !a.2) = ((φ a).1, !(φ a).2))
    (hj : ∀ a b, joinPartner ws listOne tsrc r₁ a = some b → joinPartner ws listOne tsrc r₂ (φ a) = some (φ b))
    {a b : (ℕ × ℕ) × Bool} (h : EndLinked ws listOne tsrc r₁ a b) : EndLinked ws listOne tsrc r₂ (φ a) (φ b) := by
  induction h with
  | rel x y hxy =>
      obtain ⟨u, hu⟩ := hxy
      cases u
      · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at hu
        exact endLinked_of_joinPartner (hj x y hu)
      · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hu
        rw [← hu, hflip]
        exact endLinked_flip _
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ## A fresh address -/

/-- **An address off a recipe and off its program**, reading the empty word. -/
theorem exists_fresh (ws' : WordProgram) (as : List ℕ) : ∃ x, x ∉ as ∧ ws'.word x = [] := by
  refine ⟨ws'.length + as.sum + 1, fun h => ?_, ?_⟩
  · have := List.le_sum_of_mem h
    omega
  · unfold WordProgram.word WordProgram.reads
    rw [List.getD_eq_default]
    rw [WordProgram.length_readsFrom]
    simp
    omega

/-! ## The leg through the current cup -/

/-- **The leg through the current cup spelled at distinct occurrences**: `cupSnake κ e₀ w z` with its three occurrences
of the word at `z` read at `z₁`, `z₂`, `z₃`. -/
def cupSnakeSpell (κ e w z₁ z₂ z₃ : ℕ) : SymPlGH.Record.Direct.Expr :=
  .comp (.tensor (.coupon κ e w) (.identity z₁)) (.tensor (.identity z₂) (.cap z₃))

/-- The target ends of a coupon are as many as the letters of its target word. -/
theorem length_tgtEnds_coupon (l s t : ℕ) : (tgtEnds ws (.coupon l s t)).length = (ws.word t).length := by
  simp [tgtEnds, tgtPos, posWord]

/-- The source ends of an identity are as many as the letters of its word. -/
theorem length_srcEnds_identity (w : ℕ) : (srcEnds ws (.identity w)).length = (ws.word w).length := by
  simp [srcEnds, srcPos, posWord]

/-- The source ends of a coupon are as many as the letters of its source word. -/
theorem length_srcEnds_coupon (l s t : ℕ) : (srcEnds ws (.coupon l s t)).length = (ws.word s).length := by
  simp [srcEnds, srcPos, posWord]

section Snake

variable {κ e w z₁ z₂ z₃ n : ℕ} (hnd : (cupSnakeSpell κ e w z₁ z₂ z₃).addresses.Nodup)
  (hw : (ws.word w).length = 2 * n) (h₁ : (ws.word z₁).length = n) (h₂ : (ws.word z₂).length = n)
  (h₃ : (ws.word z₃).length = n)

include hnd hw h₂ in
/-- **A letter of the new port reaches the first output of the current cup.** -/
theorem snake_tgt_link {m : ℕ} (hm : m < n) :
    EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((z₂, m), true) ((w, m), false) := by
  have hmid : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((w, m), true) ((z₂, m), false) := by
    refine endLinked_comp_mid' hnd (k := m) ?_ ?_
    · rw [tgtEnds_tensor_get_left (by rw [length_tgtEnds_coupon]; omega)]
      exact tgtEnds_coupon_get (by omega)
    · rw [srcEnds_tensor_get_left (by rw [length_srcEnds_identity]; omega)]
      exact srcEnds_identity_get (by omega)
  have hA2 : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((z₂, m), true) ((z₂, m), false) :=
    EndLinked.comp_right hnd (endLinked_flip ((z₂, m), true))
  have hA1 : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((w, m), true) ((w, m), false) :=
    EndLinked.comp_left (endLinked_flip ((w, m), true))
  exact hA2.trans' (hmid.symm'.trans' hA1)

include hnd hw h₁ h₂ h₃ in
/-- **A letter of the leg reaches the second output of the current cup** through the cap of the leg. -/
theorem snake_src_link {m : ℕ} (hm : m < n) :
    EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((z₁, m), false) ((w, 2 * n - 1 - m), false) := by
  have hlenI : (srcEnds ws (.identity z₂)).length = (ws.word z₂).length := length_srcEnds_identity z₂
  have hmid₁ : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((z₁, m), true) ((z₃, m), false) := by
    refine endLinked_comp_mid' hnd (k := 2 * n + m) ?_ ?_
    · rw [tgtEnds_tensor_get_right (by rw [length_tgtEnds_coupon]; omega), length_tgtEnds_coupon, hw,
        show 2 * n + m - 2 * n = m by omega]
      exact tgtEnds_identity_get (by omega)
    · rw [srcEnds_tensor_get_right (by rw [hlenI]; omega), hlenI, h₂, show 2 * n + m - n = n + m by omega,
        srcEnds_cap_get_snd (by omega) (by omega), h₃, show n + m - n = m by omega]
  have hmid₂ : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((w, 2 * n - 1 - m), true) ((z₃, m), true) := by
    refine endLinked_comp_mid' hnd (k := 2 * n - 1 - m) ?_ ?_
    · rw [tgtEnds_tensor_get_left (by rw [length_tgtEnds_coupon]; omega)]
      exact tgtEnds_coupon_get (by omega)
    · rw [srcEnds_tensor_get_right (by rw [hlenI]; omega), hlenI, h₂, show 2 * n - 1 - m - n = n - 1 - m by omega,
        srcEnds_cap_get_fst (by omega), h₃, show n - 1 - (n - 1 - m) = m by omega]
  have f₁ : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((z₁, m), false) ((z₁, m), true) :=
    EndLinked.comp_left (endLinked_flip ((z₁, m), false))
  have f₂ : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((z₃, m), false) ((z₃, m), true) :=
    EndLinked.comp_right hnd (endLinked_flip ((z₃, m), false))
  have f₃ : EndLinked ws listOne tsrc (cupSnakeSpell κ e w z₁ z₂ z₃) ((w, 2 * n - 1 - m), true)
      ((w, 2 * n - 1 - m), false) :=
    EndLinked.comp_left (endLinked_flip ((w, 2 * n - 1 - m), true))
  exact f₁.trans' (hmid₁.trans' (f₂.trans' (hmid₂.symm'.trans' f₃)))

end Snake

/-- The places of the target of the genuine cup of a word: the letters read forward, then their ends read dualized,
reversed. -/
theorem tgtEnds_cup_eq (l x y : ℕ) : tgtEnds ws (.cup y) =
    tgtEnds ws (.coupon l x y) ++ ((posWord ws y).map fun a => (a, false)).reverse := by
  simp [tgtEnds, tgtPos, List.map_append, List.map_reverse, List.map_map, Function.comp_def]

/-- A coupon with an empty source word has no source ends. -/
theorem srcEnds_coupon_nil {l s t : ℕ} (hs : (ws.word s).length = 0) : srcEnds ws (.coupon l s t) = [] := by
  simp [srcEnds, srcPos, posWord, hs]

/-! ## The owner with its last factor unglued -/

section Last

variable {vb J : SymPlGH.Record.Direct.Expr} {l x y κ e w z₁ z₂ z₃ n : ℕ}

/-- **The owner with its last factor unglued is anchored, on spellings** (Section 14): the strands of the owner with the
vacuum factor are its strands, those that ended inside the vacuum continuing through the dual leg of the cup to the
second output of the current cup, and the strands of the new port start at the first output of the current cup. -/
theorem anchoredOn_unglueLast
    (hnd : (Expr.comp (.tensor vb (.cup y)) (.tensor J (cupSnakeSpell κ e w z₁ z₂ z₃))).addresses.Nodup)
    (hT : (Expr.comp (.tensor vb (.cup y)) (.tensor J (cupSnakeSpell κ e w z₁ z₂ z₃))).TablesOnce ws listOne tsrc)
    (hC : TablesContinue ws listOne tsrc (.comp (.tensor vb (.cup y)) (.tensor J (cupSnakeSpell κ e w z₁ z₂ z₃))))
    (hnd₀ : (Expr.comp (.tensor vb (.coupon l x y)) J).addresses.Nodup)
    (hT₀ : (Expr.comp (.tensor vb (.coupon l x y)) J).TablesOnce ws listOne tsrc)
    (hTy₀ : (Expr.comp (.tensor vb (.coupon l x y)) J).Typed ws)
    (hC₀ : TablesContinue ws listOne tsrc (.comp (.tensor vb (.coupon l x y)) J))
    (hA₀ : AnchoredOn ws listOne tsrc rail tl (.comp (.tensor vb (.coupon l x y)) J))
    (hxr : x ∉ (Expr.comp (.tensor vb (.cup y)) (.tensor J (cupSnakeSpell κ e w z₁ z₂ z₃))).addresses)
    (hl : listOne l = false) (hκ : listOne κ = false) (hx : (ws.word x).length = 0) (he : (ws.word e).length = 0)
    (hw : (ws.word w).length = 2 * n) (h₁ : (ws.word z₁).length = n) (h₂ : (ws.word z₂).length = n)
    (h₃ : (ws.word z₃).length = n) (hy : (ws.word y).length = n) :
    AnchoredOn ws listOne tsrc rail tl (.comp (.tensor vb (.cup y)) (.tensor J (cupSnakeSpell κ e w z₁ z₂ z₃))) := by
  set S := cupSnakeSpell κ e w z₁ z₂ z₃ with hSdef
  set r := Expr.comp (.tensor vb (.cup y)) (.tensor J S) with hrdef
  set r₀ := Expr.comp (.tensor vb (.coupon l x y)) J with hr₀def
  -- the addresses
  have hndF : (Expr.tensor vb (.cup y)).addresses.Nodup := (List.nodup_append.mp hnd).1
  have hndG : (Expr.tensor J S).addresses.Nodup := (List.nodup_append.mp hnd).2.1
  have hndF₀ : (Expr.tensor vb (.coupon l x y)).addresses.Nodup := (List.nodup_append.mp hnd₀).1
  have hndS : S.addresses.Nodup := (List.nodup_append.mp hndG).2.1
  have hyvb : y ∉ vb.addresses := fun h => (List.nodup_append.mp hndF).2.2 y h y (by simp [addresses]) rfl
  have hSJ : ∀ a ∈ J.addresses, a ∉ S.addresses := fun a ha hb => (List.nodup_append.mp hndG).2.2 a ha a hb rfl
  -- the places of the middle words
  have hF : tgtEnds ws (.tensor vb (.cup y)) =
      tgtEnds ws (.tensor vb (.coupon l x y)) ++ ((posWord ws y).map fun a => (a, false)).reverse := by
    rw [tgtEnds_tensor, tgtEnds_tensor, tgtEnds_cup_eq l x y, List.append_assoc]
  have hG : srcEnds ws (.tensor J S) = srcEnds ws J ++ srcEnds ws S := rfl
  have hlen₀ : (tgtEnds ws (.tensor vb (.coupon l x y))).length = (srcEnds ws J).length := length_mid hTy₀
  -- the partners of the owner with the vacuum are partners of the unglued owner
  have hdualMem : ∀ a, a ∈ ((posWord ws y).map fun a => (a, false)).reverse → a.1.1 = y ∧ a.2 = false := by
    intro a ha
    simp only [List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨((mem_posWord ws).mp hb).1, rfl⟩
  have hnotTgtF : ∀ a, a.1 ∈ positions ws vb → a ∉ tgtEnds ws (.tensor vb (.coupon l x y)) →
      a ∉ tgtEnds ws (.tensor vb (.cup y)) := by
    intro a hav hat hm
    rw [hF] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hat hm
    · exact hyvb ((hdualMem a hm).1 ▸ addr_of_mem_positions ws hav)
  have transfer : ∀ a b, joinPartner ws listOne tsrc r₀ a = some b → joinPartner ws listOne tsrc r a = some b := by
    intro a b h
    have ha1 := (joinPartner_mem ws listOne tsrc r₀ h).1
    rcases positions_comp ha1 with haF | haJ
    · by_cases hat : a ∈ tgtEnds ws (.tensor vb (.coupon l x y))
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hat
        have hkJ : k < (srcEnds ws J).length := hlen₀ ▸ hk
        rw [joinPartner_comp_get hnd₀ hk hkJ, Option.some.injEq] at h
        subst h
        refine joinPartner_comp_get' hnd (k := k) ?_ ?_
        · rw [hF, List.getElem?_append_left hk]
          exact List.getElem?_eq_getElem hk
        · rw [hG, List.getElem?_append_left hkJ]
          exact List.getElem?_eq_getElem hkJ
      · rw [joinPartner_comp_of_left hnd₀ haF hat] at h
        rcases positions_tensor haF with havb | haV
        · rw [joinPartner_tensor_of_left hndF₀ havb] at h
          rw [joinPartner_comp_of_left hnd (positions_tensor_left ws havb) (hnotTgtF a havb hat),
            joinPartner_tensor_of_left hndF havb]
          exact h
        · rw [joinPartner_tensor_of_right hndF₀ haV, joinPartner_coupon_occ hl] at h
          exact absurd h (by simp)
    · by_cases has : a ∈ srcEnds ws J
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem has
        have hkF : k < (tgtEnds ws (.tensor vb (.coupon l x y))).length := hlen₀.symm ▸ hk
        have hb' := joinPartner_comp_get (listOne := listOne) (tsrc := tsrc) hnd₀ hkF hk
        rw [joinPartner_inv ws listOne tsrc r₀ hnd₀ hT₀ hb', Option.some.injEq] at h
        subst h
        refine joinPartner_inv ws listOne tsrc r hnd hT (joinPartner_comp_get' hnd (k := k) ?_ ?_)
        · rw [hF, List.getElem?_append_left hkF]
          exact List.getElem?_eq_getElem hkF
        · rw [hG, List.getElem?_append_left hk]
          exact List.getElem?_eq_getElem hk
      · rw [joinPartner_comp_of_right hnd₀ haJ has] at h
        have hasG : a ∉ srcEnds ws (.tensor J S) := by
          rw [hG]
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact has hm
          · exact hSJ _ (addr_of_mem_positions ws haJ) (addr_of_mem_positions ws (mem_positions_of_srcEnds ws hm))
        rw [joinPartner_comp_of_right hnd (positions_tensor_left ws haJ) hasG, joinPartner_tensor_of_left hndG haJ]
        exact h
  have lift : ∀ a b, EndLinked ws listOne tsrc r₀ a b → EndLinked ws listOne tsrc r a b := by
    intro a b hab
    refine hab.mono fun u c d hu => ?_
    cases u
    · exact transfer c d hu
    · exact hu
  -- the ends without a partner of the owner with the vacuum, off the vacuum, have none in the unglued owner
  have free : ∀ a, a.1 ∈ positions ws r₀ → joinPartner ws listOne tsrc r₀ a = none → ¬ (a.1.1 = y ∧ a.2 = false) →
      joinPartner ws listOne tsrc r a = none := by
    intro a ha hfree hnot
    rcases positions_comp ha with haF | haJ
    · have hat : a ∉ tgtEnds ws (.tensor vb (.coupon l x y)) := fun h =>
        not_free_of_tgt (listOne := listOne) (tsrc := tsrc) hnd₀ hTy₀ h hfree
      rw [joinPartner_comp_of_left hnd₀ haF hat] at hfree
      rcases positions_tensor haF with havb | haV
      · rw [joinPartner_tensor_of_left hndF₀ havb] at hfree
        rw [joinPartner_comp_of_left hnd (positions_tensor_left ws havb) (hnotTgtF a havb hat),
          joinPartner_tensor_of_left hndF havb]
        exact hfree
      · exfalso
        obtain ⟨c, hc, hac⟩ := List.mem_flatMap.mp haV
        obtain ⟨hca, hci⟩ := (mem_posWord ws).mp hac
        simp only [addresses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · omega
        · cases hb : a.2
          · exact hnot ⟨hca, hb⟩
          · exact hat (by rw [tgtEnds_tensor]; exact List.mem_append_right _ (mem_tgtEnds_coupon.mpr ⟨hca, hci, hb⟩))
    · have has : a ∉ srcEnds ws J := fun h =>
        not_free_of_src (listOne := listOne) (tsrc := tsrc) hnd₀ hT₀ hTy₀ h hfree
      rw [joinPartner_comp_of_right hnd₀ haJ has] at hfree
      have hasG : a ∉ srcEnds ws (.tensor J S) := by
        rw [hG]
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact has hm
        · exact hSJ _ (addr_of_mem_positions ws haJ) (addr_of_mem_positions ws (mem_positions_of_srcEnds ws hm))
      rw [joinPartner_comp_of_right hnd (positions_tensor_left ws haJ) hasG, joinPartner_tensor_of_left hndG haJ]
      exact hfree
  -- the second output of the current cup, a start of the unglued owner
  have hκr : (κ, e, w) ∈ recipeTriples r := by simp [hrdef, hSdef, cupSnakeSpell, recipeTriples]
  have startOut : ∀ j < 2 * n, joinPartner ws listOne tsrc r ((w, j), false) = none ∧
      AnchorEnd ws listOne tl r ((w, j), false) := by
    intro j hj
    have hocc : OccOut ws listOne r ((w, j), false) := ⟨(κ, e, w), hκr, hκ, rfl, by rw [hw]; exact hj, rfl⟩
    exact ⟨joinPartner_of_occOut hnd hocc, Or.inl hocc⟩
  -- the dual leg of the cup reaches the second output of the current cup
  have dualLink : ∀ i < n, EndLinked ws listOne tsrc r ((y, i), false) ((w, n + i), false) := by
    intro i hi
    have hmid : EndLinked ws listOne tsrc r ((y, i), false) ((z₁, n - 1 - i), false) := by
      refine endLinked_comp_mid' hnd (k := (tgtEnds ws (.tensor vb (.coupon l x y))).length + (n - 1 - i)) ?_ ?_
      · rw [hF, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_reverse (by
          simp [posWord]; omega)]
        simp [posWord, hy, show n - 1 - (n - 1 - i) = i by omega, hi]
      · rw [hG, List.getElem?_append_right (by omega), hlen₀, Nat.add_sub_cancel_left]
        simp only [hSdef, cupSnakeSpell, srcEnds_comp]
        rw [srcEnds_tensor_get_right (by rw [length_srcEnds_coupon]; omega), length_srcEnds_coupon, he,
          Nat.sub_zero]
        exact srcEnds_identity_get (by omega)
    have hsnake := snake_src_link (listOne := listOne) (tsrc := tsrc) hndS hw h₁ h₂ h₃ (m := n - 1 - i) (by omega)
    rw [show 2 * n - 1 - (n - 1 - i) = n + i by omega] at hsnake
    exact hmid.trans' ((hsnake.tensor_right hndG).comp_right hnd)
  -- positions of the owner with the vacuum avoid the leg through the current cup
  have hwr₀ : ∀ a : (ℕ × ℕ) × Bool, a.1 ∈ positions ws r₀ → a.1.1 ≠ w := by
    intro a ha hw'
    have hwS : w ∈ S.addresses := by simp [hSdef, cupSnakeSpell, addresses]
    have haddr := addr_of_mem_positions ws ha
    rw [hw'] at haddr
    simp only [hr₀def, addresses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at haddr
    rcases haddr with (h | rfl | rfl) | h
    · exact (List.nodup_append.mp hnd).2.2 w (List.mem_append_left _ h) w
        (List.mem_append_right _ hwS) rfl
    · exact hxr (by simp [hrdef, addresses, hwS])
    · exact (List.nodup_append.mp hnd).2.2 w (List.mem_append_right _ (by simp [addresses]))
        w (List.mem_append_right _ hwS) rfl
    · exact hSJ w h hwS
  -- the coupons of the owner with the vacuum: those of the unglued owner and the vacuum
  have hcases : ∀ c ∈ recipeTriples r₀, c ∈ recipeTriples r ∨ c = (l, x, y) := by
    intro c hc
    simp only [hr₀def, recipeTriples, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact Or.inl (by simp [hrdef, recipeTriples, hc])
    · exact Or.inr hc
    · exact Or.inl (by simp [hrdef, recipeTriples, hc])
  refine anchoredOn_of_other hnd hT hC fun e' he' hoff => ?_
  -- a needy end of the owner with the vacuum
  have caseR₀ : (OccIn ws listOne r₀ e' ∨ e' ∈ tgtEnds ws r₀) → ∃ x', joinPartner ws listOne tsrc r x' = none ∧
      EndLinked ws listOne tsrc r e' x' ∧ x' ≠ e' ∧ (AnchorEnd ws listOne tl r x' ∨ x' ∈ srcEnds ws r ∨
        (e' ∈ tgtEnds ws r ∧ x' ∈ tgtEnds ws r)) := by
    intro hne₀
    have hoff₀ : OffRails ws listOne tsrc rail r₀ e' := fun e'' hl => hoff e'' (lift _ _ hl)
    obtain ⟨b, hb, hbl, hbe, hba⟩ := AnchoredOn.other hA₀ hnd₀ hT₀ hC₀ hne₀ hoff₀
    have hpe := positions_of_needy hne₀
    have hpb := mem_positions_of_endLinked hbl hpe
    by_cases hdual : b.1.1 = y ∧ b.2 = false
    · -- inside the vacuum: on through the dual leg to the second output of the current cup
      obtain ⟨⟨a, i⟩, c⟩ := b
      simp only at hdual
      obtain ⟨rfl, rfl⟩ := hdual
      have hi : i < n := by
        obtain ⟨d, -, hdi⟩ := List.mem_flatMap.mp hpb
        obtain ⟨hda, hdi'⟩ := (mem_posWord ws).mp hdi
        simp only at hda hdi'
        rw [← hy, hda]
        exact hdi'
      obtain ⟨hfr, hanc⟩ := startOut (n + i) (by omega)
      refine ⟨((w, n + i), false), hfr, (lift _ _ hbl).trans' (dualLink i hi), fun h => ?_, Or.inl hanc⟩
      exact hwr₀ e' hpe (by rw [← h])
    · refine ⟨b, free b hpb hb hdual, lift _ _ hbl, hbe, ?_⟩
      rcases hba with (⟨c, hc, h1⟩ | ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩) | hbs | ⟨het, hbt⟩
      · rcases hcases c hc with hc' | rfl
        · exact Or.inl (Or.inl ⟨c, hc', h1⟩)
        · exact absurd ⟨h1.2.1, h1.2.2.2⟩ hdual
      · rcases hcases c hc with hc' | rfl
        · exact Or.inl (Or.inr (Or.inl ⟨c, hc', h1⟩))
        · exact absurd ⟨h1.2.1, h1.2.2.2.2⟩ hdual
      · rcases hcases c hc with hc' | rfl
        · exact Or.inl (Or.inr (Or.inr ⟨c, hc', h1⟩))
        · exfalso
          have := h1.2.2.1
          simp only at this
          omega
      · refine Or.inr (Or.inl ?_)
        have hbvb : b ∈ srcEnds ws vb := by
          rw [hr₀def, srcEnds_comp, srcEnds_tensor, srcEnds_coupon_nil hx, List.append_nil] at hbs
          exact hbs
        rw [hrdef, srcEnds_comp, srcEnds_tensor]
        exact List.mem_append_left _ hbvb
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hrdef, tgtEnds_comp, tgtEnds_tensor]
          exact List.mem_append_left _ het
        · rw [hrdef, tgtEnds_comp, tgtEnds_tensor]
          exact List.mem_append_left _ hbt
  rcases he' with he' | he'
  · -- an occurrence of an input letter: not the current cup, which reads the empty word
    obtain ⟨c, hc, hc1, hc2, hc3, hc4⟩ := he'
    have hc' : c ∈ recipeTriples r₀ ∨ c = (κ, e, w) := by
      simp only [hrdef, hSdef, cupSnakeSpell, recipeTriples, List.mem_append, List.mem_singleton,
        List.append_nil] at hc
      rcases hc with hc | hc | hc
      · exact Or.inl (by simp [hr₀def, recipeTriples, hc])
      · exact Or.inl (by simp [hr₀def, recipeTriples, hc])
      · exact Or.inr hc
    rcases hc' with hc' | rfl
    · exact caseR₀ (Or.inl ⟨c, hc', hc1, hc2, hc3, hc4⟩)
    · exfalso
      simp only at hc3
      omega
  · rw [hrdef, tgtEnds_comp, tgtEnds_tensor] at he'
    rcases List.mem_append.mp he' with hJ | hS
    · exact caseR₀ (Or.inr hJ)
    · -- a letter of the new port: it starts at the first output of the current cup
      have hS' : e' ∈ tgtEnds ws (.identity z₂) := by
        simpa [hSdef, cupSnakeSpell, tgtEnds_comp, tgtEnds_tensor, tgtEnds_cap] using hS
      obtain ⟨h1, h2', h3⟩ := mem_tgtEnds_identity.mp hS'
      obtain ⟨⟨a, m⟩, b⟩ := e'
      simp only at h1 h2' h3
      subst h1 h3
      have hm : m < n := by rw [← h₂]; exact h2'
      obtain ⟨hfr, hanc⟩ := startOut m (by omega)
      refine ⟨((w, m), false), hfr, ((snake_tgt_link hndS hw h₂ hm).tensor_right hndG).comp_right hnd, ?_,
        Or.inl hanc⟩
      intro h
      simp only [Prod.mk.injEq] at h
      exact Bool.false_ne_true h.2

end Last

/-- The words of a spelling of the leg through the current cup. -/
theorem wordsRel_cupSnake {κ e₀ w z : ℕ} {S' : SymPlGH.Record.Direct.Expr} {ws' : WordProgram}
    (h : WordsRel ws ws' (cupSnake κ e₀ w z) S') :
    ∃ e' w' z₁ z₂ z₃, S' = cupSnakeSpell κ e' w' z₁ z₂ z₃ ∧ ws'.word e' = ws.word e₀ ∧ ws'.word w' = ws.word w ∧
      ws'.word z₁ = ws.word z ∧ ws'.word z₂ = ws.word z ∧ ws'.word z₃ = ws.word z := by
  obtain ⟨A, B, rfl, hA, hB⟩ := wordsRel_comp h
  obtain ⟨c, i₁, rfl, hc, hi₁⟩ := wordsRel_tensor hA
  obtain ⟨i₂, k, rfl, hi₂, hk⟩ := wordsRel_tensor hB
  obtain ⟨e', w', rfl, he', hw'⟩ := wordsRel_coupon hc
  obtain ⟨z₁, rfl, h₁⟩ := wordsRel_identity hi₁
  obtain ⟨z₂, rfl, h₂⟩ := wordsRel_identity hi₂
  obtain ⟨z₃, rfl, h₃⟩ := wordsRel_cap hk
  exact ⟨e', w', z₁, z₂, z₃, rfl, he', hw', h₁, h₂, h₃⟩

/-- **The owner with its last factor unglued is anchored** (Section 14): the factor a vacuum, an occurrence
reading the empty word, the current cup an old coupon reading the empty word, its target the dual word followed by its
dual. -/
theorem anchoredRecipe_unglueLast {κ e₀ w : ℕ} {vb J : SymPlGH.Record.Direct.Expr} {l x y z : ℕ}
    (hold : AnchoredRecipe ws listOne tsrc rail tl (.comp (.tensor vb (.coupon l x y)) J))
    (hl : listOne l = false) (hκ : listOne κ = false) (hx : ws.word x = []) (he₀ : ws.word e₀ = [])
    (hw : (ws.word w).length = 2 * (ws.word z).length) (hzy : (ws.word z).length = (ws.word y).length) :
    AnchoredRecipe ws listOne tsrc rail tl (unglueLast κ e₀ w vb J y z) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨F', G', rfl, hF', hG'⟩ := wordsRel_comp hr
  obtain ⟨vb', c', rfl, hvb, hc'⟩ := wordsRel_tensor hF'
  obtain ⟨y', rfl, hy'⟩ := wordsRel_cup hc'
  obtain ⟨J', S', rfl, hJ, hS⟩ := wordsRel_tensor hG'
  obtain ⟨e', w', z₁, z₂, z₃, rfl, he', hw', h₁, h₂, h₃⟩ := wordsRel_cupSnake hS
  obtain ⟨x', hxr, hxw⟩ := exists_fresh ws'
    (Expr.comp (.tensor vb' (.cup y')) (.tensor J' (cupSnakeSpell κ e' w' z₁ z₂ z₃))).addresses
  -- the spelling of the owner with the vacuum
  have hrel : WordsRel ws ws' (.comp (.tensor vb (.coupon l x y)) J) (.comp (.tensor vb' (.coupon l x' y')) J') :=
    ⟨⟨hvb, rfl, by rw [hxw, hx], hy'⟩, hJ⟩
  have hnd₀ : (Expr.comp (.tensor vb' (.coupon l x' y')) J').addresses.Nodup := by
    have hsub : (vb'.addresses ++ [y'] ++ J'.addresses).Sublist
        (Expr.comp (.tensor vb' (.cup y')) (.tensor J' (cupSnakeSpell κ e' w' z₁ z₂ z₃))).addresses := by
      simp only [addresses]
      exact (List.sublist_append_left _ _).append_left _
    have hL := hsub.nodup hnd
    have hxL : x' ∉ vb'.addresses ++ [y'] ++ J'.addresses := fun h => hxr (hsub.subset h)
    have : (Expr.comp (.tensor vb' (.coupon l x' y')) J').addresses =
        vb'.addresses ++ x' :: ([y'] ++ J'.addresses) := by
      simp [addresses]
    rw [this, List.nodup_middle, List.nodup_cons]
    exact ⟨by simpa using hxL, by simpa using hL⟩
  have hT₀ : (Expr.comp (.tensor vb' (.coupon l x' y')) J').TablesOnce ws' listOne tsrc :=
    ⟨⟨hT.1.1, fun h => absurd h (by simp [hl])⟩, hT.2.1⟩
  have hC₀ : TablesContinue ws' listOne tsrc (.comp (.tensor vb' (.coupon l x' y')) J') :=
    ⟨⟨hC.1.1, fun h => absurd h (by simp [hl])⟩, hC.2.1⟩
  have hTy₀ : (Expr.comp (.tensor vb' (.coupon l x' y')) J').Typed ws' := by
    refine ⟨⟨hTy.1.1, trivial⟩, hTy.2.1.1, ?_⟩
    have h := hTy.2.2
    simp only [Expr.tgt, Expr.src, cupSnakeSpell, he', he₀, List.nil_append] at h ⊢
    have hlen : (WordNode.dualWord (ws'.word y')).length = (ws'.word z₁).length := by
      simp [WordNode.dualWord, h₁, hy', hzy]
    rw [← List.append_assoc] at h
    exact (List.append_inj' h hlen).1
  have hA₀ := hold ws' _ hrel hnd₀ hT₀ hTy₀ hC₀
  exact anchoredOn_unglueLast hnd hT hC hnd₀ hT₀ hTy₀ hC₀ hA₀ hxr hl hκ (by rw [hxw]; rfl) (by rw [he', he₀]; rfl)
    (by rw [hw', hw]) (by rw [h₁]) (by rw [h₂]) (by rw [h₃]) (by rw [hy', ← hzy])

end Expr

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.CircleCutsRename

/-!
# The number of circle cuts of a state, owner by owner

Lemmas 14.23 and 14.34 (every circle inside an owner has one cut) and Lemma 14.23
(the word program is persistent).

The cuts of the respelled state are those of the respelled owners, and a respelled owner reads its own copies of its
words. The respelling of a recipe from a later occurrence is the respelling from the first one with its addresses moved
(`Expr.respellFrom_add`), and the respelling over a longer program is the respelling over the program with its
addresses scaled (`Expr.respellFrom_scale`); both are renamings that keep the words. So the number of cuts of an owner
respelled anywhere is a number of the recipe and its words (`Expr.cutCount`,
`Expr.length_circleCutsOf_respellFrom`), unchanged when words are appended (`Expr.cutCount_append`), and the number of
cuts of the respelled state is the sum of the numbers of its owners (`length_circleCuts_respellState`). A recipe whose
caps read rail letters only has no cut (`Expr.cutCount_eq_zero_of_railCaps`), a grouping junction in particular
(`cutCount_junctionRecipe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

/-- **The respelling from the occurrence `k + j`** is the respelling from `j` with its addresses moved by `k` copies. -/
theorem respellFrom_add (N : ℕ) : ∀ (r : SymPlGH.Record.Direct.Expr) (k j : ℕ),
    (respellFrom N (k + j) r).2 = (respellFrom N j r).2.renameWords (· + k * N)
  | .coupon l s t, k, j => by
      simp only [respellFrom, renameWords, coupon.injEq, true_and]
      constructor <;> ring
  | .identity w, k, j => by
      simp only [respellFrom, renameWords, identity.injEq]
      ring
  | .cup w, k, j => by
      simp only [respellFrom, renameWords, cup.injEq]
      ring
  | .cap w, k, j => by
      simp only [respellFrom, renameWords, cap.injEq]
      ring
  | .comp f h, k, j => by
      simp only [respellFrom, renameWords]
      rw [respellFrom_fst, respellFrom_fst, respellFrom_add N f k j,
        show k + j + f.addresses.length = k + (j + f.addresses.length) by omega, respellFrom_add N h k]
  | .tensor f h, k, j => by
      simp only [respellFrom, renameWords]
      rw [respellFrom_fst, respellFrom_fst, respellFrom_add N f k j,
        show k + j + f.addresses.length = k + (j + f.addresses.length) by omega, respellFrom_add N h k]

/-- Rescaling the block index from `N` to `N'` keeps the offset `a < N`. -/
theorem scale_copy {N N' i a : ℕ} (ha : a < N) : ((i + 1) * N + a) / N * N' + ((i + 1) * N + a) % N =
    (i + 1) * N' + a := by
  have hN : 0 < N := by omega
  rw [show (i + 1) * N + a = N * (i + 1) + a by ring, Nat.mul_add_div hN, Nat.div_eq_of_lt ha, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

/-- **The respelling over a longer program** is the respelling over the program with its copies scaled. -/
theorem respellFrom_scale {N N' : ℕ} : ∀ (r : SymPlGH.Record.Direct.Expr) (j : ℕ), r.Within N →
    (respellFrom N' j r).2 = (respellFrom N j r).2.renameWords fun b => b / N * N' + b % N
  | .coupon l s t, j, h => by
      simp only [respellFrom, renameWords, coupon.injEq, true_and]
      exact ⟨(scale_copy h.1).symm, by rw [show j + 2 = (j + 1) + 1 by omega, scale_copy h.2]⟩
  | .identity w, j, h => by
      simp only [respellFrom, renameWords, identity.injEq]
      exact (scale_copy h).symm
  | .cup w, j, h => by
      simp only [respellFrom, renameWords, cup.injEq]
      exact (scale_copy h).symm
  | .cap w, j, h => by
      simp only [respellFrom, renameWords, cap.injEq]
      exact (scale_copy h).symm
  | .comp f g, j, h => by
      simp only [respellFrom, renameWords]
      rw [respellFrom_fst, respellFrom_fst, respellFrom_scale f j h.1, respellFrom_scale g _ h.2]
  | .tensor f g, j, h => by
      simp only [respellFrom, renameWords]
      rw [respellFrom_fst, respellFrom_fst, respellFrom_scale f j h.1, respellFrom_scale g _ h.2]

/-- **An address of a respelled recipe is the copy of an address of the recipe**, at the place of its occurrence. -/
theorem mem_addresses_respellFrom {N k : ℕ} {r : SymPlGH.Record.Direct.Expr} {b : ℕ}
    (hb : b ∈ (respellFrom N k r).2.addresses) :
    ∃ i, ∃ hi : i < r.addresses.length, b = (k + i + 1) * N + r.addresses[i] := by
  rw [addresses_respellFrom] at hb
  obtain ⟨i, hi, e⟩ := List.mem_mapIdx.mp hb
  exact ⟨i, hi, e.symm⟩

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The number of circle cuts of a recipe** (Lemma 14.34): the cuts of the recipe respelled from its first occurrence,
every occurrence reading its own copy of its word. -/
def cutCount (r : SymPlGH.Record.Direct.Expr) : ℕ :=
  (circleCutsOf (respellWords ws r.addresses.length) listOne tsrc rail (respellFrom ws.length 0 r).2).length

/-- **A recipe respelled from any occurrence has as many circle cuts as its number.** -/
theorem length_circleCutsOf_respellFrom {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length) {k M : ℕ}
    (hk : k + r.addresses.length ≤ M) :
    (circleCutsOf (respellWords ws M) listOne tsrc rail (respellFrom ws.length k r).2).length =
      cutCount ws listOne tsrc rail r := by
  unfold cutCount
  rw [show k = k + 0 from rfl, respellFrom_add ws.length r k 0]
  refine length_circleCutsOf_renameWords listOne tsrc rail (fun b hb => ?_) (fun a _ b _ e => by omega)
  obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
  have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
  rw [show (0 + i + 1) * ws.length + r.addresses[i] + k * ws.length = (k + i + 1) * ws.length + r.addresses[i] by
      ring, (copyRel_respellWords ws M (k + i) (by omega) r.addresses[i] ha).word, show 0 + i + 1 = i + 1 by omega,
    (copyRel_respellWords ws r.addresses.length i hi r.addresses[i] ha).word]

/-- **Appending words keeps the number of circle cuts of a recipe reading words of the program.** -/
theorem cutCount_append {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length) (more : WordProgram) :
    cutCount (ws ++ more) listOne tsrc rail r = cutCount ws listOne tsrc rail r := by
  unfold cutCount
  rw [List.length_append, respellFrom_scale r 0 hw]
  refine length_circleCutsOf_renameWords listOne tsrc rail (fun b hb => ?_) (fun b hb b' hb' e => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
    have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
    have hlt : r.addresses[i] < (ws ++ more).length := by rw [List.length_append]; omega
    have h₁ := (copyRel_respellWords (ws ++ more) r.addresses.length i hi r.addresses[i] hlt).word
    rw [List.length_append] at h₁
    rw [show 0 + i + 1 = i + 1 by omega, scale_copy ha, h₁, WordProgram.word_append _ _ ha,
      (copyRel_respellWords ws r.addresses.length i hi r.addresses[i] ha).word]
  · obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
    obtain ⟨i', hi', rfl⟩ := mem_addresses_respellFrom hb'
    have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
    have ha' : r.addresses[i'] < ws.length := addresses_lt r hw _ (List.getElem_mem hi')
    rw [show 0 + i + 1 = i + 1 by omega, show 0 + i' + 1 = i' + 1 by omega, scale_copy ha, scale_copy ha'] at e
    rw [show 0 + i + 1 = i + 1 by omega, show 0 + i' + 1 = i' + 1 by omega]
    have hN : r.addresses[i] < ws.length + more.length := by omega
    have hN' : r.addresses[i'] < ws.length + more.length := by omega
    have em : r.addresses[i] = r.addresses[i'] := by
      have h₂ : ((i + 1) * (ws.length + more.length) + r.addresses[i]) % (ws.length + more.length) =
          ((i' + 1) * (ws.length + more.length) + r.addresses[i']) % (ws.length + more.length) := by rw [e]
      rwa [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hN'] at h₂
    rw [em] at e ⊢
    have h₃ : (i + 1) * (ws.length + more.length) = (i' + 1) * (ws.length + more.length) := by omega
    have hpos : 0 < ws.length + more.length := by omega
    have h₄ := Nat.eq_of_mul_eq_mul_right hpos h₃
    rw [show i = i' by omega]

/-- **Respelled recipes read copies of the words of the recipe at their caps.** -/
theorem RespellRel.capAddrs {ws ws' : WordProgram} : ∀ {r r' : SymPlGH.Record.Direct.Expr},
    RespellRel ws ws' r r' → ∀ b ∈ Expr.capAddrs r', ∃ a ∈ Expr.capAddrs r, ws'.word b = ws.word a
  | .coupon _ _ _, .coupon _ _ _, _, _, hb => by simp [Expr.capAddrs] at hb
  | .identity _, .identity _, _, _, hb => by simp [Expr.capAddrs] at hb
  | .cup _, .cup _, _, _, hb => by simp [Expr.capAddrs] at hb
  | .cap w, .cap w', h, b, hb => by
      rw [List.mem_singleton.mp hb]
      exact ⟨w, List.mem_singleton_self w, h.word⟩
  | .comp f g, .comp f' g', h, b, hb => by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨a, ha, e⟩ := RespellRel.capAddrs h.1 b hb
        exact ⟨a, List.mem_append_left _ ha, e⟩
      · obtain ⟨a, ha, e⟩ := RespellRel.capAddrs h.2 b hb
        exact ⟨a, List.mem_append_right _ ha, e⟩
  | .tensor f g, .tensor f' g', h, b, hb => by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨a, ha, e⟩ := RespellRel.capAddrs h.1 b hb
        exact ⟨a, List.mem_append_left _ ha, e⟩
      · obtain ⟨a, ha, e⟩ := RespellRel.capAddrs h.2 b hb
        exact ⟨a, List.mem_append_right _ ha, e⟩
  | .coupon _ _ _, .identity _, h, _, _ => h.elim
  | .coupon _ _ _, .cup _, h, _, _ => h.elim
  | .coupon _ _ _, .cap _, h, _, _ => h.elim
  | .coupon _ _ _, .comp _ _, h, _, _ => h.elim
  | .coupon _ _ _, .tensor _ _, h, _, _ => h.elim
  | .identity _, .coupon _ _ _, h, _, _ => h.elim
  | .identity _, .cup _, h, _, _ => h.elim
  | .identity _, .cap _, h, _, _ => h.elim
  | .identity _, .comp _ _, h, _, _ => h.elim
  | .identity _, .tensor _ _, h, _, _ => h.elim
  | .cup _, .coupon _ _ _, h, _, _ => h.elim
  | .cup _, .identity _, h, _, _ => h.elim
  | .cup _, .cap _, h, _, _ => h.elim
  | .cup _, .comp _ _, h, _, _ => h.elim
  | .cup _, .tensor _ _, h, _, _ => h.elim
  | .cap _, .coupon _ _ _, h, _, _ => h.elim
  | .cap _, .identity _, h, _, _ => h.elim
  | .cap _, .cup _, h, _, _ => h.elim
  | .cap _, .comp _ _, h, _, _ => h.elim
  | .cap _, .tensor _ _, h, _, _ => h.elim
  | .comp _ _, .coupon _ _ _, h, _, _ => h.elim
  | .comp _ _, .identity _, h, _, _ => h.elim
  | .comp _ _, .cup _, h, _, _ => h.elim
  | .comp _ _, .cap _, h, _, _ => h.elim
  | .comp _ _, .tensor _ _, h, _, _ => h.elim
  | .tensor _ _, .coupon _ _ _, h, _, _ => h.elim
  | .tensor _ _, .identity _, h, _, _ => h.elim
  | .tensor _ _, .cup _, h, _, _ => h.elim
  | .tensor _ _, .cap _, h, _, _ => h.elim
  | .tensor _ _, .comp _ _, h, _, _ => h.elim

/-- **A recipe whose caps read rail letters only has no circle cut** (Lemmas 14.22 and 14.36: no
reader reads a rail letter). -/
theorem cutCount_eq_zero_of_railCaps {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length)
    (hrail : ∀ a ∈ Expr.capAddrs r, ∀ x ∈ ws.word a, rail x = true) : cutCount ws listOne tsrc rail r = 0 := by
  have hR := respellRel_respellFrom ws r.addresses.length r 0 hw (by omega)
  unfold cutCount
  rw [List.length_eq_zero_iff]
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨hc, hlt, hr⟩ := (mem_capLetters _ rail).mp ((mem_circleCutsOf _ listOne tsrc rail).mp hx).1
  obtain ⟨a, ha, e⟩ := RespellRel.capAddrs hR x.1 hc
  have hmem : letterOf (respellWords ws r.addresses.length) x ∈ ws.word a := by
    rw [← e]
    unfold letterOf
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  rw [hrail a ha _ hmem] at hr
  exact Bool.noConfusion hr

/-- Respelling a recipe without caps gives a recipe without caps. -/
theorem capAddrs_respellFrom_nil (N : ℕ) : ∀ (r : SymPlGH.Record.Direct.Expr) (k : ℕ), Expr.capAddrs r = [] →
    Expr.capAddrs (respellFrom N k r).2 = []
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, h => by simp [Expr.capAddrs] at h
  | .comp f g, k, h => by
      obtain ⟨hf, hg⟩ := List.append_eq_nil_iff.mp h
      simp only [respellFrom, Expr.capAddrs, capAddrs_respellFrom_nil N f k hf, capAddrs_respellFrom_nil N g _ hg,
        List.append_nil]
  | .tensor f g, k, h => by
      obtain ⟨hf, hg⟩ := List.append_eq_nil_iff.mp h
      simp only [respellFrom, Expr.capAddrs, capAddrs_respellFrom_nil N f k hf, capAddrs_respellFrom_nil N g _ hg,
        List.append_nil]

/-- **A recipe without caps has no circle cut.** -/
theorem cutCount_eq_zero_of_capAddrs_nil {r : SymPlGH.Record.Direct.Expr} (h : Expr.capAddrs r = []) :
    cutCount ws listOne tsrc rail r = 0 := by
  unfold cutCount
  rw [List.length_eq_zero_iff]
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨hc, -, -⟩ := (mem_capLetters _ rail).mp ((mem_circleCutsOf _ listOne tsrc rail).mp hx).1
  rw [capAddrs_respellFrom_nil ws.length r 0 h] at hc
  exact List.not_mem_nil hc

end Expr

/-! ## The nodes and the state -/

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The number of circle cuts of a node**: that of its recipe; none at a coupon. -/
def nodeCutCount (ws : WordProgram) (v : MacroVertex) : ℕ :=
  match v.1 with
  | .inl _ => 0
  | .inr r => Expr.cutCount ws listOne tsrc rail r

/-- **The number of circle cuts of a list of nodes.** -/
def nodeCutSum (ws : WordProgram) (vs : List MacroVertex) : ℕ := (vs.map (nodeCutCount listOne tsrc rail ws)).sum

/-- The respelled nodes have the cuts of the nodes, owner by owner. -/
theorem length_flatMap_respellNodes (ws : WordProgram) (M : ℕ) : ∀ (k : ℕ) (vs : List MacroVertex),
    (∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) → k + (ownerAddresses vs).length ≤ M →
    ((respellNodes ws.length k vs).2.flatMap (nodeCircleCuts listOne tsrc rail (respellWords ws M))).length =
      nodeCutSum listOne tsrc rail ws vs
  | k, [], _, _ => by simp [respellNodes, nodeCutSum]
  | k, v :: vs, hw, hk => by
      have hw' : ∀ u ∈ vs, ∀ recipe, u.1 = .inr recipe → recipe.Within ws.length :=
        fun u hu => hw u (List.mem_cons_of_mem _ hu)
      rcases hv : v.1 with l | recipe
      · simp only [ownerAddresses, List.flatMap_cons, hv, List.nil_append] at hk
        simp only [respellNodes, hv, List.flatMap_cons, List.length_append, nodeCutSum, List.map_cons,
          List.sum_cons, nodeCutCount]
        rw [length_flatMap_respellNodes ws M k vs hw' hk]
        simp [nodeCircleCuts, hv, nodeCutSum]
      · simp only [ownerAddresses, List.flatMap_cons, hv, List.length_append] at hk
        have hwv := hw v List.mem_cons_self recipe hv
        simp only [respellNodes, hv, List.flatMap_cons, List.length_append, nodeCutSum, List.map_cons,
          List.sum_cons, nodeCutCount]
        rw [length_flatMap_respellNodes ws M _ vs hw' (by rw [Expr.respellFrom_fst]; unfold ownerAddresses; omega)]
        simp only [nodeCircleCuts]
        rw [Expr.length_circleCutsOf_respellFrom ws listOne tsrc rail hwv (by omega)]
        rfl

/-- **The number of circle cuts of the respelled state is the sum of the numbers of its owners**
(Lemma 14.34), when the owner recipes read words of the program. -/
theorem length_circleCuts_respellState {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    (circleCuts listOne tsrc rail (respellState p)).length = nodeCutSum listOne tsrc rail p.1.1 p.1.2.2 :=
  length_flatMap_respellNodes listOne tsrc rail p.1.1 _ 0 p.1.2.2 hwf (by rw [respellNodes_fst])

/-- The number of circle cuts of a node renamed is that of the node. -/
@[simp] theorem nodeCutCount_renameNode (ws : WordProgram) (σ : ℕ → ℕ) (v : MacroVertex) :
    nodeCutCount listOne tsrc rail ws (renameNode σ v) = nodeCutCount listOne tsrc rail ws v := rfl

/-- **Appending words keeps the number of circle cuts of a node reading words of the program.** -/
theorem nodeCutCount_append {ws : WordProgram} (more : WordProgram) {v : MacroVertex}
    (hv : ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    nodeCutCount listOne tsrc rail (ws ++ more) v = nodeCutCount listOne tsrc rail ws v := by
  unfold nodeCutCount
  rcases h : v.1 with l | recipe
  · rfl
  · exact Expr.cutCount_append ws listOne tsrc rail (hv recipe h) more

/-- The node cut sum does not change when words are appended after the words used by the nodes. -/
theorem nodeCutSum_append {ws : WordProgram} (more : WordProgram) {vs : List MacroVertex}
    (hv : ∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    nodeCutSum listOne tsrc rail (ws ++ more) vs = nodeCutSum listOne tsrc rail ws vs := by
  unfold nodeCutSum
  congr 1
  exact List.map_congr_left fun v h => nodeCutCount_append listOne tsrc rail more (hv v h)

/-- The node cut sum of no nodes is zero. -/
@[simp] theorem nodeCutSum_nil (ws : WordProgram) : nodeCutSum listOne tsrc rail ws [] = 0 := rfl

/-- The node cut sum of a list headed by `v` adds the cut count of `v`. -/
@[simp] theorem nodeCutSum_cons (ws : WordProgram) (v : MacroVertex) (vs : List MacroVertex) :
    nodeCutSum listOne tsrc rail ws (v :: vs) =
      nodeCutCount listOne tsrc rail ws v + nodeCutSum listOne tsrc rail ws vs := by
  simp [nodeCutSum]

/-- The node cut sum of one node is its cut count. -/
theorem nodeCutSum_singleton (ws : WordProgram) (v : MacroVertex) :
    nodeCutSum listOne tsrc rail ws [v] = nodeCutCount listOne tsrc rail ws v := by
  simp [nodeCutSum]

/-- The node cut sum is additive on concatenations. -/
theorem nodeCutSum_append_nodes (ws : WordProgram) (vs vs' : List MacroVertex) :
    nodeCutSum listOne tsrc rail ws (vs ++ vs') =
      nodeCutSum listOne tsrc rail ws vs + nodeCutSum listOne tsrc rail ws vs' := by
  simp [nodeCutSum]

/-- The node cut sum is invariant under permutations. -/
theorem nodeCutSum_perm (ws : WordProgram) {vs vs' : List MacroVertex} (h : vs.Perm vs') :
    nodeCutSum listOne tsrc rail ws vs = nodeCutSum listOne tsrc rail ws vs' :=
  (h.map _).sum_eq

/-- The node cut sum is invariant under renaming the nodes. -/
theorem nodeCutSum_renameNode (ws : WordProgram) (σ : ℕ → ℕ) (vs : List MacroVertex) :
    nodeCutSum listOne tsrc rail ws (vs.map (renameNode σ)) = nodeCutSum listOne tsrc rail ws vs := by
  simp only [nodeCutSum, List.map_map]
  rfl

/-- **The number of circle cuts of a list of nodes without cuts at its coupons**: the nodes of a list kept by a filter
that keeps every owner have its number of circle cuts. -/
theorem nodeCutSum_filter (ws : WordProgram) (p : MacroVertex → Bool)
    (hp : ∀ v : MacroVertex, ∀ recipe, v.1 = .inr recipe → p v = true) (vs : List MacroVertex) :
    nodeCutSum listOne tsrc rail ws (vs.filter p) = nodeCutSum listOne tsrc rail ws vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      by_cases hv : p v = true
      · rw [List.filter_cons_of_pos hv]
        simp only [nodeCutSum, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
      · rw [List.filter_cons_of_neg hv]
        simp only [nodeCutSum, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        rcases h : v.1 with l | recipe
        · simp [nodeCutCount, h]
        · exact absurd (hp v recipe h) hv

/-- **A grouping junction has no circle cut**: it has no cap. -/
theorem cutCount_junctionRecipe (ws : WordProgram) (e₀ w : ℕ) :
    Expr.cutCount ws listOne tsrc rail (junctionRecipe e₀ w) = 0 :=
  Expr.cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail rfl

end SymPlGH.Record.Direct

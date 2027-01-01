module

public import SymPlGH.Decision.Compile.Bal.Univ.SentOne

/-!
# The sentence of a spanning prefix decides it

Lemma 43.1, computing the list: each initial segment is tested for whether it spans all compatible families,
simultaneously for `1 ≤ a ≤ k` tuples and every sequence of `a` dimensions from `0` to `p`; at a fixed
sequence this is one finite real sentence. The sentence at one sequence holds exactly when the prefix spans
there (`holds_oneF`); the conjunction over the finitely many sequences (`dims`) holds exactly when the prefix
is a spanning prefix (`holds_sentF`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest Finset

variable {gs : GenL} {X Y : Word Bool}

/-- The value of the unknown `j` encoding the readings `T` and the family `w`. -/
def blockVal {a : ℕ} (T : Fin a → ℕ → FM) (w : Fin a → FM) (j : ℕ) : ℂ :=
  if h : (Nat.unpair (Nat.unpair j).2).1 < a then
    if (Nat.unpair j).1 = 0 then
      T ⟨_, h⟩ (Nat.unpair (Nat.unpair (Nat.unpair j).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair j).2).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair j).2).2).2).2
    else if (Nat.unpair j).1 = 1 then
      w ⟨_, h⟩ (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair j).2).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair j).2).2).2).2
    else 0
  else 0

/-- The block assignment at a table variable is the table entry. -/
theorem blockVal_iT {a : ℕ} (T : Fin a → ℕ → FM) (w : Fin a → FM) (i : Fin a) (g r c : ℕ) :
    blockVal T w (iT i g r c) = T i g r c := by
  simp [blockVal, iT, Nat.unpair_pair, i.isLt]

/-- The block assignment at a family variable is the family entry. -/
theorem blockVal_iW {a : ℕ} (T : Fin a → ℕ → FM) (w : Fin a → FM) (i : Fin a) (r c : ℕ) :
    blockVal T w (iW i r c) = w i r c := by
  simp [blockVal, iW, Nat.unpair_pair, i.isLt]

/-- The prefix value depends only on the table at the generators of kind zero. -/
theorem pv_congr_T {n : ℕ} {T T' : ℕ → FM}
    (h : ∀ g < gs.length, gkind gs g = 0 → T g = T' g) (l : List ℕ) :
    pv n gs (otab n gs T) l X Y = pv n gs (otab n gs T') l X Y := by
  rw [pv_eq_pvG, pv_eq_pvG]
  refine pvG_congr _ _ (fun g hg => ?_) _ _ _
  simp only [otab, gval]
  split
  · next h0 => exact h g hg h0
  all_goals rfl

/-- **The sentence at one dimension sequence holds exactly when the prefix spans there.** -/
theorem holds_oneF (hok : GsOK gs) (p : ℕ) (L : List (List ℕ)) (ns : List ℕ) (hns : ∀ x ∈ ns, x ≤ p)
    (y : ℕ → ℝ) :
    (oneF gs X Y (bnd p gs X Y) L ns).Holds y ↔ PrefixAt gs L X Y (fun i : Fin ns.length => ns.getD i 0) := by
  have hn : ∀ i : Fin ns.length, ns.getD i 0 ≤ p := fun i => by
    rw [List.getD_eq_getElem _ _ i.isLt]; exact hns _ (List.getElem_mem _)
  rw [oneF, holds_allN]
  constructor
  · intro h T hT w hw hc
    obtain ⟨Lv, hLv, hu⟩ := exists_block (mT ns.length gs.length (bnd p gs X Y)) (blockVal T w)
    let z := prepend Lv y
    have hTz : ∀ (i : Fin ns.length), ∀ g < gs.length, gkind gs g = 0 →
        Tz gs z (ns.getD i 0) i g = T i g := by
      intro i g hg h0
      have hb := sz_le_bnd_gen p gs X Y (hn i) hg
      refine Boxed.ext (by simp only [Tz, tS, eval_tabV]; exact boxed_fbox _ _ _) (hT i g hg h0)
        fun r hr c hc' => ?_
      simp only at hr hc'
      simp only [Tz, tS, eval_tabV, fbox, hr, hc', and_self, ite_true, Nat.zero_add]
      rw [hu y _ (iT_lt i.isLt hg (by omega) (by omega)), blockVal_iT]
    have hWz : ∀ i : Fin ns.length, Wz X Y z (ns.getD i 0) i = w i := by
      intro i
      refine Boxed.ext (boxed_Wz z _ _) (hw i) fun r hr c hc' => ?_
      have hY := sz_le_bnd_Y p gs X Y (hn i)
      have hX := sz_le_bnd_X p gs X Y (hn i)
      simp only [Wz, wS, eval_tabV, fbox, hr, hc', and_self, ite_true, Nat.zero_add]
      rw [hu y _ (iW_lt (G := gs.length) i.isLt (by omega) (by omega)), blockVal_iW]
    have hyp : (hypF gs X Y ns).Holds z := by
      rw [holds_hypF]
      have hw' : (fun i : Fin ns.length => Wz X Y z (ns.getD i 0) i) = w := funext hWz
      rw [hw']
      exact hc.congr_T fun i g hg h0 => (hTz i g hg h0).symm
    have hcon := (holds_impF _ _ _).1 (h Lv hLv) hyp
    obtain ⟨c, hc'⟩ := (holds_concF hok z L ns).1 hcon
    refine ⟨c, fun i => ?_⟩
    rw [← hWz i, hc' i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pv_congr_T (fun g hg h0 => hTz i g hg h0)]
  · intro h Lv hLv
    rw [holds_impF]
    intro hh
    rw [holds_concF hok]
    exact h _ (fun i => tBoxed_Tz _ _ _) _ (fun i => boxed_Wz _ _ _) ((holds_hypF _ ns).1 hh)

/-- The dimension sequences of length at most `k` with entries at most `p`. -/
def dims (p : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => [] :: (List.range (p + 1)).flatMap fun x => (dims p k).map (x :: ·)

/-- A list is a listed dimension sequence exactly when it has at most `k` entries, each at most
    `p`. -/
theorem mem_dims (p : ℕ) : ∀ (k : ℕ) (ns : List ℕ), ns ∈ dims p k ↔ ns.length ≤ k ∧ ∀ x ∈ ns, x ≤ p
  | 0, ns => by cases ns <;> simp [dims]
  | k + 1, [] => by simp [dims]
  | k + 1, x :: ns => by
    simp only [dims, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_range,
      List.mem_map, List.cons.injEq, List.length_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨x', hx', ns', hns', rfl, rfl⟩
      have := (mem_dims p k ns').1 hns'
      exact ⟨by omega, by omega, this.2⟩
    · rintro ⟨hl, hx, hns⟩
      exact ⟨x, by omega, ns, (mem_dims p k ns).2 ⟨by omega, hns⟩, rfl, rfl⟩

/-- **The sentence of a spanning prefix.** -/
def sentF (p k : ℕ) (gs : GenL) (L : List (List ℕ)) (X Y : Word Bool) : RFormula :=
  andF ((dims p k).map (oneF gs X Y (bnd p gs X Y) L))

/-- The spanning property of a prefix is invariant under reindexing the dimension sequence. -/
theorem prefixAt_reindex {L : List (List ℕ)} {a a' : ℕ} {ns : Fin a → ℕ} {ns' : Fin a' → ℕ}
    (e : Fin a ≃ Fin a') (he : ∀ i, ns' (e i) = ns i) (h : PrefixAt gs L X Y ns') :
    PrefixAt gs L X Y ns := by
  intro T hT w hw hc
  have he' : ∀ i', ns (e.symm i') = ns' i' := fun i' => by rw [← he, e.apply_symm_apply]
  obtain ⟨c, hc'⟩ := h (fun i' => T (e.symm i')) (fun i' => he' i' ▸ hT (e.symm i'))
    (fun i' => w (e.symm i')) (fun i' => he' i' ▸ hw (e.symm i')) (by
      intro i' j' hij u hu hcar
      have h1 := he' i'
      have h2 := he' j'
      have := hc (e.symm i') (e.symm j') (by rw [h1, h2, hij]) u (h1 ▸ hu) (h1 ▸ hcar)
      rw [h1] at this
      exact this)
  refine ⟨c, fun i => ?_⟩
  have := hc' (e i)
  simp only [e.symm_apply_apply] at this
  rw [this, he]

/-- **The sentence decides the spanning property.** -/
theorem holds_sentF (hok : GsOK gs) (p k : ℕ) (L : List (List ℕ)) (y : ℕ → ℝ) :
    (sentF p k gs L X Y).Holds y ↔ PrefixOK p k gs L X Y := by
  rw [sentF, holds_andF, prefixOK_iff]
  constructor
  · intro h a ha ns hns
    have hl : List.ofFn ns ∈ dims p k := (mem_dims p k _).2 ⟨by simp [ha], by
      intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hns i⟩
    have := (holds_oneF hok p L (List.ofFn ns) ((mem_dims p k _).1 hl).2 y).1
      (h _ (List.mem_map.2 ⟨_, hl, rfl⟩))
    refine prefixAt_reindex (Fin.castOrderIso (List.length_ofFn).symm).toEquiv (fun i => ?_) this
    simp
  · intro h φ hφ
    obtain ⟨ns, hns, rfl⟩ := List.mem_map.1 hφ
    have hd := (mem_dims p k ns).1 hns
    refine (holds_oneF hok p L ns hd.2 y).2 (h _ hd.1 _ fun i => ?_)
    rw [List.getD_eq_getElem _ _ i.isLt]; exact hd.2 _ (List.getElem_mem _)

end SymPlGH.Decision.Compile.Bal.Univ

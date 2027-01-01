module

public import SymPlGH.Decision.Compile.Bal.Univ.Words

/-!
# Soundness of a spanning prefix

Lemma 43.1: the computed list is evaluated at the supplied concrete matrices; any diagram has a compatible
family of images at the actual fibres, so its value is in the span by joint faithfulness. For a shape with the
symmetric letters `D, D̄` and the cups listed first (`Shape.SymShapeOK`), data in a model with at most `k`
jointly faithful ordinary readings (`Model.JointFibres`), and a query whose diagram list is a spanning prefix
(`PrefixOK`), every symmetric map of the data between the query's words is a combination of the listed values
(`Model.sym_le_span_lvals`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile Univ

variable {s : Shape}

/-- With two symmetric letters, the swap generators are the four swaps of pairs of letters, with
    their swap slots. -/
theorem swapGens_two (hn : s.nsym = 2) : s.swapGens =
    [([2, 2, 1], [2, 2, 1], s.swapIdx 0 0), ([2, 3, 1], [3, 2, 1], s.swapIdx 0 1),
     ([3, 2, 1], [2, 3, 1], s.swapIdx 1 0), ([3, 3, 1], [3, 3, 1], s.swapIdx 1 1)] := by
  simp [Shape.swapGens, hn, List.range_succ, encW]

/-- **The typed generators of a shape are standard generators between their words.** -/
theorem gsOK_ugens (hok : s.SymShapeOK) : GsOK s.ugens := by
  intro k hk
  rw [ugens_length] at hk
  have hkind : gkind s.ugens k = s.ukind k := by rw [gkind, ugens_getD s hk]
  have hsrc : gsrc s.ugens k = wB (decW (s.allSym.getD k ([], [], 0)).1) := by
    rw [gsrc, ugens_getD s hk]; rfl
  have htgt : gtgt s.ugens k = wB (decW (s.allSym.getD k ([], [], 0)).2.1) := by
    rw [gtgt, ugens_getD s hk]; rfl
  have hk' : k < s.ugens.length := by rw [ugens_length]; exact hk
  unfold stdAt
  rw [dite_of hk']
  by_cases h0 : k = 0
  · subst h0
    have e : gkind s.ugens 0 = 1 := by rw [hkind]; rfl
    rw [dite_of_not (by rw [e]; decide), ite_of e]
    exact ⟨_, rfl, (hsrc.trans hok.cup0.1).symm, (htgt.trans hok.cup0.2).symm⟩
  by_cases h1 : k = 1
  · subst h1
    have e : gkind s.ugens 1 = 2 := by rw [hkind]; rfl
    rw [dite_of_not (by rw [e]; decide), ite_of_not (by rw [e]; decide), ite_of e]
    exact ⟨_, rfl, (hsrc.trans hok.cup1.1).symm, (htgt.trans hok.cup1.2).symm⟩
  by_cases hs : s.symGens.length ≤ k
  · have e : gkind s.ugens k = 5 := by
      rw [hkind]; unfold Shape.ukind; rw [ite_of_not h0, ite_of_not h1, ite_of hs]
    rw [dite_of_not (by rw [e]; decide), ite_of_not (by rw [e]; decide), ite_of_not (by rw [e]; decide),
      ite_of (by rw [e])]
    have hget : s.allSym.getD k ([], [], 0) = s.swapGens.getD (k - s.symGens.length) ([], [], 0) := by
      rw [Shape.allSym, List.getD_append_right _ _ _ _ hs]
    have hlen : s.allSym.length = s.symGens.length + 4 := by
      simp [Shape.allSym, swapGens_two hok.nsym]
    obtain ⟨m, hm, rfl⟩ : ∃ m, m < 4 ∧ k = s.symGens.length + m :=
      ⟨k - s.symGens.length, by omega, by omega⟩
    rw [hget, Nat.add_sub_cancel_left, swapGens_two hok.nsym] at hsrc htgt
    rw [hsrc]
    interval_cases m <;> exact ⟨_, rfl, rfl, by rw [htgt]; rfl⟩
  · have e : gkind s.ugens k = 0 := by
      rw [hkind]; unfold Shape.ukind; rw [ite_of_not h0, ite_of_not h1, ite_of_not hs]
    rw [dite_of e]
    exact ⟨_, rfl, rfl, rfl⟩

/-- The ordinary values are flat matrices of the sizes of their words. -/
theorem ov_boxed {n : ℕ} {gs : GenL} {V : ℕ → FM}
    (hV : ∀ k < gs.length, Boxed (sz n (gtgt gs k)) (sz n (gsrc gs k)) (V k)) :
    ∀ (u : UTm) {X Y : Word Bool} {F : FM}, ov n gs V u = some (X, Y, F) → Boxed (sz n Y) (sz n X) F
  | .id W, X, Y, F, h => by
    simp only [ovG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact boxed_fid _
  | .comp f g, X, Y, F, h => by
    simp only [ovG] at h
    revert h
    generalize ovG star n gs V f = o1
    generalize ovG star n gs V g = o2
    intro h
    rcases o1 with _ | ⟨U, V', F₁⟩ <;> rcases o2 with _ | ⟨V'', W, G⟩ <;> simp at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact boxed_fmul _ _ _ _ _
  | .tensor f g, X, Y, F, h => by
    simp only [ovG] at h
    revert h
    generalize ovG star n gs V f = o1
    generalize ovG star n gs V g = o2
    intro h
    rcases o1 with _ | ⟨U, V', F₁⟩ <;> rcases o2 with _ | ⟨V'', W, G⟩ <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact boxed_fkron _ _ _ _ _ _
  | .adj f, X, Y, F, h => by
    simp only [ovG] at h
    revert h
    generalize ovG star n gs V f = o1
    intro h
    rcases o1 with _ | ⟨U, V', F₁⟩ <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact boxed_fadj _ _ _
  | .assoc U V W, X, Y, F, h => by
    simp only [ovG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (boxed_fid _).mono rfl (by simp [Nat.mul_assoc])
  | .assocI U V W, X, Y, F, h => by
    simp only [ovG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (boxed_fid _).mono (by simp [Nat.mul_assoc]) rfl
  | .lu U, X, Y, F, h => by
    simp only [ovG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (boxed_fid _).mono rfl (by simp)
  | .luI U, X, Y, F, h => by
    simp only [ovG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (boxed_fid _).mono (by simp) rfl
  | .ru U, X, Y, F, h => by
    simp only [ovG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (boxed_fid _).mono rfl (by simp)
  | .ruI U, X, Y, F, h => by
    simp only [ovG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (boxed_fid _).mono (by simp) rfl
  | .gen k, X, Y, F, h => by
    simp only [ovG] at h
    split_ifs at h with hk
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hV k hk

namespace Model

variable {A : ℕ → FM} (M : Model s A) {Dt : M.WData}

/-- The value of a listed diagram between the words `U`, `V`, and `0` otherwise. -/
def lval (U V : Word s.Sym) (l : List ℕ) : real M.D U ⟶ real M.D V :=
  (M.atUV U V ((decT l).bind M.tv)).getD 0

/-- The value of every listed diagram of a query lies in the span of the listed values. -/
theorem lval_mem_span {U V : Word s.Sym} {e : List ℕ × List ℕ × List (List ℕ)} (he : e ∈ s.queries)
    (hU : s.canonS e.1 = U) (hV : s.canonS e.2.1 = V) {l : List ℕ} (hl : l ∈ e.2.2) :
    M.lval U V l ∈ Submodule.span ℂ {g | g ∈ M.lvals U V} := by
  unfold lval
  rcases h : M.atUV U V ((decT l).bind M.tv) with _ | g
  · exact Submodule.zero_mem _
  · refine Submodule.subset_span ?_
    show g ∈ M.lvals U V
    simp only [lvals, List.mem_flatMap]
    refine ⟨e, he, ?_⟩
    rw [ite_of ⟨hU, hV⟩]
    exact List.mem_filterMap.2 ⟨l, hl, h⟩

/-- The value of every listed diagram lies in the symmetric spaces of the data. -/
theorem lval_mem (hD : Dt.Matches) (hS : M.SlotsRead) (U V : Word s.Sym) (l : List ℕ) :
    M.lval U V l ∈ Dt.sym.S U V := by
  unfold lval
  rcases hd : decT l with _ | u
  · simp only [Option.bind_none, atUV, Option.getD_none]; exact Submodule.zero_mem _
  · rcases h : M.atUV U V ((some u).bind M.tv) with _ | g
    · exact Submodule.zero_mem _
    · exact atUV_mem hD (hr_of_slots hS) h

/-- The ordinary value of a listed diagram is the reading of its value in the model. -/
theorem pv_eq (hn : s.nsym = 2) (m : ℕ) (T : ℕ → FM) (Φ : ∀ U V : Word s.Sym, (real M.D U ⟶ real M.D V) →ₗ[ℂ] FM)
    (hval : ∀ (u : UTm) (U V : Word s.Sym) (f : real M.D U ⟶ real M.D V), M.tv u = some ⟨U, V, f⟩ →
      ov m s.ugens (otab m s.ugens T) u = some (wordB U, wordB V, Φ U V f))
    (U V : Word s.Sym) (l : List ℕ) :
    pv m s.ugens (otab m s.ugens T) l (wordB U) (wordB V) = Φ U V (M.lval U V l) := by
  unfold pv lval
  rcases hd : decT l with _ | u
  · simp [atUV]
  simp only [Option.bind_some]
  rcases ht : M.tv u with _ | ⟨U', V', φ⟩
  · have hw := M.ov_words hn m (otab m s.ugens T) u
    rw [ht] at hw
    have : ov m s.ugens (otab m s.ugens T) u = none := by
      revert hw; generalize ov m s.ugens (otab m s.ugens T) u = o; rcases o with _ | _ <;> simp
    rw [this]; simp [atUV]
  · rw [hval u U' V' φ ht]
    simp only [atUV]
    by_cases h : U' = U ∧ V' = V
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬ (wordB U' = wordB U ∧ wordB V' = wordB V) := fun h' =>
        h ⟨wordB_injective hn h'.1, wordB_injective hn h'.2⟩
      rw [ite_of_not h', dite_of_not h]
      simp

/-- **Soundness of a spanning prefix** (for Theorem 43.4): with at most `k` jointly faithful ordinary
readings, every symmetric map between the words of a query whose diagrams form a spanning prefix is
a combination of the listed values. -/
theorem sym_le_span_lvals (hD : Dt.Matches) (hS : M.SlotsRead) (hok : s.SymShapeOK)
    (hJ : M.JointFibres Dt) {e : List ℕ × List ℕ × List (List ℕ)} (he : e ∈ s.queries)
    (hP : PrefixOK (s.dim 0) s.kdim s.ugens e.2.2 (wordB (s.canonS e.1)) (wordB (s.canonS e.2.1))) :
    ∀ f ∈ Dt.sym.S (s.canonS e.1) (s.canonS e.2.1),
      f ∈ Submodule.span ℂ {g | g ∈ M.lvals (s.canonS e.1) (s.canonS e.2.1)} := by
  intro f₀ hf₀
  obtain ⟨a, n, T, Φ, ha, hdim, hTb, hinj, hval⟩ := hJ
  have hn := hok.nsym
  have gok := gsOK_ugens hok
  have hTB : ∀ i, TBoxed (n i) s.ugens (T i) := hTb
  have hVb : ∀ i, ∀ k < s.ugens.length,
      Boxed (sz (n i) (gtgt s.ugens k)) (sz (n i) (gsrc s.ugens k)) (otab (n i) s.ugens (T i) k) := by
    intro i k hk
    by_cases h0 : gkind s.ugens k = 0
    · simp only [otab, gval, h0]; exact hTB i k hk h0
    · have e1 : otab (n i) s.ugens (T i) k = otab (n i) s.ugens (flatR (tOf (n := n i) (gs := s.ugens) (T i))) k := by
        simp only [otab, gval]
        split
        · next h => exact absurd h h0
        all_goals rfl
      rw [e1, otab_eq_vtab gok _ k hk]
      obtain ⟨d, hd, h1, h2⟩ := gok k hk
      simp only [vtab, hd]
      rw [← h1, ← h2]
      exact boxed_matFM _
  -- the family of readings of `f` is compatible and boxed
  have key : ∀ g ∈ Submodule.span ℂ (M.vals (s.canonS e.1) (s.canonS e.2.1)),
      FCompat n s.ugens T (wordB (s.canonS e.1)) (wordB (s.canonS e.2.1)) (fun i => Φ i _ _ g) ∧
        ∀ i, Boxed (sz (n i) (wordB (s.canonS e.2.1))) (sz (n i) (wordB (s.canonS e.1))) (Φ i _ _ g) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, ht⟩ := hg
      exact ⟨fcompat_ov gok n T hTB t _ fun i => hval t _ _ g ht i,
        fun i => ov_boxed (hVb i) t (hval t _ _ g ht i)⟩
    | zero =>
      simp only [map_zero]
      exact ⟨FCompat.zero, fun i => fun _ _ _ => rfl⟩
    | add g g' _ _ ih ih' =>
      simp only [map_add]
      exact ⟨ih.1.add ih'.1, fun i => (ih.2 i).add (ih'.2 i)⟩
    | smul c g _ ih =>
      simp only [map_smul]
      exact ⟨ih.1.smul c, fun i => (ih.2 i).smul c⟩
  obtain ⟨hcomp, hbox⟩ := key f₀ (M.genS_le_span_vals hS hD _ _ hf₀)
  obtain ⟨c, hc⟩ := hP a ha n hdim T hTB _ hbox hcomp
  let g : real M.D (s.canonS e.1) ⟶ real M.D (s.canonS e.2.1) :=
    ∑ l : Fin e.2.2.length, c l • M.lval _ _ e.2.2[l]
  have hfg : f₀ = g := by
    have hmem : f₀ - g ∈ Dt.sym.S _ _ :=
      Submodule.sub_mem _ hf₀ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (M.lval_mem hD hS _ _ _))
    have h0 : ∀ i, Φ i _ _ (f₀ - g) = 0 := by
      intro i
      rw [map_sub, hc i, map_sum]
      simp only [map_smul, M.pv_eq hn (n i) (T i) (Φ i) (fun u U' V' f' h => hval u U' V' f' h i)]
      exact sub_self _
    exact sub_eq_zero.1 (hinj _ _ _ hmem h0)
  rw [hfg]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (M.lval_mem_span he rfl rfl (List.getElem_mem _))

end Model

end SymPlGH.Decision.Compile.Bal

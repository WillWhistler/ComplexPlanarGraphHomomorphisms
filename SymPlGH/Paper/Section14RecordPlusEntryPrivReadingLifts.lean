module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingKept
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars

/-!
# The start data of the private copies of the readers (Section 14.10, Lemma 14.47; Lemma 14.37)

The start datum of a label (`varStart`) is the letter and the lift of the reader of its variable. The private copy of
a reader variable of `D⁺` under the sites of the comparison has the same letter and the same lift in the evaluation
expression, at every right lift: `PairLifts` records this along a pair of expressions with their sites, together with
the equality of their output letters (which fix the lifts of the arms on their left). It passes through composites and
tensor products (`pairLifts_comp`, `pairLifts_tensor`), holds at equal subterms with their ports in the public program
(`pairLifts_reflN`), and at a fixed tensor read at its outputs by one reader layer, whose reader at the output `k` has
the lift of the leg `k` of the public tensor (`pairLifts_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws ws' : WordProgram) {d : ℕ}

/-- **The private copies of the readers have the public start data**: one forced entry per public variable, one source
per private variable, every source a public variable, the same output letters, and every private copy of a reader
variable a reader of the same letter at the same lift, at every right lift. -/
def PairLifts (c c' : CExpr R₀.signature) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  s.2.length = nVars c ∧ s.1.length = nVars c' ∧ (∀ o ∈ s.1, ∀ i ∈ o, i < nVars c) ∧
    outLettersC X ws' c' = outLettersC X ws c ∧
    ∀ (j i : ℕ) (a : Fin R₀.letters), s.1[j]? = some (some i) → (CExpr.varKinds c)[i]? = some (some a) →
      (CExpr.varKinds c')[j]? = some (some a) ∧
        ∀ ρ, (varLifts T (outPC T X ws') ρ c')[j]? = (varLifts T (outPC T X ws) ρ c)[i]?

/-- **The private copies of the readers have the public start data**, without the output letters. -/
def PairVars (c c' : CExpr R₀.signature) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  s.2.length = nVars c ∧ s.1.length = nVars c' ∧ (∀ o ∈ s.1, ∀ i ∈ o, i < nVars c) ∧
    ∀ (j i : ℕ) (a : Fin R₀.letters), s.1[j]? = some (some i) → (CExpr.varKinds c)[i]? = some (some a) →
      (CExpr.varKinds c')[j]? = some (some a) ∧
        ∀ ρ, (varLifts T (outPC T X ws') ρ c')[j]? = (varLifts T (outPC T X ws) ρ c)[i]?

variable {T X ws ws'}

theorem PairLifts.vars {c c' : CExpr R₀.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : PairLifts T X ws ws' c c' s) : PairVars T X ws ws' c c' s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem getElem?_catSites_left {a b : List (Option ℕ) × List (Option (Fin d))} {j : ℕ} (hj : j < a.1.length) :
    (catSites a b).1[j]? = a.1[j]? := by
  simp only [catSites]; rw [List.getElem?_append_left hj]

theorem getElem?_catSites_right {a b : List (Option ℕ) × List (Option (Fin d))} (j : ℕ) :
    (catSites a b).1[a.1.length + j]? = (b.1[j]?).map (Option.map (· + a.2.length)) := by
  simp only [catSites, shiftSrc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map]

/-- The common core of `pairLifts_comp` and `pairLifts_tensor`. -/
theorem pairLifts_cat {c c' f f' g g' : CExpr R₀.signature} {sf sg : List (Option ℕ) × List (Option (Fin d))}
    (hf : PairVars T X ws ws' f f' sf) (hg : PairLifts T X ws ws' g g' sg)
    (hk : CExpr.varKinds c = CExpr.varKinds f ++ CExpr.varKinds g)
    (hk' : CExpr.varKinds c' = CExpr.varKinds f' ++ CExpr.varKinds g')
    (hout : outLettersC X ws' c' = outLettersC X ws c)
    (hl : ∀ ρ, ∃ ρf, varLifts T (outPC T X ws) ρ c = varLifts T (outPC T X ws) ρf f ++ varLifts T (outPC T X ws) ρ g ∧
      varLifts T (outPC T X ws') ρ c' = varLifts T (outPC T X ws') ρf f' ++ varLifts T (outPC T X ws') ρ g') :
    PairLifts T X ws ws' c c' (catSites sf sg) := by
  obtain ⟨f1, f2, f3, f5⟩ := hf
  obtain ⟨g1, g2, g3, -, g5⟩ := hg
  have hnf : (CExpr.varKinds f).length = nVars f := rfl
  have hnf' : (CExpr.varKinds f').length = nVars f' := rfl
  refine ⟨by simp [catSites, f1, g1, nVars, hk], by simp [catSites, shiftSrc, f2, g2, nVars, hk'], ?_, hout, ?_⟩
  · intro o ho i hi
    simp only [catSites, List.mem_append, shiftSrc, List.mem_map] at ho
    rcases ho with ho | ⟨o', ho', rfl⟩
    · have := f3 o ho i hi; simp only [nVars, hk, List.length_append] at this ⊢; omega
    · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
      have := g3 o' ho' i' hi'
      rw [f1]; simp only [nVars, hk, List.length_append] at this ⊢; omega
  · intro j i a hj hi
    by_cases hlt : j < sf.1.length
    · rw [getElem?_catSites_left hlt] at hj
      have hib : i < nVars f := f3 _ (List.mem_of_getElem? hj) i rfl
      rw [hk, List.getElem?_append_left hib] at hi
      obtain ⟨k1, k2⟩ := f5 j i a hj hi
      have hjb : j < (CExpr.varKinds f').length := by rw [hnf', ← f2]; exact hlt
      refine ⟨by rw [hk', List.getElem?_append_left hjb]; exact k1, fun ρ => ?_⟩
      obtain ⟨ρf, e1, e2⟩ := hl ρ
      rw [e1, e2, List.getElem?_append_left (by rw [length_varLifts]; exact hjb),
        List.getElem?_append_left (by rw [length_varLifts]; exact hib)]
      exact k2 ρf
    · obtain ⟨j₀, rfl⟩ : ∃ j₀, j = sf.1.length + j₀ := ⟨j - sf.1.length, by omega⟩
      rw [getElem?_catSites_right] at hj
      cases hsj : sg.1[j₀]? with
      | none => rw [hsj] at hj; cases hj
      | some o =>
          rw [hsj] at hj
          cases o with
          | none => cases hj
          | some i₀ =>
              simp only [Option.map_some, Option.some.injEq] at hj
              subst hj
              rw [hk, List.getElem?_append_right (by rw [hnf, ← f1]; omega), f1, hnf,
                show i₀ + nVars f - nVars f = i₀ by omega] at hi
              obtain ⟨k1, k2⟩ := g5 j₀ i₀ a hsj hi
              refine ⟨by rw [hk', List.getElem?_append_right (by rw [hnf', ← f2]; omega), hnf', f2,
                show nVars f' + j₀ - nVars f' = j₀ by omega]; exact k1, fun ρ => ?_⟩
              obtain ⟨ρf, e1, e2⟩ := hl ρ
              rw [e1, e2, List.getElem?_append_right (by rw [length_varLifts, hnf', ← f2]; omega),
                List.getElem?_append_right (by rw [length_varLifts, hnf, ← f1]; omega), length_varLifts,
                length_varLifts, hnf', hnf, f2, f1, show nVars f' + j₀ - nVars f' = j₀ by omega,
                show i₀ + nVars f - nVars f = i₀ by omega]
              exact k2 ρ

theorem pairLifts_comp {f f' g g' : CExpr R₀.signature} {sf sg : List (Option ℕ) × List (Option (Fin d))}
    (hf : PairLifts T X ws ws' f f' sf) (hg : PairLifts T X ws ws' g g' sg) :
    PairLifts T X ws ws' (.comp f g) (.comp f' g') (catSites sf sg) :=
  pairLifts_cat hf.vars hg rfl rfl hg.2.2.2.1 fun ρ => ⟨ρ, rfl, rfl⟩

/-- **A composite whose first arms have no common output keeps the start data**, the output letters being those of
the second arms. -/
theorem pairLifts_comp_vars {f f' g g' : CExpr R₀.signature} {sf sg : List (Option ℕ) × List (Option (Fin d))}
    (hf : PairVars T X ws ws' f f' sf) (hg : PairLifts T X ws ws' g g' sg) :
    PairLifts T X ws ws' (.comp f g) (.comp f' g') (catSites sf sg) :=
  pairLifts_cat hf hg rfl rfl hg.2.2.2.1 fun ρ => ⟨ρ, rfl, rfl⟩

theorem pairLifts_tensor {f f' g g' : CExpr R₀.signature} {sf sg : List (Option ℕ) × List (Option (Fin d))}
    (hf : PairLifts T X ws ws' f f' sf) (hg : PairLifts T X ws ws' g g' sg) :
    PairLifts T X ws ws' (.tensor f g) (.tensor f' g') (catSites sf sg) := by
  refine pairLifts_cat hf.vars hg rfl rfl ?_ fun ρ => ⟨permLift (outPC T X ws g) ρ, rfl, ?_⟩
  · simp only [outLettersC, hf.2.2.2.1, hg.2.2.2.1]
  · simp only [varLifts]
    have : outPC T X ws' g' = outPC T X ws g := by simp only [outPC, hg.2.2.2.1]
    rw [this]

theorem pairLifts_nil {c c' : CExpr R₀.signature} (hk : CExpr.varKinds c = []) (hk' : CExpr.varKinds c' = [])
    (hout : outLettersC X ws' c' = outLettersC X ws c) : PairLifts (d := d) T X ws ws' c c' ([], []) :=
  ⟨by simp [nVars, hk], by simp [nVars, hk'], by simp, hout, fun j i a hj => by simp at hj⟩

theorem pairLifts_congr {c₁ c₁' c c' : CExpr R₀.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : PairLifts T X ws ws' c c' s) (hk : CExpr.varKinds c₁ = CExpr.varKinds c)
    (hk' : CExpr.varKinds c₁' = CExpr.varKinds c') (hout : outLettersC X ws' c₁' = outLettersC X ws c₁)
    (hl : ∀ ρ, varLifts T (outPC T X ws) ρ c₁ = varLifts T (outPC T X ws) ρ c)
    (hl' : ∀ ρ, varLifts T (outPC T X ws') ρ c₁' = varLifts T (outPC T X ws') ρ c') :
    PairLifts T X ws ws' c₁ c₁' s := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  refine ⟨by simp [nVars, hk, h1], by simp [nVars, hk', h2], by simpa [nVars, hk] using h3, hout,
    fun j i a hj hi => ?_⟩
  rw [hk] at hi
  obtain ⟨k1, k2⟩ := h5 j i a hj hi
  exact ⟨by rw [hk']; exact k1, fun ρ => by rw [hl, hl']; exact k2 ρ⟩

/-! ## Equal subterms -/

variable (more : WordProgram)

theorem outLettersC_append (hlo : True) : ∀ (c : CExpr R₀.signature), c.PortsBelow ws.length →
    outLettersC X (ws ++ more) c = outLettersC X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .identity q, h => by simp only [outLettersC]; rw [portWordAt_append ws more h]
  | .cup q, h => by simp only [outLettersC]; rw [portWordAt_append ws more h]
  | .cap _, _ => rfl
  | .table _ _ t, h => by simp only [outLettersC]; rw [portWordAt_append ws more h.2]
  | .comp _ g, h => by simp only [outLettersC]; exact outLettersC_append hlo g h.2
  | .tensor f g, h => by
      simp only [outLettersC]; rw [outLettersC_append hlo f h.1, outLettersC_append hlo g h.2]

theorem varLifts_append : ∀ (c : CExpr R₀.signature), c.PortsBelow ws.length → ∀ ρ,
    varLifts T (outPC T X (ws ++ more)) ρ c = varLifts T (outPC T X ws) ρ c
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .comp f g, h, ρ => by
      simp only [varLifts]; rw [varLifts_append f h.1, varLifts_append g h.2]
  | .tensor f g, h, ρ => by
      simp only [varLifts]
      have : outPC T X (ws ++ more) g = outPC T X ws g := by
        simp only [outPC]; rw [outLettersC_append more trivial g h.2]
      rw [this, varLifts_append f h.1, varLifts_append g h.2]

/-- **An equal subterm with its ports in the public program keeps the start data of its readers.** -/
theorem pairLifts_reflN (c : CExpr R₀.signature) (h : c.PortsBelow ws.length) :
    PairLifts T X ws (ws ++ more) c c (reflN (d := d) (CExpr.varKinds c).length) := by
  refine ⟨by simp [reflN, nVars], by simp [reflN, nVars], ?_, outLettersC_append more trivial c h, ?_⟩
  · intro o ho i hi
    simp only [reflN, List.mem_map, List.mem_range] at ho
    obtain ⟨k, hk, rfl⟩ := ho
    simp only [Option.mem_def, Option.some.injEq] at hi
    simp only [nVars]; omega
  · intro j i a hj hi
    have hjl : j < (CExpr.varKinds c).length := by
      by_contra hc
      rw [show (reflN (d := d) (CExpr.varKinds c).length).1 = (List.range _).map some from rfl,
        List.getElem?_eq_none (by simp; omega)] at hj
      cases hj
    simp only [reflN, List.getElem?_map, List.getElem?_range hjl, Option.map_some, Option.some.injEq] at hj
    subst hj
    exact ⟨hi, fun ρ => by rw [varLifts_append more c h ρ]⟩

end Generic

/-! ## A reader layer -/

section Layer

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws' : WordProgram)

theorem varLifts_select_zero (b : Fin R₀.letters) (lr : List (Fin R₀.letters)) (ρ : H) :
    (varLifts T (outPC T X ws') ρ (.select (b :: lr)))[0]? =
      some (some ((T.σ b)⁻¹ * ((wordPerm T.σ lr)⁻¹ * ρ))) := by
  simp only [varLifts, List.length_cons]
  rw [List.getElem?_map, List.getElem?_range (Nat.succ_pos _)]
  simp only [Option.map_some, List.take_zero, wordPerm_nil, one_mul, permLift, outPC, outLettersC, wordPerm_cons,
    mul_inv_rev, mul_assoc]

theorem varLifts_select_succ (b : Fin R₀.letters) (lr : List (Fin R₀.letters)) (ρ : H) (j : ℕ) :
    (varLifts T (outPC T X ws') ρ (.select (b :: lr)))[j + 1]? = (varLifts T (outPC T X ws') ρ (.select lr))[j]? := by
  simp only [varLifts, List.length_cons, permLift]
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hj : j < lr.length
  · rw [List.getElem?_range (by omega), List.getElem?_range hj]
    simp only [Option.map_some, List.take_succ_cons, outPC, outLettersC, wordPerm_cons, mul_inv_rev]
    congr 2
    group
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rfl

end Layer

section Chain

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (wsP ws' : WordProgram) {d : ℕ}

/-- **A chain of legs read by one reader layer keeps the start data of its readers** (`chainSrc`): the reader of the
layer at the output `k` has the letter and the lift of the reader on the leg `k`, every leg a reader, a selection of
one letter or an identity, with the letter of its leg as its output. -/
theorem pairLifts_chain (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, a ∈ Cat.letters → LegOne (lg o a) ∧ outLettersC P.X wsP (lg o a) = [P.X.letterOf a])
    (hemp : portWordAt wsP (Cat.emptyAddr ws, false) = []) :
    ∀ (o : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → PairLifts T P.X wsP ws' (Cat.readsAt ws lg o w) (.select (w.map P.X.letterOf))
      ((chainSrc (Cat.readsAt ws lg o w), chainForced (Cat.readsAt ws lg o w)) :
        List (Option ℕ) × List (Option (Fin d)))
  | o, [], _ => by
      refine ⟨rfl, rfl, by simp [PlusCatalogue.readsAt, chainSrc], ?_, fun j i a hj => by
        simp [PlusCatalogue.readsAt, chainSrc] at hj⟩
      simp [PlusCatalogue.readsAt, outLettersC, hemp]
  | o, a :: rest, hw => by
      have ih := pairLifts_chain lg hlg hemp (o + 1) rest (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      obtain ⟨⟨hp, hn⟩, hout⟩ := hlg o a (hw a List.mem_cons_self)
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      set Rr := Cat.readsAt ws lg (o + 1) rest with hRr
      have hR : Cat.readsAt ws lg o (a :: rest) = .tensor (lg o a) Rr := rfl
      have hlr : outLettersC P.X wsP Rr = rest.map P.X.letterOf := by rw [← i4]; rfl
      rw [hR]
      have hO : outLettersC P.X ws' (CExpr.select ((a :: rest).map P.X.letterOf)) =
          outLettersC P.X wsP (CExpr.tensor (lg o a) Rr) := by
        simp only [outLettersC, hout, hlr, List.map_cons, List.singleton_append]
      cases hl : lg o a with
      | read b =>
          rw [hl] at hout
          simp only [outLettersC, List.cons.injEq, and_true] at hout
          subst hout
          have hs : ((chainSrc (CExpr.tensor (.read (P.X.letterOf a)) Rr),
              chainForced (CExpr.tensor (.read (P.X.letterOf a)) Rr)) : List (Option ℕ) × List (Option (Fin d))) =
              (some 0 :: shiftSrc 1 (chainSrc Rr), none :: chainForced Rr) := by
            simp [chainSrc, chainForced, isReadLeg]
          rw [hs]
          refine ⟨by simp [i1, nVars, CExpr.varKinds], by simp [shiftSrc, i2, nVars, CExpr.varKinds], ?_,
            by rw [← hl]; exact hO, ?_⟩
          · intro x hx i hi
            simp only [List.mem_cons, shiftSrc, List.mem_map] at hx
            rcases hx with rfl | ⟨x', hx', rfl⟩
            · simp only [Option.mem_def, Option.some.injEq] at hi; subst hi; simp [nVars, CExpr.varKinds]
            · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
              have := i3 x' hx' i' hi'; simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢; simp; omega
          · intro j i a' hj hi
            cases j with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                subst hj
                simp only [CExpr.varKinds, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi
                refine ⟨by simp [CExpr.varKinds], fun ρ => ?_⟩
                rw [List.map_cons, varLifts_select_zero]
                simp only [varLifts, List.singleton_append, List.getElem?_cons_zero, permLift, outPC, outLettersC,
                  wordPerm_cons, wordPerm_nil, one_mul, hlr]
            | succ j =>
                simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at hj
                cases hsj : (chainSrc Rr)[j]? with
                | none => rw [hsj] at hj; cases hj
                | some x =>
                    rw [hsj] at hj
                    cases x with
                    | none => cases hj
                    | some i₀ =>
                        simp only [Option.map_some, Option.some.injEq] at hj
                        subst hj
                        simp only [CExpr.varKinds, List.singleton_append, List.getElem?_cons_succ] at hi
                        obtain ⟨k1, k2⟩ := i5 j i₀ a' hsj hi
                        refine ⟨by simpa [CExpr.varKinds] using k1, fun ρ => ?_⟩
                        rw [List.map_cons, varLifts_select_succ]
                        simp only [varLifts, List.singleton_append, List.getElem?_cons_succ]
                        exact k2 ρ
      | select ls =>
          have hls : ls.length = 1 := by
            have := hn; rw [hl] at this; simpa [nVars, CExpr.varKinds, isReadLeg] using this
          obtain ⟨b, rfl⟩ : ∃ b, ls = [b] := by
            match ls, hls with
            | [b], _ => exact ⟨b, rfl⟩
          rw [hl] at hout
          simp only [outLettersC, List.cons.injEq, and_true] at hout
          subst hout
          have hs : ((chainSrc (CExpr.tensor (.select [P.X.letterOf a]) Rr),
              chainForced (CExpr.tensor (.select [P.X.letterOf a]) Rr)) : List (Option ℕ) × List (Option (Fin d))) =
              (some 0 :: shiftSrc 1 (chainSrc Rr), none :: chainForced Rr) := by
            simp [chainSrc, chainForced, isReadLeg]
          rw [hs]
          refine ⟨by simp [i1, nVars, CExpr.varKinds], by simp [shiftSrc, i2, nVars, CExpr.varKinds], ?_,
            by rw [← hl]; exact hO, ?_⟩
          · intro x hx i hi
            simp only [List.mem_cons, shiftSrc, List.mem_map] at hx
            rcases hx with rfl | ⟨x', hx', rfl⟩
            · simp only [Option.mem_def, Option.some.injEq] at hi; subst hi; simp [nVars, CExpr.varKinds]
            · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
              have := i3 x' hx' i' hi'; simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢; simp; omega
          · intro j i a' hj hi
            cases j with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                subst hj
                simp only [CExpr.varKinds, List.map_cons, List.map_nil, List.singleton_append,
                  List.getElem?_cons_zero, Option.some.injEq] at hi
                subst hi
                refine ⟨by simp [CExpr.varKinds], fun ρ => ?_⟩
                rw [List.map_cons, varLifts_select_zero]
                simp [varLifts, permLift, outPC, outLettersC, hlr]
            | succ j =>
                simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at hj
                cases hsj : (chainSrc Rr)[j]? with
                | none => rw [hsj] at hj; cases hj
                | some x =>
                    rw [hsj] at hj
                    cases x with
                    | none => cases hj
                    | some i₀ =>
                        simp only [Option.map_some, Option.some.injEq] at hj
                        subst hj
                        simp only [CExpr.varKinds, List.map_cons, List.map_nil, List.singleton_append,
                          List.getElem?_cons_succ] at hi
                        obtain ⟨k1, k2⟩ := i5 j i₀ a' hsj hi
                        refine ⟨by simpa [CExpr.varKinds] using k1, fun ρ => ?_⟩
                        rw [List.map_cons, varLifts_select_succ]
                        simp only [varLifts, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
                          List.singleton_append, List.getElem?_cons_succ]
                        exact k2 ρ
      | identity q =>
          have hs : ((chainSrc (CExpr.tensor (.identity q) Rr),
              chainForced (CExpr.tensor (.identity q) Rr)) : List (Option ℕ) × List (Option (Fin d))) =
              (none :: chainSrc Rr, chainForced Rr) := by
            simp [chainSrc, chainForced, isReadLeg]
          rw [hs]
          refine ⟨by simp [i1, nVars, CExpr.varKinds], by simp [i2, nVars, CExpr.varKinds],
            fun x hx i hi => ?_, by rw [← hl]; exact hO, ?_⟩
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · simp at hi
            · have := i3 x hx i hi; simpa [nVars, CExpr.varKinds] using this
          · intro j i a' hj hi
            cases j with
            | zero => simp at hj
            | succ j =>
                simp only [List.getElem?_cons_succ] at hj
                simp only [CExpr.varKinds, List.nil_append] at hi
                obtain ⟨k1, k2⟩ := i5 j i a' hj hi
                refine ⟨by simpa [CExpr.varKinds] using k1, fun ρ => ?_⟩
                rw [List.map_cons, varLifts_select_succ]
                simp only [varLifts, List.nil_append]
                exact k2 ρ
      | _ => rw [hl] at hp; simp [legPiece] at hp

end Chain

/-! ## Node by node -/

section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) {RT : RecordDatum P.L}
  {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}

theorem isSome_expandVars_comp {X : CompressedExpansion P.R.signature} {ws : WordProgram} {f g : CExpr P.R.signature}
    (h : (CExpr.expandVars X ws (.comp f g)).isSome) :
    (CExpr.expandVars X ws f).isSome ∧ (CExpr.expandVars X ws g).isSome := by
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨⟨Ef, pf, hf⟩, ⟨Eg, pg, hg⟩⟩ := expandVars_comp_arms hE
  exact ⟨by rw [hf]; rfl, by rw [hg]; rfl⟩

theorem isSome_expandVars_tensor {X : CompressedExpansion P.R.signature} {ws : WordProgram} {f g : CExpr P.R.signature}
    (h : (CExpr.expandVars X ws (.tensor f g)).isSome) :
    (CExpr.expandVars X ws f).isSome ∧ (CExpr.expandVars X ws g).isSome := by
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨⟨Ef, pf, hf⟩, ⟨Eg, pg, hg⟩⟩ := expandVars_tensor_arms hE
  exact ⟨by rw [hf]; rfl, by rw [hg]; rfl⟩

/-- The sites of an expression without variables with its ports in the public program. -/
theorem pairLifts_free (ws more : WordProgram) (c : CExpr P.R.signature) (hk : CExpr.varKinds c = [])
    (h : c.PortsBelow ws.length) : PairLifts (d := d) T P.X ws (ws ++ more) c c ([], []) :=
  pairLifts_nil hk hk (outLettersC_append more trivial c h)

/-- **The sites of the comparison at one node keep the start data of the private copies of the readers** when those
of the earlier nodes do, the legs of the node carry one variable at most with the letter of their leg as output, and
the island sites of a detached tree keep them. -/
theorem pairNodeSites_lifts (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (envProgram envV : ℕ → Option (CExpr P.R.signature))
    (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d)))) (more : WordProgram)
    (hinv : ∀ j c c' sx, envProgram j = some c → envV j = some c' → envS j = some sx →
      (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome →
      PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c' sx)
    (i : ℕ) (e : ENode)
    (hlg : ∀ o a, a ∈ Cat.letters →
      LegOne (leg i 0 o a) ∧ outLettersC P.X (Cat.plusProgram r.program) (leg i 0 o a) = [P.X.letterOf a])
    (hfixL : ∀ t s g, (e = .fixed t s g ∨ e = .fixedMap t s g) → ∀ a ∈ Cat.flatW (legWord r.program g),
      a ∈ Cat.letters)
    (hdet : ∀ t w, e = .detached t w → ∀ c c'', Cat.nodePlus r.program leg K legs envProgram i e = some c →
      evalNode Cat Ev K leg r legs envV i e = some c'' →
      (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome →
      PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c'' (isl c c''))
    {c c' : CExpr P.R.signature} {sx : List (Option ℕ) × List (Option (Fin d))}
    (hpb : c.PortsBelow (Cat.plusProgram r.program).length)
    (hEx : (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome)
    (hc : Cat.nodePlus r.program leg K legs envProgram i e = some c)
    (hc' : evalNode Cat Ev K leg r legs envV i e = some c')
    (hs : pairNodeSites Cat leg r.program isl legs envS (some c) (some c') i e = some sx) :
    PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c' sx := by
  set wsP := Cat.plusProgram r.program with hwsP
  have hemp : portWordAt wsP (Cat.emptyAddr r.program, false) = [] := by
    simp [portWordAt, hwsP, Cat.word_emptyAddr]
  have free : ∀ (x : CExpr P.R.signature), CExpr.varKinds x = [] → x.PortsBelow wsP.length →
      PairLifts (d := d) T P.X wsP (wsP ++ more) x x ([], []) := fun x hk hx => pairLifts_free T wsP more x hk hx
  have hfixed : ∀ t sl gl (k : Fin P.R.signature.coupons), (e = .fixed t sl gl ∨ e = .fixedMap t sl gl) →
      (Cat.wrapOcc r.program (leg i 0) k (Cat.flatW (legWord r.program sl)) (Cat.flatW (legWord r.program gl))).PortsBelow
        wsP.length →
      PairLifts T P.X wsP (wsP ++ more)
        (Cat.wrapOcc r.program (leg i 0) k (Cat.flatW (legWord r.program sl)) (Cat.flatW (legWord r.program gl)))
        (.comp (Cat.readsAt r.program (leg i 0) 0 (Cat.flatW (legWord r.program sl)))
          (.comp (.occ k) (.select ((Cat.flatW (legWord r.program gl)).map P.X.letterOf))))
        (fixedPairSites (d := d) Cat leg r.program i (Cat.flatW (legWord r.program sl))
          (Cat.flatW (legWord r.program gl))) := by
    intro t sl gl k he hp
    unfold fixedPairSites
    exact pairLifts_comp (pairLifts_reflN more _ hp.1)
      (pairLifts_comp (pairLifts_reflN more (.occ k) trivial)
        (pairLifts_chain Cat r.program T wsP _ (leg i 0) hlg hemp _ _ (hfixL t sl gl he)))
  cases e with
  | fixed t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [evalNode, evalFixed, hk, Option.map_some, Option.some.injEq] at hc'
      subst hc'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hfixed t sl gl k (Or.inl rfl) hpb
  | fixedMap t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [evalNode, evalFixed, hk, Option.map_some, Option.some.injEq] at hc'
      subst hc'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hfixed t sl gl k (Or.inr rfl) hpb
  | detached t w =>
      simp only [pairNodeSites, Option.bind_some, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hdet t w rfl c c' hc hc' hEx
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc hc'
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact free _ rfl hpb
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc hc'
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact free _ rfl hpb
  | transport p w inv =>
      have hcc : c' = c := by
        have : evalNode Cat Ev K leg r legs envV i (.transport p w inv) =
            Cat.nodePlus r.program leg K legs envProgram i (.transport p w inv) := rfl
        rw [this, hc] at hc'; exact (Option.some.inj hc').symm
      subst hcc
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      have h1 : (CExpr.varKinds c').length = 1 := by
        simp only [PlusCatalogue.nodePlus] at hc
        split at hc
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · cases hc
      have := pairLifts_reflN (d := d) (T := T) (X := P.X) more c' hpb
      rw [h1] at this
      exact this
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact pairLifts_tensor (hinv a x x' xs hx hx' hxs (isSome_expandVars_tensor hEx).1)
        (hinv b y y' ys hy hy' hys (isSome_expandVars_tensor hEx).2)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact pairLifts_tensor (hinv a x x' xs hx hx' hxs (isSome_expandVars_tensor hEx).1)
        (hinv b y y' ys hy hy' hys (isSome_expandVars_tensor hEx).2)
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact pairLifts_comp (hinv a x x' xs hx hx' hxs (isSome_expandVars_comp hEx).1)
        (hinv m y y' ys hy hy' hys (isSome_expandVars_comp hEx).2)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact pairLifts_comp (hinv a x x' xs hx hx' hxs (isSome_expandVars_comp hEx).1)
        (hinv b y y' ys hy hy' hys (isSome_expandVars_comp hEx).2)
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus] at hc
      simp only [evalNode, PlusCatalogue.nodePlus] at hc'
      simp only [pairNodeSites] at hs
      exact hinv a c c' sx hc hc' hs hEx
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      simp only [pairNodeSites] at hs
      have := pairLifts_comp (hinv a x x' sx hx hx' hs (isSome_expandVars_comp hEx).1)
        (free _ (by simp [CExpr.varKinds]) hpb.2)
      simpa using this
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', dd', hdd', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      rw [hdd] at hdd'; cases hdd'
      simp only [pairNodeSites] at hs
      have := pairLifts_comp (hinv a x x' sx hx hx' hs (isSome_expandVars_comp hEx).1)
        (free _ (by simp [CExpr.varKinds]) hpb.2)
      simpa using this
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      simp only [pairNodeSites] at hs
      obtain ⟨p1, ⟨p2, -, p3⟩, p4⟩ := hpb
      have := pairLifts_comp (free _ (by simp [CExpr.varKinds]) p1) (pairLifts_comp
        (pairLifts_tensor (free _ (by simp [CExpr.varKinds]) p2) (pairLifts_tensor (hinv a x x' sx hx hx' hs
          (isSome_expandVars_tensor (isSome_expandVars_tensor (isSome_expandVars_comp
            (isSome_expandVars_comp hEx).2).1).2).1) (free _ (by simp [CExpr.varKinds]) p3)))
        (free _ (by simp [CExpr.varKinds]) p4))
      simpa using this
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      simp only [pairNodeSites] at hs
      obtain ⟨p1, ⟨p2, -⟩⟩ := hpb
      have := pairLifts_comp (free _ (by simp [CExpr.varKinds]) p1)
        (pairLifts_tensor (free _ (by simp [CExpr.varKinds]) p2) (hinv a x x' sx hx hx' hs
          (isSome_expandVars_tensor (isSome_expandVars_comp hEx).2).2))
      simpa using this
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨xR', hR', xL', hL', xJ', hJ', lR', hlR', lL', hlL', lJ', hlJ', cJ', hcJ', cR', hcR', cL', hcL',
        cLt', hcLt', cRt', hcRt', rfl⟩ := hc'
      rw [hlR] at hlR'; cases hlR'
      rw [hlL] at hlL'; cases hlL'
      rw [hlJ] at hlJ'; cases hlJ'
      rw [hcJ] at hcJ'; cases hcJ'
      rw [hcR] at hcR'; cases hcR'
      rw [hc_l] at hcL'; cases hcL'
      rw [hcLt] at hcLt'; cases hcLt'
      rw [hcRt] at hcRt'; cases hcRt'
      simp only [pairNodeSites, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hs
      obtain ⟨xLs, hxLs, xRs, hxRs, xJs, hxJs, rfl⟩ := hs
      obtain ⟨q12, ⟨⟨⟨q3, q4⟩, ⟨q5, q6⟩⟩, q7⟩, ⟨q8, ⟨-, q9⟩⟩, q10, q11⟩ := hpb
      have side : ∀ (t : ℕ) (wires tgt : List Item) {y y' : CExpr P.R.signature}
          {xs : List (Option ℕ) × List (Option (Fin d))}, envProgram t = some y → envV t = some y' →
          (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt
            y).PortsBelow wsP.length →
          (CExpr.expandVars P.X wsP (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1))
            (cJ.1.all (itemIsNode r.program)) wires tgt y)).isSome →
          rotSideSites Cat r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires
            tgt (envS t) = some xs →
          PairLifts T P.X wsP (wsP ++ more)
            (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt y)
            (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt
              y') xs := by
        intro t wires tgt y y' xs hy hy' hpy hey h1
        rw [sideE_eq_getD, sideE_eq_getD] at *
        unfold rotSideSites at h1
        cases hsc : Cat.sideConst r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program))
            wires tgt with
        | none =>
            rw [hsc] at h1
            simp only [Option.getD_none]
            rw [hsc] at hey
            exact hinv t y y' xs hy hy' h1 hey
        | some c0 =>
            rw [hsc, Option.some.injEq] at h1
            subst h1
            rw [hsc] at hpy
            simp only [Option.getD_some] at hpy ⊢
            exact pairLifts_reflN more c0 hpy
      have hG := (isSome_expandVars_tensor (isSome_expandVars_comp (isSome_expandVars_comp hEx).2).1).1
      have hhL := side tL _ _ hL hL' q4 (isSome_expandVars_tensor (isSome_expandVars_comp hG).1).2 hxLs
      have hhR := side tR _ _ hR hR' q5 (isSome_expandVars_tensor (isSome_expandVars_comp hG).2).1 hxRs
      have hhJ := hinv j xJ xJ' xJs hJ hJ' hxJs (isSome_expandVars_tensor (isSome_expandVars_tensor
        (isSome_expandVars_comp (isSome_expandVars_comp (isSome_expandVars_comp hEx).2).2).1).2).1
      have := pairLifts_comp (free _ (by simp [CExpr.varKinds]) q12) (pairLifts_comp
        (pairLifts_tensor (pairLifts_comp (pairLifts_tensor (free _ (by simp [CExpr.varKinds]) q3) hhL)
          (pairLifts_tensor hhR (free _ (by simp [CExpr.varKinds]) q6))) (free _ (by simp [CExpr.varKinds]) q7))
        (pairLifts_comp (pairLifts_tensor (free _ (by simp [CExpr.varKinds]) q8) (pairLifts_tensor hhJ (free _ (by simp [CExpr.varKinds]) q9)))
          (pairLifts_tensor (free _ (by simp [CExpr.varKinds]) q10) (free _ (by simp [CExpr.varKinds]) q11))))
      simpa [catSites_assoc] using this

end Nodes

/-! ## Along the nodes of a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) {RT : RecordDatum P.L}
  {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}

/-- **The sites of the comparison along the expressions of a record keep the start data of the private copies of the
readers**, when every node satisfies the hypotheses of `pairNodeSites_lifts`. -/
theorem jointFrom_lifts (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d))) (more : WordProgram)
    (hleg : ∀ i j o a, Cat.PB r.program (leg i j o a)) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hlg : ∀ i o a, a ∈ Cat.letters →
      LegOne (leg i 0 o a) ∧ outLettersC P.X (Cat.plusProgram r.program) (leg i 0 o a) = [P.X.letterOf a])
    (hfixL : ∀ i t s g, (r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g) →
      ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters)
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K (r.exprLegs K) env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' →
      (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome →
      PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c'' (isl c c'')) :
    ∀ (es : List ENode) (i : ℕ) acc, es = r.exprs.drop i → acc.1.length = acc.2.2.length →
      acc.2.1.length = acc.2.2.length → (∀ j x, acc.1.getD j none = some x → Cat.PB r.program x) →
      (∀ j c c' sx, acc.1.getD j none = some c → acc.2.1.getD j none = some c' → acc.2.2.getD j none = some sx →
        (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome → PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c' sx) →
      (∀ j x, (jointFrom Cat Ev K leg isl r (r.exprLegs K) i acc es).1.getD j none = some x → Cat.PB r.program x) ∧
      ∀ j c c' sx, (jointFrom Cat Ev K leg isl r (r.exprLegs K) i acc es).1.getD j none = some c →
        (jointFrom Cat Ev K leg isl r (r.exprLegs K) i acc es).2.1.getD j none = some c' →
        (jointFrom Cat Ev K leg isl r (r.exprLegs K) i acc es).2.2.getD j none = some sx →
        (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome → PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c' sx
  | [], _, _, _, _, _, hpb, hinv => ⟨hpb, hinv⟩
  | e :: rest, i, acc, hl, hn1, hn2, hpb, hinv => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h0 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hmem : e ∈ r.exprs := by
        have : e ∈ r.exprs.drop i := by rw [← hl]; exact List.mem_cons_self
        exact List.mem_of_mem_drop this
      have hrest : rest = r.exprs.drop (i + 1) := by rw [← List.drop_drop, ← hl]; rfl
      simp only [jointFrom]
      refine jointFrom_lifts r leg isl more hleg hwt hcov hlg hfixL hdet rest (i + 1) _ hrest (by simp [hn1])
        (by simp [hn2]) ?_ ?_
      · intro j x hx
        simp only at hx
        rw [getD_append_last] at hx
        split_ifs at hx with h1 h2
        · exact hpb j x hx
        · exact PlusCatalogue.pb_nodePlus leg hleg K (r.exprLegs K) _ (fun j c hc => hpb j c hc)
            (Record.exprLegs_inProgram K r hwt) i e (hcov e hmem) x hx
      · intro j c c' sx hc hc' hs hEc
        simp only at hc hc' hs
        rw [getD_append_last] at hc hc' hs
        by_cases hj : j < acc.1.length
        · rw [if_pos hj] at hc
          rw [if_pos (by omega)] at hc' hs
          exact hinv j c c' sx hc hc' hs hEc
        · by_cases hj2 : j = acc.1.length
          · rw [if_neg hj, if_pos hj2] at hc
            rw [if_neg (by omega), if_pos (by omega)] at hc' hs
            rw [hc, hc'] at hs
            have hpbc := PlusCatalogue.pb_nodePlus leg hleg K (r.exprLegs K) _ (fun j c hc => hpb j c hc)
              (Record.exprLegs_inProgram K r hwt) i e (hcov e hmem) c hc
            refine pairNodeSites_lifts Cat Ev K T r leg isl (r.exprLegs K) _ _ _ more hinv i e (hlg i)
              (fun t s g h => hfixL i t s g (by rw [he]; exact h)) ?_ hpbc hEc hc hc' hs
            intro t w htw c₁ c₃ h₁ h₃ hE₁
            subst htw
            simp only [evalNode] at h₃
            exact hdet i t w _ c₁ c₃ he h₁ h₃ hE₁
          · rw [if_neg hj, if_neg hj2] at hc
            cases hc

/-- **The sites of the comparison of `D⁺` with its evaluation keep the start data of the private copies of the
readers** at the root of a record, when the island sites keep them at every detached tree. -/
theorem pairLifts_siteFrom (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d))) (more : WordProgram)
    (L : ℕ → Prop)
    (hleg : ∀ i j o a, Cat.PB r.program (leg i j o a)) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hlg : ∀ i o a, a ∈ Cat.letters →
      LegOne (leg i 0 o a) ∧ outLettersC P.X (Cat.plusProgram r.program) (leg i 0 o a) = [P.X.letterOf a])
    (hfixL : ∀ i t s g, (r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g) →
      ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters)
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K (r.exprLegs K) env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' →
      (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome →
      PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c'' (isl c c''))
    {c c' : CExpr P.R.signature}
    (hc : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some c)
    (hc' : (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some c')
    (hE : (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome) :
    PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c'
      (siteFrom P.X (Cat.plusProgram r.program) L isl c c') := by
  have h1 := siteFrom_root Cat Ev K leg isl P.X (Cat.plusProgram r.program) L r (r.exprLegs K) hc hc' hE
  refine (jointFrom_lifts Cat Ev K T r leg isl more hleg hwt hcov hlg hfixL hdet r.exprs 0 ([], [], []) (by simp)
    rfl rfl (fun j x h => by simp at h) (fun j c c' sx h => by simp at h)).2 r.rootNode c c' _ ?_ ?_ h1 hE
  · rw [jointFrom_fst]; exact hc
  · rw [jointFrom_snd]; exact hc'

end Record

/-! ## The start data -/

section Start

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws ws' : WordProgram) {d : ℕ}

/-- **The private copy of a reader variable has the start datum of the public variable**: the same letter and the
same lift at the right lift `1`, at every label on it. -/
theorem varStart_of_pairLifts {c c' : CExpr R₀.signature} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : PairLifts T X ws ws' c c' s) (a₀ : Fin R₀.letters) {j v : ℕ} (hj : s.1[j]? = some (some v))
    {a : Fin R₀.letters} (hv : (CExpr.varKinds c)[v]? = some (some a)) (k : ℕ) :
    varStart T (outPC T X ws') a₀ c' (j, k) = varStart T (outPC T X ws) a₀ c (v, k) := by
  obtain ⟨k1, k2⟩ := h.2.2.2.2 j v a hj hv
  unfold varStart
  simp only
  rw [k1, hv, k2 1]

end Start

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingReach

/-!
# The flows agree at a fixed tensor read at its outputs (Section 14.10; proof of Lemma 14.23)

A fixed tensor of `D⁺` is the coupon `k` with its legs (`legChain`: a reader or a selection of the letter on a leg
carrying a variable, the identity of the letter elsewhere); its evaluation reads the coupon at all its outputs by one
selection. The private variables at the selection are those of the sources of the chain (`chainSrc`): the public
variable of every leg carrying a variable, and an added position at every identity leg.

The selection matches the output legs (`legsMatch_legChain`) when every kept selection variable carries the public
variable of its leg, the public variables read in range, and at every identity leg the private variable is the
position that the output of the coupon carries there. At a pair of the fixed tensor and its evaluation carrying the
variable invariant (`VarsInv`), the two flows then agree (`siteAt_fixed_varsInv`): the source legs and the coupon
are read at the same variables, the turn slots are empty on both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Legs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ}
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A leg of a fixed tensor**: a selection or a reader of its letter, or the identity of a port of its letter. -/
def LegShape (l : CExpr R₀.signature) (a : Letter) : Prop :=
  (l = .select [X.letterOf a] ∨ l = .read (X.letterOf a)) ∨
    ∃ p, l = .identity p ∧ (portWordAt ws p).map X.letterOf = [X.letterOf a]

variable {X ws}

theorem isReadLeg_of_legShape {l : CExpr R₀.signature} {a : Letter} (h : LegShape X ws l a) :
    (isReadLeg l = true ∧ CExpr.varKinds l = [some (X.letterOf a)]) ∨
      (isReadLeg l = false ∧ CExpr.varKinds l = [] ∧
        ∃ p, l = .identity p ∧ (portWordAt ws p).map X.letterOf = [X.letterOf a]) := by
  rcases h with (rfl | rfl) | ⟨p, rfl, hp⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, p, rfl, hp⟩

/-- **The selection matches the output legs of a chain**: every selection variable kept from a public variable
carries it, the public variables read in range, and at every identity leg the private variable is the position that
the output carries there. -/
theorem legsMatch_legChain (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (he0 : portWordAt ws e0 = [])
    (hlg : ∀ o a, LegShape X ws (lg o a) a) :
    ∀ (o : ℕ) (w : Word) (yv zs : List (Fin d)) (σ : TSel R₀.readerCount),
      yv.length = nVars (legChain lg (.identity e0) o w) → zs.length = w.length → w.length ≤ σ.length →
      (∀ j i : ℕ, (chainSrc (legChain lg (.identity e0) o w))[j]? = some (some i) → zs[j]? = yv[i]?) →
      (∀ (i : ℕ) (a : Fin R₀.letters), (CExpr.varKinds (legChain lg (.identity e0) o w))[i]? = some (some a) →
        ((yv[i]?).map Fin.val).getD 0 < R₀.readerCount a) →
      (∀ j : ℕ, (chainSrc (legChain lg (.identity e0) o w))[j]? = some none →
        ∃ s, σ[j]? = some s ∧ s.1 = X.letterOf (w.getD j (0, false)) ∧ (zs[j]?).map Fin.val = some s.2.val) →
      LegsMatch X ws (legChain lg (.identity e0) o w) (w.map X.letterOf) yv zs σ
  | o, [], yv, zs, σ, hyv, hzs, _, _, _, _ => by
      have h1 : yv = [] := List.eq_nil_of_length_eq_zero (by rw [hyv]; rfl)
      have h2 : zs = [] := List.eq_nil_of_length_eq_zero (by simpa using hzs)
      subst h1 h2
      exact he0
  | o, a :: rest, yv, zs, σ, hyv, hzs, hσ, hkept, hrange, hid => by
      obtain ⟨z, zs', rfl⟩ : ∃ z zs', zs = z :: zs' := by
        cases zs with
        | nil => simp at hzs
        | cons z zs' => exact ⟨z, zs', rfl⟩
      obtain ⟨s, σ', rfl⟩ : ∃ s σ', σ = s :: σ' := by
        cases σ with
        | nil => simp at hσ
        | cons s σ' => exact ⟨s, σ', rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hzs
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hσ
      have hnv : nVars (legChain lg (.identity e0) o (a :: rest)) =
          (CExpr.varKinds (lg o a)).length + nVars (legChain lg (.identity e0) (o + 1) rest) := by
        simp [legChain, nVars, CExpr.varKinds]
      have hvk : CExpr.varKinds (legChain lg (.identity e0) o (a :: rest)) =
          CExpr.varKinds (lg o a) ++ CExpr.varKinds (legChain lg (.identity e0) (o + 1) rest) := rfl
      simp only [legChain, List.map_cons]
      rcases isReadLeg_of_legShape (hlg o a) with ⟨hr, hk⟩ | ⟨hr, hk, p, hp, hpw⟩
      · -- a leg carrying a variable
        have hcs : chainSrc (legChain lg (.identity e0) o (a :: rest)) =
            some 0 :: shiftSrc 1 (chainSrc (legChain lg (.identity e0) (o + 1) rest)) := by
          simp [legChain, chainSrc, hr]
        obtain ⟨y0, yv', rfl⟩ : ∃ y0 yv', yv = y0 :: yv' := by
          cases yv with
          | nil => rw [hnv, hk] at hyv; simp at hyv; omega
          | cons y0 yv' => exact ⟨y0, yv', rfl⟩
        have hz : z = y0 := by
          have := hkept 0 0 (by rw [hcs]; rfl)
          simpa using this
        subst hz
        refine Or.inl ⟨(hlg o a).elim id (fun ⟨p, hp, _⟩ => by rw [hp] at hr; cases hr), ?_, yv', rfl, ?_⟩
        · have := hrange 0 (X.letterOf a) (by rw [hvk, hk]; rfl)
          simpa using this
        · refine legsMatch_legChain lg e0 he0 hlg (o + 1) rest yv' zs' σ' ?_ hzs hσ ?_ ?_ ?_
          · rw [hnv, hk] at hyv; simp at hyv; omega
          · intro j i hj
            have := hkept (j + 1) (i + 1) (by
              rw [hcs, List.getElem?_cons_succ]; simp [shiftSrc, List.getElem?_map, hj])
            simpa using this
          · intro i b hi
            have := hrange (i + 1) b (by rw [hvk, hk]; simpa using hi)
            simpa using this
          · intro j hj
            have := hid (j + 1) (by rw [hcs, List.getElem?_cons_succ]; simp [shiftSrc, List.getElem?_map, hj])
            simpa using this
      · -- an identity leg
        have hcs : chainSrc (legChain lg (.identity e0) o (a :: rest)) =
            none :: chainSrc (legChain lg (.identity e0) (o + 1) rest) := by
          simp [legChain, chainSrc, hr]
        obtain ⟨s₀, hs₀, hs1, hs2⟩ := hid 0 (by rw [hcs]; rfl)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs₀
        subst hs₀
        simp only [List.getD_cons_zero] at hs1
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hs2
        refine Or.inr ⟨⟨p, hp, hpw⟩, hs1, hs2, ?_⟩
        refine legsMatch_legChain lg e0 he0 hlg (o + 1) rest yv zs' σ' ?_ hzs hσ ?_ ?_ ?_
        · rw [hnv, hk] at hyv; simpa using hyv
        · intro j i hj
          have := hkept (j + 1) i (by rw [hcs, List.getElem?_cons_succ]; exact hj)
          simpa using this
        · intro i b hi
          exact hrange i b (by rw [hvk, hk]; simpa using hi)
        · intro j hj
          have := hid (j + 1) (by rw [hcs, List.getElem?_cons_succ]; exact hj)
          simpa using this

theorem legChain_ne_select (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (o : ℕ) (w : Word)
    (ls : List (Fin R₀.letters)) : legChain lg (.identity e0) o w ≠ .select ls := by
  cases w <;> simp [legChain]

theorem legChain_ne_table (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (o : ℕ) (w : Word)
    (l : ℕ) (s t : ℕ × Bool) : legChain lg (.identity e0) o w ≠ .table l s t := by
  cases w <;> simp [legChain]

/-- **The sources of a chain of legs are its variables**, one per leg. -/
theorem chainSrc_lt (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (hlg : ∀ o a, LegShape X ws (lg o a) a) :
    ∀ (o : ℕ) (w : Word) (j i : ℕ), (chainSrc (legChain lg (.identity e0) o w))[j]? = some (some i) →
      i < nVars (legChain lg (.identity e0) o w)
  | o, [], j, i, h => by simp [legChain, chainSrc] at h
  | o, a :: rest, j, i, h => by
      have hnv : nVars (legChain lg (.identity e0) o (a :: rest)) =
          (CExpr.varKinds (lg o a)).length + nVars (legChain lg (.identity e0) (o + 1) rest) := by
        simp [legChain, nVars, CExpr.varKinds]
      rw [hnv]
      rcases isReadLeg_of_legShape (hlg o a) with ⟨hr, hk⟩ | ⟨hr, hk, -⟩
      · simp only [legChain, chainSrc, hr, ↓reduceIte] at h
        rw [hk]
        cases j with
        | zero => simp at h; subst h; simp
        | succ j =>
            simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at h
            cases hj : (chainSrc (legChain lg (.identity e0) (o + 1) rest))[j]? with
            | none => rw [hj] at h; cases h
            | some x =>
                rw [hj] at h
                cases x with
                | none => simp at h
                | some i' =>
                    simp at h
                    have := chainSrc_lt lg e0 hlg (o + 1) rest j i' hj
                    simp; omega
      · simp only [legChain, chainSrc, hr, Bool.false_eq_true, ↓reduceIte] at h
        rw [hk]
        cases j with
        | zero => simp at h
        | succ j =>
            simp only [List.getElem?_cons_succ] at h
            have := chainSrc_lt lg e0 hlg (o + 1) rest j i h
            simp; omega

theorem length_chainSrc (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) :
    ∀ (o : ℕ) (w : Word), (chainSrc (legChain lg (.identity e0) o w)).length = w.length
  | o, [] => rfl
  | o, a :: rest => by
      simp only [legChain, chainSrc]
      split_ifs <;> simp [shiftSrc, length_chainSrc lg e0 (o + 1) rest]

variable (X ws) in
/-- **A chain of legs has no turn slot.** -/
theorem nTurns_legChain (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (hlg : ∀ o a, LegShape X ws (lg o a) a) :
    ∀ (o : ℕ) (w : Word), nTurns X ws letterCup (legChain lg (.identity e0) o w) = 0
  | o, [] => rfl
  | o, a :: rest => by
      simp only [legChain]
      rw [nTurns_tensor, nTurns_legChain letterCup lg e0 hlg (o + 1) rest]
      rcases hlg o a with (h | h) | ⟨p, h, -⟩ <;> rw [h] <;> rfl

end Legs

section Site

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **A chain of legs agrees with itself off the sites** over two programs with the same ports at its identities. -/
theorem sameOK_legChain (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (hlg : ∀ o a, LegShape X ws (lg o a) a)
    (hp : ∀ o a p, lg o a = .identity p → portWordAt ws' p = portWordAt ws p)
    (he0 : portWordAt ws' e0 = portWordAt ws e0) :
    ∀ (o : ℕ) (w : Word), SameOK X X' ws ws' letterCup letterCup' tabF tabF' (legChain lg (.identity e0) o w)
  | o, [] => ⟨he0, rfl⟩
  | o, a :: rest => by
      refine ⟨?_, sameOK_legChain lg e0 hlg hp he0 (o + 1) rest⟩
      rcases hlg o a with (h | h) | ⟨p, h, -⟩ <;> rw [h]
      · trivial
      · trivial
      · exact ⟨hp o a p h, rfl⟩

theorem slice_cons_split {α : Type} (l : List α) (i m n : ℕ) (h : i + m < l.length) :
    (l.drop i).take (m + (1 + n)) = (l.drop i).take m ++ l[i + m] :: (l.drop (i + m + 1)).take n := by
  rw [List.take_add, List.drop_drop, List.drop_eq_getElem_cons h, Nat.add_comm 1 n, List.take_succ_cons]

/-- **The flows agree at a fixed tensor read at its outputs** (the site condition at a fixed tensor of `D⁺`): the
coupon `k` with the legs `lg` on its source `U` and its target `V`, and its evaluation reading it at all outputs by one
selection, at a pair carrying the variable invariant, when the public variables of the output legs read in range and
at every identity leg the private variable is the position that the output of the coupon carries there. -/
theorem siteAt_fixed_varsInv (hlo : X'.letterOf = X.letterOf) (hact : ∀ u, act u 1 = 1) {Lt : ℕ → Prop}
    {isl : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (he0 : portWordAt ws e0 = [])
    (he0' : portWordAt ws' e0 = portWordAt ws e0) (hlg : ∀ o a, LegShape X ws (lg o a) a)
    (hp : ∀ o a p, lg o a = .identity p → portWordAt ws' p = portWordAt ws p)
    (k : Fin R₀.signature.coupons) (U V : Word) {y y' t t' : List (Fin d)} {vb vb' tb tb' : ℕ} (ρ : H)
    (σ : TSel R₀.readerCount)
    (hV : VarsInv X ws Lt (chainOrIsland isl) y y'
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf)))) vb vb')
    (hy : vb + nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
      (.comp (.occ k) (legChain lg (.identity e0) U.length V))) ≤ y.length)
    (hy' : vb' + nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
      (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf)))) ≤ y'.length)
    (hrange : ∀ (i : ℕ) (a : Fin R₀.letters),
      (CExpr.varKinds (legChain lg (.identity e0) U.length V))[i]? = some (some a) →
      ((y[vb + nVars (legChain lg (.identity e0) 0 U) + 1 + i]?).map Fin.val).getD 0 < R₀.readerCount a)
    (hid : ∀ yk : Fin d, y[vb + nVars (legChain lg (.identity e0) 0 U)]? = some yk →
      V.length ≤ (couponOutL ρ k (topCL code act (inPC T X ws) (outPC T X ws) (.occ k) [yk] ρ)
        (T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ
          (legChain lg (.identity e0) 0 U) ((y.drop vb).take (nVars (legChain lg (.identity e0) 0 U))) [] σ)).length ∧
      ∀ j : ℕ, (chainSrc (legChain lg (.identity e0) U.length V))[j]? = some none →
        ∃ s, (couponOutL ρ k (topCL code act (inPC T X ws) (outPC T X ws) (.occ k) [yk] ρ)
          (T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ
            (legChain lg (.identity e0) 0 U) ((y.drop vb).take (nVars (legChain lg (.identity e0) 0 U))) [] σ))[j]? =
            some s ∧ s.1 = X.letterOf (V.getD j (0, false)) ∧
          (y'[vb' + nVars (legChain lg (.identity e0) 0 U) + 1 + j]?).map Fin.val = some s.2.val) :
    SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF'
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf))))
      ((y.drop vb).take (nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
        (.comp (.occ k) (legChain lg (.identity e0) U.length V)))))
      ((y'.drop vb').take (nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
        (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf))))))
      ((t.drop tb).take (nTurns X ws letterCup (.comp (legChain lg (.identity e0) 0 U)
        (.comp (.occ k) (legChain lg (.identity e0) U.length V)))))
      ((t'.drop tb').take (nTurns X' ws' letterCup' (.comp (legChain lg (.identity e0) 0 U)
        (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf)))))) ρ σ := by
  set R₁ := legChain lg (.identity e0) 0 U with hR₁
  set R₂ := legChain lg (.identity e0) U.length V with hR₂
  obtain ⟨-, ⟨E, ps, hE⟩, -, hK⟩ := hV
  obtain ⟨⟨E₁, p₁, hE₁⟩, ⟨E₂, p₂, hE₂⟩⟩ := expandVars_comp_arms hE
  obtain ⟨⟨Eo, po, hEo⟩, -⟩ := expandVars_comp_arms hE₂
  -- the sites of the pair
  have hne1 : CExpr.comp R₁ (.comp (.occ k) R₂) ≠ .comp R₁ (.comp (.occ k) (.select (V.map X.letterOf))) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hne2 : CExpr.comp (.occ k) R₂ ≠ .comp (.occ k) (.select (V.map X.letterOf)) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hs1 : ¬ SpecL Lt (CExpr.comp R₁ (.comp (.occ k) R₂)) (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp only [CExpr.comp.injEq] at hb
    exact legChain_ne_table lg e0 0 U l s t hb.1
  have hs2 : ¬ SpecL Lt (CExpr.comp (.occ k) R₂) (.comp (.occ k) (.select (V.map X.letterOf))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp at hb
  have hps : pairSites X ws (SpecL Lt) (chainOrIsland isl) (.comp R₁ (.comp (.occ k) R₂))
      (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) =
      catSites (reflSrc X ws R₁, reflForced X ws R₁) (catSites (reflSrc X ws (.occ k), reflForced X ws (.occ k))
        (chainSrc R₂, chainForced R₂)) := by
    rw [pairSites_comp_ne hne1 hs1, pairSites_eq, pairSites_comp_ne hne2 hs2, pairSites_eq,
      pairSites_of_not (legChain_ne_select lg e0 _ V _ ∘ fun h => h) (by rintro ⟨l, s, t, e, hb, -⟩; cases hb)
        (by intro f g f' g' _ h; cases h) (by intro f g f' g' _ h; cases h)]
    rfl
  rw [hps] at hK
  obtain ⟨k1, k23⟩ := keptAt_cat hK
  obtain ⟨k2, k3⟩ := keptAt_cat k23
  have hl1 := length_vars_of_expandVars hE₁
  have hlo' := length_vars_of_expandVars hEo
  have hno : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  simp only [reflForced, reflSrc, List.length_replicate, List.length_map, List.length_range, hl1, hlo', hno] at k2 k3
  have hys₁ := keptAt_reflSrc_slice hE₁ k1
  -- the variable of the coupon
  have hnv : nVars (CExpr.comp R₁ (.comp (.occ k) R₂)) = nVars R₁ + (1 + nVars R₂) := by
    simp [nVars, CExpr.varKinds]; omega
  have hnv' : nVars (CExpr.comp R₁ (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf)))) =
      nVars R₁ + (1 + V.length) := by
    simp [nVars, CExpr.varKinds]; omega
  have hlt : vb + nVars R₁ < y.length := by rw [hnv] at hy; omega
  have hlt' : vb' + nVars R₁ < y'.length := by rw [hnv'] at hy'; omega
  have hk0 := k2 0 0 (by simp)
  simp only [Nat.add_zero] at hk0
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt'] at hk0
  have hyk : y'[vb' + nVars R₁] = y[vb + nVars R₁] := Option.some.inj hk0
  -- the slices
  have hT : nTurns X ws letterCup (.comp R₁ (.comp (.occ k) R₂)) = 0 := by
    rw [Evaluation.Odd.Record.nTurns_comp, Evaluation.Odd.Record.nTurns_comp, nTurns_legChain X ws letterCup lg e0 hlg, nTurns_legChain X ws letterCup lg e0 hlg]
    rfl
  have hT' : nTurns X' ws' letterCup' (.comp R₁ (.comp (CExpr.occ (S := R₀.signature) k)
      (.select (V.map X.letterOf)))) = 0 := by
    rw [Evaluation.Odd.Record.nTurns_comp, Evaluation.Odd.Record.nTurns_comp]
    have h1 : nTurns X' ws' letterCup' R₁ = 0 := by
      rw [(sameOK_letters hlo R₁ (sameOK_legChain (letterCup := letterCup) (letterCup' := letterCup')
        (tabF := tabF) (tabF' := tabF') lg e0 hlg hp he0' 0 U)).2.2.2]
      exact nTurns_legChain X ws letterCup lg e0 hlg 0 U
    rw [h1]; rfl
  rw [hT, hT', List.take_zero, List.take_zero, hnv, hnv', slice_cons_split y vb (nVars R₁) (nVars R₂) hlt,
    slice_cons_split y' vb' (nVars R₁) V.length hlt', ← hys₁, hyk]
  have h₁ : SameOK X X' ws ws' letterCup letterCup' tabF tabF' R₁ :=
    sameOK_legChain lg e0 hlg hp he0' 0 U
  have hlen₁ : ((y.drop vb).take (nVars R₁)).length = nVars R₁ := by
    simp; omega
  obtain ⟨hσ, hidv⟩ := hid _ (List.getElem?_eq_getElem hlt)
  refine siteAt_fixed hlo hact R₁ R₂ k (V.map X.letterOf) h₁ _ hlen₁ _ _ _ [] ρ σ ?_
  simp only [List.take_nil]
  refine legsMatch_legChain lg e0 he0 hlg U.length V _ _ _ ?_ ?_ hσ ?_ ?_ ?_
  · rw [hnv] at hy; rw [← hR₂]; simp; omega
  · rw [hnv'] at hy'; simp; omega
  · intro j i hj
    have hi := chainSrc_lt lg e0 hlg U.length V j i hj
    have hjl : j < V.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rwa [length_chainSrc] at this
    have := k3 j i hj
    rw [List.getElem?_take_of_lt hjl, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_drop]
    rw [show vb' + nVars R₁ + 1 + j = vb' + (nVars R₁ + 1) + j by omega,
      show vb + nVars R₁ + 1 + i = vb + (nVars R₁ + 1) + i by omega]
    exact this
  · intro i a hi
    have hil : i < nVars R₂ := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.getElem?_take_of_lt hil, List.getElem?_drop]
    exact hrange i a hi
  · intro j hj
    obtain ⟨s, h1, h2, h3⟩ := hidv j hj
    have hjl : j < V.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rwa [length_chainSrc] at this
    refine ⟨s, h1, h2, ?_⟩
    rw [List.getElem?_take_of_lt hjl, List.getElem?_drop]
    exact h3

/-- **The added positions of a fixed tensor stand in the sources of the roots**: the sources of the chain of its
output legs, past the variables of its source legs and of its coupon. -/
theorem srcIn_fixed {Lt : ℕ → Prop} {isl : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (k : Fin R₀.signature.coupons) (U V : Word)
    {y y' : List (Fin d)} {vb vb' : ℕ} (src : List (Option ℕ))
    (hV : VarsInv X ws Lt (chainOrIsland isl) y y'
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf)))) vb vb')
    (h : SrcIn src (pairSites X ws (SpecL Lt) (chainOrIsland isl)
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf))))).1 vb vb') :
    SrcIn src (chainSrc (legChain lg (.identity e0) U.length V))
      (vb + nVars (legChain lg (.identity e0) 0 U) + 1) (vb' + nVars (legChain lg (.identity e0) 0 U) + 1) := by
  set R₁ := legChain lg (.identity e0) 0 U with hR₁
  set R₂ := legChain lg (.identity e0) U.length V with hR₂
  obtain ⟨-, ⟨E, ps, hE⟩, -, -⟩ := hV
  obtain ⟨⟨E₁, p₁, hE₁⟩, ⟨E₂, p₂, hE₂⟩⟩ := expandVars_comp_arms hE
  obtain ⟨⟨Eo, po, hEo⟩, -⟩ := expandVars_comp_arms hE₂
  have hne1 : CExpr.comp R₁ (.comp (.occ k) R₂) ≠ .comp R₁ (.comp (.occ k) (.select (V.map X.letterOf))) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hne2 : CExpr.comp (.occ k) R₂ ≠ .comp (.occ k) (.select (V.map X.letterOf)) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hs1 : ¬ SpecL Lt (CExpr.comp R₁ (.comp (.occ k) R₂)) (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp only [CExpr.comp.injEq] at hb
    exact legChain_ne_table lg e0 0 U l s t hb.1
  have hs2 : ¬ SpecL Lt (CExpr.comp (.occ k) R₂) (.comp (.occ k) (.select (V.map X.letterOf))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp at hb
  rw [pairSites_comp_ne hne1 hs1, pairSites_eq, pairSites_comp_ne hne2 hs2, pairSites_eq,
    pairSites_of_not (legChain_ne_select lg e0 _ V _ ∘ fun h => h) (by rintro ⟨l, s, t, e, hb, -⟩; cases hb)
      (by intro f g f' g' _ h; cases h) (by intro f g f' g' _ h; cases h)] at h
  obtain ⟨-, h23⟩ := srcIn_cat h
  obtain ⟨-, h3⟩ := srcIn_cat h23
  have hl1 := length_vars_of_expandVars hE₁
  have hlo' := length_vars_of_expandVars hEo
  simp only [reflForced, reflSrc, List.length_replicate, List.length_map, List.length_range, hl1, hlo'] at h3
  exact h3

end Site


/-! ## The position at an identity leg -/

section IdLeg

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **A chain of legs has the top label `1`.** -/
theorem topCL_legChain (hact : ∀ u, act u 1 = 1) (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool)
    (hlg : ∀ o a, LegShape X ws (lg o a) a) :
    ∀ (o : ℕ) (w : Word) (vs : List (Fin d)) (ρ : H),
      topCL code act inProgram outP (legChain lg (.identity e0) o w) vs ρ = 1
  | o, [], _, _ => rfl
  | o, a :: rest, vs, ρ => by
      simp only [legChain, topCL]
      rw [topCL_legChain hact lg e0 hlg (o + 1) rest, hact]
      rcases hlg o a with (h | h) | ⟨p, h, -⟩ <;> rw [h] <;> rfl

theorem inLen_legShape {l : CExpr R₀.signature} {a : Letter} (h : LegShape X ws l a) : inLen ws l = 1 := by
  rcases h with (rfl | rfl) | ⟨p, rfl, hp⟩
  · rfl
  · rfl
  · show (portWordAt ws p).length = 1
    have := congrArg List.length hp
    simpa using this

/-- **The leaf of an identity leg carries the position of the input there**: the leg `j` of a chain of legs read on
the input `σ` is the leaf `ol + j`, and when it is an identity its letter carries the position `σ.pos j`. -/
theorem letterVals_legChain_identity (hact : ∀ u, act u 1 = 1) (lg : ℕ → Letter → CExpr R₀.signature)
    (e0 : ℕ × Bool) (hlg : ∀ o a, LegShape X ws (lg o a) a) (y t : List (Fin d)) :
    ∀ (o : ℕ) (w : Word) (vb tb ol : ℕ) (ρ : H) (σ : TSel R₀.readerCount) (j : ℕ), j < w.length →
      (∃ p, lg (o + j) (w.getD j (0, false)) = .identity p) →
      ((ol + j, 0), σ.pos j) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
        (legChain lg (.identity e0) o w) vb tb ol y t σ
  | o, [], _, _, _, _, _, j, hj, _ => by simp at hj
  | o, a :: rest, vb, tb, ol, ρ, σ, j, hj, ⟨p, hp⟩ => by
      simp only [legChain, letterVals, List.mem_append]
      rw [topCL_legChain hact lg e0 hlg (o + 1) rest, inLen_legShape (hlg o a), moveSel_one_take]
      cases j with
      | zero =>
          left
          simp only [Nat.add_zero, List.getD_cons_zero] at hp
          rw [hp]
          have hpw : (portWordAt ws p).length = 1 := by
            have h := hlg o a
            rw [hp] at h
            rcases h with (h | h) | ⟨q, hq, hq'⟩
            · cases h
            · cases h
            · cases hq; have := congrArg List.length hq'; simpa using this
          simp only [letterVals, leafVals, runSrc, lettersAt, hpw, List.mem_append, List.mem_map, List.mem_range]
          refine Or.inl ⟨0, Nat.one_pos, ?_⟩
          cases σ <;> simp [TSel.pos]
      | succ j =>
          right
          have hl1 : leafCount (lg o a) = 1 := by
            rcases hlg o a with (h | h) | ⟨q, h, -⟩ <;> rw [h] <;> rfl
          have := letterVals_legChain_identity hact lg e0 hlg y t (o + 1) rest
            (vb + nVars (lg o a)) (tb + nTurns X ws letterCup (lg o a)) (ol + leafCount (lg o a)) ρ (σ.drop 1) j
            (by simpa using hj) ⟨p, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hp⟩
          rw [hl1] at this ⊢
          have e1 : ol + 1 + j = ol + (j + 1) := by omega
          have e2 : TSel.pos (σ.drop 1) j = σ.pos (j + 1) := by
            simp [TSel.pos, List.getElem?_drop, Nat.add_comm 1 j]
          rw [e1, e2] at this
          exact this

/-- **A chain of legs keeps the letters of its input**, its variables read in range. -/
theorem letters_flowCL_legChain (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool)
    (hlg : ∀ o a, LegShape X ws (lg o a) a) :
    ∀ (o : ℕ) (w : Word) (ys ts : List (Fin d)) (ρ : H) (σ : TSel R₀.readerCount),
      ys.length = nVars (legChain lg (.identity e0) o w) →
      (∀ (i : ℕ) (a : Fin R₀.letters), (CExpr.varKinds (legChain lg (.identity e0) o w))[i]? = some (some a) →
        ((ys[i]?).map Fin.val).getD 0 < R₀.readerCount a) →
      TSel.letters σ = w.map X.letterOf →
      TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
        (legChain lg (.identity e0) o w) ys ts σ) = w.map X.letterOf
  | o, [], ys, ts, ρ, σ, _, _, hσ => by simpa [legChain, LiftedLetters.flowCL] using hσ
  | o, a :: rest, ys, ts, ρ, σ, hys, hrange, hσ => by
      have hnv : nVars (legChain lg (.identity e0) o (a :: rest)) =
          (CExpr.varKinds (lg o a)).length + nVars (legChain lg (.identity e0) (o + 1) rest) := by
        simp [legChain, nVars, CExpr.varKinds]
      have hvk : CExpr.varKinds (legChain lg (.identity e0) o (a :: rest)) =
          CExpr.varKinds (lg o a) ++ CExpr.varKinds (legChain lg (.identity e0) (o + 1) rest) := rfl
      obtain ⟨s₀, σ', rfl⟩ : ∃ s₀ σ', σ = s₀ :: σ' := by
        cases σ with
        | nil => simp at hσ
        | cons s₀ σ' => exact ⟨s₀, σ', rfl⟩
      simp only [TSel.letters, List.map_cons, List.cons.injEq] at hσ
      have hrest := letters_flowCL_legChain lg e0 hlg (o + 1) rest (ys.drop (nVars (lg o a)))
        (ts.drop (wordCoords ws X (turnCoords X letterCup ws) (lg o a)).length) ρ σ'
        (by rw [hnv] at hys; simp [nVars] at hys ⊢; omega)
        (fun i b hi => by
          have := hrange (nVars (lg o a) + i) b (by
            rw [hvk, List.getElem?_append_right (by simp [nVars])]; simpa [nVars] using hi)
          simpa [List.getElem?_drop] using this)
        hσ.2
      simp only [legChain, LiftedLetters.flowCL, inLen_legShape (hlg o a), List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, TSel.letters, List.map_append, List.map_cons]
      rw [show (List.map Sigma.fst (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
        (legChain lg (.identity e0) (o + 1) rest) (ys.drop (nVars (lg o a)))
        (ts.drop (wordCoords ws X (turnCoords X letterCup ws) (lg o a)).length) σ')) = rest.map X.letterOf from hrest]
      rcases hlg o a with (h | h) | ⟨p, h, -⟩
      · rw [h]
        obtain ⟨y0, ys', rfl⟩ : ∃ y0 ys', ys = y0 :: ys' := by
          cases ys with
          | nil => rw [hnv, h] at hys; simp [CExpr.varKinds] at hys; omega
          | cons y0 ys' => exact ⟨y0, ys', rfl⟩
        have h0 := hrange 0 (X.letterOf a) (by rw [hvk, h]; rfl)
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h0
        simp [LiftedLetters.flowCL, nVars, CExpr.varKinds, readsSel, h0, LiftedLetters.moveSel]
      · rw [h]
        obtain ⟨y0, ys', rfl⟩ : ∃ y0 ys', ys = y0 :: ys' := by
          cases ys with
          | nil => rw [hnv, h] at hys; simp [CExpr.varKinds] at hys; omega
          | cons y0 ys' => exact ⟨y0, ys', rfl⟩
        have h0 := hrange 0 (X.letterOf a) (by rw [hvk, h]; rfl)
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h0
        simp [LiftedLetters.flowCL, nVars, CExpr.varKinds, readsSel, h0]
      · rw [h]
        simp [LiftedLetters.flowCL, LiftedLetters.moveSel, hσ.1]

/-- **The output of a fixed tensor has the letters of its target** (the hypothesis `hσL` of `fixed_hid`): the coupons
output their letters, the coupon is typed by the words of its legs, the input has the letters of the source and the
variables of the source legs read in range. -/
theorem letters_fixedOut (hCL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (hlg : ∀ o a, LegShape X ws (lg o a) a)
    (k : Fin R₀.signature.coupons) (U V : Word)
    (hfw : R₀.signature.input k = U.map X.letterOf ∧ R₀.signature.output k = V.map X.letterOf)
    (ys : List (Fin d)) (hys : ys.length = nVars (legChain lg (.identity e0) 0 U))
    (hrange : ∀ (i : ℕ) (a : Fin R₀.letters), (CExpr.varKinds (legChain lg (.identity e0) 0 U))[i]? = some (some a) →
      ((ys[i]?).map Fin.val).getD 0 < R₀.readerCount a)
    (ρ : H) (σ : TSel R₀.readerCount) (hσ : TSel.letters σ = U.map X.letterOf) (g : RT.Perms) :
    TSel.letters (couponOutL ρ k g (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (legChain lg (.identity e0) 0 U) ys [] σ)) = V.map X.letterOf := by
  rw [hCL, hfw.2]
  rw [hfw.1]
  exact letters_flowCL_legChain lg e0 hlg 0 U ys [] ρ σ hys hrange hσ

end IdLeg


/-! ## The value at an identity leg of a fixed tensor -/

section FixedValue

variable {Q : PlusData} (Cat : PlusCatalogue Q) (K : RecordKit) (r : Record)
  {RT : RecordDatum Q.L} {G : Type} [Group G] {TL : LiftedLetters RT Q.R.letters G} {act : G → RT.Perms → RT.Perms}
  {code : RT.Perms ↪ Fin Q.labels}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = Q.R.readerCount a}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [Q.X.letterOf a, Q.X.letterOf (dualLetter a)]}
  {couponOutL : G → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → G → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {carries : Fin Q.R.signature.coupons → Bool}

/-- **The output of a fixed tensor at an identity leg is the value printed at that leg** (the value of the identity
legs of `siteAt_fixed_varsInv`): at a public reading of `D⁺` whose leaves have their facts at the root, the fixed
tensor `k` with its legs reached along the flow from its first leaf `oe`, the output of the coupon at the identity leg
`j` of its target is the value printed at the backward leg `kk` whose letter is the letter of that leg. -/
theorem fixed_identity_pos (hact : ∀ u, act u 1 = 1) (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (z t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) z)
    (hroot : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 z t [])
    (hrootS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 z t [])
    (lg : ℕ → Letter → CExpr Q.R.signature) (e0 : ℕ × Bool)
    (hlg : ∀ o a, LegShape Q.X (Record.tws Cat K r) (lg o a) a) (k : Fin Q.R.signature.coupons) (U V : Word)
    {vb tb oe : ℕ} {ρ : G} {σ : TSel Q.R.readerCount}
    (hsub : SubFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF carries z t
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V))) vb tb oe ρ σ
      (Record.plusD Cat K r) 0 0 0 1 [])
    (j : ℕ) (hj : j < V.length) (hid : ∃ p, lg (U.length + j) (V.getD j (0, false)) = .identity p)
    (kk : ℕ) (hkk : kk < (Record.bwdLegs Cat K r).length)
    (hlet : Record.bwdLegLetter Cat K r kk = (oe + leafCount (legChain lg (.identity e0) 0 U) + 1 + j, 0)) :
    TSel.pos (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ (.occ k) (vb + nVars (legChain lg (.identity e0) 0 U))
        (tb + nTurns Q.X (Record.tws Cat K r) letterCup (legChain lg (.identity e0) 0 U)) z t
        (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
          (Record.tws Cat K r) letterCup couponOutL tabF ρ (legChain lg (.identity e0) 0 U) vb tb z t σ)) j =
      (pvU z kk).val := by
  have hm := letterVals_legChain_identity (T := TL) (hreaders := hreaders) (code := code)
    (inProgram := inPC TL Q.X (Record.tws Cat K r)) (outP := outPC TL Q.X (Record.tws Cat K r)) (couponOutL := couponOutL)
    (letterCup := letterCup) (tabF := tabF) hact lg e0 hlg z t U.length V
    (vb + nVars (legChain lg (.identity e0) 0 U) + nVars (CExpr.occ (S := Q.R.signature) k))
    (tb + nTurns Q.X (Record.tws Cat K r) letterCup (legChain lg (.identity e0) 0 U) +
      nTurns Q.X (Record.tws Cat K r) letterCup (CExpr.occ (S := Q.R.signature) k))
    (oe + leafCount (legChain lg (.identity e0) 0 U) + leafCount (CExpr.occ (S := Q.R.signature) k)) ρ
    (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ (.occ k) (vb + nVars (legChain lg (.identity e0) 0 U))
        (tb + nTurns Q.X (Record.tws Cat K r) letterCup (legChain lg (.identity e0) 0 U)) z t
        (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
          (Record.tws Cat K r) letterCup couponOutL tabF ρ (legChain lg (.identity e0) 0 U) vb tb z t σ)) j hj hid
  have he : ((oe + leafCount (legChain lg (.identity e0) 0 U) + 1 + j, 0), TSel.pos (flowAt TL hreaders code act
      (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ (.occ k) (vb + nVars (legChain lg (.identity e0) 0 U))
        (tb + nTurns Q.X (Record.tws Cat K r) letterCup (legChain lg (.identity e0) 0 U)) z t
        (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
          (Record.tws Cat K r) letterCup couponOutL tabF ρ (legChain lg (.identity e0) 0 U) vb tb z t σ)) j) ∈
      letterVals TL hreaders code act
      (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X (Record.tws Cat K r) letterCup
      couponOutL tabF ρ (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      vb tb oe z t σ := by
    simp only [letterVals, List.mem_append]
    right; right
    simpa [leafCount, nVars, CExpr.varKinds] using hm
  have hroot' := letterVals_subFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r))
    (outPC TL Q.X (Record.tws Cat K r)) Q.X (Record.tws Cat K r) letterCup couponOutL tabF carries z t hsub _ he
  rw [← hlet] at hroot'
  exact (printsLegs_letterVal Cat K r TL code pvU hpv z t hR hroot hrootS kk hkk).2 _ hroot'

/-- **An added source of a chain of legs is an identity leg.** -/
theorem identity_of_chainSrc_none {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
    (lg : ℕ → Letter → CExpr S) (e0 : ℕ × Bool)
    (hlg : ∀ o a, (lg o a = .select [X.letterOf a] ∨ lg o a = .read (X.letterOf a)) ∨ ∃ p, lg o a = .identity p ∧
      (portWordAt ws p).map X.letterOf = [X.letterOf a]) :
    ∀ (o : ℕ) (w : Word) (j : ℕ), (chainSrc (legChain lg (.identity e0) o w))[j]? = some none →
      j < w.length ∧ ∃ p, lg (o + j) (w.getD j (0, false)) = .identity p
  | o, [], j, h => by simp [legChain, chainSrc] at h
  | o, a :: rest, j, h => by
      simp only [legChain, chainSrc] at h
      cases j with
      | zero =>
          rcases hlg o a with (h1 | h1) | ⟨p, h1, -⟩
          · simp [h1, isReadLeg] at h
          · simp [h1, isReadLeg] at h
          · exact ⟨by simp, p, by simpa using h1⟩
      | succ j =>
          split_ifs at h
          · simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at h
            cases hj : (chainSrc (legChain lg (.identity e0) (o + 1) rest))[j]? with
            | none => rw [hj] at h; cases h
            | some x =>
                rw [hj] at h
                cases x with
                | some _ => simp at h
                | none =>
                    obtain ⟨h1, p, h2⟩ := identity_of_chainSrc_none lg e0 hlg (o + 1) rest j hj
                    exact ⟨by simp; omega, p, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h2⟩
          · simp only [List.getElem?_cons_succ] at h
            obtain ⟨h1, p, h2⟩ := identity_of_chainSrc_none lg e0 hlg (o + 1) rest j h
            exact ⟨by simp; omega, p, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h2⟩

/-- **The values of the identity legs of a fixed tensor** (the hypothesis `hid` of `siteAt_fixed_varsInv`): at a
public reading of `D⁺` whose leaves have their facts at the root, a fixed tensor with its legs reached along the flow,
and the converted tuple `fillTuple dflt src z w` whose added positions hold the values printed at the legs of their
ranks, every identity leg of the target carries in the private tuple the position of the output of the coupon there,
when the added positions of the chain stand in `src`, the outputs have the letters of the target, and the ranks of the
added positions name the legs at their leaves (`bwdLegLetter_of_rank`). -/
theorem fixed_hid (hact : ∀ u, act u 1 = 1) (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (z t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) z)
    (hroot : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 z t [])
    (hrootS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 z t [])
    (lg : ℕ → Letter → CExpr Q.R.signature) (e0 : ℕ × Bool)
    (hlg : ∀ o a, LegShape Q.X (Record.tws Cat K r) (lg o a) a) (k : Fin Q.R.signature.coupons) (U V : Word)
    {vb vb' tb oe : ℕ} {ρ : G} {σ : TSel Q.R.readerCount}
    (hsub : SubFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF carries z t
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V))) vb tb oe ρ σ
      (Record.plusD Cat K r) 0 0 0 1 [])
    (dflt : Fin Q.labels) (src : List (Option ℕ)) (w : List (Fin Q.labels))
    (hw : ∀ j, src[j]? = some none → w[j]? = some (pvU z (addedRank src j)))
    (hsrc : SrcIn src (chainSrc (legChain lg (.identity e0) U.length V))
      (vb + nVars (legChain lg (.identity e0) 0 U) + 1) (vb' + nVars (legChain lg (.identity e0) 0 U) + 1))
    (cA : CExpr Q.R.signature) (srcA : List (Option ℕ))
    (hrank : ∀ j, src[j]? = some none → ∃ p, srcA[j]? = some (some p) ∧
      ∃ hk : addedRank src j < (Record.bwdLegs Cat K r).length,
        (((Record.bwdLegs Cat K r)[addedRank src j].1, 1), p) ∈ varLetters cA 0 0)
    (hsiteA : ∀ j, (chainSrc (legChain lg (.identity e0) U.length V))[j]? = some none → ∀ p,
      srcA[vb' + nVars (legChain lg (.identity e0) 0 U) + 1 + j]? = some (some p) →
        ((oe + leafCount (legChain lg (.identity e0) 0 U) + 1 + j, 1), p) ∈ varLetters cA 0 0)
    (yk : Fin Q.labels) (hyk : z[vb + nVars (legChain lg (.identity e0) 0 U)]? = some yk)
    (hσL : TSel.letters (couponOutL ρ k (topCL code act (inPC TL Q.X (Record.tws Cat K r))
        (outPC TL Q.X (Record.tws Cat K r)) (.occ k) [yk] ρ)
      (TL.flowCL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ (legChain lg (.identity e0) 0 U)
        ((z.drop vb).take (nVars (legChain lg (.identity e0) 0 U))) [] σ)) = V.map Q.X.letterOf) :
    V.length ≤ (couponOutL ρ k (topCL code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
        (.occ k) [yk] ρ)
      (TL.flowCL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ (legChain lg (.identity e0) 0 U)
        ((z.drop vb).take (nVars (legChain lg (.identity e0) 0 U))) [] σ)).length ∧
    ∀ j : ℕ, (chainSrc (legChain lg (.identity e0) U.length V))[j]? = some none →
      ∃ s, (couponOutL ρ k (topCL code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
          (.occ k) [yk] ρ)
        (TL.flowCL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
          (Record.tws Cat K r) letterCup couponOutL tabF ρ (legChain lg (.identity e0) 0 U)
          ((z.drop vb).take (nVars (legChain lg (.identity e0) 0 U))) [] σ))[j]? = some s ∧
        s.1 = Q.X.letterOf (V.getD j (0, false)) ∧
        ((fillTuple dflt src z w)[vb' + nVars (legChain lg (.identity e0) 0 U) + 1 + j]?).map Fin.val =
          some s.2.val := by
  set R₁ := legChain lg (.identity e0) 0 U with hR₁
  set σ₂ := couponOutL ρ k (topCL code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
      (.occ k) [yk] ρ)
    (TL.flowCL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF ρ R₁ ((z.drop vb).take (nVars R₁)) [] σ) with hσ₂
  have hlenσ : σ₂.length = V.length := by
    have := congrArg List.length hσL
    simpa using this
  refine ⟨hlenσ.ge, fun j hj => ?_⟩
  obtain ⟨hjl, hidl⟩ := identity_of_chainSrc_none (X := Q.X) (ws := Record.tws Cat K r) lg e0 hlg U.length V j hj
  have hjσ : j < σ₂.length := by omega
  refine ⟨σ₂[j], List.getElem?_eq_getElem hjσ, ?_, ?_⟩
  · have := congrArg (fun l => l[j]?) hσL
    simp only [TSel.letters, List.getElem?_map, List.getElem?_eq_getElem hjσ,
      List.getElem?_eq_getElem (show j < V.length from hjl), Option.map_some, Option.some.injEq] at this
    rw [this, List.getD_eq_getElem _ _ hjl]
  -- the private value
  have hsj := hsrc j none hj
  simp only [Option.map_none] at hsj
  have hpos : vb' + nVars R₁ + 1 + j = vb' + nVars R₁ + 1 + j := rfl
  have hfill : (fillTuple dflt src z w)[vb' + nVars R₁ + 1 + j]? = some (pvU z (addedRank src (vb' + nVars R₁ + 1 + j))) := by
    have hwj := hw _ hsj
    have hlt : vb' + nVars R₁ + 1 + j < w.length := (List.getElem?_eq_some_iff.mp hwj).1
    rw [getElem?_fillTuple_added dflt src z w hsj hlt, hwj]
  obtain ⟨hk, hlet⟩ := bwdLegLetter_of_rank Cat K r cA src srcA (vb' + nVars R₁ + 1 + j)
    (oe + leafCount R₁ + 1 + j) (hrank _ hsj) (hsiteA j hj)
  have hP := fixed_identity_pos Cat K r (carries := carries) (tabTurns := tabTurns) hact pvU hpv z t hR hroot hrootS
    lg e0 hlg k U V hsub j hjl hidl _ hk hlet
  rw [hfill, Option.map_some]
  congr 1
  rw [← hP]
  have hnt : nTurns Q.X (Record.tws Cat K r) letterCup R₁ = 0 := nTurns_legChain Q.X _ letterCup lg e0 hlg 0 U
  have htk : (z.drop (vb + nVars R₁)).take (nVars (CExpr.occ (S := Q.R.signature) k)) = [yk] := by
    have hlt : vb + nVars R₁ < z.length := (List.getElem?_eq_some_iff.mp hyk).1
    rw [show nVars (CExpr.occ (S := Q.R.signature) k) = 1 from rfl, List.drop_eq_getElem_cons hlt]
    simp only [List.take_succ_cons, List.take_zero]
    rw [List.getElem?_eq_getElem hlt] at hyk
    rw [Option.some.inj hyk]
  simp only [flowAt, LiftedLetters.flowCL]
  rw [← hR₁, hnt, List.take_zero, htk, ← hσ₂]
  simp [TSel.pos, List.getElem?_eq_getElem hjσ]

end FixedValue

end SymPlGH.Paper.Section14Record

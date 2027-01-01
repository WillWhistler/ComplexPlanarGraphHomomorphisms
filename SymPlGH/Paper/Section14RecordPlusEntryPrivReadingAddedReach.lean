module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingFixedLegs
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanks

/-!
# The added readers at the identity legs of a fixed tensor (Section 14.10; proof of Lemma 14.23)

The public expression with readers on the added legs agrees with the public expression except at the legs, where an
identity may become a reader (`LegRel LegUp`). Compared with the same private expression, it is read along every pair
reached from the roots (`PairReach`) in step (`addedReach`): at a reached pair `c`, `c'` there is a subterm `cA`
related to `c` at the legs, at the same leaves and the same private variables, whose pair with `c'` is good and whose
sources stand in the sources of the roots, its readers being readers of the root.

At a fixed tensor of `D⁺` reached in this way, every identity leg of its target whose private position is kept in the
comparison with readers on the added legs is kept from the variable of a reader at the leaf of that leg
(`siteA_fixed`; at the root of a record, `siteA_fixed_plusWith`): the hypothesis `hsiteA` of `fixed_hid`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram}
  {Lt : ℕ → Prop} {special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}

/-! ## Expressions related at the legs -/

theorem legUp_comp_inv {f g cA : CExpr S} (h : LegRel LegUp (.comp f g) cA) :
    ∃ fA gA, cA = .comp fA gA ∧ LegRel LegUp f fA ∧ LegRel LegUp g gA := by
  cases h with
  | plain hp => exact absurd hp (by simp [PlainLeaf])
  | leg hl => exact absurd hl.1 (by simp [IsLeaf])
  | comp hf hg => exact ⟨_, _, rfl, hf, hg⟩

theorem legUp_tensor_inv {f g cA : CExpr S} (h : LegRel LegUp (.tensor f g) cA) :
    ∃ fA gA, cA = .tensor fA gA ∧ LegRel LegUp f fA ∧ LegRel LegUp g gA := by
  cases h with
  | plain hp => exact absurd hp (by simp [PlainLeaf])
  | leg hl => exact absurd hl.1 (by simp [IsLeaf])
  | tensor hf hg => exact ⟨_, _, rfl, hf, hg⟩

theorem legUp_occ_inv {k : Fin S.coupons} {cA : CExpr S} (h : LegRel LegUp (.occ k) cA) : cA = .occ k := by
  cases h with
  | plain => rfl
  | leg hl =>
      rcases hl.2 with h | ⟨x, a, h, -⟩
      · exact h.symm
      · cases h

theorem legUp_select_inv {c : CExpr S} {ls : List (Fin n)} (h : LegRel LegUp c (.select ls)) : c = .select ls := by
  cases h with
  | plain => rfl
  | leg hl =>
      rcases hl.2 with h | ⟨x, a, -, h⟩
      · exact h
      · cases h

theorem leafCount_legUp {c cA : CExpr S} (h : LegRel LegUp c cA) : leafCount cA = leafCount c :=
  ((varFlags_legUp h 0).2.2.2).symm

/-- **A private table of a related arm is in `L`**, when the public arm has its tables in `L` and no site has a private
table outside `L`. -/
theorem tableL_of_sited {Site : CExpr S → CExpr S → Prop}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l) {f f' : CExpr S} (hf : Sited Site f f')
    (hT : f.TablesIn Lt) : ∀ l s t, f' = .table l s t → Lt l := by
  intro l s t he
  subst he
  cases hf with
  | refl => exact hT
  | site hS => exact hSiteT _ _ l s t hS rfl

/-! ## One step of the reach with readers on the added legs -/

/-- **The good pair and the sources pass to the arms of composites**, the private first arm not a table outside
`L`. -/
theorem srcA_comp {src : List (Option ℕ)} {fA gA f' g' : CExpr S}
    (hf' : ∀ l s t, f' = .table l s t → Lt l) {vb vb' : ℕ}
    (hg : LenGood X ws (SpecL Lt) special (.comp fA gA) (.comp f' g'))
    (hE : ∃ E ps, CExpr.expandVars X ws (.comp fA gA) = some (E, ps))
    (h : SrcIn src (pairSites X ws (SpecL Lt) special (.comp fA gA) (.comp f' g')).1 vb vb') :
    (LenGood X ws (SpecL Lt) special fA f' ∧ ∃ E ps, CExpr.expandVars X ws fA = some (E, ps)) ∧
      (LenGood X ws (SpecL Lt) special gA g' ∧ ∃ E ps, CExpr.expandVars X ws gA = some (E, ps)) ∧
      SrcIn src (pairSites X ws (SpecL Lt) special fA f').1 vb vb' ∧
      SrcIn src (pairSites X ws (SpecL Lt) special gA g').1 (vb + nVars fA) (vb' + nVars f') := by
  obtain ⟨E, ps, hE⟩ := hE
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_comp_arms hE
  by_cases he : CExpr.comp fA gA = .comp f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj he
    rw [pairSites_eq] at h
    rw [pairSites_eq, pairSites_eq]
    have hn : nVars (CExpr.comp fA gA) = nVars fA + nVars gA := nVars_comp_sites fA gA
    rw [reflSrc_eq_range hE, hn] at h
    obtain ⟨k1, k2⟩ := srcIn_refl_arms (nVars fA) (nVars gA) (reflSrc_eq_range hEf) (reflSrc_eq_range hEg)
      (Or.inl (by rw [reflSrc_eq_range hE, hn])) h
    exact ⟨⟨lenGood_self fA, _, _, hEf⟩, ⟨lenGood_self gA, _, _, hEg⟩, k1, k2⟩
  have hs : ¬ SpecL Lt (CExpr.comp fA gA) (.comp f' g') := by
    rintro ⟨l, s, t, e, hb, hl⟩
    obtain ⟨rfl, rfl⟩ := CExpr.comp.inj hb
    exact hl (hf' l s t rfl)
  obtain ⟨h1, h2⟩ := lenGood_comp_ne he hs hg
  rw [pairSites_comp_ne he hs] at h
  obtain ⟨k1, k2⟩ := srcIn_cat h
  obtain ⟨l1, l2, -⟩ := pairSites_ok fA f' h1 hEf
  rw [l1, l2] at k2
  exact ⟨⟨h1, _, _, hEf⟩, ⟨h2, _, _, hEg⟩, k1, k2⟩

/-- **The good pair and the sources pass to the arms of tensor products.** -/
theorem srcA_tensor {src : List (Option ℕ)} {fA gA f' g' : CExpr S} {vb vb' : ℕ}
    (hg : LenGood X ws (SpecL Lt) special (.tensor fA gA) (.tensor f' g'))
    (hE : ∃ E ps, CExpr.expandVars X ws (.tensor fA gA) = some (E, ps))
    (h : SrcIn src (pairSites X ws (SpecL Lt) special (.tensor fA gA) (.tensor f' g')).1 vb vb') :
    (LenGood X ws (SpecL Lt) special fA f' ∧ ∃ E ps, CExpr.expandVars X ws fA = some (E, ps)) ∧
      (LenGood X ws (SpecL Lt) special gA g' ∧ ∃ E ps, CExpr.expandVars X ws gA = some (E, ps)) ∧
      SrcIn src (pairSites X ws (SpecL Lt) special fA f').1 vb vb' ∧
      SrcIn src (pairSites X ws (SpecL Lt) special gA g').1 (vb + nVars fA) (vb' + nVars f') := by
  obtain ⟨E, ps, hE⟩ := hE
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_tensor_arms hE
  by_cases he : CExpr.tensor fA gA = .tensor f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj he
    rw [pairSites_eq] at h
    rw [pairSites_eq, pairSites_eq]
    have hn : nVars (CExpr.tensor fA gA) = nVars fA + nVars gA := nVars_tensor_sites fA gA
    rw [reflSrc_eq_range hE, hn] at h
    obtain ⟨k1, k2⟩ := srcIn_refl_arms (nVars fA) (nVars gA) (reflSrc_eq_range hEf) (reflSrc_eq_range hEg)
      (Or.inr (by rw [reflSrc_eq_range hE, hn])) h
    exact ⟨⟨lenGood_self fA, _, _, hEf⟩, ⟨lenGood_self gA, _, _, hEg⟩, k1, k2⟩
  have hs : ¬ SpecL Lt (CExpr.tensor fA gA) (.tensor f' g') := by
    rintro ⟨l, s, t, e, hb, -⟩
    cases hb
  obtain ⟨h1, h2⟩ := lenGood_tensor_ne he hs hg
  rw [pairSites_tensor_ne he hs] at h
  obtain ⟨k1, k2⟩ := srcIn_cat h
  obtain ⟨l1, l2, -⟩ := pairSites_ok fA f' h1 hEf
  rw [l1, l2] at k2
  exact ⟨⟨h1, _, _, hEf⟩, ⟨h2, _, _, hEg⟩, k1, k2⟩

/-! ## Chains of legs with readers on the added legs -/

/-- **A chain of reader, selection and identity legs**, closed by any expression. -/
def RSLegs : CExpr S → Prop
  | .tensor l rest => ((∃ x, l = .select [x]) ∨ (∃ x, l = .read x) ∨ ∃ p, l = .identity p) ∧ RSLegs rest
  | _ => True

/-- **A chain of legs related at the legs to a chain of fixed-tensor legs is a chain of reader, selection and identity
legs.** -/
theorem rsLegs_of_legUp {L₀ : ExactFieldPresentation} {R₀ : RecordDatum L₀} {X₀ : CompressedExpansion R₀.signature}
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (hlg : ∀ o a, LegShape X₀ ws (lg o a) a) :
    ∀ (o : ℕ) (w : Word) (C : CExpr R₀.signature), LegRel LegUp (legChain lg (.identity e0) o w) C → RSLegs C
  | o, [], C, h => by
      simp only [legChain] at h
      cases C with
      | tensor l r => cases h with
          | leg hu => rcases hu.2 with h | ⟨_, _, _, h⟩ <;> cases h
      | _ => trivial
  | o, a :: rest, C, h => by
      obtain ⟨lA, cA, rfl, hl, hr⟩ := legUp_tensor_inv h
      refine ⟨?_, rsLegs_of_legUp lg e0 hlg (o + 1) rest cA hr⟩
      have hleaf : ∀ {l' : CExpr R₀.signature}, LegRel LegUp (lg o a) l' →
          l' = lg o a ∨ ∃ x b, lg o a = .identity x ∧ l' = .read b := by
        intro l' h'
        rcases hlg o a with (he | he) | ⟨p, he, -⟩ <;> rw [he] at h' ⊢ <;> cases h' with
          | plain => exact Or.inl rfl
          | leg hu => rcases hu.2 with h1 | h1
                      · exact Or.inl h1.symm
                      · exact Or.inr h1
      rcases hleaf hl with rfl | ⟨x, b, -, rfl⟩
      · rcases hlg o a with (he | he) | ⟨p, he, -⟩ <;> rw [he]
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
        · exact Or.inr (Or.inr ⟨p, rfl⟩)
      · exact Or.inr (Or.inl ⟨b, rfl⟩)

/-- **A kept source of a chain of reader, selection and identity legs is the variable of the reader at its leaf.** -/
theorem varLetters_of_chainSrc : ∀ (C : CExpr S), RSLegs C → ∀ (j i vb o : ℕ),
    (chainSrc C)[j]? = some (some i) → ((o + j, 1), vb + i) ∈ varLetters C vb o
  | .tensor l rest, ⟨hl, hr⟩, j, i, vb, o, h => by
      rcases hl with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨p, rfl⟩
      · simp only [chainSrc, isReadLeg, ↓reduceIte] at h
        simp only [varLetters, List.mem_append]
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            left; simp
        | succ j =>
            right
            simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at h
            cases hj : (chainSrc rest)[j]? with
            | none => rw [hj] at h; cases h
            | some x =>
                rw [hj] at h
                cases x with
                | none => simp at h
                | some i' =>
                    simp only [Option.map_some, Option.some.injEq] at h
                    subst h
                    have := varLetters_of_chainSrc rest hr j i' (vb + nVars (CExpr.select (S := S) [x]))
                      (o + leafCount (CExpr.select (S := S) [x])) hj
                    have e1 : nVars (CExpr.select (S := S) [x]) = 1 := by simp [nVars, CExpr.varKinds]
                    have e2 : leafCount (CExpr.select (S := S) [x]) = 1 := rfl
                    rw [e1, e2] at this
                    rw [show o + (j + 1) = o + 1 + j by omega, show vb + (i' + 1) = vb + 1 + i' by omega]
                    exact this
      · simp only [chainSrc, isReadLeg, ↓reduceIte] at h
        simp only [varLetters, List.mem_append]
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            left; simp
        | succ j =>
            right
            simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map] at h
            cases hj : (chainSrc rest)[j]? with
            | none => rw [hj] at h; cases h
            | some x' =>
                rw [hj] at h
                cases x' with
                | none => simp at h
                | some i' =>
                    simp only [Option.map_some, Option.some.injEq] at h
                    subst h
                    have := varLetters_of_chainSrc rest hr j i' (vb + nVars (CExpr.read (S := S) x))
                      (o + leafCount (CExpr.read (S := S) x)) hj
                    have e1 : nVars (CExpr.read (S := S) x) = 1 := by simp [nVars, CExpr.varKinds]
                    have e2 : leafCount (CExpr.read (S := S) x) = 1 := rfl
                    rw [e1, e2] at this
                    rw [show o + (j + 1) = o + 1 + j by omega, show vb + (i' + 1) = vb + 1 + i' by omega]
                    exact this
      · simp only [chainSrc, isReadLeg, Bool.false_eq_true, ↓reduceIte] at h
        simp only [varLetters, List.mem_append]
        cases j with
        | zero => simp at h
        | succ j =>
            right
            simp only [List.getElem?_cons_succ] at h
            have := varLetters_of_chainSrc rest hr j i (vb + nVars (CExpr.identity (S := S) p))
              (o + leafCount (CExpr.identity (S := S) p)) h
            have e1 : nVars (CExpr.identity (S := S) p) = 0 := by simp [nVars, CExpr.varKinds]
            have e2 : leafCount (CExpr.identity (S := S) p) = 1 := rfl
            rw [e1, e2, Nat.add_zero] at this
            rw [show o + (j + 1) = o + 1 + j by omega]
            exact this
  | .comp _ _, _, j, i, vb, o, h => by simp [chainSrc] at h
  | .occ _, _, j, i, vb, o, h => by simp [chainSrc] at h
  | .read _, _, j, i, vb, o, h => by simp [chainSrc] at h
  | .select _, _, j, i, vb, o, h => by simp [chainSrc] at h
  | .table _ _ _, _, j, i, vb, o, h => by simp [chainSrc] at h
  | .identity _, _, j, i, vb, o, h => by simp [chainSrc] at h
  | .cup _, _, j, i, vb, o, h => by simp [chainSrc] at h
  | .cap _, _, j, i, vb, o, h => by simp [chainSrc] at h

/-- **Expressions related at the legs have sources of chains of the same length.** -/
theorem length_chainSrc_legUp : ∀ {C C' : CExpr S}, LegRel LegUp C C' → (chainSrc C').length = (chainSrc C).length
  | _, _, .plain _ => rfl
  | _, _, .leg ⟨hl, h⟩ => by
      rcases h with rfl | ⟨x, a, rfl, rfl⟩
      · rfl
      · rfl
  | _, _, .comp _ _ => rfl
  | _, _, .tensor (f := f) (f' := f') hf hg => by
      have ih := length_chainSrc_legUp hg
      simp only [chainSrc]
      split_ifs <;> simp [shiftSrc, ih]

end Generic

/-! ## The reach with readers on the added legs -/

section Reach

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **The pairs reached from the roots, read with readers on the added legs**: at every pair `c`, `c'` reached from
the roots `c₀`, `c₀'`, a public expression `cA₀` related to `c₀` at the legs, whose pair with `c₀'` is good and which
expands, has a subterm `cA` related to `c` at the legs, at the same leaves and private variables and at the public
variables `vbA`, whose pair with `c'` is good and which expands, with its sources standing in those of `cA₀`, `c₀'`,
and its readers readers of `cA₀`. -/
theorem addedReach {Lt : ℕ → Prop}
    {special : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l) {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H}
    {σ₀ : TSel R₀.readerCount} (h₀ : VarsInv X ws Lt special y y' c₀ c₀' 0 0)
    {cA₀ : CExpr R₀.signature} (hLU : LegRel LegUp c₀ cA₀)
    (hA₀ : LenGood X ws (SpecL Lt) special cA₀ c₀') (hEA₀ : ∃ E ps, CExpr.expandVars X ws cA₀ = some (E, ps))
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ∃ (cA : CExpr R₀.signature) (vbA : ℕ), LegRel LegUp c cA ∧ LenGood X ws (SpecL Lt) special cA c' ∧
      (∃ E ps, CExpr.expandVars X ws cA = some (E, ps)) ∧
      SrcIn (pairSites X ws (SpecL Lt) special cA₀ c₀').1 (pairSites X ws (SpecL Lt) special cA c').1 vbA vb' ∧
      ∀ e ∈ varLetters cA vbA lo, e ∈ varLetters cA₀ 0 0 := by
  induction h with
  | root => exact ⟨cA₀, 0, hLU, hA₀, hEA₀, fun j o hj => by simpa using hj, fun e he => he⟩
  | compL hp hf _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, -⟩ := legUp_comp_inv hl
      obtain ⟨-, -, hT, -⟩ := varsInv_reach hSiteT h₀ hp
      obtain ⟨⟨g1, e1⟩, -, s1, -⟩ := srcA_comp (tableL_of_sited hSiteT hf hT.1) hg hE hs
      exact ⟨fA, vbA, hlf, g1, e1, s1, fun e he => hv e (by simp only [varLetters, List.mem_append]; exact Or.inl he)⟩
  | compR hp hf _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, hlg⟩ := legUp_comp_inv hl
      obtain ⟨-, -, hT, -⟩ := varsInv_reach hSiteT h₀ hp
      obtain ⟨-, ⟨g2, e2⟩, -, s2⟩ := srcA_comp (tableL_of_sited hSiteT hf hT.1) hg hE hs
      refine ⟨gA, vbA + nVars fA, hlg, g2, e2, s2, fun e he => hv e ?_⟩
      simp only [varLetters, List.mem_append]
      right
      rw [leafCount_legUp hlf]
      exact he
  | tensorL _ _ _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, -⟩ := legUp_tensor_inv hl
      obtain ⟨⟨g1, e1⟩, -, s1, -⟩ := srcA_tensor hg hE hs
      exact ⟨fA, vbA, hlf, g1, e1, s1, fun e he => hv e (by simp only [varLetters, List.mem_append]; exact Or.inl he)⟩
  | tensorR _ _ _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, hlg⟩ := legUp_tensor_inv hl
      obtain ⟨-, ⟨g2, e2⟩, -, s2⟩ := srcA_tensor hg hE hs
      refine ⟨gA, vbA + nVars fA, hlg, g2, e2, s2, fun e he => hv e ?_⟩
      simp only [varLetters, List.mem_append]
      right
      rw [leafCount_legUp hlf]
      exact he

/-- **The added readers at the identity legs of a fixed tensor** (the hypothesis `hsiteA` of `fixed_hid`): at a fixed
tensor of `D⁺` with its legs reached from the roots, read with readers on the added legs from a public root `cA₀`
related to `c₀` at the legs, whose pair with `c₀'` is good and which expands, every identity leg `j` of the target
whose private position is kept in the comparison of `cA₀` with `c₀'` from the variable `p` has a reader of `cA₀` at
its leaf with the variable `p`. -/
theorem siteA_fixed {Lt : ℕ → Prop}
    {isl : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l) {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H}
    {σ₀ : TSel R₀.readerCount} (h₀ : VarsInv X ws Lt (chainOrIsland isl) y y' c₀ c₀' 0 0)
    {cA₀ : CExpr R₀.signature} (hLU : LegRel LegUp c₀ cA₀)
    (hA₀ : LenGood X ws (SpecL Lt) (chainOrIsland isl) cA₀ c₀')
    (hEA₀ : ∃ E ps, CExpr.expandVars X ws cA₀ = some (E, ps))
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (hlg : ∀ o a, LegShape X ws (lg o a) a)
    (k : Fin R₀.signature.coupons) (U V : Word)
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf))))
      vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ∀ j, (chainSrc (legChain lg (.identity e0) U.length V))[j]? = some none → ∀ p,
      (pairSites X ws (SpecL Lt) (chainOrIsland isl) cA₀ c₀').1[vb' + nVars (legChain lg (.identity e0) 0 U) + 1 + j]? =
        some (some p) →
      ((lo + leafCount (legChain lg (.identity e0) 0 U) + 1 + j, 1), p) ∈ varLetters cA₀ 0 0 := by
  intro j hj p hp
  set R₁ := legChain lg (.identity e0) 0 U with hR₁
  set R₂ := legChain lg (.identity e0) U.length V with hR₂
  obtain ⟨cA, vbA, hl, hg, ⟨E, ps, hE⟩, hs, hv⟩ := addedReach hSiteT h₀ hLU hA₀ hEA₀ h
  obtain ⟨R₁A, cA₂, rfl, hl₁, hl₂⟩ := legUp_comp_inv hl
  obtain ⟨oA, R₂A, rfl, hlo, hlr⟩ := legUp_comp_inv hl₂
  have hoA := legUp_occ_inv hlo
  subst hoA
  obtain ⟨⟨E₁, p₁, hE₁⟩, ⟨E₂, p₂, hE₂⟩⟩ := expandVars_comp_arms hE
  obtain ⟨⟨Eo, po, hEo⟩, -⟩ := expandVars_comp_arms hE₂
  have hR₂s : R₂A ≠ .select (V.map X.letterOf) := by
    intro he
    rw [he] at hlr
    exact legChain_ne_select lg e0 _ V _ (legUp_select_inv hlr)
  have hne1 : CExpr.comp R₁A (.comp (.occ k) R₂A) ≠ .comp R₁ (.comp (.occ k) (.select (V.map X.letterOf))) := by
    intro he; simp only [CExpr.comp.injEq] at he; exact hR₂s he.2.2
  have hne2 : CExpr.comp (.occ k) R₂A ≠ .comp (.occ k) (.select (V.map X.letterOf)) := by
    intro he; simp only [CExpr.comp.injEq, true_and] at he; exact hR₂s he
  have hs1 : ¬ SpecL Lt (CExpr.comp R₁A (.comp (.occ k) R₂A))
      (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp only [CExpr.comp.injEq] at hb
    exact legChain_ne_table lg e0 0 U l s t hb.1
  have hs2 : ¬ SpecL Lt (CExpr.comp (.occ k) R₂A) (.comp (.occ k) (.select (V.map X.letterOf))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp at hb
  obtain ⟨hg₁, -⟩ := lenGood_comp_ne hne1 hs1 hg
  rw [pairSites_comp_ne hne1 hs1, pairSites_comp_ne hne2 hs2, pairSites_eq,
    pairSites_of_not hR₂s (by rintro ⟨l, s, t, e, hb, -⟩; cases hb)
      (by intro f g f' g' _ h; cases h) (by intro f g f' g' _ h; cases h)] at hs
  obtain ⟨-, h23⟩ := srcIn_cat hs
  obtain ⟨-, h3⟩ := srcIn_cat h23
  obtain ⟨l1, l2, -⟩ := pairSites_ok R₁A R₁ hg₁ hE₁
  have hlo' := length_vars_of_expandVars hEo
  have hno : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  rw [l1, l2] at h3
  simp only [reflForced, reflSrc, List.length_replicate, List.length_map, List.length_range, hlo', hno] at h3
  -- the source of the leg `j` with readers on the added legs
  have hjl : j < (chainSrc R₂A).length := by
    rw [length_chainSrc_legUp hlr]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨o, ho⟩ : ∃ o, (chainSrc R₂A)[j]? = some o := ⟨_, List.getElem?_eq_getElem hjl⟩
  have hsrc := h3 j o ho
  rw [hp] at hsrc
  obtain ⟨i, rfl, hpi⟩ : ∃ i, o = some i ∧ p = i + (vbA + nVars R₁A + 1) := by
    cases o with
    | none => simp at hsrc
    | some i => exact ⟨i, rfl, by simpa using hsrc⟩
  have hm := varLetters_of_chainSrc R₂A (rsLegs_of_legUp lg e0 hlg U.length V R₂A hlr) j i
    (vbA + nVars R₁A + nVars (CExpr.occ (S := R₀.signature) k))
    (lo + leafCount R₁A + leafCount (CExpr.occ (S := R₀.signature) k)) ho
  apply hv
  simp only [varLetters, List.mem_append]
  right; right
  rw [leafCount_legUp hl₁, hno, hpi] at *
  have e2 : leafCount (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  rw [e2] at hm
  convert hm using 2 <;> omega

end Reach

/-! ## At the root of a record -/

section Record

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)
  {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {code : RT.Perms ↪ Fin Q.labels} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {X' : CompressedExpansion Q.R.signature} {ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [Q.X.letterOf a, Q.X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t : List (Fin Q.labels)} {Site : CExpr Q.R.signature → CExpr Q.R.signature → Prop}

/-- **The added readers at the identity legs of a fixed tensor of `D⁺`** (the hypothesis `hsiteA` of `fixed_hid`, with
`cA` the expression `D⁺` with readers on the added legs and `srcA` the sources of its comparison with the evaluation
expression): at a fixed tensor reached from the roots `D⁺`, evaluation expression, whose comparison with readers on the
added legs is a good pair, every identity leg `j` of the target whose private position is kept from the variable `p` has
a reader of `D⁺` with readers on the added legs at its leaf with the variable `p`. -/
theorem siteA_fixed_plusWith (starts : ℕ → ℕ → ℕ → Bool) {Lt : ℕ → Prop}
    {isl : CExpr Q.R.signature → CExpr Q.R.signature → List (Option ℕ) × List (Option (Fin Q.labels))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l) {ρ₀ : H} {σ₀ : TSel Q.R.readerCount}
    (h₀ : VarsInv Q.X (Record.tws Cat K r) Lt (chainOrIsland isl) y y' (Record.plusWith Cat starts K r).2
      (Record.evalWith Cat Ev K starts r).2 0 0)
    (hA₀ : LenGood Q.X (Record.tws Cat K r) (SpecL Lt) (chainOrIsland isl)
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2)
    (hEA₀ : ∃ E ps, CExpr.expandVars Q.X (Record.tws Cat K r)
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 = some (E, ps))
    (lg : ℕ → Letter → CExpr Q.R.signature) (e0 : ℕ × Bool)
    (hlg : ∀ o a, LegShape Q.X (Record.tws Cat K r) (lg o a) a)
    (k : Fin Q.R.signature.coupons) (U V : Word)
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel Q.R.readerCount}
    (h : PairReach T hreaders code act couponOutL Q.X X' (Record.tws Cat K r) ws' letterCup letterCup' tabF y t Site
      (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2 ρ₀ σ₀
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map Q.X.letterOf))))
      vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ∀ j, (chainSrc (legChain lg (.identity e0) U.length V))[j]? = some none → ∀ p,
      (siteFrom Q.X (Record.tws Cat K r) Lt isl (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2
        (Record.evalWith Cat Ev K starts r).2).1[vb' + nVars (legChain lg (.identity e0) 0 U) + 1 + j]? =
        some (some p) →
      ((lo + leafCount (legChain lg (.identity e0) 0 U) + 1 + j, 1), p) ∈
        varLetters (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 0 0 :=
  siteA_fixed hSiteT h₀ (plusWith_legUp Cat K r starts) hA₀ hEA₀ lg e0 hlg k U V h

end Record

end SymPlGH.Paper.Section14Record

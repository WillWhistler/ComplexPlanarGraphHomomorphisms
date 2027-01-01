module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingKept
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksIslands
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingAddedReach

/-!
# The places of the local tensors of an expression (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The local tensors with their legs of an expression (`wrapUnits`), each with the number of its first leaf and of its
first variable (`unitsPos`). When every variable stands in a local tensor with chains of legs (`UnitsOnly`), the listed
readouts with the positions of their first variables are the unforced local tensors with the numbers of their first
variables (`readoutUnits_unitsPos`), the reader of a leg carrying a variable stands at the letter `1` of its leaf
(`unitsPos_reader_out`, `unitsPos_reader_in`), and every reader is such a reader (`varLetters_unitsPos`). Expressions
that agree except at the legs, where an identity may become a reader, have their local tensors at the same leaves with
the same coupons and as many legs (`unitsPos_legUp`), and the second has all its variables in its local tensors when
these carry as many variables as it (`unitsOnly_legUp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **The local tensors with their legs of an expression, at their places**: the number of the first leaf and of the
first variable of each, in the order of `wrapUnits`. -/
def unitsPos : CExpr S → ℕ → ℕ → List (ℕ × ℕ × WrapUnit S)
  | .comp f g, vb, o =>
      match f, g with
      | f, .comp (.occ k) g' =>
          if isLegChain f && isLegChain g' then [(o, vb, (k, chainFlags f, chainFlags g'))]
          else unitsPos f vb o ++ unitsPos (.comp (.occ k) g') (vb + nVars f) (o + leafCount f)
      | f, g => unitsPos f vb o ++ unitsPos g (vb + nVars f) (o + leafCount f)
  | .tensor f g, vb, o => unitsPos f vb o ++ unitsPos g (vb + nVars f) (o + leafCount f)
  | _, _, _ => []

theorem unitsPos_tensor (f g : CExpr S) (vb o : ℕ) :
    unitsPos (.tensor f g) vb o = unitsPos f vb o ++ unitsPos g (vb + nVars f) (o + leafCount f) := rfl

theorem unitsPos_comp_of_not {f g : CExpr S} (hg : ∀ k g', g ≠ .comp (.occ k) g') (vb o : ℕ) :
    unitsPos (.comp f g) vb o = unitsPos f vb o ++ unitsPos g (vb + nVars f) (o + leafCount f) := by
  cases g with
  | comp a b =>
      cases a with
      | occ k => exact absurd rfl (hg k b)
      | _ => rfl
  | _ => rfl

theorem unitsPos_comp_occ (f : CExpr S) (k : Fin S.coupons) (g' : CExpr S) (vb o : ℕ) :
    unitsPos (.comp f (.comp (.occ k) g')) vb o =
      if isLegChain f && isLegChain g' then [(o, vb, (k, chainFlags f, chainFlags g'))]
      else unitsPos f vb o ++ unitsPos (.comp (.occ k) g') (vb + nVars f) (o + leafCount f) := rfl

theorem unitsPos_leaf {c : CExpr S} (hc : IsLeaf c) (vb o : ℕ) : unitsPos c vb o = [] := by
  cases c <;> first | rfl | exact absurd hc id

/-- **The local tensors at their places are the local tensors.** -/
theorem unitsPos_map : ∀ (c : CExpr S) (vb o : ℕ), (unitsPos c vb o).map (fun t => t.2.2) = wrapUnits c := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro vb o
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        rw [unitsPos_comp_occ]
        simp only [wrapUnits]
        split_ifs with h
        · rfl
        · rw [List.map_append, ihf, ihg]
      · have hg' : ∀ k g', g ≠ .comp (.occ k) g' := fun k g' e => hg ⟨k, g', e⟩
        rw [unitsPos_comp_of_not hg', wrapUnits_comp_of_not hg', List.map_append, ihf, ihg]
  | tensor f g ihf ihg =>
      intro vb o
      rw [unitsPos_tensor, wrapUnits_tensor, List.map_append, ihf, ihg]
  | _ => intro vb o; rfl

theorem length_unitsPos (c : CExpr S) (vb o : ℕ) : (unitsPos c vb o).length = (wrapUnits c).length := by
  rw [← unitsPos_map c vb o, List.length_map]

/-! ## Chains of legs -/

theorem leafCount_legChain_of {g : CExpr S} : isLegChain g = true → leafCount g = (chainFlags g).length + 1 := by
  induction g with
  | identity _ => intro _; rfl
  | tensor l rest _ ihr =>
      intro h
      simp only [isLegChain, Bool.and_eq_true] at h
      have hl : leafCount l = 1 := by cases l <;> simp_all [legPiece, leafCount]
      simp only [leafCount, chainFlags, List.length_cons, ihr h.2, hl]
      omega
  | _ => intro h; simp [isLegChain] at h

theorem nVars_legChainOne {g : CExpr S} : LegChainOne g → nVars g = (chainFlags g).count true := by
  induction g with
  | identity _ => intro _; rfl
  | tensor l rest _ ihr =>
      intro h
      obtain ⟨⟨-, hn⟩, hr⟩ := h
      rw [nVars_tensor_add, hn, ihr hr]
      simp only [chainFlags, List.count_cons]
      cases isReadLeg l <;> simp <;> omega
  | _ => intro h; exact h.elim

theorem isLegChain_of_legChainOne {g : CExpr S} : LegChainOne g → isLegChain g = true := by
  induction g with
  | identity _ => intro _; rfl
  | tensor l rest _ ihr =>
      intro h
      simp only [isLegChain, h.1.1, ihr h.2, Bool.and_self]
  | _ => intro h; exact h.elim

/-- **The reader of a leg of a chain carrying a variable** stands at the letter `1` of its leaf. -/
theorem legChain_reader : ∀ {g : CExpr S}, LegChainOne g → ∀ (o' vb o : ℕ), (chainFlags g).getD o' false = true →
    ((o + o', 1), vb + ((chainFlags g).take o').count true) ∈ varLetters g vb o
  | .identity _, _, o', _, _, h => by simp [chainFlags] at h
  | .tensor l rest, ⟨⟨hp, hn⟩, hr⟩, o', vb, o, h => by
      have hl : leafCount l = 1 := by cases l <;> simp_all [legPiece, leafCount]
      simp only [varLetters, List.mem_append]
      cases o' with
      | zero =>
          left
          simp only [chainFlags, List.getD_cons_zero] at h
          rw [h] at hn
          simp only [chainFlags, List.take_zero, List.count_nil, Nat.add_zero]
          cases l with
          | read b => simp [varLetters]
          | select ls =>
              have h1 : ls.length = 1 := by simpa [nVars, CExpr.varKinds] using hn
              simp [varLetters, h1]
          | _ => simp [isReadLeg] at h
      | succ o' =>
          right
          simp only [chainFlags, List.getD_cons_succ] at h
          have := legChain_reader hr o' (vb + nVars l) (o + leafCount l) h
          have e1 : o + (o' + 1) = o + leafCount l + o' := by rw [hl]; omega
          have e2 : vb + ((chainFlags (CExpr.tensor l rest)).take (o' + 1)).count true =
              vb + nVars l + ((chainFlags rest).take o').count true := by
            simp only [chainFlags, List.take_succ_cons, List.count_cons, hn]
            rcases Bool.eq_false_or_eq_true (isReadLeg l) with hb | hb <;> simp [hb] <;> omega
          rw [e1, e2]
          exact this
  | .comp _ _, h, _, _, _, _ | .occ _, h, _, _, _, _ | .read _, h, _, _, _, _ | .select _, h, _, _, _, _
  | .table _ _ _, h, _, _, _, _ | .cup _, h, _, _, _, _ | .cap _, h, _, _, _, _ => h.elim

/-- **Every reader of a chain of legs** is the reader of a leg carrying a variable, at the letter `1` of its leaf. -/
theorem legChain_reader_inv : ∀ {g : CExpr S}, LegChainOne g → ∀ (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ),
    (x, v) ∈ varLetters g vb o → ∃ o', (chainFlags g).getD o' false = true ∧ x = (o + o', 1) ∧
      v = vb + ((chainFlags g).take o').count true
  | .identity _, _, _, _, _, _, h => by simp [varLetters] at h
  | .tensor l rest, ⟨⟨hp, hn⟩, hr⟩, vb, o, x, v, h => by
      have hl : leafCount l = 1 := by cases l <;> simp_all [legPiece, leafCount]
      simp only [varLetters, List.mem_append] at h
      rcases h with h | h
      · refine ⟨0, ?_⟩
        cases l with
        | read b =>
            simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [chainFlags, isReadLeg]
        | select ls =>
            have h1 : ls.length = 1 := by simpa [nVars, CExpr.varKinds, isReadLeg] using hn
            simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq, h1] at h
            obtain ⟨j, hj, rfl, rfl⟩ := h
            obtain rfl : j = 0 := by omega
            simp [chainFlags, isReadLeg]
        | identity _ => simp [varLetters] at h
        | _ => simp [legPiece] at hp
      · obtain ⟨o', h1, h2, h3⟩ := legChain_reader_inv hr _ _ x v h
        have hx : x = (o + (o' + 1), 1) := by
          rw [h2, hl, Nat.add_assoc, Nat.add_comm 1 o']
        have hv : v = vb + ((chainFlags (CExpr.tensor l rest)).take (o' + 1)).count true := by
          rw [h3]
          simp only [chainFlags, List.take_succ_cons, List.count_cons, hn]
          rcases Bool.eq_false_or_eq_true (isReadLeg l) with hb | hb <;> simp [hb] <;> omega
        exact ⟨o' + 1, by simpa [chainFlags] using h1, hx, hv⟩
  | .comp _ _, h, _, _, _, _, _ | .occ _, h, _, _, _, _, _ | .read _, h, _, _, _, _, _
  | .select _, h, _, _, _, _, _ | .table _ _ _, h, _, _, _, _, _ | .cup _, h, _, _, _, _, _
  | .cap _, h, _, _, _, _, _ => h.elim

/-! ## Expressions whose variables stand in local tensors -/

/-- **The local tensors carry all the variables** of an expression whose variables stand in local tensors. -/
theorem sum_nVars_unitsOnly (c : CExpr S) (h : UnitsOnly c) : ((wrapUnits c).map WrapUnit.nVars).sum = nVars c := by
  have e := congrArg List.length (kinds_unitsOnly c h)
  rw [List.length_map, List.length_flatMap] at e
  unfold nVars
  rw [e]
  congr 1
  exact List.map_congr_left fun u _ => (length_unitBits u).symm

theorem unitsPos_vb_le : ∀ (c : CExpr S) (vb o : ℕ), ∀ t ∈ unitsPos c vb o, vb ≤ t.2.1 := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro vb o t ht
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        rw [unitsPos_comp_occ] at ht
        split_ifs at ht
        · simp only [List.mem_singleton] at ht; subst ht; exact le_rfl
        · rcases List.mem_append.mp ht with ht | ht
          · exact ihf vb o t ht
          · have := ihg _ _ t ht; omega
      · have hg' : ∀ k g', g ≠ .comp (.occ k) g' := fun k g' e => hg ⟨k, g', e⟩
        rw [unitsPos_comp_of_not hg'] at ht
        rcases List.mem_append.mp ht with ht | ht
        · exact ihf vb o t ht
        · have := ihg _ _ t ht; omega
  | tensor f g ihf ihg =>
      intro vb o t ht
      rw [unitsPos_tensor] at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ihf vb o t ht
      · have := ihg _ _ t ht; omega
  | _ => intro vb o t ht; simp [unitsPos] at ht

/-- **The listed readouts with the positions of their first variables** are the unforced local tensors with the
numbers of their first variables, in an expression whose variables stand in local tensors. -/
theorem readoutUnits_unitsPos (fc : Fin S.coupons → Bool) : ∀ (c : CExpr S), UnitsOnly c → ∀ (vb o off : ℕ),
    readoutUnits fc off (wrapUnits c) =
      ((unitsPos c vb o).filter (fun t => !fc t.2.2.1)).map (fun t => (t.2.1 - vb + off, t.2.2)) := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro h vb o off
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        obtain ⟨h1, h2, -, -⟩ := h
        rw [unitsPos_comp_occ]
        simp only [wrapUnits, h1, h2, Bool.and_self, ↓reduceIte, readoutUnits, List.append_nil]
        cases hk : fc k <;> simp [hk]
      · have hg' : ∀ k g', g ≠ .comp (.occ k) g' := fun k g' e => hg ⟨k, g', e⟩
        obtain ⟨h1, h2⟩ := (unitsOnly_comp_of_not hg').mp h
        rw [unitsPos_comp_of_not hg', wrapUnits_comp_of_not hg', readoutUnits_append, ihf h1 vb o off,
          ihg h2 (vb + nVars f) (o + leafCount f), sum_nVars_unitsOnly f h1, List.filter_append, List.map_append]
        congr 1
        refine List.map_congr_left fun t ht => ?_
        have := unitsPos_vb_le g _ _ t (List.mem_of_mem_filter ht)
        simp only [Prod.mk.injEq, and_true]
        omega
  | tensor f g ihf ihg =>
      intro h vb o off
      obtain ⟨h1, h2⟩ := h
      rw [unitsPos_tensor, wrapUnits_tensor, readoutUnits_append, ihf h1 vb o off,
        ihg h2 (vb + nVars f) (o + leafCount f), sum_nVars_unitsOnly f h1, List.filter_append, List.map_append]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have := unitsPos_vb_le g _ _ t (List.mem_of_mem_filter ht)
      simp only [Prod.mk.injEq, and_true]
      omega
  | _ => intro _ vb o off; rfl

/-- **The reader of a target leg carrying a variable of a local tensor** stands at the letter `1` of its leaf, in an
expression whose variables stand in local tensors. -/
theorem unitsPos_reader_out : ∀ (c : CExpr S), UnitsOnly c → ∀ (vb o : ℕ), ∀ t ∈ unitsPos c vb o, ∀ o',
    t.2.2.2.2.getD o' false = true →
      ((t.1 + t.2.2.2.1.length + 2 + o', 1), t.2.1 + t.2.2.2.1.count true + 1 + (t.2.2.2.2.take o').count true) ∈
        varLetters c vb o := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro h vb o t ht o' ho
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        obtain ⟨h1, h2, h3, h4⟩ := h
        rw [unitsPos_comp_occ] at ht
        simp only [h1, h2, Bool.and_self, ↓reduceIte, List.mem_singleton] at ht
        subst ht
        simp only at ho ⊢
        have hno : nVars (CExpr.occ (S := S) k) = 1 := rfl
        have hlo : leafCount (CExpr.occ (S := S) k) = 1 := rfl
        have hr := legChain_reader h4 o' (vb + nVars f + nVars (CExpr.occ (S := S) k))
          (o + leafCount f + leafCount (CExpr.occ (S := S) k)) ho
        have hmem : ((o + leafCount f + leafCount (CExpr.occ (S := S) k) + o', 1),
            vb + nVars f + nVars (CExpr.occ (S := S) k) + ((chainFlags g').take o').count true) ∈
            varLetters (CExpr.comp f (.comp (.occ k) g')) vb o := by
          simp only [varLetters, List.mem_append]
          exact Or.inr (Or.inr (by simpa only [Nat.add_assoc] using hr))
        have e1 : o + leafCount f + leafCount (CExpr.occ (S := S) k) + o' = o + (chainFlags f).length + 2 + o' := by
          rw [hlo, leafCount_legChain_of h1]; omega
        have e2 : vb + nVars f + nVars (CExpr.occ (S := S) k) + ((chainFlags g').take o').count true =
            vb + (chainFlags f).count true + 1 + ((chainFlags g').take o').count true := by
          rw [hno, nVars_legChainOne h3]
        rw [e1, e2] at hmem
        exact hmem
      · have hg' : ∀ k g', g ≠ .comp (.occ k) g' := fun k g' e => hg ⟨k, g', e⟩
        obtain ⟨h1, h2⟩ := (unitsOnly_comp_of_not hg').mp h
        rw [unitsPos_comp_of_not hg'] at ht
        simp only [varLetters, List.mem_append]
        rcases List.mem_append.mp ht with ht | ht
        · exact Or.inl (ihf h1 vb o t ht o' ho)
        · exact Or.inr (ihg h2 _ _ t ht o' ho)
  | tensor f g ihf ihg =>
      intro h vb o t ht o' ho
      obtain ⟨h1, h2⟩ := h
      rw [unitsPos_tensor] at ht
      simp only [varLetters, List.mem_append]
      rcases List.mem_append.mp ht with ht | ht
      · exact Or.inl (ihf h1 vb o t ht o' ho)
      · exact Or.inr (ihg h2 _ _ t ht o' ho)
  | _ => intro _ vb o t ht; simp [unitsPos] at ht

/-- **The reader of a source leg carrying a variable of a local tensor** stands at the letter `1` of its leaf, in an
expression whose variables stand in local tensors. -/
theorem unitsPos_reader_in : ∀ (c : CExpr S), UnitsOnly c → ∀ (vb o : ℕ), ∀ t ∈ unitsPos c vb o, ∀ o',
    t.2.2.2.1.getD o' false = true →
      ((t.1 + o', 1), t.2.1 + (t.2.2.2.1.take o').count true) ∈ varLetters c vb o := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro h vb o t ht o' ho
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        obtain ⟨h1, h2, h3, h4⟩ := h
        rw [unitsPos_comp_occ] at ht
        simp only [h1, h2, Bool.and_self, ↓reduceIte, List.mem_singleton] at ht
        subst ht
        simp only at ho ⊢
        simp only [varLetters, List.mem_append]
        exact Or.inl (legChain_reader h3 o' vb o ho)
      · have hg' : ∀ k g', g ≠ .comp (.occ k) g' := fun k g' e => hg ⟨k, g', e⟩
        obtain ⟨h1, h2⟩ := (unitsOnly_comp_of_not hg').mp h
        rw [unitsPos_comp_of_not hg'] at ht
        simp only [varLetters, List.mem_append]
        rcases List.mem_append.mp ht with ht | ht
        · exact Or.inl (ihf h1 vb o t ht o' ho)
        · exact Or.inr (ihg h2 _ _ t ht o' ho)
  | tensor f g ihf ihg =>
      intro h vb o t ht o' ho
      obtain ⟨h1, h2⟩ := h
      rw [unitsPos_tensor] at ht
      simp only [varLetters, List.mem_append]
      rcases List.mem_append.mp ht with ht | ht
      · exact Or.inl (ihf h1 vb o t ht o' ho)
      · exact Or.inr (ihg h2 _ _ t ht o' ho)
  | _ => intro _ vb o t ht; simp [unitsPos] at ht

theorem varLetters_nil_of_unitsOnly_leaf {c : CExpr S} (hc : IsLeaf c) (h : UnitsOnly c) (vb o : ℕ) :
    varLetters c vb o = [] := by
  have h0 := nVars_eq_zero_of_unitsOnly_leaf hc h
  cases c with
  | read b => simp [nVars, CExpr.varKinds] at h0
  | select ls =>
      have : ls.length = 0 := by simpa [nVars, CExpr.varKinds] using h0
      simp [varLetters, this]
  | comp _ _ | tensor _ _ => exact absurd hc id
  | _ => rfl

/-- **Every reader of an expression whose variables stand in local tensors** is the reader of a leg of a local tensor
carrying a variable: a source leg or a target leg. -/
theorem varLetters_unitsPos : ∀ (c : CExpr S), UnitsOnly c → ∀ (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ),
    (x, v) ∈ varLetters c vb o → ∃ t ∈ unitsPos c vb o,
      (∃ o', t.2.2.2.1.getD o' false = true ∧ x = (t.1 + o', 1) ∧ v = t.2.1 + (t.2.2.2.1.take o').count true) ∨
      (∃ o', t.2.2.2.2.getD o' false = true ∧ x = (t.1 + t.2.2.2.1.length + 2 + o', 1) ∧
        v = t.2.1 + t.2.2.2.1.count true + 1 + (t.2.2.2.2.take o').count true) := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro h vb o x v hx
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        obtain ⟨h1, h2, h3, h4⟩ := h
        rw [unitsPos_comp_occ]
        simp only [h1, h2, Bool.and_self, ↓reduceIte, List.mem_singleton, exists_eq_left]
        simp only [varLetters, List.mem_append] at hx
        rcases hx with hx | hx | hx
        · obtain ⟨o', a1, a2, a3⟩ := legChain_reader_inv h3 vb o x v hx
          exact Or.inl ⟨o', a1, a2, a3⟩
        · simp [varLetters] at hx
        · obtain ⟨o', a1, a2, a3⟩ := legChain_reader_inv h4 _ _ x v hx
          refine Or.inr ⟨o', a1, ?_, ?_⟩
          · rw [a2, leafCount_legChain_of h1]; simp only [leafCount, Prod.mk.injEq, and_true]; omega
          · rw [a3, nVars_legChainOne h3]; simp [nVars, CExpr.varKinds]
      · have hg' : ∀ k g', g ≠ .comp (.occ k) g' := fun k g' e => hg ⟨k, g', e⟩
        obtain ⟨h1, h2⟩ := (unitsOnly_comp_of_not hg').mp h
        rw [unitsPos_comp_of_not hg']
        simp only [varLetters, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨t, ht, h⟩ := ihf h1 vb o x v hx
          exact ⟨t, List.mem_append_left _ ht, h⟩
        · obtain ⟨t, ht, h⟩ := ihg h2 _ _ x v hx
          exact ⟨t, List.mem_append_right _ ht, h⟩
  | tensor f g ihf ihg =>
      intro h vb o x v hx
      obtain ⟨h1, h2⟩ := h
      rw [unitsPos_tensor]
      simp only [varLetters, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨t, ht, h⟩ := ihf h1 vb o x v hx
        exact ⟨t, List.mem_append_left _ ht, h⟩
      · obtain ⟨t, ht, h⟩ := ihg h2 _ _ x v hx
        exact ⟨t, List.mem_append_right _ ht, h⟩
  | _ =>
      intro h vb o x v hx
      rw [varLetters_nil_of_unitsOnly_leaf (by simp [IsLeaf]) h] at hx
      simp at hx

/-! ## Expressions that agree except at the legs -/

theorem legUp_identity_inv {c' : CExpr S} {w : ℕ × Bool} (h : LegRel LegUp (.identity w) c') :
    c' = .identity w ∨ ∃ a, c' = .read a := by
  rcases legRel_leaf_inv h trivial with e | ⟨x, a, -, e⟩
  · exact Or.inl e.symm
  · exact Or.inr ⟨a, e⟩

theorem legPiece_legUp {l l' : CExpr S} (h : LegRel LegUp l l') (hl : legPiece l = true) : legPiece l' = true := by
  have hleaf : IsLeaf l := by cases l <;> simp_all [legPiece, IsLeaf]
  rcases legRel_leaf_inv h hleaf with rfl | ⟨x, a, -, rfl⟩
  · exact hl
  · rfl

theorem isReadLeg_legUp_le {l l' : CExpr S} (h : LegRel LegUp l l') (hl : legPiece l = true) :
    isReadLeg l = true → isReadLeg l' = true := by
  have hleaf : IsLeaf l := by cases l <;> simp_all [legPiece, IsLeaf]
  rcases legRel_leaf_inv h hleaf with rfl | ⟨x, a, rfl, rfl⟩
  · exact id
  · intro h; simp [isReadLeg] at h

/-- **A chain of legs whose image is a chain of legs has as many legs**, each carrying a variable at most when the
first does. -/
theorem legChain_legUp : ∀ {g g' : CExpr S}, LegRel LegUp g g' → isLegChain g = true → isLegChain g' = true →
    (chainFlags g').length = (chainFlags g).length ∧ (LegChainOne g → LegChainOne g')
  | .identity w, g', h, _, hc' => by
      rcases legUp_identity_inv h with rfl | ⟨a, rfl⟩
      · exact ⟨rfl, fun h => h⟩
      · simp [isLegChain] at hc'
  | .tensor l rest, g', h, hc, hc' => by
      obtain ⟨l', rest', rfl, hl, hr⟩ := legUp_tensor_inv h
      simp only [isLegChain, Bool.and_eq_true] at hc hc'
      obtain ⟨a1, a2⟩ := legChain_legUp hr hc.2 hc'.2
      refine ⟨by simp [chainFlags, a1], fun ⟨⟨hp, hn⟩, hrest⟩ => ⟨⟨hc'.1, ?_⟩, a2 hrest⟩⟩
      have hleaf : IsLeaf l := by cases l <;> simp_all [legPiece, IsLeaf]
      rcases legRel_leaf_inv hl hleaf with rfl | ⟨x, a, rfl, rfl⟩
      · exact hn
      · simp [nVars, CExpr.varKinds, isReadLeg]
  | .comp _ _, _, _, hc, _ | .occ _, _, _, hc, _ | .read _, _, _, hc, _ | .select _, _, _, hc, _
  | .table _ _ _, _, _, hc, _ | .cup _, _, _, hc, _ | .cap _, _, _, hc, _ => by simp [isLegChain] at hc

/-- The image of a chain of legs has no local tensor. -/
theorem wrapUnits_legUp_chain : ∀ {g g' : CExpr S}, LegRel LegUp g g' → isLegChain g = true → wrapUnits g' = []
  | .identity w, g', h, _ => by
      rcases legUp_identity_inv h with rfl | ⟨a, rfl⟩ <;> rfl
  | .tensor l rest, g', h, hc => by
      obtain ⟨l', rest', rfl, hl, hr⟩ := legUp_tensor_inv h
      simp only [isLegChain, Bool.and_eq_true] at hc
      have hleaf : IsLeaf l := by cases l <;> simp_all [legPiece, IsLeaf]
      have hl' : wrapUnits l' = [] := by
        rcases legRel_leaf_inv hl hleaf with rfl | ⟨x, a, -, rfl⟩
        · cases l <;> first | rfl | exact absurd hleaf id
        · rfl
      rw [wrapUnits_tensor, hl', wrapUnits_legUp_chain hr hc.2]; rfl
  | .comp _ _, _, _, hc | .occ _, _, _, hc | .read _, _, _, hc | .select _, _, _, hc
  | .table _ _ _, _, _, hc | .cup _, _, _, hc | .cap _, _, _, hc => by simp [isLegChain] at hc

theorem legRel_not_occComp {g g' : CExpr S} (h : LegRel LegUp g g') (hg : ∀ k g₀, g ≠ .comp (.occ k) g₀) :
    ∀ k g₀, g' ≠ .comp (.occ k) g₀ := by
  rintro k g₀ rfl
  cases h with
  | leg hlu =>
      rcases hlu with ⟨hl, e | ⟨x, a, -, e⟩⟩
      · subst e; exact hl.elim
      · cases e
  | plain hp => exact hp.elim
  | @comp X _ _ _ hX _ => exact hg k _ (by rw [legRel_occ_right hX])

/-- **The local tensors of the image carry at most its variables**, and all of them only when every variable of the
image stands in a local tensor with chains of legs. -/
theorem unitsOnly_legUp_le : ∀ {c c' : CExpr S}, LegRel LegUp c c' → UnitsOnly c →
    ((wrapUnits c').map WrapUnit.nVars).sum ≤ nVars c' ∧
      (((wrapUnits c').map WrapUnit.nVars).sum = nVars c' → UnitsOnly c')
  | _, _, .plain (c := c) hp, h => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      have h0 := nVars_eq_zero_of_unitsOnly_leaf hl h
      rw [← unitsPos_map c 0 0, unitsPos_leaf hl]
      exact ⟨by simp, fun _ => h⟩
  | _, _, .leg (c := c) (d := c') ⟨hl, hlu⟩, h => by
      have hl' : IsLeaf c' := by
        rcases hlu with rfl | ⟨x, a, -, rfl⟩
        · exact hl
        · trivial
      rw [← unitsPos_map c' 0 0, unitsPos_leaf hl']
      refine ⟨by simp, fun he => ?_⟩
      simp only [List.map_nil, List.sum_nil] at he
      cases c' with
      | comp _ _ | tensor _ _ => exact absurd hl' id
      | _ => exact he.symm
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, h => by
      obtain ⟨h1, h2⟩ := h
      obtain ⟨a1, a2⟩ := unitsOnly_legUp_le hf h1
      obtain ⟨b1, b2⟩ := unitsOnly_legUp_le hg h2
      rw [wrapUnits_tensor, List.map_append, List.sum_append, nVars_tensor_add]
      exact ⟨by omega, fun he => ⟨a2 (by omega), b2 (by omega)⟩⟩
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, h => by
      by_cases hgo : ∃ k g₀, g = .comp (.occ k) g₀
      · obtain ⟨k, g₀, rfl⟩ := hgo
        cases hg with
        | leg hlu => exact hlu.1.elim
        | plain hp => exact hp.elim
        | @comp X _ _ g₀' hX hg₀ =>
            have hX' := legRel_occ_left hX
            subst hX'
            obtain ⟨c1, c2, c3, c4⟩ := h
            by_cases hch : isLegChain f' = true ∧ isLegChain g₀' = true
            · obtain ⟨-, e1⟩ := legChain_legUp hf c1 hch.1
              obtain ⟨-, e2⟩ := legChain_legUp hg₀ c2 hch.2
              have d3 := e1 c3
              have d4 := e2 c4
              have hw : wrapUnits (CExpr.comp f' (.comp (.occ k) g₀')) = [(k, chainFlags f', chainFlags g₀')] := by
                simp [wrapUnits, hch.1, hch.2]
              rw [hw]
              have hn : nVars (CExpr.comp f' (.comp (.occ k) g₀')) = nVars f' + 1 + nVars g₀' := by
                simp [nVars, CExpr.varKinds]; omega
              have hu : WrapUnit.nVars (k, chainFlags f', chainFlags g₀') = nVars f' + 1 + nVars g₀' := by
                simp only [WrapUnit.nVars, nVars_legChainOne d3, nVars_legChainOne d4]
              refine ⟨by simp [hu, hn], fun _ => ⟨hch.1, hch.2, d3, d4⟩⟩
            · have hw : wrapUnits (CExpr.comp f' (.comp (.occ k) g₀')) = [] := by
                have e1 : wrapUnits f' = [] := wrapUnits_legUp_chain hf c1
                have e2 : wrapUnits g₀' = [] := wrapUnits_legUp_chain hg₀ c2
                have hb : (isLegChain f' && isLegChain g₀') = false := by
                  cases h1 : isLegChain f' <;> cases h2 : isLegChain g₀' <;> simp_all
                simp only [wrapUnits, hb, Bool.false_eq_true, ↓reduceIte, e1, List.nil_append]
                rw [wrapUnits_comp_of_not (legRel_not_occComp hg₀ (fun k g e => by
                  cases g₀ <;> simp_all [isLegChain])), e2]
                rfl
              rw [hw]
              have hn : 1 ≤ nVars (CExpr.comp f' (.comp (.occ k) g₀')) := by
                simp [nVars, CExpr.varKinds]; omega
              exact ⟨by simp, fun he => by simp at he; omega⟩
      · have hg2 : ∀ k g₀, g ≠ .comp (.occ k) g₀ := fun k g₀ e => hgo ⟨k, g₀, e⟩
        have hg' := legRel_not_occComp hg hg2
        rw [unitsOnly_comp_of_not hg2] at h
        obtain ⟨a1, a2⟩ := unitsOnly_legUp_le hf h.1
        obtain ⟨b1, b2⟩ := unitsOnly_legUp_le hg h.2
        rw [wrapUnits_comp_of_not hg', List.map_append, List.sum_append, nVars_comp_add, unitsOnly_comp_of_not hg']
        exact ⟨by omega, fun he => ⟨a2 (by omega), b2 (by omega)⟩⟩

/-- **The image has all its variables in local tensors** when these carry as many variables as it. -/
theorem unitsOnly_legUp {c c' : CExpr S} (h : LegRel LegUp c c') (hc : UnitsOnly c)
    (hs : ((wrapUnits c').map WrapUnit.nVars).sum = nVars c') : UnitsOnly c' :=
  (unitsOnly_legUp_le h hc).2 hs

/-- The place, the coupon and the numbers of legs of a local tensor. -/
def unitPlace (t : ℕ × ℕ × WrapUnit S) : ℕ × Fin S.coupons × ℕ × ℕ :=
  (t.1, t.2.2.1, t.2.2.2.1.length, t.2.2.2.2.length)

/-- **Expressions that agree except at the legs have their local tensors at the same leaves**, with the same coupons
and as many legs, when both have their variables in local tensors. -/
theorem unitsPos_legUp : ∀ {c c' : CExpr S}, LegRel LegUp c c' → UnitsOnly c → UnitsOnly c' → ∀ (vb vb' o : ℕ),
    (unitsPos c' vb' o).map unitPlace = (unitsPos c vb o).map unitPlace
  | _, _, .plain (c := c) hp, _, _, vb, vb', o => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [unitsPos_leaf hl, unitsPos_leaf hl]
  | _, _, .leg (c := c) (d := c') ⟨hl, hlu⟩, _, _, vb, vb', o => by
      have hl' : IsLeaf c' := by
        rcases hlu with rfl | ⟨x, a, -, rfl⟩
        · exact hl
        · trivial
      rw [unitsPos_leaf hl, unitsPos_leaf hl']
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, h, h', vb, vb', o => by
      rw [unitsPos_tensor, unitsPos_tensor, List.map_append, List.map_append, unitsPos_legUp hf h.1 h'.1 vb vb' o,
        leafCount_legUp hf, unitsPos_legUp hg h.2 h'.2 _ _ _]
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, h, h', vb, vb', o => by
      by_cases hgo : ∃ k g₀, g = .comp (.occ k) g₀
      · obtain ⟨k, g₀, rfl⟩ := hgo
        cases hg with
        | leg hlu => exact hlu.1.elim
        | plain hp => exact hp.elim
        | @comp X _ _ g₀' hX hg₀ =>
            have hX' := legRel_occ_left hX
            subst hX'
            obtain ⟨c1, c2, -, -⟩ := h
            obtain ⟨d1, d2, -, -⟩ := h'
            rw [unitsPos_comp_occ, unitsPos_comp_occ]
            simp only [c1, c2, d1, d2, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, unitPlace]
            rw [(legChain_legUp hf c1 d1).1, (legChain_legUp hg₀ c2 d2).1]
      · have hg2 : ∀ k g₀, g ≠ .comp (.occ k) g₀ := fun k g₀ e => hgo ⟨k, g₀, e⟩
        have hg' := legRel_not_occComp hg hg2
        rw [unitsOnly_comp_of_not hg2] at h
        rw [unitsOnly_comp_of_not hg'] at h'
        rw [unitsPos_comp_of_not hg2, unitsPos_comp_of_not hg', List.map_append, List.map_append,
          unitsPos_legUp hf h.1 h'.1 vb vb' o, leafCount_legUp hf, unitsPos_legUp hg h.2 h'.2 _ _ _]

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryAddedIslandLegs

/-!
# The new variables of the local tensors of an island (Lemma 14.37)

The new variables of the local tensors with their legs (`unitsF`): at each local tensor, the legs carrying a variable
in the second expression and none in the first. An expression whose variables all stand in local tensors with chains
of legs (`UnitsOnly`) has these as the flags of its new variables (`varFlags_units`). The island sites refine with
these flags along local tensors with readers on more target legs of the listed readouts, the forced local tensors
unchanged and every output of a listed readout read by its decoder (`UnitsRefX`, `islandSitesU_refF`,
`islandSitesB_refF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-! ## Flags of new legs -/

/-- **The new legs**: one flag per leg flagged in `g`, set where `f` does not flag it. -/
def newFlags (f g : List Bool) : List Bool := (f.zip g).filterMap fun p => if p.2 then some (!p.1) else none

theorem newFlags_cons (b c : Bool) (f g : List Bool) :
    newFlags (b :: f) (c :: g) = (if c then [!b] else []) ++ newFlags f g := by
  unfold newFlags
  cases c <;> simp [List.zip_cons_cons, List.filterMap_cons]

theorem newFlags_nil_left (g : List Bool) : newFlags [] g = [] := rfl

theorem newFlags_self : ∀ f : List Bool, newFlags f f = List.replicate (f.count true) false
  | [] => rfl
  | b :: f => by
      rw [newFlags_cons, newFlags_self f]
      cases b <;> simp [List.replicate_succ]

theorem newFlags_allTrue : ∀ (f g : List Bool), f.length = g.length → (∀ b ∈ g, b = true) → newFlags f g = f.map not
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: f, c :: g, h, hg => by
      have hc : c = true := hg c (by simp)
      subst hc
      rw [newFlags_cons, newFlags_allTrue f g (by simpa using h) (fun x hx => hg x (by simp [hx]))]
      simp

/-- **The new variables of a local tensor with its legs**: its new source legs, its occurrence, its new target legs. -/
def unitF (u u' : WrapUnit S) : List Bool := newFlags u.2.1 u'.2.1 ++ [false] ++ newFlags u.2.2 u'.2.2

/-- **The new variables of local tensors with their legs.** -/
def unitsF (U U' : List (WrapUnit S)) : List Bool := (U.zip U').flatMap fun p => unitF p.1 p.2

theorem unitsF_nil : unitsF ([] : List (WrapUnit S)) [] = [] := rfl

theorem unitsF_cons (u u' : WrapUnit S) (U U' : List (WrapUnit S)) :
    unitsF (u :: U) (u' :: U') = unitF u u' ++ unitsF U U' := rfl

theorem unitsF_append {U₁ U₁' : List (WrapUnit S)} (U₂ U₂' : List (WrapUnit S)) (h : U₁.length = U₁'.length) :
    unitsF (U₁ ++ U₂) (U₁' ++ U₂') = unitsF U₁ U₁' ++ unitsF U₂ U₂' := by
  unfold unitsF
  rw [List.zip_append h, List.flatMap_append]

theorem unitF_self (u : WrapUnit S) : unitF u u = List.replicate u.nVars false := by
  unfold unitF WrapUnit.nVars
  rw [newFlags_self, newFlags_self]
  simp [List.replicate_add]

/-! ## Expressions whose variables stand in local tensors -/

/-- **A chain of legs carrying one variable at most each.** -/
def LegChainOne : CExpr S → Prop
  | .identity _ => True
  | .tensor l rest => (legPiece l = true ∧ nVars l = if isReadLeg l then 1 else 0) ∧ LegChainOne rest
  | _ => False

/-- **An expression whose variables all stand in local tensors with chains of legs.** -/
def UnitsOnly : CExpr S → Prop
  | .comp f g => match g with
      | .comp (.occ _) g' => isLegChain f = true ∧ isLegChain g' = true ∧ LegChainOne f ∧ LegChainOne g'
      | _ => UnitsOnly f ∧ UnitsOnly g
  | .tensor f g => UnitsOnly f ∧ UnitsOnly g
  | c => nVars c = 0

theorem unitsOnly_comp_of_not {f g : CExpr S} (hg : ∀ k g', g ≠ .comp (.occ k) g') :
    UnitsOnly (.comp f g) ↔ UnitsOnly f ∧ UnitsOnly g := by
  cases g with
  | comp a b =>
      cases a with
      | occ k => exact absurd rfl (hg k b)
      | _ => rfl
  | _ => rfl

theorem legRel_leaf_inv {c c' : CExpr S} (h : LegRel LegUp c c') (hc : IsLeaf c) :
    c = c' ∨ ∃ x a, c = .identity x ∧ c' = .read a := by
  cases h with
  | plain _ => exact Or.inl rfl
  | leg h => exact h.2
  | comp _ _ => exact absurd hc id
  | tensor _ _ => exact absurd hc id

theorem legRel_occ_right {X : CExpr S} {k : Fin S.coupons} (h : LegRel LegUp X (.occ k)) : X = .occ k := by
  cases h with
  | plain _ => rfl
  | leg h =>
      rcases h.2 with e | ⟨x, a, -, e⟩
      · exact e
      · cases e

theorem legRel_occ_left {X : CExpr S} {k : Fin S.coupons} (h : LegRel LegUp (.occ k) X) : X = .occ k := by
  rcases legRel_leaf_inv h trivial with e | ⟨x, a, e, -⟩
  · exact e.symm
  · cases e

/-- **The flags of the new variables of a chain of legs** are its new legs. -/
theorem varFlags_chain : ∀ {f f' : CExpr S}, LegChainOne f → LegChainOne f' → LegRel LegUp f f' →
    varFlags f f' = newFlags (chainFlags f) (chainFlags f') ∧ (chainFlags f).length = (chainFlags f').length
  | .identity x, f', _, hf', h => by
      rcases legRel_leaf_inv h trivial with rfl | ⟨y, a, -, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact hf'.elim
  | .tensor l rest, f', hf, hf', h => by
      cases h with
      | leg h => exact h.1.elim
      | plain h => exact h.elim
      | @tensor _ _ l' rest' hl hr =>
          obtain ⟨⟨hp, hn⟩, hrest⟩ := hf
          obtain ⟨⟨hp', hn'⟩, hrest'⟩ := hf'
          obtain ⟨ih1, ih2⟩ := varFlags_chain hrest hrest' hr
          have hleaf : IsLeaf l := by cases l <;> simp_all [legPiece, IsLeaf]
          refine ⟨?_, by simp [chainFlags, ih2]⟩
          show varFlags l l' ++ varFlags rest rest' = _
          simp only [chainFlags]
          rw [newFlags_cons, ih1]
          congr 1
          rcases legRel_leaf_inv hl hleaf with rfl | ⟨x, a, rfl, rfl⟩
          · rw [varFlags_leaf_self hleaf, hn]
            cases isReadLeg l <;> rfl
          · rfl
  | .comp _ _, _, hf, _, _ => hf.elim
  | .occ _, _, hf, _, _ => hf.elim
  | .read _, _, hf, _, _ => hf.elim
  | .select _, _, hf, _, _ => hf.elim
  | .cup _, _, hf, _, _ => hf.elim
  | .cap _, _, hf, _, _ => hf.elim
  | .table _ _ _, _, hf, _, _ => hf.elim

theorem nVars_eq_zero_of_unitsOnly_leaf {c : CExpr S} (hc : IsLeaf c) (h : UnitsOnly c) : nVars c = 0 := by
  cases c <;> first | exact h | exact absurd hc id

/-- **The flags of the new variables of an expression whose variables stand in local tensors** are the new
variables of its local tensors. -/
theorem varFlags_units : ∀ {c c' : CExpr S}, LegRel LegUp c c' → UnitsOnly c → UnitsOnly c' →
    varFlags c c' = unitsF (wrapUnits c) (wrapUnits c') ∧ (wrapUnits c).length = (wrapUnits c').length
  | _, _, .plain (c := c) hp, h, _ => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [varFlags_leaf_self hl, nVars_eq_zero_of_unitsOnly_leaf hl h]
      cases c <;> first | exact ⟨rfl, rfl⟩ | exact absurd hl id
  | _, _, .leg (c := c) (d := c') ⟨hl, hlu⟩, h, h' => by
      rcases hlu with rfl | ⟨x, a, rfl, rfl⟩
      · rw [varFlags_leaf_self hl, nVars_eq_zero_of_unitsOnly_leaf hl h]
        cases c <;> first | exact ⟨rfl, rfl⟩ | exact absurd hl id
      · exact absurd h' (by simp [UnitsOnly, nVars, CExpr.varKinds])
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, h, h' => by
      obtain ⟨a1, a2⟩ := varFlags_units hf h.1 h'.1
      obtain ⟨b1, b2⟩ := varFlags_units hg h.2 h'.2
      show varFlags f f' ++ varFlags g g' = _ ∧ _
      rw [wrapUnits_tensor, wrapUnits_tensor, unitsF_append _ _ a2, a1, b1]
      simp [a2, b2]
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, h, h' => by
      by_cases hgo : ∃ k g₀, g = .comp (.occ k) g₀
      · obtain ⟨k, g₀, rfl⟩ := hgo
        cases hg with
        | leg hlu => exact hlu.1.elim
        | plain hp => exact hp.elim
        | @comp _ _ X g₀' hX hg₀ =>
            have hX' := legRel_occ_left hX
            subst hX'
            obtain ⟨c1, c2, c3, c4⟩ := h
            obtain ⟨d1, d2, d3, d4⟩ := h'
            obtain ⟨e1, e2⟩ := varFlags_chain c3 d3 hf
            obtain ⟨e3, e4⟩ := varFlags_chain c4 d4 hg₀
            refine ⟨?_, by simp [wrapUnits, c1, c2, d1, d2]⟩
            show varFlags f f' ++ (varFlags (.occ k) (.occ k) ++ varFlags g₀ g₀') = _
            simp only [wrapUnits, c1, c2, d1, d2, Bool.and_self, ↓reduceIte, unitsF_cons, unitsF_nil, List.append_nil,
              unitF, e1, e3]
            simp [varFlags, nVars, CExpr.varKinds]
      · have hg' : ∀ k g₀, g' ≠ .comp (.occ k) g₀ := by
          rintro k g₀ rfl
          cases hg with
          | leg hlu =>
              rcases hlu with ⟨hl, e | ⟨x, a, -, e⟩⟩
              · subst e; exact hl.elim
              · cases e
          | plain hp => exact hp.elim
          | @comp X _ _ _ hX _ => exact hgo ⟨k, _, by rw [legRel_occ_right hX]⟩
        have hg2 : ∀ k g₀, g ≠ .comp (.occ k) g₀ := fun k g₀ e => hgo ⟨k, g₀, e⟩
        rw [unitsOnly_comp_of_not hg2] at h
        rw [unitsOnly_comp_of_not hg'] at h'
        obtain ⟨a1, a2⟩ := varFlags_units hf h.1 h'.1
        obtain ⟨b1, b2⟩ := varFlags_units hg h.2 h'.2
        show varFlags f f' ++ varFlags g g' = _ ∧ _
        rw [wrapUnits_comp_of_not hg2, wrapUnits_comp_of_not hg', unitsF_append _ _ a2, a1, b1]
        simp [a2, b2]

/-! ## The island sites -/

/-- **The relation of the local tensors with readers on more target legs of the listed readouts**, the decoders of
the island core reading the listed readouts in order: a forced local tensor unchanged; a listed readout with its
coupon and its source legs, every target leg carrying a variable in the larger one, all of them read by its
decoder. -/
inductive UnitsRefX (fc : Fin S.coupons → Bool) : List (WrapUnit S) → List (WrapUnit S) → List (Fin S.coupons × ℕ) →
    Prop
  | nil : UnitsRefX fc [] [] []
  | forced {u : WrapUnit S} {U U' : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)} :
      fc u.1 = true → UnitsRefX fc U U' D → UnitsRefX fc (u :: U) (u :: U') D
  | readout {k : Fin S.coupons} {a f g : List Bool} {U U' : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
      {dk : Fin S.coupons} {m : ℕ} :
      fc k = false → f.length = g.length → (∀ b ∈ g, b = true) → m = g.length → UnitsRefX fc U U' D →
      UnitsRefX fc ((k, a, f) :: U) ((k, a, g) :: U') ((dk, m) :: D)

theorem UnitsRefX.length_eq {fc : Fin S.coupons → Bool} {U U' : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
    (h : UnitsRefX fc U U' D) : U.length = U'.length := by
  induction h <;> simp_all

/-- **The island sites refine along the new variables of the local tensors.** -/
theorem islandSitesU_refF (fc : Fin S.coupons → Bool) (c₁ : Fin d) {U U' : List (WrapUnit S)}
    {D : List (Fin S.coupons × ℕ)} (h : UnitsRefX fc U U' D) :
    ∃ emb, SiteRefF (islandSitesU fc c₁ U D) (islandSitesU fc c₁ U' D) emb (unitsF U U') := by
  induction h with
  | nil => exact ⟨id, by simpa [islandSitesU, unitsForced, unitsF] using SiteRefF.noFlags (d := d)⟩
  | @forced u U U' D hu _ ih =>
      obtain ⟨e, he⟩ := ih
      rw [islandSitesU_forced_cons fc c₁ hu, islandSitesU_forced_cons fc c₁ hu, unitsF_cons, unitF_self]
      have h0 := SiteRefF.forcedRefl (unitsForced fc c₁ [u])
      rw [length_unitsForced_single] at h0
      exact ⟨_, SiteRefF.catFlags h0 he⟩
  | @readout k a f g U U' D dk m hk hl hg hm _ ih =>
      obtain ⟨e, he⟩ := ih
      rw [islandSitesU_readout_cons fc c₁ hk, islandSitesU_readout_cons fc c₁ hk,
        decoderSrc_readout k a f m (by omega), decoderSrc_readout k a g m (by omega),
        unitsForced_readout fc c₁ k a f hk, unitsForced_readout fc c₁ k a g hk,
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have e1 : ∀ (b l : List Bool), ((some (b.count true) :: shiftSrc (b.count true + 1) (flagSrc l),
          List.replicate (b.count true + 1) none ++ List.replicate (l.count true) none) :
            List (Option ℕ) × List (Option (Fin d))) =
          catSites (catSites ([], List.replicate (b.count true) none) ([some 0], [none]))
            (flagSrc l, List.replicate (l.count true) none) := by
        intro b l; simp [catSites, shiftSrc, List.replicate_succ']
      rw [e1 a f, e1 a g, unitsF_cons]
      obtain ⟨eb, hb⟩ := SiteRefF.flags (d := d) f g hl hg
      have h1 := SiteRefF.forcedRefl (d := d) (List.replicate (a.count true) none)
      have h2 := SiteRefF.ofKept (d := d) ([some 0], [none]) (fun j i hj => by cases j <;> simp_all)
        (fun o ho => by simp at ho; simp [ho])
      have hc := SiteRefF.catFlags (SiteRefF.catFlags (SiteRefF.catFlags h1 h2) hb) he
      have hF : unitF (k, a, f) (k, a, g) ++ unitsF U U' =
          ((List.replicate (List.replicate (a.count true) none : List (Option (Fin d))).length false ++
            List.replicate ([none] : List (Option (Fin d))).length false) ++ f.map not) ++ unitsF U U' := by
        simp [unitF, newFlags_self, newFlags_allTrue f g hl hg]
      rw [hF]
      exact ⟨_, hc⟩

/-- **The island sites with the bank start refine along the new variables of the local tensors**, behind the same
forced first local tensor. -/
theorem islandSitesB_refF (fc : Fin S.coupons → Bool) (c₁ : Fin d) {c cp c' : CExpr S} {u : WrapUnit S}
    {U Up : List (WrapUnit S)} (hw : wrapUnits c = u :: U) (hwp : wrapUnits cp = u :: Up) (hu : fc u.1 = true)
    (h : UnitsRefX fc U Up (decoderUnits c')) :
    ∃ emb, SiteRefF (islandSitesB fc c₁ c c') (islandSitesB fc c₁ cp c') emb (unitsF (wrapUnits c) (wrapUnits cp)) := by
  obtain ⟨e, he⟩ := islandSitesU_refF fc c₁ h
  have h0 := SiteRefF.forcedRefl (unitsForced fc c₁ [u])
  have hc := SiteRefF.catFlags h0 he
  rw [← islandSitesU_forced_cons fc c₁ hu, ← islandSitesU_forced_cons fc c₁ hu] at hc
  unfold islandSitesB
  rw [islandSites_eq_U, islandSites_eq_U, hw, hwp, unitsF_cons, unitF_self, ← length_unitsForced_single fc c₁ u]
  refine ⟨_, SiteRefF.prefixKept hc _ fun o ho => ?_⟩
  obtain ⟨k, rfl, hk⟩ := bankSrc_bound fc u U o ho
  have hl : (unitsForced fc c₁ [u]).length = u.nVars := length_unitsForced_single fc c₁ u
  have hk' : k < u.nVars := by unfold WrapUnit.nVars; omega
  refine ⟨k, rfl, ?_, ?_⟩
  · have := (SiteRef.cat h0.ref he.ref).embLt
    simp only [catSites, List.length_append] at this ⊢
    rw [islandSitesU_forced_cons fc c₁ hu]
    simp only [catSites, List.length_append]
    omega
  · simp only [SiteRef.catEmb, hl, hk', ↓reduceIte, id]

end SymPlGH.Paper.Section14Record

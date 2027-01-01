module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSteps
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivSites
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivFrame

/-!
# Matched flows are matched off their sites (Section 14.10, Lemmas 14.46 and 14.47;
proof of Lemma 14.23)

Two expressions matched along the public flow (`FrameMatch`) are matched off their sites (`smatch_of_flowMatch`): off
the sites they agree with the same words of the ports, and on a site the two flows have the same letters at the source
and at the target. A leaf off the sites (`FrameLeafIn`) carries corresponding letters (`siteCorr_of_leafIn`).

A crossing that continues the letter `j - 1` of its source at the letter `j` of its target continues it at the same
place over a longer program (`tableCont_append_of_pass`), so a chain of letters of `D⁺` crossing at its transport
tables crosses the same tables of an expression read over a longer program (`crossCorr_append`). A selection free in
the first expression stays free in the second when the composites of the second read at an occurrence are read at an
occurrence in the first, for corresponding letters off the sites of related expressions (`SitedCorr`), when no site
is replaced by an occurrence, a selection, an identity or a selection beside an identity (`freeSelects_sitedCorr`); then a chain of letters through
letters off the sites is a chain of letters of the second expression (`letterChainIn_corrOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## From the flow match to the match off the sites -/

section Bridge

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

/-- **Subterms agreeing off the sites have the same words of the ports.** -/
theorem portsEq_of_sameOK : ∀ c : CExpr R₀.signature, SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    PortsEq ws ws' c
  | .comp f g, h => ⟨portsEq_of_sameOK f h.1, portsEq_of_sameOK g h.2⟩
  | .tensor f g, h => ⟨portsEq_of_sameOK f h.1, portsEq_of_sameOK g h.2⟩
  | .table _ _ _, h => ⟨h.2.1, h.2.2.1⟩
  | .identity _, h => h.1
  | .cup _, h => h.1
  | .cap _, h => h.1
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial

/-- **Expressions matched along the public flow are matched off their sites.** -/
theorem smatch_of_flowMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ) : SMatch ws ws' c c' := by
  induction h with
  | same hs _ _ => exact .same (portsEq_of_sameOK _ hs)
  | comp _ _ _ ihf ihg => exact .comp ihf ihg
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | @site e e' _ _ _ _ _ _ hs =>
      refine .site ?_ ?_
      · rw [length_runSrc, length_runSrc, ← length_inLettersC X', ← length_inLettersC X, hs.1]
      · rw [length_runTgt_out X', length_runTgt_out X, hs.2.1]

/-- **A leaf off the sites carries corresponding letters.** -/
theorem siteCorr_of_leafIn {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') (k : ℕ) : SiteCorr ws ws' c c' o o' (p, k) (p', k) := by
  induction h with
  | @same c _ _ _ _ _ _ o o' i hs _ _ hi =>
      have := SiteCorr.same (ws := ws) (ws' := ws') (o' := o') (k := k) (portsEq_of_sameOK c hs)
        (show o ≤ o + i by omega) (show o + i < o + leafCount c by omega)
      rwa [show o + i - o + o' = o' + i by omega] at this
  | compL _ hf hg ih => exact .compL (smatch_of_flowMatch hf.flowMatch) (smatch_of_flowMatch hg) ih
  | compR _ hf hg ih => exact .compR (smatch_of_flowMatch hf) (smatch_of_flowMatch hg.flowMatch) ih
  | tensorL hf hg ih => exact .tensorL (smatch_of_flowMatch hf.flowMatch) (smatch_of_flowMatch hg) ih
  | tensorR hf hg ih => exact .tensorR (smatch_of_flowMatch hf) (smatch_of_flowMatch hg.flowMatch) ih

end Bridge

/-! ## Crossings over a longer program -/

section Cross

theorem mod_pred_eq_mod_succ {j m : ℕ} (hj : 0 < j) (h : (j + 1) % m = j - 1) : (j + m - 1) % m = (j + 1) % m := by
  rcases m with _ | _ | _ | m
  · simp at h; omega
  · simp
  · omega
  · have hd := Nat.div_add_mod (j + 1) (m + 3)
    rw [h] at hd
    rcases hq : (j + 1) / (m + 3) with _ | q
    · rw [hq] at hd; omega
    · rw [hq] at hd
      have h3 : m + 3 ≤ (m + 3) * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
      generalize (m + 3) * (q + 1) = P at hd h3
      omega

/-- **A crossing continuing the letter before over a longer program continues it at the same place.** -/
theorem tableCont_append_of_pass (ws more : WordProgram) (s : ℕ × Bool) (m j : ℕ) (hj : 0 < j)
    (h : tableCont ws s m j = j - 1) : tableCont (ws ++ more) s m j = tableCont ws s m j := by
  unfold tableCont at h ⊢
  by_cases hs : s.2 = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hl : s.1 < ws.length
    · have hg : (ws ++ more).getD s.1 .empty = ws.getD s.1 .empty := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
      rw [hg]
      cases hn : ws.getD s.1 .empty with
      | cat x z =>
          rw [hn] at h
          simp only at h ⊢
          by_cases hz : (ws.word z).length = 1
          · have hzl : z < ws.length := by
              by_contra hc
              have : ws.word z = [] := by
                unfold WordProgram.word
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
                  rw [WordProgram.reads, WordProgram.length_readsFrom]; simp; omega)]
                rfl
              rw [this] at hz
              simp at hz
            rw [WordProgram.word_append ws more hzl]
          · rw [if_neg hz] at h
            have key := mod_pred_eq_mod_succ hj h
            split_ifs <;> simp [key]
      | empty => rfl
      | letter a b => rfl
      | dual x => rfl
    · have hg : ws.getD s.1 .empty = .empty := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hg] at h
      simp only at h
      omega

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The crossings of an expression over a program, at its transport tables, are crossings over a longer
program** (the hypothesis `hcross` of `letterChainIn_corr`): a crossing passing the letter `j` of its target from the
letter `j - 1` of its source passes it over the longer program, from the same place, when every table of the
expression is at the transport label and a transport table over the longer program passes what `D⁺` passes. -/
theorem crossCorr_append {c : CExpr R₀.signature} (ws more : WordProgram) (trL : ℕ)
    {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
    (htr : ∀ o l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 → l = trL)
    (hpass : ∀ l s t j, l = trL → plusPasses (ws ++ more) l s t j → passes' l s t j) :
    ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom c 0 →
      PortsEq ws (ws ++ more) (CExpr.table l s t : CExpr R₀.signature) → plusPasses ws l s t j →
      passes' l s t j ∧
        tableCont (ws ++ more) s (portWordAt (ws ++ more) s).length j = tableCont ws s (portWordAt ws s).length j := by
  intro o l s t j hm hpe hp
  obtain ⟨hj, hc⟩ := hp
  have hps : portWordAt (ws ++ more) s = portWordAt ws s := hpe.1
  have e := tableCont_append_of_pass ws more s _ j hj hc
  refine ⟨hpass l s t j (htr o l s t hm) ⟨hj, ?_⟩, by rw [hps, e]⟩
  rw [hps, e, hc]

end Cross

/-! ## Letters off the sites of related expressions -/

section Free

variable {n : ℕ} {S : CouponSignature n} {Site : CExpr S → CExpr S → Prop}

/-- **Corresponding letters off the sites of related expressions**: the letter `(p, k)` of an equal subterm and the
letter at the same place, through composites and tensor products of related arms. -/
inductive SitedCorr (Site : CExpr S → CExpr S → Prop) : CExpr S → CExpr S → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → Prop
  | refl {c : CExpr S} {o o' p k : ℕ} : o ≤ p → p < o + leafCount c → SitedCorr Site c c o o' (p, k) (p - o + o', k)
  | compL {f g f' g' : CExpr S} {o o' : ℕ} {x x' : ℕ × ℕ} : Sited Site f f' → Sited Site g g' →
      SitedCorr Site f f' o o' x x' → SitedCorr Site (.comp f g) (.comp f' g') o o' x x'
  | compR {f g f' g' : CExpr S} {o o' : ℕ} {x x' : ℕ × ℕ} : Sited Site f f' → Sited Site g g' →
      SitedCorr Site g g' (o + leafCount f) (o' + leafCount f') x x' → SitedCorr Site (.comp f g) (.comp f' g') o o' x x'
  | tensorL {f g f' g' : CExpr S} {o o' : ℕ} {x x' : ℕ × ℕ} : Sited Site f f' → Sited Site g g' →
      SitedCorr Site f f' o o' x x' → SitedCorr Site (.tensor f g) (.tensor f' g') o o' x x'
  | tensorR {f g f' g' : CExpr S} {o o' : ℕ} {x x' : ℕ × ℕ} : Sited Site f f' → Sited Site g g' →
      SitedCorr Site g g' (o + leafCount f) (o' + leafCount f') x x' →
        SitedCorr Site (.tensor f g) (.tensor f' g') o o' x x'

theorem SitedCorr.range {c c' : CExpr S} {o o' : ℕ} {x x' : ℕ × ℕ} (h : SitedCorr Site c c' o o' x x') :
    o ≤ x.1 ∧ x.1 < o + leafCount c := by
  induction h with
  | refl h1 h2 => exact ⟨h1, h2⟩
  | compL _ _ _ ih => simp only [leafCount]; omega
  | compR _ _ _ ih => simp only [leafCount]; omega
  | tensorL _ _ _ ih => simp only [leafCount]; omega
  | tensorR _ _ _ ih => simp only [leafCount]; omega

theorem freeSelects_mem_leaves : ∀ (c : CExpr S) (o : ℕ) {e : ℕ × CExpr S}, e ∈ freeSelects c o → e ∈ leavesFrom c o
  | .comp f g, o, e, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (freeSelects_mem_leaves f o h)
      · split at h
        · simp at h
        · exact List.mem_append_right _ (freeSelects_mem_leaves g _ h)
  | .tensor f g, o, e, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (freeSelects_mem_leaves f o h)
      · exact List.mem_append_right _ (freeSelects_mem_leaves g _ h)
  | .select _, _, _, h => h
  | .occ _, _, _, h | .read _, _, _, h | .table _ _ _, _, _, h | .identity _, _, _, h | .cup _, _, _, h
  | .cap _, _, _, h => by simp [freeSelects] at h

theorem freeSelects_offShift : ∀ (c : CExpr S) (o o' : ℕ),
    freeSelects c o' = (freeSelects c o).map fun e => (e.1 - o + o', e.2)
  | .comp f g, o, o' => by
      simp only [freeSelects, List.map_append]
      rw [freeSelects_offShift f o o']
      congr 1
      split
      · rfl
      · rw [freeSelects_offShift g (o + leafCount f) (o' + leafCount f)]
        refine List.map_congr_left fun e he => ?_
        have := (leavesFrom_fst_bounds g _ (freeSelects_mem_leaves g _ he)).1
        simp only [Prod.mk.injEq, and_true]
        omega
  | .tensor f g, o, o' => by
      simp only [freeSelects, List.map_append]
      rw [freeSelects_offShift f o o', freeSelects_offShift g (o + leafCount f) (o' + leafCount f)]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := (leavesFrom_fst_bounds g _ (freeSelects_mem_leaves g _ he)).1
      simp only [Prod.mk.injEq, and_true]
      omega
  | .select _, _, _ => by simp [freeSelects]
  | .occ _, _, _ | .read _, _, _ | .table _ _ _, _, _ | .identity _, _, _ | .cup _, _, _ | .cap _, _, _ => by
      simp [freeSelects]

/-- A site never replaced by an occurrence, a selection or an identity leaves an occurrence, a selection and an
identity in place. -/
theorem sited_eq_of_atom
    (hsite : ∀ e e', Site e e' → (∀ k, e' ≠ .occ k) ∧ (∀ ls, e' ≠ .select ls) ∧ ∀ w, e' ≠ .identity w)
    {e e' : CExpr S} (h : Sited Site e e')
    (ha : (∃ k, e' = .occ k) ∨ (∃ ls, e' = .select ls) ∨ ∃ w, e' = .identity w) : e = e' := by
  cases h with
  | refl => rfl
  | comp _ _ => rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | tensor _ _ => rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | site hs =>
      obtain ⟨h1, h2, h3⟩ := hsite _ _ hs
      rcases ha with ⟨k, rfl⟩ | ⟨ls, rfl⟩ | ⟨w, rfl⟩
      · exact absurd rfl (h1 k)
      · exact absurd rfl (h2 ls)
      · exact absurd rfl (h3 w)

/-- **A composite of related arms read at an occurrence in the second expression is read at an occurrence in the
first**, when no site is replaced by an occurrence, a selection, an identity or a selection beside an identity. -/
theorem selAfterOcc_of_sited
    (hsite : ∀ e e', Site e e' → (∀ k, e' ≠ .occ k) ∧ (∀ ls, e' ≠ .select ls) ∧ ∀ w, e' ≠ .identity w)
    (hsite2 : ∀ e e', Site e e' → ∀ ls w, e' ≠ .tensor (.select ls) (.identity w))
    {f g f' g' : CExpr S} (hf : Sited Site f f') (hg : Sited Site g g') (hs : selAfterOcc f' g' = true) :
    selAfterOcc f g = true := by
  have hfo : ∃ k, f' = .occ k := by
    unfold selAfterOcc at hs
    split at hs <;> first | exact ⟨_, rfl⟩ | cases hs
  obtain ⟨k, rfl⟩ := hfo
  rw [sited_eq_of_atom hsite hf (Or.inl ⟨k, rfl⟩)]
  have hg' : (∃ ls, g' = .select ls) ∨ ∃ ls w, g' = .tensor (.select ls) (.identity w) := by
    cases g' with
    | select ls => exact Or.inl ⟨ls, rfl⟩
    | tensor a b => cases a <;> cases b <;> simp [selAfterOcc] at hs ⊢
    | _ => simp [selAfterOcc] at hs
  rcases hg' with ⟨ls, rfl⟩ | ⟨ls, w, rfl⟩
  · rw [sited_eq_of_atom hsite hg (Or.inr (Or.inl ⟨ls, rfl⟩))]
    rfl
  · cases hg with
    | refl => rfl
    | tensor h1 h2 =>
        rw [sited_eq_of_atom hsite h1 (Or.inr (Or.inl ⟨ls, rfl⟩)),
          sited_eq_of_atom hsite h2 (Or.inr (Or.inr ⟨w, rfl⟩))]
        rfl
    | site hs' => exact absurd rfl (hsite2 _ _ hs' ls w)

/-- **A free selection off the sites stays free**, when no site is replaced by an occurrence, a selection, an
identity or a selection beside an identity. -/
theorem freeSelects_sitedCorr
    (hsite : ∀ e e', Site e e' → (∀ k, e' ≠ .occ k) ∧ (∀ ls, e' ≠ .select ls) ∧ ∀ w, e' ≠ .identity w)
    (hsite2 : ∀ e e', Site e e' → ∀ ls w, e' ≠ .tensor (.select ls) (.identity w))
    {c c' : CExpr S} {o o' : ℕ} {x x' : ℕ × ℕ} (h : SitedCorr Site c c' o o' x x') (d : CExpr S)
    (hx : (x.1, d) ∈ freeSelects c o) : (x'.1, d) ∈ freeSelects c' o' := by
  induction h with
  | @refl c o o' p k _ _ =>
      rw [freeSelects_offShift c o o']
      exact List.mem_map.mpr ⟨_, hx, rfl⟩
  | @compL f g f' g' o o' x x' _ _ hxf ih =>
      have hr := hxf.range
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (ih hx)
      · split at hx
        · simp at hx
        · have := (leavesFrom_fst_bounds g _ (freeSelects_mem_leaves g _ hx)).1
          simp only at this
          omega
  | @compR f g f' g' o o' x x' hf hg hxg ih =>
      have hr := hxg.range
      rcases List.mem_append.mp hx with hx | hx
      · have := (leavesFrom_fst_bounds f _ (freeSelects_mem_leaves f _ hx)).2
        simp only at this
        omega
      · simp only [freeSelects]
        split at hx
        · simp at hx
        · rename_i hsel
          have hsel' : selAfterOcc f' g' = false := by
            cases h' : selAfterOcc f' g'
            · rfl
            · exact absurd (selAfterOcc_of_sited hsite hsite2 hf hg h') (by simp [hsel])
          rw [hsel']
          exact List.mem_append_right _ (ih hx)
  | @tensorL f g f' g' o o' x x' _ _ hxf ih =>
      have hr := hxf.range
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (ih hx)
      · have := (leavesFrom_fst_bounds g _ (freeSelects_mem_leaves g _ hx)).1
        simp only at this
        omega
  | @tensorR f g f' g' o o' x x' _ _ hxg ih =>
      have hr := hxg.range
      rcases List.mem_append.mp hx with hx | hx
      · have := (leavesFrom_fst_bounds f _ (freeSelects_mem_leaves f _ hx)).2
        simp only at this
        omega
      · exact List.mem_append_right _ (ih hx)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws ws' : WordProgram}
  {Site' : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **Related expressions are matched off their sites**, when they agree on the words of the ports off the sites and
every site keeps the numbers of letters of its source and of its target. -/
theorem smatch_of_sited
    (hlen : ∀ e e', Site' e e' → (runSrc ws' e' 0).length = (runSrc ws e 0).length ∧
      (runTgt ws' e' 0).length = (runTgt ws e 0).length)
    {c c' : CExpr R₀.signature} (h : Sited Site' c c') : PortsEq ws ws' c → SMatch ws ws' c c' := by
  induction h with
  | refl c => exact fun hp => .same hp
  | comp _ _ ihf ihg => exact fun hp => .comp (ihf hp.1) (ihg hp.2)
  | tensor _ _ ihf ihg => exact fun hp => .tensor (ihf hp.1) (ihg hp.2)
  | site hs => exact fun _ => .site (hlen _ _ hs).1 (hlen _ _ hs).2

/-- **Corresponding letters off the sites of related expressions are corresponding letters of the match off the
sites.** -/
theorem SitedCorr.siteCorr
    (hlen : ∀ e e', Site' e e' → (runSrc ws' e' 0).length = (runSrc ws e 0).length ∧
      (runTgt ws' e' 0).length = (runTgt ws e 0).length)
    {c c' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} (h : SitedCorr Site' c c' o o' x x') :
    PortsEq ws ws' c → SiteCorr ws ws' c c' o o' x x' := by
  induction h with
  | refl h1 h2 => exact fun hp => .same hp h1 h2
  | compL hf hg _ ih => exact fun hp => .compL (smatch_of_sited hlen hf hp.1) (smatch_of_sited hlen hg hp.2) (ih hp.1)
  | compR hf hg _ ih => exact fun hp => .compR (smatch_of_sited hlen hf hp.1) (smatch_of_sited hlen hg hp.2) (ih hp.2)
  | tensorL hf hg _ ih =>
      exact fun hp => .tensorL (smatch_of_sited hlen hf hp.1) (smatch_of_sited hlen hg hp.2) (ih hp.1)
  | tensorR hf hg _ ih =>
      exact fun hp => .tensorR (smatch_of_sited hlen hf hp.1) (smatch_of_sited hlen hg hp.2) (ih hp.2)

end Free

/-! ## Chains through letters off the sites -/

section Steps

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws ws' : WordProgram}
  {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

/-- **A step of the flow between corresponding letters is a step of the flow of the second expression**, when the
crossings off the sites pass the same letters and the free selection of the arriving letter stays free. -/
theorem stepJoins_corrAt {c c' : CExpr R₀.signature}
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom c 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    {st : FlowStep} {x y x' y' : ℕ × ℕ}
    (hfree : ∀ a : Fin R₀.letters, (y.1, CExpr.select [a]) ∈ freeSelects c 0 → (y'.1, CExpr.select [a]) ∈ freeSelects c' 0)
    (hs : StepJoins ws passes c st x y) (hx : SiteCorr ws ws' c c' 0 0 x x')
    (hy : SiteCorr ws ws' c c' 0 0 y y') : ∃ st', StepJoins ws' passes' c' st' x' y' := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs
      obtain ⟨i', Tl', Sr', h1, h2, h3⟩ := band_corr hx hy i Tl Sr k hi hT hS
      exact ⟨.band i' k, Tl', Sr', h1, h2, h3⟩
  | cross o j =>
      obtain ⟨l, s, t, hm, hj, hp, rfl, rfl⟩ := hs
      obtain ⟨hm', hpe⟩ := hy.leaf _ hm
      have hpe' : portWordAt ws' s = portWordAt ws s ∧ portWordAt ws' t = portWordAt ws t := hpe
      obtain ⟨hp', hc⟩ := hcross o l s t j hm hpe hp
      have hf := hx.fst_eq hy rfl
      have hx2 := hx.range.2.2.2.2
      have hy2 := hy.range.2.2.2.2
      refine ⟨.cross y'.1 j, l, s, t, hm', by rw [hpe'.2]; exact hj, hp', ?_, ?_⟩
      · refine Prod.ext hf ?_
        simp only [hx2, hc]
      · refine Prod.ext rfl ?_
        simp only [hy2, hpe'.1]
  | read o =>
      obtain ⟨⟨a, ha⟩, rfl, rfl⟩ := hs
      have hf := hx.fst_eq hy rfl
      have hx2 := hx.range.2.2.2.2
      have hy2 := hy.range.2.2.2.2
      refine ⟨.read y'.1, ⟨a, ?_⟩, Prod.ext hf hx2, Prod.ext rfl hy2⟩
      rcases ha with ha | ha
      · exact Or.inl (hy.leaf _ ha).1
      · exact Or.inr (hfree a ha)

/-- **A chain of letters through letters off the sites is a chain of letters of the second expression** through the
corresponding letters, when the crossings off the sites pass the same letters and the free selections of the letters
off the sites stay free. -/
theorem letterChainIn_corrOff {c c' : CExpr R₀.signature} (Off : ℕ × ℕ → Prop) (μ : ℕ × ℕ → ℕ × ℕ)
    (hμ : ∀ z, Off z → SiteCorr ws ws' c c' 0 0 z (μ z))
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom c 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), Off z → (z.1, CExpr.select [a]) ∈ freeSelects c 0 →
      ((μ z).1, CExpr.select [a]) ∈ freeSelects c' 0) :
    ∀ (s : List (FlowStep × Bool)) (x y : ℕ × ℕ), Off x → LetterChainIn (ws := ws) (passes := passes) Off c x s y →
      ∃ s' : List (FlowStep × Bool), LetterChainOK ws' passes' c' (μ x) s' (μ y)
  | [], x, y, _, h => ⟨[], by
      have e : x = y := h
      subst e
      rfl⟩
  | (st, true) :: rest, x, y, hx, h => by
      obtain ⟨z, hz, hs, hr⟩ := h
      obtain ⟨st', hst'⟩ := stepJoins_corrAt hcross (hfree z · hz) hs (hμ x hx) (hμ z hz)
      obtain ⟨s', hs'⟩ := letterChainIn_corrOff Off μ hμ hcross hfree rest z y hz hr
      exact ⟨(st', true) :: s', μ z, hst', hs'⟩
  | (st, false) :: rest, x, y, hx, h => by
      obtain ⟨z, hz, hs, hr⟩ := h
      obtain ⟨st', hst'⟩ := stepJoins_corrAt hcross (hfree x · hx) hs (hμ z hz) (hμ x hx)
      obtain ⟨s', hs'⟩ := letterChainIn_corrOff Off μ hμ hcross hfree rest z y hz hr
      exact ⟨(st', false) :: s', μ z, hst', hs'⟩

end Steps

end SymPlGH.Paper.Section14Record

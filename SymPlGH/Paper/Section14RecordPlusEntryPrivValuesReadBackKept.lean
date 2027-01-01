module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingKept

/-!
# Every variable of `D⁺` is kept or forced by the sites (Section 14.10; Lemma 14.23, Lemma 14.43)

The sites of the comparison of `D⁺` with its evaluation (`siteFrom`) keep every variable of `D⁺` or force its label:
a variable of a reader or a selection is a source (`KeepsAt`), and so is every occurrence outside the island cores
(equal subterms keep all their variables); at a detached tree the occurrence of a listed readout is the source of the
occurrence of its decoder, and the occurrence of a forced local tensor is forced (`islandSitesB_occ`). Sites with
this property **keep all the variables** (`KeepsAll`). Node by node (`pairNodeSites_keepsAll`, `jointFrom_keepsAll`)
the sites of the comparison keep all the variables of `D⁺` at the root (`keptAll_siteFrom`): every variable of `D⁺` is
a source or forced (`KeepsAll.kept_or_forced`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Keeping all the variables -/

section Keeps

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **Sites keeping the occurrences**: every variable of an occurrence is a source or forced. -/
def OccKeeps (c : CExpr S) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  ∀ i, (CExpr.varKinds c)[i]? = some none → some i ∈ s.1 ∨ ∃ a, s.2[i]? = some (some a)

/-- **Sites keeping all the variables** of an expression: they keep its readers and its occurrences. -/
def KeepsAll (c : CExpr S) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  KeepsAt c s ∧ OccKeeps c s

/-- **Every variable is a source or forced** under sites keeping all the variables. -/
theorem KeepsAll.kept_or_forced {c : CExpr S} {s : List (Option ℕ) × List (Option (Fin d))} (h : KeepsAll c s)
    {i : ℕ} (hi : i < nVars c) : some i ∈ s.1 ∨ ∃ a, s.2[i]? = some (some a) := by
  have hk : (CExpr.varKinds c)[i]? = some (CExpr.varKinds c)[i] := List.getElem?_eq_getElem hi
  cases hv : (CExpr.varKinds c)[i] with
  | none => exact h.2 i (by rw [hk, hv])
  | some a => exact Or.inl (h.1.2 i a (by rw [hk, hv]))

theorem keepsAll_cat {c x y : CExpr S} {sx sy : List (Option ℕ) × List (Option (Fin d))} (hx : KeepsAll x sx)
    (hy : KeepsAll y sy) (h : CExpr.varKinds c = CExpr.varKinds x ++ CExpr.varKinds y) :
    KeepsAll c (catSites sx sy) := by
  refine ⟨keepsAt_cat hx.1 hy.1 h, fun i hi => ?_⟩
  have hx1 : sx.2.length = (CExpr.varKinds x).length := hx.1.1
  rw [h] at hi
  simp only [catSites, List.mem_append]
  by_cases hlt : i < (CExpr.varKinds x).length
  · rw [List.getElem?_append_left hlt] at hi
    rcases hx.2 i hi with hm | ⟨a, ha⟩
    · exact Or.inl (Or.inl hm)
    · exact Or.inr ⟨a, by rw [List.getElem?_append_left (by omega)]; exact ha⟩
  · rw [List.getElem?_append_right (by omega)] at hi
    rcases hy.2 _ hi with hm | ⟨a, ha⟩
    · refine Or.inl (Or.inr (List.mem_map.mpr ⟨_, hm, ?_⟩))
      simp only [Option.map_some, hx1]
      congr 1
      omega
    · exact Or.inr ⟨a, by rw [List.getElem?_append_right (by omega), hx1]; exact ha⟩

theorem keepsAll_congr {c c' : CExpr S} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : CExpr.varKinds c' = CExpr.varKinds c) (hc : KeepsAll c s) : KeepsAll c' s :=
  ⟨keepsAt_congr h hc.1, fun i hi => hc.2 i (by rw [← h]; exact hi)⟩

theorem keepsAll_nil {c : CExpr S} (h : CExpr.varKinds c = []) : KeepsAll (d := d) c ([], []) :=
  ⟨keepsAt_nil h, fun i hi => by rw [h] at hi; simp at hi⟩

theorem keepsAll_reflN (c : CExpr S) : KeepsAll c (reflN (d := d) (CExpr.varKinds c).length) := by
  refine ⟨keepsAt_reflN c, fun i hi => Or.inl ?_⟩
  have hlt : i < (CExpr.varKinds c).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  simp [reflN, hlt]

/-- **A chain of legs carries no occurrence**, so its chain sites keep all its variables. -/
theorem keepsAll_chain (c : CExpr S) (hc : LegChainOne c) :
    KeepsAll c ((chainSrc c, chainForced c) : List (Option ℕ) × List (Option (Fin d))) := by
  refine ⟨keepsAt_chain c hc, fun i hi => ?_⟩
  have hk := kinds_legChainOne c hc
  have h1 : ((CExpr.varKinds c).map Option.isSome)[i]? = some false := by rw [List.getElem?_map, hi]; rfl
  rw [hk, List.getElem?_replicate] at h1
  split_ifs at h1
  cases h1

/-! ## The occurrences of the local tensors -/

theorem getElem?_unitBits_false {u : WrapUnit S} {i : ℕ} (h : (unitBits u)[i]? = some false) :
    i = u.2.1.count true := by
  unfold unitBits at h
  rcases lt_trichotomy i (u.2.1.count true) with hl | he | hg
  · rw [List.append_assoc, List.getElem?_append_left (by simpa using hl), List.getElem?_replicate] at h
    rw [if_pos hl] at h
    cases h
  · exact he
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate] at h
    split_ifs at h
    cases h

theorem getElem?_unitsForced_single (fc : Fin S.coupons → Bool) (c₁ : Fin d) (u : WrapUnit S) :
    (unitsForced fc c₁ [u])[u.2.1.count true]? = some (if fc u.1 then some c₁ else none) := by
  simp only [unitsForced, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.append_assoc, List.getElem?_append_right (by simp)]
  simp

variable (fc : Fin S.coupons → Bool) (c₁ : Fin d)

/-- **The occurrences of the local tensors are kept or forced**: the occurrence of a forced local tensor is forced,
the occurrence of a listed readout is the source of the occurrence of the decoder facing it. -/
theorem occ_readouts : ∀ {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}, ReadsAlignedLen fc U D →
    ∀ (off i : ℕ), (U.flatMap unitBits)[i]? = some false →
      some (off + i) ∈ (D.zip (readoutUnits fc off U)).flatMap (fun p => decoderSrc (some p.2) p.1.2) ∨
        ∃ a, (unitsForced fc c₁ U)[i]? = some (some a) := by
  intro U D h
  induction h with
  | nil => intro off i hi; simp at hi
  | @forced u U D hu _ ih =>
      intro off i hi
      rw [List.flatMap_cons] at hi
      rw [unitsForced_cons]
      simp only [readoutUnits, hu, if_true, List.nil_append]
      by_cases hlt : i < (unitBits u).length
      · rw [List.getElem?_append_left hlt] at hi
        have he := getElem?_unitBits_false hi
        subst he
        right
        refine ⟨c₁, ?_⟩
        rw [List.getElem?_append_left (by rw [length_unitsForced_single, ← length_unitBits]; exact hlt),
          getElem?_unitsForced_single, if_pos hu]
      · rw [List.getElem?_append_right (by omega)] at hi
        rcases ih (off + u.nVars) _ hi with hm | ⟨a, ha⟩
        · left
          rw [length_unitBits] at hm
          rw [show off + i = off + u.nVars + (i - u.nVars) by rw [length_unitBits] at hlt; omega]
          exact hm
        · right
          refine ⟨a, ?_⟩
          rw [List.getElem?_append_right (by rw [length_unitsForced_single, ← length_unitBits]; omega),
            length_unitsForced_single, ← length_unitBits]
          exact ha
  | @readout k a g U D dk m hk hm _ ih =>
      intro off i hi
      rw [List.flatMap_cons] at hi
      rw [unitsForced_cons]
      simp only [readoutUnits, hk, Bool.false_eq_true, if_false, List.singleton_append, List.zip_cons_cons,
        List.flatMap_cons, List.mem_append]
      by_cases hlt : i < (unitBits (k, a, g)).length
      · rw [List.getElem?_append_left hlt] at hi
        have he := getElem?_unitBits_false hi
        subst he
        left; left
        simp [decoderSrc]
      · rw [List.getElem?_append_right (by omega)] at hi
        rcases ih (off + WrapUnit.nVars (k, a, g)) _ hi with hm' | ⟨a', ha⟩
        · left; right
          rw [length_unitBits] at hm'
          rw [show off + i = off + WrapUnit.nVars (k, a, g) + (i - WrapUnit.nVars (k, a, g)) by
            rw [length_unitBits] at hlt; omega]
          exact hm'
        · right
          refine ⟨a', ?_⟩
          rw [List.getElem?_append_right (by rw [length_unitsForced_single, ← length_unitBits]; omega),
            length_unitsForced_single, ← length_unitBits]
          exact ha

variable {fc} in
/-- **The island sites with the bank start keep the occurrences of the local tensors** or force them: the inclusion
first, forced, then the listed readouts facing the decoders in order. -/
theorem islandSitesB_occ {c c' : CExpr S} {u₀ : WrapUnit S} {U : List (WrapUnit S)}
    (hw : wrapUnits c = u₀ :: U) (h0 : fc u₀.1 = true) (hal : ReadsAlignedLen fc U (decoderUnits c')) :
    ∀ i, ((wrapUnits c).flatMap unitBits)[i]? = some false →
      some i ∈ (islandSitesB fc c₁ c c').1 ∨ ∃ a, (islandSitesB fc c₁ c c').2[i]? = some (some a) := by
  intro i hi
  rw [hw] at hi
  rcases occ_readouts fc c₁ (ReadsAlignedLen.forced h0 hal) 0 i hi with hm | ⟨a, ha⟩
  · left
    simp only [islandSitesB, islandSites_eq_U, islandSitesU, hw, List.mem_append]
    right
    rw [Nat.zero_add] at hm
    exact mem_zipIdx_flatMap_of_zip hm
  · right
    refine ⟨a, ?_⟩
    simp only [islandSitesB, islandSites_eq_U, islandSitesU, hw]
    exact ha

variable {fc} in
/-- **The island sites keep all the variables of an expression whose variables stand in its local tensors**, the
inclusion first. -/
theorem keepsAll_islandSitesB {c c' : CExpr S} (hU : UnitsOnly c) {u₀ : WrapUnit S}
    {U : List (WrapUnit S)} (hw : wrapUnits c = u₀ :: U) (h0 : fc u₀.1 = true) (h0t : u₀.2.2.count true = 0)
    (hF : ∀ u ∈ U, fc u.1 = true → u.2.1.count true = 0 ∧ u.2.2.count true = 0)
    (hR : ∀ u ∈ U, fc u.1 = false → u.2.1.count true = 0) (hal : ReadsAlignedLen fc U (decoderUnits c')) :
    KeepsAll c (islandSitesB fc c₁ c c') := by
  refine ⟨keepsAt_islandSitesB c₁ hU hw h0 h0t hF hR hal, fun i hi => ?_⟩
  apply islandSitesB_occ c₁ hw h0 hal i
  rw [← kinds_unitsOnly c hU, List.getElem?_map, hi]
  rfl

end Keeps

/-! ## A detached tree -/

section Detached

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The leg pieces of `D⁺`. -/
local notation "𝐥𝐠" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

variable {d : ℕ} (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

/-- **The island sites keep all the variables of a detached tree**: its readers (`keepsAt_islandSitesB_detached`),
the occurrence of its inclusion and of its equality tensors forced, the occurrences of its listed readouts the sources
of the occurrences of the decoders of its island core. -/
theorem keepsAll_islandSitesB_detached
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) {c c' : CExpr P.R.signature}
    (hc : Cat.nodePlus r.program 𝐥𝐠 K legs env i (.detached t w) = some c)
    (hal : ReadsAlignedLen fc (wrapUnits c).tail (decoderUnits c')) :
    KeepsAll c (islandSitesB fc c₁ c c') := by
  refine ⟨keepsAt_islandSitesB_detached Cat K r fc c₁ hK hfc hfcE hfcR hwire hi legs env hc hal, fun j hv => ?_⟩
  have hlp : ∀ j o a, legPiece (𝐥𝐠 i j o a) = true := fun j o a => legPiece_stdLegS Cat r.program _ _ i j o a
  have hlo : ∀ j o a, LegOne (𝐥𝐠 i j o a) := fun j o a => legOne_stdLegS Cat r.program _ _ i j o a
  have hU := unitsOnly_nodePlus Cat r.program hlo K legs env hc
  obtain ⟨m, ki, k₁, k₂, tm, hm, hki, hk₁, hk₂, htm, hw⟩ := wrapUnits_detached Cat r.program K hlp legs env hc
  have hal' := hal
  rw [hw, List.tail_cons] at hal'
  apply islandSitesB_occ c₁ hw (hfc m ki (hK t r.program w m hm) hki) hal' j
  rw [← kinds_unitsOnly c hU, List.getElem?_map, hv]
  rfl

end Detached

/-! ## Node by node -/

section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {d : ℕ}

/-- **The sites of the comparison at one node keep all its variables** when those of the earlier nodes do, every leg piece
carries one variable at most, and the island sites of a detached tree keep all its variables. -/
theorem pairNodeSites_keepsAll (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (ws : WordProgram)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (envProgram : ℕ → Option (CExpr P.R.signature))
    (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (hinv : ∀ j c sx, envProgram j = some c → envS j = some sx → KeepsAll c sx)
    (privE : Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (hlo : ∀ j o a, LegOne (leg i j o a))
    (hdet : ∀ t w, e = .detached t w → ∀ c c'', Cat.nodePlus ws leg K legs envProgram i e = some c → privE = some c'' →
      KeepsAll c (isl c c''))
    {c : CExpr P.R.signature} {sx : List (Option ℕ) × List (Option (Fin d))}
    (hc : Cat.nodePlus ws leg K legs envProgram i e = some c)
    (hs : pairNodeSites Cat leg ws isl legs envS (some c) privE i e = some sx) :
    KeepsAll c sx := by
  have hfixed : ∀ (k : Fin P.R.signature.coupons) (u v : Word),
      KeepsAll (Cat.wrapOcc ws (leg i 0) k u v) (fixedPairSites (d := d) Cat leg ws i u v) := by
    intro k u v
    unfold fixedPairSites
    refine keepsAll_cat (keepsAll_reflN _) (keepsAll_cat (keepsAll_reflN (CExpr.occ k))
      (keepsAll_chain _ (legChainOne_readsAt Cat ws (leg i 0) (hlo 0) _ v)) rfl) rfl
  cases e with
  | fixed t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hfixed k _ _
  | fixedMap t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hfixed k _ _
  | detached t w =>
      cases privE with
      | none => simp [pairNodeSites] at hs
      | some c'' =>
          simp only [pairNodeSites, Option.bind_some, Option.map_some, Option.some.injEq] at hs
          subst hs
          exact hdet t w rfl c c'' hc rfl
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      subst hc
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact keepsAll_nil (by simp [CExpr.varKinds])
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      subst hc
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact keepsAll_nil (by simp [CExpr.varKinds])
  | transport p w inv =>
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      have h1 : (CExpr.varKinds c).length = 1 := by
        simp only [PlusCatalogue.nodePlus] at hc
        split at hc
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · cases hc
      have := keepsAll_reflN (d := d) c
      rw [h1] at this
      exact this
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAll_cat (hinv a x xs hx hxs) (hinv b y ys hy hys) rfl
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAll_cat (hinv a x xs hx hxs) (hinv b y ys hy hys) rfl
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAll_cat (hinv a x xs hx hxs) (hinv m y ys hy hys) rfl
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAll_cat (hinv a x xs hx hxs) (hinv b y ys hy hys) rfl
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus] at hc
      simp only [pairNodeSites] at hs
      exact hinv a c sx hc hs
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAll_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAll_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAll_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAll_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc
      simp only [pairNodeSites, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hs
      obtain ⟨xLs, hxLs, xRs, hxRs, xJs, hxJs, rfl⟩ := hs
      have side : ∀ (t : ℕ) (wires tgt : List Item) {y : CExpr P.R.signature}
          {xs : List (Option ℕ) × List (Option (Fin d))}, envProgram t = some y →
          rotSideSites Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt (envS t) = some xs →
          KeepsAll (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt y) xs := by
        intro t wires tgt y xs hy h1
        rw [sideE_eq_getD]
        unfold rotSideSites at h1
        cases hsc : Cat.sideConst ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt with
        | none =>
            rw [hsc] at h1
            simp only [Option.getD_none]
            exact hinv t y xs hy h1
        | some c0 =>
            rw [hsc, Option.some.injEq] at h1
            subst h1
            simp only [Option.getD_some]
            exact keepsAll_reflN c0
      have hhL := side tL _ _ hL hxLs
      have hhR := side tR _ _ hR hxRs
      have hhJ := hinv j xJ xJs hJ hxJs
      refine keepsAll_cat (keepsAll_cat (c := .tensor _ _) hhL hhR rfl) hhJ ?_
      simp [CExpr.varKinds]

variable (Ev : EvalData (P := P))

/-- **The sites of the comparison along the expressions of a record keep all the variables** of every node, when every node
satisfies the hypotheses of `pairNodeSites_keepsAll`. -/
theorem jointFrom_keepsAll (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (hlo : ∀ i j o a, LegOne (leg i j o a))
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → KeepsAll c (isl c c'')) :
    ∀ (es : List ENode) (i : ℕ) acc, es = r.exprs.drop i → acc.1.length = acc.2.2.length →
      (∀ j c sx, acc.1.getD j none = some c → acc.2.2.getD j none = some sx → KeepsAll c sx) →
      ∀ j c sx, (jointFrom Cat Ev K leg isl r legs i acc es).1.getD j none = some c →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.2.getD j none = some sx → KeepsAll c sx
  | [], _, _, _, _, hinv => hinv
  | e :: rest, i, acc, hl, hn1, hinv => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h0 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hrest : rest = r.exprs.drop (i + 1) := by rw [← List.drop_drop, ← hl]; rfl
      simp only [jointFrom]
      refine jointFrom_keepsAll r leg isl legs hlo hdet rest (i + 1) _ hrest (by simp [hn1]) ?_
      intro j c sx hc hs
      simp only at hc hs
      rw [getD_append_last] at hc hs
      by_cases hj : j < acc.1.length
      · rw [if_pos hj] at hc
        rw [if_pos (by omega)] at hs
        exact hinv j c sx hc hs
      · by_cases hj2 : j = acc.1.length
        · rw [if_neg hj, if_pos hj2] at hc
          rw [if_neg (by omega), if_pos (by omega)] at hs
          rw [hc] at hs
          refine pairNodeSites_keepsAll Cat K leg r.program isl legs _ _ hinv _ i e (hlo i) ?_ hc hs
          intro t w htw c₁ c₃ h₁ h₃
          subst htw
          simp only [evalNode] at h₃
          exact hdet i t w _ c₁ c₃ he h₁ h₃
        · rw [if_neg hj, if_neg hj2] at hc
          cases hc

/-- **The sites of the comparison of `D⁺` with its evaluation keep all the variables of `D⁺`** at the root of a record,
when the island sites keep all the variables of every detached tree. -/
theorem keepsAll_siteFrom (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (legs : ℕ → Option (List Item × List Item)) (hlo : ∀ i j o a, LegOne (leg i j o a))
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → KeepsAll c (isl c c''))
    {c c' : CExpr P.R.signature}
    (hc : (Cat.plusFrom r.program leg K legs 0 [] r.exprs).getD r.rootNode none = some c)
    (hc' : (evalFrom Cat Ev K leg r legs 0 [] r.exprs).getD r.rootNode none = some c')
    (hE : (CExpr.expandVars X wsP c).isSome) :
    KeepsAll c (siteFrom X wsP L isl c c') := by
  have h1 := siteFrom_root Cat Ev K leg isl X wsP L r legs hc hc' hE
  refine jointFrom_keepsAll Cat K Ev r leg isl legs hlo hdet r.exprs 0 ([], [], []) (by simp) rfl
    (fun j c sx h => by simp at h) r.rootNode c _ ?_ h1
  rw [jointFrom_fst]; exact hc

end Nodes


/-! ## All the variables of `D⁺` -/

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)

/-- The leg pieces of `D⁺`. -/
local notation "𝐥𝐠" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

variable {d : ℕ} (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

/-- **The sites of the comparison of `D⁺` with its evaluation keep all the variables of `D⁺`** (the island sites with
the bank start at the forced coupons `fc`): every variable of `D⁺` is the source of a private variable or forced, under
the hypotheses of `keptReads_siteFrom`. -/
theorem keptAll_siteFrom (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K 𝐥𝐠 r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program 𝐥𝐠 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K 𝐥𝐠 r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars X wsP (Record.plusD Cat K r)).isSome) :
    KeepsAll (Record.plusD Cat K r) (siteFrom X wsP L (islandSitesB fc c₁) (Record.plusD Cat K r)
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2) := by
  refine keepsAll_siteFrom Cat K Ev r 𝐥𝐠 (islandSitesB fc c₁) X wsP L (r.exprLegs K)
    (fun i j o a => legOne_stdLegS Cat r.program _ _ i j o a) ?_ (plusFrom_root_of_isSome Cat K r _ hc)
    (evalFrom_root_of_isSome Cat Ev K r _ hc') hE
  intro i t w env c c'' hi h1 h2
  exact keepsAll_islandSitesB_detached Cat K r fc c₁ hK hfc hfcE hfcR hwire hi (r.exprLegs K) env h1
    (readsAlignedLen_detached_runs Cat Ev K r fc hlen hi h1 h2)

end Plus

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Even.Direct.OwnerStartReaders
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.TypingMarksOwner

/-!
# The labels the nodes start are the labels of their starts but the reads

Lemma 14.34 (one start is chosen and every
further start equals its transported slot).

The starts of a node (`nodeMarksOfF`) are its starts but its reads (`nodeStartMarksF`), then its reads
(`nodeMarksOfF_split`): at a coupon node not of list `1` the reader variables of its leaving letters, at an owner its
carried positions at the start variables of its recipe. A label starts at a node (`ReplayDeco.NodeStarted`) exactly
when it is the label of one of these starts (`nodeStarted_iff_startMarks`). The labels of the reader variables of a
coupon node are those of its leaving letters (`map_fst_couponMarks`). On segments of one letter each, a start variable
of an owner reads the letter of a leaving output segment of an occurrence (at a decoder, but the leg), of a read or a
fresh segment of a table leaving the table, or of the segment of a cut (`label_mem_of_startMark`), and every such letter
is read by a start variable (`exists_startMark_of_mem`), when the tables flag only read inputs they read and the cuts
lie at the caps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The labels of the leaving letters -/

section Letters

variable (P : DecoProgram)

/-- The labels of the indexed letters are the labels of the letters. -/
theorem map_fst_mapIdx_label (w : DecoWord) (base : ℕ) :
    (w.mapIdx fun i t => (t.2.1, base + i)).map Prod.fst = w.map fun t => t.2.1 := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- **The labels of the starts of the leaving letters of a list of segments** are the labels of the letters of its
leaving segments. -/
theorem map_fst_couponMarks : ∀ (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)),
    (couponMarks P base l).map Prod.fst =
      ((l.filter fun s => s.2.2.1).flatMap fun s => decoWordAt P s.1 s.2.1).map fun t => t.2.1
  | _, [] => rfl
  | base, s :: l => by
      have ih := map_fst_couponMarks (base + P.len s.1) l
      cases h : s.2.2.1
      · simp [couponMarks, h, ih]
      · simp [couponMarks, h, ih, map_fst_mapIdx_label]

/-- The letter of a segment of one letter. -/
def segLetter (σ : ℕ × Bool × Bool × ℕ) : DecoLetter := (decoWordAt P σ.1 σ.2.1).getD 0 ((0, false), (0, 0), [])

/-- **A segment of one letter reads its letter.** -/
theorem decoWordAt_eq_segLetter {σ : ℕ × Bool × Bool × ℕ} (h : P.len σ.1 = 1) :
    decoWordAt P σ.1 σ.2.1 = [segLetter P σ] := by
  have hl : (decoWordAt P σ.1 σ.2.1).length = 1 := by rw [length_decoWordAt, h]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  simp [segLetter, ha]

/-- **On segments of one letter each, the letters with the directions of their segments are one per segment.** -/
theorem flatMap_dirLetters_one : ∀ l : List (ℕ × Bool × Bool × ℕ), (∀ σ ∈ l, P.len σ.1 = 1) →
    (l.flatMap fun s => (decoWordAt P s.1 s.2.1).map fun t => (t, s.2.2.1)) =
      l.map fun s => (segLetter P s, s.2.2.1)
  | [], _ => rfl
  | σ :: l, h => by
      rw [List.flatMap_cons, List.map_cons, decoWordAt_eq_segLetter P (h σ List.mem_cons_self),
        flatMap_dirLetters_one l fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)]
      rfl

/-- The flagged place after the flagged places below it. -/
theorem getElem?_filter_range_flag (f : ℕ → Bool) {n j : ℕ} (hj : j < n) (hf : f j = true) :
    ((List.range n).filter f)[((List.range j).filter f).length]? = some j := by
  rw [filter_range_cons_split f hj hf, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

end Letters

/-! ## The start letters of a recipe -/

namespace ReplayDeco

variable (Dd : ReplayDeco) (NT : NodeTables R.signature) (p : MacroState)

/-- **The start letters of a recipe** (Lemma 14.34): the start letters of its tables and occurrences, then the
letters of the cuts of its words. -/
def recipeStartLetters (r : Recipe) : List DecoLetter :=
  (recipeTriples r).flatMap (fun c =>
      if NT.listOne c.1 then Dd.tableReadLetters NT p c else Dd.occReadLetters NT p c) ++
    r.addresses.flatMap (Dd.cutLetters p)

/-- The start letters of an owner node are the start letters of its recipe. -/
theorem startLetters_owner {v : MacroVertex} {r : Recipe} (hv : v.1 = .inr r) :
    Dd.startLetters NT p v = Dd.recipeStartLetters NT p r := by
  obtain ⟨kind, row⟩ := v
  simp only at hv
  subst hv
  rfl

/-- The start letters of a coupon node are the starting letters of its port segments. -/
theorem startLetters_coupon {v : MacroVertex} {l : ℕ} (hv : v.1 = .inl l) :
    Dd.startLetters NT p v = if NT.listOne l then [] else v.2.flatMap fun q =>
      ((Dd.portSegs p q).filter fun s => s.2.2.1).flatMap fun s => decoWordAt (Dd.prog p) s.1 s.2.1 := by
  obtain ⟨kind, row⟩ := v
  simp only at hv
  subst hv
  rfl

/-- A start letter of a composite is a start letter of one of its factors. -/
theorem mem_recipeStartLetters_comp {f g : Recipe} {t : DecoLetter} :
    t ∈ Dd.recipeStartLetters NT p (.comp f g) ↔
      t ∈ Dd.recipeStartLetters NT p f ∨ t ∈ Dd.recipeStartLetters NT p g := by
  simp only [recipeStartLetters, recipeTriples, Expr.addresses, List.flatMap_append, List.mem_append]
  tauto

/-- A start letter of a tensor is a start letter of one of its factors. -/
theorem mem_recipeStartLetters_tensor {f g : Recipe} {t : DecoLetter} :
    t ∈ Dd.recipeStartLetters NT p (.tensor f g) ↔
      t ∈ Dd.recipeStartLetters NT p f ∨ t ∈ Dd.recipeStartLetters NT p g := by
  simp only [recipeStartLetters, recipeTriples, Expr.addresses, List.flatMap_append, List.mem_append]
  tauto

end ReplayDeco

/-! ## The start variables of an owner read its start letters -/

section Owner

variable (Dd : ReplayDeco) (NT : NodeTables R.signature) (p : MacroState) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

/-- The word program erases the decorated program. -/
alias words_prog := SymPlGH.Record.Direct.hws_prog

/-- **A start variable of an owner reads a start letter** (Lemma 14.34): in a recipe typed by
segments of one letter each, the label of the letter of every carried position at a start variable is the label of a
start letter of the recipe: of a leaving output segment of an occurrence (at a decoder, but the leg), of a read source
segment or a fresh target segment of a table leaving it, or of the segment of a cut. -/
theorem label_mem_of_startMark : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries r →
    AtomsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc (Dd.segsAt p) (Dd.raOf p)).length →
    (∀ a ∈ r.addresses, ∀ σ ∈ Dd.segsAt p (Dd.raOf p a), (Dd.prog p).len σ.1 = 1) →
    ∀ e ∈ passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) r offW offV ms,
      recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) r offV e.2.2 = true →
      carriedLabel (Dd.prog p) e ∈ (Dd.recipeStartLetters NT p r).map fun t => t.2.1
  | .coupon l s t, offW, offV, ms, hW, hA, hl, hone, e, he, hst => by
      have hws := words_prog Dd p
      have hl' : ms.length = (Dd.segsAt p (Dd.raOf p s)).length := by simpa [Expr.segSrc] using hl
      have hone_s : ∀ σ ∈ Dd.segsAt p (Dd.raOf p s), (Dd.prog p).len σ.1 = 1 := hone s (by simp [Expr.addresses])
      have hone_t : ∀ σ ∈ Dd.segsAt p (Dd.raOf p t), (Dd.prog p).len σ.1 = 1 := hone t (by simp [Expr.addresses])
      have hws1 : ∀ σ ∈ Dd.segsAt p (Dd.raOf p t), ((Dd.words p).word σ.1).length = 1 := fun σ hσ => by
        rw [← hws σ.1, List.length_map]
        exact hone_t σ hσ
      have he' : e ∈ passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
          (.coupon l s t) offW offV ms := he
      have hRS : Dd.recipeStartLetters NT p (.coupon l s t) =
          (if NT.listOne l then Dd.tableReadLetters NT p (l, s, t) else Dd.occReadLetters NT p (l, s, t)) ++
            (Dd.cutLetters p s ++ Dd.cutLetters p t) := by
        simp [ReplayDeco.recipeStartLetters, recipeTriples, Expr.addresses]
      rw [hRS]
      cases hL : NT.listOne l
      · -- an occurrence: the reader of a leaving output letter
        obtain ⟨hs, -, hocc, -⟩ := hW
        obtain ⟨k, hk, hin, -, -, -⟩ := hocc hL
        have hli : (letterRefs (Dd.prog p) (Dd.segsAt p (Dd.raOf p s)) ms).length =
            (R.signature.input k).length := by
          rw [length_letterRefs_segDecoWord (Dd.prog p) _ ms hl'.symm,
            length_labelled (Dd.words p) (Dd.prog p) hws _ _ hs, hin, List.length_map]
        simp only [recipeStartF, hL, Bool.false_eq_true, ↓reduceIte, hk, Bool.and_eq_true, decide_eq_true_eq] at hst
        simp only [passCarried, hL, Bool.false_eq_true, ↓reduceIte, hk, List.mem_append] at he'
        rcases he' with he' | he'
        · -- the input layer reads no start variable
          have := carriedAt_vars (Dd.prog p) _ _ _ e he'
          omega
        · obtain ⟨j, σ, m, hσ, hdec, rfl⟩ : ∃ j σ m, (Dd.segsAt p (Dd.raOf p t))[j]? = some σ ∧
              ((decoderLeg NT (Dd.words p) l (Dd.raOf p t) k).isSome = true →
                j + 1 < (Dd.segsAt p (Dd.raOf p t)).length) ∧
              e = (m, (σ.1, 0, σ.2.1), offV + (R.signature.input k).length + 1 + j) := by
            cases hd : decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
            | none =>
                simp only [hd] at he'
                obtain ⟨j, σ, m, hσ, -, rfl⟩ := mem_carriedAt_one (Dd.prog p) hone_t he'
                exact ⟨j, σ, m, hσ, fun h => absurd h (by simp), rfl⟩
            | some _ =>
                simp only [hd] at he'
                obtain ⟨j, σ, m, hσ, -, rfl⟩ := mem_carriedAt_one (Dd.prog p)
                  (fun τ hτ => hone_t τ ((List.dropLast_prefix _).subset hτ)) he'
                have hj : j < (Dd.segsAt p (Dd.raOf p t)).dropLast.length := lt_length_of_getElem? hσ
                rw [List.length_dropLast] at hj
                exact ⟨j, σ, m, getElem?_of_dropLast hσ, fun _ => by omega, rfl⟩
          have hdir : σ.2.2.1 = true := by
            obtain ⟨-, h2⟩ := hst
            dsimp only at h2
            rw [show offV + (R.signature.input k).length + 1 + j - (offV + (R.signature.input k).length + 1) = j by
              omega, segDirAt_one (Dd.words p) hws1 hσ] at h2
            exact h2
          refine List.mem_map.mpr ⟨segLetter (Dd.prog p) σ, List.mem_append_left _ ?_, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte, ReplayDeco.occReadLetters, hk]
          rw [flatMap_dirLetters_one (Dd.prog p) _ hone_t]
          refine List.mem_map.mpr ⟨(segLetter (Dd.prog p) σ, σ.2.2.1), List.mem_filter.mpr ⟨?_, hdir⟩, rfl⟩
          split_ifs with hd
          · rw [← List.map_dropLast]
            refine List.mem_map_of_mem ?_
            have hj := hdec hd
            refine List.mem_of_getElem? (i := j) ?_
            have hj1 : j < (Dd.segsAt p (Dd.raOf p t)).length - 1 := by omega
            rw [List.getElem?_dropLast]
            simp only [hj1, ↓reduceIte]
            exact hσ
          · exact List.mem_map_of_mem (List.mem_of_getElem? hσ)
      · have hfa := hW.2.2.2 hL
        simp only [passCarried, hL, ↓reduceIte, List.mem_append] at he'
        simp only [recipeStartF, hL, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
        rcases he' with he' | he'
        · -- a reader of a read input
          unfold inCarried at he'
          cases hi : inReadOf NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) with
          | none => simp [hi] at he'
          | some ri =>
              simp only [hi] at he'
              obtain ⟨i, j, σ, m, hij, hσ, -, rfl⟩ := mem_freshCarried (Dd.prog p) hl' he'
              dsimp only at hst
              have hiv : i < inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) := by
                rw [inVars_eq_length hfa offV ms hl']
                simp only [inCarried, hi, length_freshCarried, hl', Nat.min_self]
                exact lt_length_of_getElem? hij
              have hdir : σ.2.2.1 = false := by
                rcases hst with ⟨-, hst⟩ | ⟨⟨h1, -⟩, -⟩
                · rw [show offV + i - offV = i by omega] at hst
                  simp only [inStartAt, hij, List.getD_eq_getElem?_getD, hσ, Option.getD_some,
                    Bool.not_eq_true'] at hst
                  exact hst
                · omega
              have hflag := (flag_of_getElem?_filter hij).1
              refine List.mem_map.mpr ⟨segLetter (Dd.prog p) σ, List.mem_append_left _ ?_, rfl⟩
              simp only [↓reduceIte, ReplayDeco.tableReadLetters]
              refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, ?_, ?_⟩)
              · refine List.mem_filter.mpr ⟨List.mem_range.mpr (lt_length_of_getElem? hσ), ?_⟩
                simp [hflag, List.getD_eq_getElem?_getD, hσ, hdir]
              · rw [List.getD_eq_getElem?_getD, hσ, Option.getD_some,
                  decoWordAt_eq_segLetter (Dd.prog p) (hone_s σ (List.mem_of_getElem? hσ))]
                exact List.mem_singleton_self _
        · -- a reader of a fresh output
          have hlenT : (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))).length =
              (Dd.segsAt p (Dd.raOf p t)).length := by
            simp only [AtomsOK, hL, ↓reduceIte] at hA
            exact hA.1
          obtain ⟨i, j, σ, m, hij, hσ, -, rfl⟩ := mem_freshCarried (Dd.prog p) hlenT he'
          dsimp only at hst
          have hdir : σ.2.2.1 = true := by
            rcases hst with ⟨⟨-, h2⟩, -⟩ | ⟨-, hst⟩
            · omega
            · rw [show offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) + i -
                  (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) = i by omega] at hst
              simp only [freshStartAt, hij, List.getD_eq_getElem?_getD, hσ, Option.getD_some] at hst
              exact hst
          have hflag := (flag_of_getElem?_filter hij).1
          refine List.mem_map.mpr ⟨segLetter (Dd.prog p) σ, List.mem_append_left _ ?_, rfl⟩
          simp only [↓reduceIte, ReplayDeco.tableReadLetters]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, ?_, ?_⟩)
          · refine List.mem_filter.mpr ⟨List.mem_range.mpr (lt_length_of_getElem? hσ), ?_⟩
            simp [hflag, ReplayDeco.outSeg, List.getD_eq_getElem?_getD, hσ, hdir]
          · simp only [ReplayDeco.outSeg, List.getD_eq_getElem?_getD, hσ, Option.getD_some]
            rw [decoWordAt_eq_segLetter (Dd.prog p) (hone_t σ (List.mem_of_getElem? hσ))]
            exact List.mem_singleton_self _
  | .identity _, _, _, _, _, _, _, _, e, he, _ => by simp [passCarriedR] at he
  | .cup _, _, _, _, _, _, _, _, e, he, _ => by simp [passCarriedR] at he
  | .cap w, offW, offV, ms, hW, _, _, hone, e, he, _ => by
      simp only [passCarriedR, List.mem_map] at he
      obtain ⟨ci, hci, rfl⟩ := he
      have hcw : (Dd.cutsAt p w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      have hc : ci.1 ∈ Dd.cutsAt p w := List.mem_of_getElem? hcw
      have hlt : ci.1.1 < (Dd.segsAt p (Dd.raOf p w)).length := (hW.2 ci.1 hc).1
      have hσ : (Dd.segsAt p (Dd.raOf p w)).getD ci.1.1 (0, false, false, 0) ∈ Dd.segsAt p (Dd.raOf p w) := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      have h1 := hone w (by simp [Expr.addresses]) _ hσ
      refine List.mem_map.mpr ⟨segLetter (Dd.prog p) ((Dd.segsAt p (Dd.raOf p w)).getD ci.1.1 (0, false, false, 0)),
        ?_, rfl⟩
      simp only [ReplayDeco.recipeStartLetters, recipeTriples, List.flatMap_nil, Expr.addresses, List.flatMap_cons,
        List.append_nil, List.nil_append]
      refine List.mem_flatMap.mpr ⟨ci.1, hc, ?_⟩
      rw [decoWordAt_eq_segLetter (Dd.prog p) h1]
      exact List.mem_singleton_self _
  | .comp f g, offW, offV, ms, hW, hA, hl, hone, e, he, hst => by
      have hws := words_prog Dd p
      have hlg : (memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv f offW offV ms).length =
          (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        rw [length_memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p) X carries
          TableOK f offW offV ms hW.1 hA.1 hl, length_eq_of_key hW.2.2]
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws f offW offV ms hW.1 hA.1 hl e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) f offW offV ms e
            he)
        have hst' : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f offV e.2.2 = true := by
          simp only [recipeStartF] at hst
          rwa [recipeStartF_left NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.2] at hst
        obtain ⟨t, ht, htl⟩ := List.mem_map.mp (label_mem_of_startMark f offW offV ms hW.1 hA.1 hl
          (fun a ha => hone a (List.mem_append_left _ ha)) e he hst')
        exact List.mem_map.mpr ⟨t, (ReplayDeco.mem_recipeStartLetters_comp Dd NT p).mpr (Or.inl ht), htl⟩
      · have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws g _ _ _ hW.2.1 hA.2 hlg e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) g _ _ _ e he)
        have hst' : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) g
            (offV + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) e.2.2 = true := by
          simp only [recipeStartF] at hst
          rwa [recipeStartF_right NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.1] at hst
        obtain ⟨t, ht, htl⟩ := List.mem_map.mp (label_mem_of_startMark g _ _ _ hW.2.1 hA.2 hlg
          (fun a ha => hone a (List.mem_append_right _ ha)) e he hst')
        exact List.mem_map.mpr ⟨t, (ReplayDeco.mem_recipeStartLetters_comp Dd NT p).mpr (Or.inr ht), htl⟩
  | .tensor f g, offW, offV, ms, hW, hA, hl, hone, e, he, hst => by
      have hws := words_prog Dd p
      have hl2 : ms.length =
          (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length + (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f g offV ms).length =
          (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simp [armIn]
        omega
      have hlg : (ms.drop (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length).length =
          (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simp
        omega
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws f offW offV _ hW.1 hA.1 hlf e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) f offW offV _ e
            he)
        have hst' : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f offV e.2.2 = true := by
          simp only [recipeStartF] at hst
          rwa [recipeStartF_left NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.2] at hst
        obtain ⟨t, ht, htl⟩ := List.mem_map.mp (label_mem_of_startMark f offW offV _ hW.1 hA.1 hlf
          (fun a ha => hone a (List.mem_append_left _ ha)) e he hst')
        exact List.mem_map.mpr ⟨t, (ReplayDeco.mem_recipeStartLetters_tensor Dd NT p).mpr (Or.inl ht), htl⟩
      · have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws g _ _ _ hW.2 hA.2 hlg e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) g _ _ _ e he)
        have hst' : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) g
            (offV + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) e.2.2 = true := by
          simp only [recipeStartF] at hst
          rwa [recipeStartF_right NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.1] at hst
        obtain ⟨t, ht, htl⟩ := List.mem_map.mp (label_mem_of_startMark g _ _ _ hW.2 hA.2 hlg
          (fun a ha => hone a (List.mem_append_right _ ha)) e he hst')
        exact List.mem_map.mpr ⟨t, (ReplayDeco.mem_recipeStartLetters_tensor Dd NT p).mpr (Or.inr ht), htl⟩

/-- **Every start letter of an owner is read by a start variable** (Lemma 14.34): in a recipe
reading each address once, typed by segments of one letter each, whose tables flag only read inputs they read and
whose words carry cuts only at its caps, every start letter has the label of the letter of a carried position at a
start variable. -/
theorem exists_startMark_of_mem : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    r.addresses.Nodup →
    WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries r →
    AtomsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc (Dd.segsAt p) (Dd.raOf p)).length →
    (∀ a ∈ r.addresses, ∀ σ ∈ Dd.segsAt p (Dd.raOf p a), (Dd.prog p).len σ.1 = 1) →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ j,
      segInFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true →
      (inReadOf NT (Dd.words p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2)).isSome) →
    (∀ w ∈ r.addresses, Dd.cutsAt p w ≠ [] → w ∈ Expr.capAddrs r) →
    ∀ x ∈ Dd.recipeStartLetters NT p r, ∃ e ∈ passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      cw cv (Dd.prog p) r offW offV ms,
      recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) r offV e.2.2 = true ∧
        carriedLabel (Dd.prog p) e = x.2.1
  | .coupon l s t, offW, offV, ms, _, hW, hA, hl, hone, hinR, hcut, x, hx => by
      have hws := words_prog Dd p
      have hl' : ms.length = (Dd.segsAt p (Dd.raOf p s)).length := by simpa [Expr.segSrc] using hl
      have hone_s : ∀ σ ∈ Dd.segsAt p (Dd.raOf p s), (Dd.prog p).len σ.1 = 1 := hone s (by simp [Expr.addresses])
      have hone_t : ∀ σ ∈ Dd.segsAt p (Dd.raOf p t), (Dd.prog p).len σ.1 = 1 := hone t (by simp [Expr.addresses])
      have hws1 : ∀ σ ∈ Dd.segsAt p (Dd.raOf p t), ((Dd.words p).word σ.1).length = 1 := fun σ hσ => by
        rw [← hws σ.1, List.length_map]
        exact hone_t σ hσ
      have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
      have hnocut : ∀ w ∈ (Expr.coupon l s t).addresses, Dd.cutLetters p w = [] := by
        intro w hw
        by_contra hne
        have hcw : Dd.cutsAt p w ≠ [] := fun h => hne (by simp [ReplayDeco.cutLetters, h])
        have := hcut w hw hcw
        simp [Expr.capAddrs] at this
      have hx' : x ∈ (if NT.listOne l then Dd.tableReadLetters NT p (l, s, t)
          else Dd.occReadLetters NT p (l, s, t)) := by
        simp only [ReplayDeco.recipeStartLetters, recipeTriples, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hx
        rcases hx with hx | hx
        · exact hx
        · obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
          rw [hnocut w hw] at hxw
          exact absurd hxw List.not_mem_nil
      have hvars := fun e he => passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV
        rail (Dd.prog p) X carries TableOK hws (.coupon l s t) offW offV ms hW hA hl e he
      have hc : recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t) =
          couponExpr NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) := rfl
      cases hL : NT.listOne l
      · -- an occurrence: a leaving output letter
        simp only [hL, Bool.false_eq_true, ↓reduceIte] at hx'
        obtain ⟨-, -, hocc, -⟩ := hW
        obtain ⟨k, hk, -, -, -, -⟩ := hocc hL
        have hcvl : (cv offV).length = (Dd.segsAt p (Dd.raOf p t)).length := by
          simpa [AtomsOK, hL] using hA
        simp only [ReplayDeco.occReadLetters, hk] at hx'
        rw [flatMap_dirLetters_one (Dd.prog p) _ hone_t] at hx'
        obtain ⟨⟨x', b⟩, hxb, rfl⟩ := List.mem_map.mp hx'
        obtain ⟨hxb, hb⟩ := List.mem_filter.mp hxb
        simp only at hb
        subst hb
        obtain ⟨j, σ, m, hσ, hxσ, hmem⟩ : ∃ j σ m, (Dd.segsAt p (Dd.raOf p t))[j]? = some σ ∧
            (segLetter (Dd.prog p) σ, σ.2.2.1) = (x', true) ∧
            (m, (σ.1, 0, σ.2.1), offV + (R.signature.input k).length + 1 + j) ∈
              passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
                (.coupon l s t) offW offV ms := by
          cases hd : decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
          | none =>
              simp only [hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hxb
              obtain ⟨σ, hσm, hfσ⟩ := List.mem_map.mp hxb
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hσm
              have hjl := lt_length_of_getElem? hj
              have hσj : (Dd.segsAt p (Dd.raOf p t))[j] = σ :=
                Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hj)
              have hm := mem_carriedAt_index (Dd.prog p) (base := offV + (R.signature.input k).length + 1) hone_t hjl
                (show j < (cv offV).length by omega)
              simp only [hσj] at hm
              refine ⟨j, σ, (cv offV)[j]'(by omega), hj, hfσ, ?_⟩
              simp only [passCarried, hL, Bool.false_eq_true, ↓reduceIte, hk, hd, List.mem_append]
              exact Or.inr hm
          | some _ =>
              simp only [hd, Option.isSome_some, ↓reduceIte] at hxb
              rw [← List.map_dropLast] at hxb
              obtain ⟨σ, hσm, hfσ⟩ := List.mem_map.mp hxb
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hσm
              have hjd := lt_length_of_getElem? hj
              have hσj : (Dd.segsAt p (Dd.raOf p t)).dropLast[j] = σ :=
                Option.some.inj ((List.getElem?_eq_getElem hjd).symm.trans hj)
              have hjc : j < (cv offV).length := by
                rw [List.length_dropLast] at hjd
                omega
              have hm := mem_carriedAt_index (Dd.prog p) (base := offV + (R.signature.input k).length + 1)
                (l := (Dd.segsAt p (Dd.raOf p t)).dropLast) (fun τ hτ => hone_t τ (List.dropLast_subset _ hτ)) hjd hjc
              simp only [hσj] at hm
              refine ⟨j, σ, (cv offV)[j]'hjc, getElem?_of_dropLast hj, hfσ, ?_⟩
              simp only [passCarried, hL, Bool.false_eq_true, ↓reduceIte, hk, hd, List.mem_append]
              exact Or.inr hm
        refine ⟨_, hmem, ?_, ?_⟩
        · have hb := hvars _ hmem
          simp only [recipeStartF, hL, Bool.false_eq_true, ↓reduceIte, hk, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by simpa [hc] using hb.2⟩, ?_⟩
          rw [show offV + (R.signature.input k).length + 1 + j - (offV + (R.signature.input k).length + 1) = j by
            omega, segDirAt_one (Dd.words p) hws1 hσ]
          exact (Prod.mk.inj hxσ).2
        · exact congrArg (fun z => z.2.1) (Prod.mk.inj hxσ).1
      · simp only [hL, ↓reduceIte] at hx'
        have hfa := hW.2.2.2 hL
        have hlenT : (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))).length =
            (Dd.segsAt p (Dd.raOf p t)).length := by
          have h := hA
          simp only [AtomsOK, hL, ↓reduceIte] at h
          exact h.1
        simp only [ReplayDeco.tableReadLetters, List.mem_append] at hx'
        rcases hx' with hx' | hx'
        · -- a letter of a read source segment leaving the table
          obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx'
          obtain ⟨hjr, hjf⟩ := List.mem_filter.mp hj
          have hjl := List.mem_range.mp hjr
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hjf
          obtain ⟨hf, hdir⟩ := hjf
          obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.mp (hinR (l, s, t) hc0 hL j hf)
          have hgetD : (Dd.segsAt p (Dd.raOf p s)).getD j (0, false, false, 0) = (Dd.segsAt p (Dd.raOf p s))[j] :=
            List.getD_eq_getElem _ _ hjl
          rw [hgetD] at hdir hxj
          rw [decoWordAt_eq_segLetter (Dd.prog p) (hone_s _ (List.getElem_mem hjl)), List.mem_singleton] at hxj
          have hm := mem_freshCarried_of_flag (Dd.prog p) (base := offV)
            (fresh := segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) hjl (show j < ms.length by omega) hf
          have hin : (ms[j]'(by omega), ((Dd.segsAt p (Dd.raOf p s))[j].1, 0, (Dd.segsAt p (Dd.raOf p s))[j].2.1),
              offV + ((List.range j).filter (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t))).length) ∈
              inCarried NT (Dd.words p) (Dd.prog p) (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t) offV ms := by
            simp only [inCarried, hri]
            exact hm
          refine ⟨_, by simp only [passCarriedR, passCarried, hL, ↓reduceIte, List.mem_append]; exact Or.inl hin,
            ?_, ?_⟩
          · have hiv := (inCarried_var _ hin).2
            rw [← inVars_eq_length hfa offV ms hl'] at hiv
            simp only [recipeStartF, hL, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            refine Or.inl ⟨⟨by omega, hiv⟩, ?_⟩
            rw [Nat.add_sub_cancel_left]
            simp only [inStartAt, getElem?_filter_range_flag _ hjl hf, hgetD, hdir, Bool.not_false]
          · rw [hxj]
            rfl
        · -- a letter of a fresh target segment leaving the table
          obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx'
          obtain ⟨hjr, hjf⟩ := List.mem_filter.mp hj
          have hjl := List.mem_range.mp hjr
          simp only [Bool.and_eq_true] at hjf
          obtain ⟨hf, hdir⟩ := hjf
          have hgetD : (Dd.segsAt p (Dd.raOf p t)).getD j (0, false, false, 0) = (Dd.segsAt p (Dd.raOf p t))[j] :=
            List.getD_eq_getElem _ _ hjl
          simp only [ReplayDeco.outSeg, hgetD] at hdir hxj
          rw [decoWordAt_eq_segLetter (Dd.prog p) (hone_t _ (List.getElem_mem hjl)), List.mem_singleton] at hxj
          have hm := mem_freshCarried_of_flag (Dd.prog p)
            (base := offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
            (msT := cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)))
            (fresh := segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) hjl (by omega) hf
          have hmem : ((cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)))[j]'(by omega),
              ((Dd.segsAt p (Dd.raOf p t))[j].1, 0, (Dd.segsAt p (Dd.raOf p t))[j].2.1),
              offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) +
                ((List.range j).filter (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t))).length) ∈
              passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
                (.coupon l s t) offW offV ms := by
            simp only [passCarried, hL, ↓reduceIte, List.mem_append]
            exact Or.inr hm
          refine ⟨_, hmem, ?_, ?_⟩
          · have hb := hvars _ hmem
            simp only [recipeStartF, hL, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            refine Or.inr ⟨⟨by omega, by simpa [hc] using hb.2⟩, ?_⟩
            rw [Nat.add_sub_cancel_left]
            simp only [freshStartAt, getElem?_filter_range_flag _ hjl hf, hgetD, hdir]
          · rw [hxj]
            rfl
  | .identity w, _, _, _, _, _, _, _, _, _, hcut, x, hx => by
      have hcw : Dd.cutsAt p w = [] := by
        by_contra hne
        have := hcut w (by simp [Expr.addresses]) hne
        simp [Expr.capAddrs] at this
      simp [ReplayDeco.recipeStartLetters, recipeTriples, Expr.addresses, ReplayDeco.cutLetters, hcw] at hx
  | .cup w, _, _, _, _, _, _, _, _, _, hcut, x, hx => by
      have hcw : Dd.cutsAt p w = [] := by
        by_contra hne
        have := hcut w (by simp [Expr.addresses]) hne
        simp [Expr.capAddrs] at this
      simp [ReplayDeco.recipeStartLetters, recipeTriples, Expr.addresses, ReplayDeco.cutLetters, hcw] at hx
  | .cap w, offW, offV, ms, _, hW, _, _, hone, _, _, x, hx => by
      simp only [ReplayDeco.recipeStartLetters, recipeTriples, List.flatMap_nil, Expr.addresses, List.flatMap_cons,
        List.append_nil, List.nil_append] at hx
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
      obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hc
      have hci : (c, idx) ∈ (Dd.cutsAt p w).zipIdx := List.mem_zipIdx_iff_getElem?.mpr hidx
      have hlt : c.1 < (Dd.segsAt p (Dd.raOf p w)).length := (hW.2 c hc).1
      have hσ : (Dd.segsAt p (Dd.raOf p w)).getD c.1 (0, false, false, 0) ∈ Dd.segsAt p (Dd.raOf p w) := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      have h1 := hone w (by simp [Expr.addresses]) _ hσ
      rw [decoWordAt_eq_segLetter (Dd.prog p) h1, List.mem_singleton] at hxc
      refine ⟨_, List.mem_map.mpr ⟨(c, idx), hci, rfl⟩, ?_, ?_⟩
      · have := (List.getElem?_eq_some_iff.mp hidx).1
        simp only [recipeStartF, decide_eq_true_eq]
        omega
      · rw [hxc]
        rfl
  | .comp f g, offW, offV, ms, hnd, hW, hA, hl, hone, hinR, hcut, x, hx => by
      have hws := words_prog Dd p
      have hlg : (memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv f offW offV ms).length =
          (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        rw [length_memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p) X carries
          TableOK f offW offV ms hW.1 hA.1 hl, length_eq_of_key hW.2.2]
      have hcutf : ∀ w ∈ f.addresses, Dd.cutsAt p w ≠ [] → w ∈ Expr.capAddrs f := fun w hw hne => by
        rcases List.mem_append.mp (hcut w (List.mem_append_left _ hw) hne) with h | h
        · exact h
        · exact absurd (Expr.capAddrs_sub g w h) (List.disjoint_of_nodup_append hnd hw)
      have hcutg : ∀ w ∈ g.addresses, Dd.cutsAt p w ≠ [] → w ∈ Expr.capAddrs g := fun w hw hne => by
        rcases List.mem_append.mp (hcut w (List.mem_append_right _ hw) hne) with h | h
        · exact absurd hw (List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f w h))
        · exact h
      rcases (ReplayDeco.mem_recipeStartLetters_comp Dd NT p).mp hx with hx | hx
      · obtain ⟨e, he, hst, hlab⟩ := exists_startMark_of_mem f offW offV ms (List.nodup_append.mp hnd).1 hW.1 hA.1 hl
          (fun a ha => hone a (List.mem_append_left _ ha)) (fun c hc => hinR c (List.mem_append_left _ hc)) hcutf x hx
        have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws f offW offV ms hW.1 hA.1 hl e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) f offW offV ms e
            he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, hlab⟩
        simp only [recipeStartF]
        rw [recipeStartF_left NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.2]
        exact hst
      · obtain ⟨e, he, hst, hlab⟩ := exists_startMark_of_mem g _ _ _ (List.nodup_append.mp hnd).2.1 hW.2.1 hA.2 hlg
          (fun a ha => hone a (List.mem_append_right _ ha)) (fun c hc => hinR c (List.mem_append_right _ hc)) hcutg x hx
        have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws g _ _ _ hW.2.1 hA.2 hlg e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) g _ _ _ e he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, hlab⟩
        simp only [recipeStartF]
        rw [recipeStartF_right NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.1]
        exact hst
  | .tensor f g, offW, offV, ms, hnd, hW, hA, hl, hone, hinR, hcut, x, hx => by
      have hws := words_prog Dd p
      have hl2 : ms.length =
          (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length + (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f g offV ms).length =
          (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simp [armIn]
        omega
      have hlg : (ms.drop (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length).length =
          (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simp
        omega
      have hcutf : ∀ w ∈ f.addresses, Dd.cutsAt p w ≠ [] → w ∈ Expr.capAddrs f := fun w hw hne => by
        rcases List.mem_append.mp (hcut w (List.mem_append_left _ hw) hne) with h | h
        · exact h
        · exact absurd (Expr.capAddrs_sub g w h) (List.disjoint_of_nodup_append hnd hw)
      have hcutg : ∀ w ∈ g.addresses, Dd.cutsAt p w ≠ [] → w ∈ Expr.capAddrs g := fun w hw hne => by
        rcases List.mem_append.mp (hcut w (List.mem_append_right _ hw) hne) with h | h
        · exact absurd hw (List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f w h))
        · exact h
      rcases (ReplayDeco.mem_recipeStartLetters_tensor Dd NT p).mp hx with hx | hx
      · obtain ⟨e, he, hst, hlab⟩ := exists_startMark_of_mem f offW offV _ (List.nodup_append.mp hnd).1 hW.1 hA.1 hlf
          (fun a ha => hone a (List.mem_append_left _ ha)) (fun c hc => hinR c (List.mem_append_left _ hc)) hcutf x hx
        have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws f offW offV _ hW.1 hA.1 hlf e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) f offW offV _ e
            he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, hlab⟩
        simp only [recipeStartF]
        rw [recipeStartF_left NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.2]
        exact hst
      · obtain ⟨e, he, hst, hlab⟩ := exists_startMark_of_mem g _ _ _ (List.nodup_append.mp hnd).2.1 hW.2 hA.2 hlg
          (fun a ha => hone a (List.mem_append_right _ ha)) (fun c hc => hinR c (List.mem_append_right _ hc)) hcutg x hx
        have hb := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
          X carries TableOK hws g _ _ _ hW.2 hA.2 hlg e
          (passCarriedR_sub NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) g _ _ _ e he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, hlab⟩
        simp only [recipeStartF]
        rw [recipeStartF_right NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) hb.1]
        exact hst

end Owner

/-! ## The starts of a node but its reads -/

section Nodes

variable {K : Type} [Field K] [StarRing K] (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The starts of a node but its reads** (Lemma 14.34): at a coupon node not of list `1` the reader
variables of its leaving letters, none at a coupon node of list `1`, at an owner its carried positions but the returns
at the start variables of its recipe with the cuts. -/
def nodeStartMarksF (p : MacroState) (v : MacroVertex) : List ((ℕ × ℕ) × ℕ) :=
  match v.1 with
  | .inl l => if NT.listOne l then [] else
      couponMarks (compressDeco progOf addrOf p) 1 (v.2.flatMap (portSegsAt (segsAt p) (addrOf p)))
  | .inr recipe => startMarks (compressDeco progOf addrOf p)
      (passCarriedR NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p)
        (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
        (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
        (compressDeco progOf addrOf p) recipe 0 0 [])
      (recipeStartF NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) recipe 0)

/-- The variables of a node before its reads. -/
def nodeReadsBaseF (p : MacroState) (v : MacroVertex) : ℕ :=
  match v.1 with
  | .inl _ => nVars (nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) v)
  | .inr recipe => nVars (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe)

/-- **The starts of a node are its starts but its reads, then its reads.** -/
theorem nodeMarksOfF_split (p : MacroState) (v : MacroVertex) :
    (nodeMarksOfF NT T progOf addrOf raOf cutsAtOf segsAt memOf p v).1 =
      nodeStartMarksF NT progOf addrOf raOf cutsAtOf segsAt memOf p v ++
        readsMarks (compressDeco progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) v.2
          (nodeReadsBaseF NT T progOf addrOf raOf cutsAtOf p v) (startPieces progOf addrOf p) := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      cases h : NT.listOne l <;>
        simp [nodeMarksOfF, nodeMarksOf, nodeStartMarksF, nodeReadsBaseF, couponNodeMarks, h]
  | inr recipe => simp [nodeMarksOfF, ownerMarksF, nodeStartMarksF, nodeReadsBaseF]

/-- A coupon node of list `1` starts no strand but at its reads. -/
example (p : MacroState) (v : MacroVertex) (l : ℕ) (hv : v.1 = .inl l) (h1 : NT.listOne l = true) :
    nodeStartMarksF NT progOf addrOf raOf cutsAtOf segsAt memOf p v = [] := by
  simp [nodeStartMarksF, hv, h1]

end Nodes

/-! ## A label starts at a node exactly when it is the label of a start but a read -/

section State

variable (Dd : ReplayDeco) (NT : NodeTables R.signature) (p : MacroState) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)

/-- **A label starts at a node exactly when it is the label of a start of a node but its reads** (Lemma 14.34): at a
state whose owner recipes read each address once, are typed by segments of one letter each from the empty source with
their creators reading the members of their segments, flag only read inputs their tables read and carry cuts only at
their caps. -/
theorem nodeStarted_iff_startMarks
    (hW : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries r)
    (hsrc : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.segSrc (Dd.segsAt p) (Dd.raOf p) = [])
    (hA : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      AtomsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) tabV rail
        (fun _ _ _ _ _ _ => True) r 0 0 [])
    (hnd : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.addresses.Nodup)
    (hone : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ a ∈ r.addresses, ∀ σ ∈ Dd.segsAt p (Dd.raOf p a),
      (Dd.prog p).len σ.1 = 1)
    (hinR : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ j,
      segInFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true →
      (inReadOf NT (Dd.words p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2)).isSome)
    (hcut : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses, Dd.cutsAt p w ≠ [] → w ∈ Expr.capAddrs r)
    (lab : StrandStart) :
    Dd.NodeStarted NT p lab ↔
      ∃ v ∈ p.1.2.2, ∃ m ∈ nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v,
        m.1 = lab := by
  unfold ReplayDeco.NodeStarted
  refine exists_congr fun v => and_congr_right fun hv => ?_
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      rw [ReplayDeco.startLetters_coupon Dd NT p (v := (.inl l, row)) rfl]
      simp only [nodeStartMarksF]
      cases h1 : NT.listOne l
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← List.mem_map (f := Prod.fst), map_fst_couponMarks]
        simp only [List.filter_flatMap, List.flatMap_assoc]
      · simp
  | inr r =>
      rw [ReplayDeco.startLetters_owner Dd NT p (v := (.inr r, row)) rfl]
      simp only [nodeStartMarksF]
      have hl : ([] : List AccTerm).length = (r.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simp [hsrc _ hv r rfl]
      constructor
      · intro h
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        obtain ⟨e, he, hst, hlab⟩ := exists_startMark_of_mem Dd NT p X carries
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr r, row))
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr r, row)) tabV rail
          (fun _ _ _ _ _ _ => True) r 0 0 [] (hnd _ hv r rfl) (hW _ hv r rfl) (hA _ hv r rfl) hl (hone _ hv r rfl)
          (hinR _ hv r rfl) (hcut _ hv r rfl) t ht
        exact ⟨_, (mem_startMarks (Dd.prog p)).mpr ⟨e, he, hst, rfl⟩, hlab⟩
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨e, he, hst, rfl⟩ := (mem_startMarks (Dd.prog p)).mp hm
        exact label_mem_of_startMark Dd NT p X carries
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr r, row))
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr r, row)) tabV rail
          (fun _ _ _ _ _ _ => True) r 0 0 [] (hW _ hv r rfl) (hA _ hv r rfl) hl (hone _ hv r rfl) e he hst

end State


/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **At the respelled terminal states of the route a label starts at a node exactly when it is the label of a start
of a node but its reads** (Lemma 14.34): in the decorated replay of
the route, its owners typed by segments of one letter each, their transports reading their old currents and their cuts
at their caps. -/
theorem routeNodeStarted_iff_startMarks {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (lab : StrandStart) :
    (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab ↔
      ∃ v ∈ (respellState p).1.2.2, ∃ m ∈ nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (routeDeco X p).memOf (respellState p) v, m.1 = lab := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hD := routeRecipeDatum_laws X hT hprobes typed hlabels hLC
  have hnd0 := respellState_addresses_nodup p hT.wellFormed.recipes
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  have hfresh : (routeTableSide X).NT.freshFlags = routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _
  have hinF : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  refine nodeStarted_iff_startMarks (routeDeco X p) (routeTableSide X).NT (respellState p) (routeEx X) (routeCarry X)
    (fun _ _ _ _ _ => none) (routeRail X) (fun v hv r hr => (hL.owners v hv r hr).1)
    (fun v hv r hr => (hL.owners v hv r hr).2.1) ?_ (fun v hv r hr => addresses_nodup_of_owners hnd0 hv hr) ?_ ?_ ?_
    lab
  · -- the atoms at tables of no condition
    intro v hv r hr
    exact atomsOK_deco (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).memOf (respellState p) v) _ _
      (fun _ _ _ _ _ => none) _ (routeRail X) ((routeDeco X p).prog (respellState p)) _ _ r 0 0 []
      (hL.owners v hv r hr).1
      (creatorsAt_decoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v r hr)
      (hL.threadIn v hv r hr) (tablesDeco_true _ _ _ _ _ r) (hL.dual v hv r hr)
  · -- the segments of one letter
    intro v hv r hr a ha σ hσ
    obtain ⟨t', ht'⟩ := hD.recipes.oneLetter v hv r hr a ha σ hσ
    exact len_of_segWidth _ _ hws (segWidth_of_letter (routeDeco X p) (respellState p) ht')
  · -- a flagged input is the old current of a transport, which the transport reads
    intro v hv r hr c hc hL1 j hj
    have hflag : ((routeTableSide X).NT.inFlags c.1
        ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).length
        ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length).getD j
          false = true := by
      have h := hj
      unfold segInFresh segInFlags at h
      by_cases hjl : j < ((routeDeco X p).segsAt (respellState p)
          ((routeDeco X p).raOf (respellState p) c.2.1)).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjl, Option.map_some,
          Option.getD_some] at h
        exact h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hjl)] at h
        simp at h
    rw [hinF] at hflag
    obtain ⟨htr, -⟩ := routeInFlags_spec hflag
    have H := routeOwnerTables_shape X hT hprobes typed hlabels hLC v hv r hr c hc hL1
    have hhf : headFresh (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeChartL (routeTable X (routeTyping X))) c.1 = true := by
      rw [htr]
      simp [headFresh, tableSrcAt, lineOut]
    obtain ⟨d, ds, hsp, -⟩ := H.head hhf
    obtain ⟨init, d', hsp', -⟩ := H.last htr
    obtain ⟨ri, hri⟩ := inReadOf_transport ((routeDeco X p).words (respellState p)) (routeEx X)
      (letterCupOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
        ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)))
      (fun _ _ _ => []) hfresh hinF ⟨d, ds, hsp⟩ ⟨init, d', hsp'⟩
    rw [htr]
    exact Option.isSome_iff_exists.mpr ⟨ri, hri⟩
  · -- the cuts lie at the caps of the circles of their owner
    intro v hv r hr w hw hne
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
    have hcut : (w, c.1) ∈ circleCuts (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (routeRail X) (respellState p) := derivedCuts_of_mem_cutsAt (dd := fun _ => routeRecipeDatum X p) hc
    obtain ⟨v', hv', hx⟩ := List.mem_flatMap.mp hcut
    obtain ⟨r', hr', hw'⟩ := address_of_mem_nodeCircleCuts _ _ _ hx
    have hvv : v' = v := by
      have e1 := addrOwner_eq hnd0 hv' hr' hw'
      have e2 := addrOwner_eq hnd0 hv hr hw
      exact Option.some.inj (e1.symm.trans e2)
    subst hvv
    rw [hr] at hr'
    obtain rfl := Sum.inr.inj hr'
    unfold nodeCircleCuts at hx
    rw [hr] at hx
    exact ((Expr.mem_capLetters _ _).mp ((Expr.mem_circleCutsOf _ _ _ _).mp hx).1).1

end Route

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Lifted.LiftedCutSlots
public import SymPlGH.Even.Direct.Lifted.LiftedCutReturns
public import SymPlGH.Even.Direct.Lifted.LiftedRouteReads

/-!
# The cuts of the circles of an owner read at the lifts

Lemma 14.34, read at the lifts.

A circle inside an owner is cut at a read cap and read there by its variable. The read caps of an owner are those of
its recipe: the coupons, the read layers of the cuts and the reads of the owner have no cap (`NoCapsC`). The return
slot of a cut lies in the turn slots of its cap (`passCuts_range`), so the pairs whose first slot is a return slot are
the pairs of the cuts. At the pair of a cut, the first slot is the return of the circle and the second slot, the slot of
the cut letter, is read by the variable of the cut at every reading compatible off the pairs (`passCuts_cutPairsL`,
`cutPairs_ownerL`). The reader values of a reading of the variables at the typed datum are in range and its occurrence
values are the codes of the labels of the leaves (`varReadsL_TD_hyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Expressions without caps -/

section NoCaps

variable {n : ℕ} {S : CouponSignature n}

/-- **An expression without caps.** -/
def NoCapsC : CExpr S → Prop
  | .cap _ => False
  | .comp f g => NoCapsC f ∧ NoCapsC g
  | .tensor f g => NoCapsC f ∧ NoCapsC g
  | _ => True

/-- A tensor of cap-free expressions is cap free. -/
theorem noCapsC_tensorList : ∀ (l : List (CExpr S)) (c : CExpr S), (∀ e ∈ l, NoCapsC e) →
    tensorList l = some c → NoCapsC c
  | [], _, _, h => by simp [tensorList] at h
  | [e], c, hl, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hl e List.mem_cons_self
  | e :: e' :: l, c, hl, h => by
      simp only [tensorList] at h
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hl e List.mem_cons_self,
        noCapsC_tensorList (e' :: l) c' (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hc'⟩

/-- A fresh piece is cap free. -/
theorem noCapsC_freshPiece (rl : Letter → Fin n) (ws : WordProgram) (fresh : Bool) (c : ℕ) :
    NoCapsC (freshPiece (S := S) rl ws fresh c) := by
  unfold freshPiece
  split <;> simp [NoCapsC]

/-- Fresh pieces are cap free. -/
theorem noCapsC_zipWith_freshPiece (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fl : List Bool) (ps : List ℕ), ∀ e ∈ List.zipWith (freshPiece (S := S) rl ws) fl ps, NoCapsC e
  | [], _, e, he => by simp at he
  | _ :: _, [], e, he => by simp at he
  | b :: fl, c :: ps, e, he => by
      rw [List.zipWith_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact noCapsC_freshPiece rl ws b c
      · exact noCapsC_zipWith_freshPiece rl ws fl ps e he

/-- **The expression of a coupon has no cap.** -/
theorem noCapsC_couponExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    NoCapsC (couponExpr NT ws l s t) := by
  have hF : ∀ r, freshReadOf NT ws l s t = some r → NoCapsC r := fun r h => by
    unfold freshReadOf at h
    split_ifs at h
    exact noCapsC_tensorList _ r (noCapsC_zipWith_freshPiece _ _ _ _) h
  have hT : NoCapsC (tableExpr NT ws l s t) := by
    unfold tableExpr
    split
    · rename_i r hr
      exact ⟨trivial, hF r hr⟩
    · trivial
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      refine ⟨?_, hT⟩
      unfold inReadOf at hri
      split at hri
      · exact absurd hri (by simp)
      · split_ifs at hri
        exact noCapsC_tensorList _ ri (noCapsC_zipWith_freshPiece _ _ _ _) hri
    · exact hT
  · split
    · split
      · exact ⟨trivial, trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩
    · trivial

/-- A read piece is cap free. -/
theorem noCapsC_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    NoCapsC (readPiece (S := S) a u) :=
  ⟨trivial, ⟨trivial, trivial⟩, trivial⟩

/-- A read layer over a cap-free piece is cap free. -/
theorem noCapsC_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr S) (hp : NoCapsC piece) :
    ∀ row : List (ℕ × Bool), NoCapsC (readLayer e0 addr q0 piece row)
  | [] => trivial
  | q :: row => ⟨by split; exacts [hp, trivial], noCapsC_readLayer e0 addr q0 piece hp row⟩

/-- A cut layer is cap free. -/
theorem noCapsC_cutLayer (a : Fin n) (A : ℕ) (t : ℕ × ℕ × ℕ) : NoCapsC (cutLayer (S := S) a A t) :=
  ⟨trivial, noCapsC_readPiece a _⟩

end NoCaps

/-! ## The cut pairs of the caps of an owner -/

section PairsCaps

variable {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool) (free : List ℕ)

/-- **Without caps every relation holds at the cut pairs.** -/
theorem cutPairs_of_noCaps {Pr : ℕ → ℕ → Prop} : ∀ (c : CExpr R₀.signature) (tb : ℕ), NoCapsC c →
    CutPairs X ws letterCup carries free Pr c tb
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .select _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .table _ _ _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, h => h.elim
  | .comp f g, tb, h => fun _ => ⟨cutPairs_of_noCaps f tb h.1, cutPairs_of_noCaps g _ h.2⟩
  | .tensor f g, tb, h => ⟨cutPairs_of_noCaps f tb h.1, cutPairs_of_noCaps g _ h.2⟩

/-- **The cut pairs of a compiled cap are those of its cap**: the read layers of its cuts have no cap and no turn
slot. -/
theorem cutPairs_cutCap (letter : ℕ × Bool → Fin R₀.letters) (A tb : ℕ) {Pr : ℕ → ℕ → Prop}
    (hP : turnCoords X letterCup ws (.cap (A, false)) ≠ [] → ∀ k < (ws.word A).length, tb + k ∈ free →
      Pr (tb + k) (tb + ((ws.word A).length + (ws.word A).length - 1 - k))) :
    ∀ ts : List (ℕ × ℕ × ℕ), CutPairs X ws letterCup carries free Pr (cutCap letter A ts) tb
  | [] => hP
  | t :: ts => fun _ => by
      refine ⟨cutPairs_of_noCaps X ws letterCup carries free _ tb (noCapsC_cutLayer _ A t), ?_⟩
      rw [nTurns_freshLayer X ws letterCup (isFreshLayer_cutLayer _ A t), Nat.add_zero]
      exact cutPairs_cutCap letter A tb hP ts

/-- **The reads of a node keep the cut pairs**: the read layers have no cap. -/
theorem cutPairs_withReads {Pr : ℕ → ℕ → Prop} (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature) (tb : ℕ),
      CutPairs X ws letterCup carries free Pr c tb →
      CutPairs X ws letterCup carries free Pr (withReads letter endOf e0 addr row pieces c) tb
  | [], _, _, h => h
  | st :: rest, c, tb, h => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        rw [hW]
        exact cutPairs_withReads letter endOf e0 addr row rest _ tb fun _ =>
          ⟨h, cutPairs_of_noCaps X ws letterCup carries free _ _
            (noCapsC_readLayer e0 addr _ _ (noCapsC_readPiece _ _) row)⟩
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW]
        exact cutPairs_withReads letter endOf e0 addr row rest c tb h

end PairsCaps

/-! ## The return slots of the cuts lie at their caps -/

section Range

variable {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (rail : Letter → Bool) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The cut letter of a cut of a recipe cap lies in its word**: its prefix is shorter than the word. -/
theorem cut_prefix_lt (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {w : ℕ}
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w)) {c : ℕ × ℕ × ℕ × ℕ} (hc : c ∈ cutsAt w) :
    (ws.word c.2.1).length < (ws.word (ra w)).length := by
  obtain ⟨hWw, hWc⟩ := hW
  obtain ⟨hk, h1, h2, h3, h4⟩ := hWc c hc
  obtain ⟨x, -, hxw⟩ := cut_words ws P hws hWw hk h1 h2 h3 h4
  rw [← hxw]
  simp only [List.length_append, List.length_singleton]
  omega

/-- **A recipe cap with a cut has two turn slots for each letter of its word.** -/
theorem nTurns_cutCap_cut (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false)
    {w : ℕ} (hcr : RecipeCapsRead ws ra rail X letterCup (.cap w)) (hne : cutsAt w ≠ []) :
    nTurns X ws letterCup (recipeC NT ws ra cutsAt (.cap w)) = (ws.word (ra w)).length + (ws.word (ra w)).length := by
  simp only [RecipeCapsRead, hcutRail w hne, Bool.false_eq_true, ↓reduceIte] at hcr
  exact (nTurns_cutCap X ws letterCup (readLetterAt NT ws) (ra w) _).trans hcr

/-- **The return slot of every cut lies in the turn slots of the recipe** (Lemma 14.36): at the cap of the cut, in the
dual half of the cap of its word. -/
theorem passCuts_range (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false) :
    ∀ (r : Expr) (offW offV offT : ℕ) (ms : List AccTerm), RecipeCapsRead ws ra rail X letterCup r →
      WordsOK NT ws ra cutsAt segs P X carries r →
      ∀ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms,
        offT ≤ p.2 ∧ p.2 < offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt r)
  | .coupon _ _ _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | .identity _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | .cup _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | .cap w, offW, offV, offT, ms, hcr, hW, p, hp => by
      simp only [passCuts, List.mem_map] at hp
      obtain ⟨ci, hci, rfl⟩ := hp
      have hcm : ci.1 ∈ cutsAt w := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hci)
      have hm := cut_prefix_lt NT ws ra cutsAt segs P X carries hws hW hcm
      rw [nTurns_cutCap_cut NT ws ra cutsAt rail X letterCup hcutRail hcr (List.ne_nil_of_mem hcm)]
      constructor <;> omega
  | .comp f g, offW, offV, offT, ms, hcr, hW, p, hp => by
      simp only [passCuts, List.mem_append] at hp
      have hnt := nTurns_comp X ws letterCup (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)
      rw [show recipeC NT ws ra cutsAt (.comp f g) = .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)
        from rfl, hnt]
      rcases hp with hp | hp
      · have := passCuts_range hws hcutRail f offW offV offT ms hcr.1 hW.1 p hp
        omega
      · have := passCuts_range hws hcutRail g _ _ _ _ hcr.2 hW.2.1 p hp
        omega
  | .tensor f g, offW, offV, offT, ms, hcr, hW, p, hp => by
      simp only [passCuts, List.mem_append] at hp
      have hnt := nTurns_tensor X ws letterCup (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)
      rw [show recipeC NT ws ra cutsAt (.tensor f g) =
        .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) from rfl, hnt]
      rcases hp with hp | hp
      · have := passCuts_range hws hcutRail f offW offV offT _ hcr.1 hW.1 p hp
        omega
      · have := passCuts_range hws hcutRail g _ _ _ _ hcr.2 hW.2 p hp
        omega

end Range

/-! ## The variable of a cut reads the slot of its cut letter at the lifts -/

section CutsL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (rail : Letter → Bool) (P : DecoProgram)

/-- **The slot `s'` holds the variable `v`** at every reading at a lift of an expression whose variables start at `vb`
and whose turn slots start at `tb`, compatible off the pairs `free`. -/
def CutFlowL (c : CExpr R₀.signature) (vb tb s' v : ℕ) : Prop :=
  ∀ (occVal : ℕ → Fin d) (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ c vb tb y t σ →
      slotVal t s' = slotVal y v

/-- **At every cut pair of a recipe the first slot is the return of a cut whose variable holds the second slot**
(Section 12), when every slot of `free` among the turn slots of the recipe is the return of a cut: the
second slot of the pair of a cut is the slot of the cut letter, and the read layer of the cut reads its position. -/
theorem passCuts_cutPairsL (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false) :
    ∀ (r : Expr) (offW vb tb : ℕ) (ms : List AccTerm),
      RecipeCapsRead ws ra rail X letterCup r → WordsOK NT ws ra cutsAt segs P X carries r →
      LetTyped X ws (recipeC NT ws ra cutsAt r) →
      LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps (recipeC NT ws ra cutsAt r) →
      (∀ s ∈ free, tb ≤ s → s < tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt r) →
        ∃ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW vb tb ms, p.2 = s) →
      CutPairs X ws letterCup carries free (fun s s' =>
          ∃ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW vb tb ms, p.2 = s ∧
            CutFlowL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free
            (recipeC NT ws ra cutsAt r) vb tb s' p.1.2.2)
        (recipeC NT ws ra cutsAt r) tb
  | .coupon l s t, _, _, tb, _, _, _, _, _, _ =>
      cutPairs_of_noCaps X ws letterCup carries free _ tb (noCapsC_couponExpr NT ws l (ra s) (ra t))
  | .identity _, _, _, _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _, _, _, _ => trivial
  | .cap w, offW, vb, tb, ms, hcr, hW, _, _, hfree => by
      refine cutPairs_cutCap X ws letterCup carries free (readLetterAt NT ws) (ra w) tb (fun hne k hk hf => ?_) _
      -- the cap has turn slots, so its word has a cut-free rail status and two slots per letter
      have hnt0 : nTurns X ws letterCup (.cap (ra w, false)) ≠ 0 := by
        intro h0
        apply hne
        simpa [nTurns, wordCoords] using h0
      have hntC : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.cap w)) =
          nTurns X ws letterCup (.cap (ra w, false)) :=
        nTurns_cutCap X ws letterCup (readLetterAt NT ws) (ra w) _
      have hcr' := hcr
      have hpw : portWordAt ws (ra w, false) = ws.word (ra w) := rfl
      simp only [RecipeCapsRead, hpw] at hcr'
      split_ifs at hcr' with hrw
      · exact absurd hcr' hnt0
      obtain ⟨p, hp, hp2⟩ := hfree (tb + k) hf (by omega) (by rw [hntC, hcr']; omega)
      refine ⟨p, hp, hp2, ?_⟩
      simp only [passCuts, List.mem_map] at hp
      obtain ⟨ci, hci, rfl⟩ := hp
      have hget : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      have hcm : ci.1 ∈ cutsAt w := List.mem_of_getElem? hget
      have hm := cut_prefix_lt NT ws ra cutsAt segs P X carries hws hW hcm
      have hp2' : tb + ((ws.word (ra w)).length - 1 - (ws.word ci.1.2.1).length) = tb + k := hp2
      have hk' : k = (ws.word (ra w)).length - 1 - (ws.word ci.1.2.1).length := by omega
      have hs' : tb + ((ws.word (ra w)).length + (ws.word (ra w)).length - 1 - k) =
          tb + ((ws.word (ra w)).length + (ws.word ci.1.2.1).length) := by
        congr 1
        omega
      rw [hs']
      intro occVal ρ y t σ hF
      obtain ⟨hWw, hWc⟩ := hW
      have hcw : ∀ c ∈ cutsAt w, ∃ x, ws.word c.2.2.1 = [x] ∧
          ws.word c.2.1 ++ ([x] ++ ws.word c.2.2.2) = ws.word (ra w) := fun c hc => by
        obtain ⟨hk, h1, h2, h3, h4⟩ := hWc c hc
        exact cut_words ws P hws hWw hk h1 h2 h3 h4
      have htsOK : CutPiecesOK X ws (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        exact ⟨hrl _, hcw c hc⟩
      have hA : ¬turnCoords X letterCup ws (.cap (ra w, false)) = [] := hne
      obtain ⟨hl, -, -, -, -, hc⟩ := hF
      have hσl : TSel.letters σ = (WordNode.dualWord (ws.word (ra w)) ++ ws.word (ra w)).map X.letterOf :=
        hl.trans (inLettersC_cutCap ws X (readLetterAt NT ws) (ra w) _ fun t ht => (htsOK t ht).2)
      have hts : ((cutsAt w).map Prod.snd)[ci.2]? = some ci.1.2 := by rw [List.getElem?_map, hget]; rfl
      have e := (cutCap_slotsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free
        (readLetterAt NT ws) (ra w) hact1 ρ tb hA ((cutsAt w).map Prod.snd) _ _ σ htsOK hσl hc ci.2 ci.1.2 hts).1
      have hil : ci.2 < nVars (recipeC NT ws ra cutsAt (.cap w)) := by
        rw [show recipeC NT ws ra cutsAt (.cap w) = cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)
          from rfl, nVars_cutCap, List.length_map]
        exact (List.getElem?_eq_some_iff.mp hget).1
      have hb : (ws.word (ra w)).length + (ws.word ci.1.2.1).length <
          nTurns X ws letterCup (recipeC NT ws ra cutsAt (.cap w)) := by
        rw [hntC, hcr']
        omega
      rw [slotVal_loc t tb _ hb, slotVal_loc y vb _ hil] at e
      exact e
  | .comp f g, offW, vb, tb, ms, hcr, hW, htyp, htabs, hfree => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      have hnt := nTurns_comp X ws letterCup (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)
      have hrc : recipeC NT ws ra cutsAt (.comp f g) = .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) :=
        rfl
      rw [hrc] at hfree
      have hpc : passCuts NT ws ra cutsAt segs cw cv X letterCup (.comp f g) offW vb tb ms =
          passCuts NT ws ra cutsAt segs cw cv X letterCup f offW vb tb ms ++
            passCuts NT ws ra cutsAt segs cw cv X letterCup g (offW + wordCount (recipeC NT ws ra cutsAt f))
              (vb + nVars (recipeC NT ws ra cutsAt f)) (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
              (memOut NT ws ra cutsAt segs cw cv f offW vb ms) := rfl
      have rf := passCuts_range NT ws ra cutsAt segs cw cv rail P X carries letterCup hws hcutRail f offW vb tb ms
        hcr.1 hW.1
      have rg := passCuts_range NT ws ra cutsAt segs cw cv rail P X carries letterCup hws hcutRail g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (vb + nVars (recipeC NT ws ra cutsAt f))
        (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
        hcr.2 hW.2.1
      have cf := passCuts_cutPairsL hact1 couponLettersL hws hrl hcutRail f offW vb tb ms hcr.1 hW.1 htf htabs.1
        fun s hs h1 h2 => by
          obtain ⟨p, hp, hp2⟩ := hfree s hs h1 (by rw [hnt]; omega)
          rw [hpc, List.mem_append] at hp
          rcases hp with hp | hp
          · exact ⟨p, hp, hp2⟩
          · have := (rg p hp).1
            omega
      have cg := passCuts_cutPairsL hact1 couponLettersL hws hrl hcutRail g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (vb + nVars (recipeC NT ws ra cutsAt f))
        (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
        hcr.2 hW.2.1 htg htabs.2
        fun s hs h1 h2 => by
          obtain ⟨p, hp, hp2⟩ := hfree s hs (by omega) (by rw [hnt]; omega)
          rw [hpc, List.mem_append] at hp
          rcases hp with hp | hp
          · have := (rf p hp).2
            omega
          · exact ⟨p, hp, hp2⟩
      rw [hrc]
      intro _
      refine ⟨cutPairs_mono (fun s s' hss => ?_) _ tb cf, cutPairs_mono (fun s s' hss => ?_) _ _ cg⟩
      · obtain ⟨p, hp, hp2, hcf⟩ := hss
        refine ⟨p, by rw [hpc]; exact List.mem_append_left _ hp, hp2, fun occVal ρ y t σ hF => ?_⟩
        exact hcf occVal ρ y t σ (flowHypsFL_comp_split (occRead_recipeC NT ws ra cutsAt carries f g) hF).1
      · obtain ⟨p, hp, hp2, hcf⟩ := hss
        refine ⟨p, by rw [hpc]; exact List.mem_append_right _ hp, hp2, fun occVal ρ y t σ hF => ?_⟩
        obtain ⟨hFf, hFg⟩ := flowHypsFL_comp_split (occRead_recipeC NT ws ra cutsAt carries f g) hF
        have hlet := (LiftedLetters.agree_flowFL (T := T) (tabOrig := tabOrig) (tabSteps := tabSteps)
          couponLettersL y t y t (recipeC NT ws ra cutsAt f) ρ vb tb σ σ htf htabs.1 hFf hFf).1
        exact hcf occVal ρ y t _ (hFg (hlet.trans hfg))
  | .tensor f g, offW, vb, tb, ms, hcr, hW, htyp, htabs, hfree => by
      have hnt := nTurns_tensor X ws letterCup (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)
      have hrc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rw [hrc] at hfree
      have hpc : passCuts NT ws ra cutsAt segs cw cv X letterCup (.tensor f g) offW vb tb ms =
          passCuts NT ws ra cutsAt segs cw cv X letterCup f offW vb tb
              (armIn NT ws ra cutsAt segs f g vb ms) ++
            passCuts NT ws ra cutsAt segs cw cv X letterCup g (offW + wordCount (recipeC NT ws ra cutsAt f))
              (vb + nVars (recipeC NT ws ra cutsAt f)) (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
              (ms.drop (f.segSrc segs ra).length) := rfl
      have rf := passCuts_range NT ws ra cutsAt segs cw cv rail P X carries letterCup hws hcutRail f offW vb tb
        (armIn NT ws ra cutsAt segs f g vb ms) hcr.1 hW.1
      have rg := passCuts_range NT ws ra cutsAt segs cw cv rail P X carries letterCup hws hcutRail g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (vb + nVars (recipeC NT ws ra cutsAt f))
        (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length) hcr.2 hW.2
      have cf := passCuts_cutPairsL hact1 couponLettersL hws hrl hcutRail f offW vb tb
        (armIn NT ws ra cutsAt segs f g vb ms) hcr.1 hW.1 htyp.1
        htabs.1 fun s hs h1 h2 => by
          obtain ⟨p, hp, hp2⟩ := hfree s hs h1 (by rw [hnt]; omega)
          rw [hpc, List.mem_append] at hp
          rcases hp with hp | hp
          · exact ⟨p, hp, hp2⟩
          · have := (rg p hp).1
            omega
      have cg := passCuts_cutPairsL hact1 couponLettersL hws hrl hcutRail g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (vb + nVars (recipeC NT ws ra cutsAt f))
        (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)
        hcr.2 hW.2 htyp.2 htabs.2
        fun s hs h1 h2 => by
          obtain ⟨p, hp, hp2⟩ := hfree s hs (by omega) (by rw [hnt]; omega)
          rw [hpc, List.mem_append] at hp
          rcases hp with hp | hp
          · have := (rf p hp).2
            omega
          · exact ⟨p, hp, hp2⟩
      rw [hrc]
      refine ⟨cutPairs_mono (fun s s' hss => ?_) _ tb cf, cutPairs_mono (fun s s' hss => ?_) _ _ cg⟩
      · obtain ⟨p, hp, hp2, hcf⟩ := hss
        refine ⟨p, by rw [hpc]; exact List.mem_append_left _ hp, hp2, fun occVal ρ y t σ hF => ?_⟩
        exact hcf occVal _ y t _ (flowHypsFL_tensor_split hF).1
      · obtain ⟨p, hp, hp2, hcf⟩ := hss
        refine ⟨p, by rw [hpc]; exact List.mem_append_right _ hp, hp2, fun occVal ρ y t σ hF => ?_⟩
        exact hcf occVal ρ y t _ (flowHypsFL_tensor_split hF).2

end CutsL

/-! ## The cut pairs of an owner at the lifts -/

section OwnerL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (rail : Letter → Bool) (P : DecoProgram)
  (mr : MemberReading R₀ RT) (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)

/-- **The reads of an owner read the slot of the cut letter of every cut of its recipe** at every reading at a lift
by admissible values compatible off the pairs `free` (Section 12), when the readings of its variables have
one code per variable, reader values in range and occurrence values given by the leaves: at every cut pair of the
owner the first slot is the return of a cut, a carried position of the owner, whose variable is read at the second
slot. -/
theorem cutPairs_ownerL (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false)
    (recipe : Expr) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (x : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hcar : ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P recipe 0 0 [], e ∈ x.2.2.2)
    (hcr : RecipeCapsRead ws ra rail X letterCup recipe) (hW : WordsOK NT ws ra cutsAt segs P X carries recipe)
    (hin : inLen ws (recipeC NT ws ra cutsAt recipe) = 0) (htc : LetTyped X ws (recipeC NT ws ra cutsAt recipe))
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps (recipeC NT ws ra cutsAt recipe))
    (hfree : ∀ s ∈ free, s < nTurns X ws letterCup (recipeC NT ws ra cutsAt recipe) →
      ∃ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup recipe 0 0 0 [], p.2 = s)
    (hRd : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      y.length = nVars x.1 ∧
        (∀ i a, (CExpr.varKinds x.1)[i]? = some (some a) → slotVal y i < R₀.readerCount a) ∧
        ∃ occVal : ℕ → Fin d, ∀ i, (CExpr.varKinds x.1)[i]? = some none → y[i]? = some (occVal i)) :
    CutPairs X ws letterCup carries free (fun s s' =>
      ∃ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup recipe 0 0 0 [], p.2 = s ∧ p.1 ∈ x.2.2.2 ∧
        CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free x s' p.1)
      x.1 0 := by
  have hc := passCuts_cutPairsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig
    tabSteps free NT ra cutsAt segs cw cv rail P hact1 couponLettersL hws hrl hcutRail recipe 0 0 0 [] hcr hW htc htabs
    fun s hs _ h2 => hfree s hs (by omega)
  rw [hx1]
  refine cutPairs_withReads X ws letterCup carries free letter endOf e0 addr row pieces _ 0
    (cutPairs_mono (fun s s' hss => ?_) _ 0 hc)
  obtain ⟨p, hp, hp2, hcf⟩ := hss
  refine ⟨p, hp, hp2, hcar _ (passCuts_sub NT ws ra cutsAt segs cw cv P X letterCup recipe 0 0 0 [] p hp), ?_⟩
  intro ρ leaf fr y t hA hR ht hcomp
  obtain ⟨hyl, hrange, occVal, hocc⟩ := hRd ρ leaf fr y hA hR
  rw [hx1] at hyl hrange hocc ht hcomp
  have ht' : t.length = nTurns X ws letterCup (recipeC NT ws ra cutsAt recipe) :=
    ht.trans (nTurns_withReads X ws letterCup addr letter endOf e0 row pieces _)
  have hcc := compatFL_of_withReads T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free
    letter endOf e0 addr row ρ y t pieces _ ht' (by rw [List.take_of_length_le (le_of_eq hyl)]; exact hcomp)
  have hnv := nVars_le_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)
  obtain ⟨tail, htail⟩ := varKinds_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)
  have hil : (inLettersC X ws (recipeC NT ws ra cutsAt recipe)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_inLettersC, hin]
  refine hcf occVal ρ y t [] ⟨by rw [hil]; rfl, by omega, fun i a hi => ?_, fun i hi => ?_, by omega, ?_⟩
  · have hil' : i < nVars (recipeC NT ws ra cutsAt recipe) := (List.getElem?_eq_some_iff.mp hi).1
    rw [Nat.zero_add]
    exact hrange i a (by rw [htail, List.getElem?_append_left hil']; exact hi)
  · have hil' : i < nVars (recipeC NT ws ra cutsAt recipe) := (List.getElem?_eq_some_iff.mp hi).1
    rw [Nat.zero_add]
    exact hocc i (by rw [htail, List.getElem?_append_left hil']; exact hi)
  · rw [List.drop_zero, List.drop_zero, ← ht', List.take_length]
    exact hcc

/-- **The cut pairs of an owner in the form of a state in order off its cut pairs** (Lemma 14.36): the second slot of
every pair is read by the variable of a carried position whose return the oracle holds at the first slot. -/
theorem cutPairs_cutsL (hr : ∀ a, RT.readerCount a ≤ d) (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
    (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift) (x : NodeWG R₀.signature R₀)
    (PC : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × ℕ))
    (h : CutPairs X ws letterCup carries free (fun s s' => ∃ p ∈ PC, p.2 = s ∧ p.1 ∈ x.2.2.2 ∧
      CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free x s' p.1) x.1 0)
    (hret : ∀ p ∈ PC, RetOracleL hr outP P mr Adm wv cl x p.2 p.1) :
    CutPairs X ws letterCup carries free (fun s s' => ∃ e ∈ x.2.2.2,
      (CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free x s' e ∧
        RetOracleL hr outP P mr Adm wv cl x s e) ∨
      (CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free x s e ∧
        RetOracleL hr outP P mr Adm wv cl x s' e)) x.1 0 :=
  cutPairs_mono (fun _ _ ⟨p, hp, hp2, hmem, hcut⟩ => ⟨p.1, hmem, Or.inl ⟨hcut, hp2 ▸ hret p hp⟩⟩) x.1 0 h

end OwnerL

/-! ## The readings of the variables at the typed datum -/

section VarReadsTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (outP : CExpr R₀.signature → H)

/-- **A reading of the variables at the typed datum has one code per variable, reader values in range and the codes
of the labels of the leaves at the occurrences.** -/
theorem varReadsL_TD_hyps {ρ : H} {leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {c : CExpr R₀.signature}
    {y : List (Fin d)} (h : VarReadsL outP (VarReadTD hτ code) ρ leaf c y) :
    y.length = nVars c ∧ (∀ i a, (CExpr.varKinds c)[i]? = some (some a) → slotVal y i < R₀.readerCount a) ∧
      ∀ i, (CExpr.varKinds c)[i]? = some none → y[i]? = some (code (leaf i).left) := by
  obtain ⟨hlen, hB⟩ := h
  have hlift : ∀ i, i < nVars c → ∃ l, (varLiftsL outP ρ c)[i]? = some l := fun i hi =>
    ⟨_, List.getElem?_eq_getElem (by rw [length_varLiftsL]; exact hi)⟩
  have hy : ∀ i (hi : i < nVars c), y[i]? = some (y[i]'(by omega)) := fun i hi => List.getElem?_eq_getElem _
  refine ⟨hlen, fun i a hi => ?_, fun i hi => ?_⟩
  · have hil : i < nVars c := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨l, hl⟩ := hlift i hil
    have hv := hB i (some a) l _ hi hl (hy i hil)
    simp only [VarReadTD] at hv
    simpa [slotVal, hy i hil] using hv
  · have hil : i < nVars c := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨l, hl⟩ := hlift i hil
    have hv := hB i none l _ hi hl (hy i hil)
    simp only [VarReadTD] at hv
    rw [hy i hil, hv]

end VarReadsTD

end SymPlGH.Record.Direct

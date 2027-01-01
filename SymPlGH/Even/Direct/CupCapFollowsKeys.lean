module

public import SymPlGH.Even.Direct.Lifted.LiftedCupCapRoute
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
public import SymPlGH.Even.Direct.TD.TDKappa

/-!
# The read cups and read caps at every key of an expression follow the running lifts

Lemmas 14.34 and 14.37, at the typed datum (Lemma 13.25). A condition on the word nodes
of an expression holds at the word node of every key, at its right lift (`shapesAt_keyNodeL`). So when the values of an
oracle table carry the letters read by the word nodes and have no repeated reference, the read cups and read caps of an
expansion with read cups and caps unread at the rail words have, at every key, their letters at the running lifts of
their turn coordinates (`cupCapFollows_keys`). Relabelling the members of a table keeps both conditions
(`lettersReadAt_mapTable`, `noDupRef_mapTable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Keys

variable {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H)

/-- **A condition on the word nodes holds at the word node of every key**, read at any right lift. -/
theorem shapesAt_keyNodeL {S : CExpr R₀.signature → ℕ → Prop} :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ), ShapesAt S c off →
      ∀ k < nWord c, S (keyNodeL outP ρ c k).2 (off + k)
  | .comp f g, ρ, off, h, k, hk => by
      unfold keyNodeL
      simp only [wordLiftAtL]
      rw [← nWord_eq_wordCount]
      split_ifs with hkf
      · exact shapesAt_keyNodeL f ρ off h.1 k hkf
      · have hk' : k - nWord f < nWord g := by simp only [nWord] at hk; omega
        have e : off + nWord f + (k - nWord f) = off + k := by omega
        have := shapesAt_keyNodeL g ρ (off + nWord f) h.2 (k - nWord f) hk'
        rw [e] at this
        exact this
  | .tensor f g, ρ, off, h, k, hk => by
      unfold keyNodeL
      simp only [wordLiftAtL]
      rw [← nWord_eq_wordCount]
      split_ifs with hkf
      · exact shapesAt_keyNodeL f _ off h.1 k hkf
      · have hk' : k - nWord f < nWord g := by simp only [nWord] at hk; omega
        have e : off + nWord f + (k - nWord f) = off + k := by omega
        have := shapesAt_keyNodeL g ρ (off + nWord f) h.2 (k - nWord f) hk'
        rw [e] at this
        exact this
  | .table _ _ _, _, off, h, k, hk => by
      have hk0 : k = 0 := by simp only [nWord] at hk; omega
      subst hk0
      exact h
  | .identity _, _, off, h, k, hk => by
      have hk0 : k = 0 := by simp only [nWord] at hk; omega
      subst hk0
      exact h
  | .cup _, _, off, h, k, hk => by
      have hk0 : k = 0 := by simp only [nWord] at hk; omega
      subst hk0
      exact h
  | .cap _, _, off, h, k, hk => by
      have hk0 : k = 0 := by simp only [nWord] at hk; omega
      subst hk0
      exact h
  | .occ _, _, _, _, k, hk => by simp only [nWord] at hk; omega
  | .read _, _, _, _, k, hk => by simp only [nWord] at hk; omega
  | .select _, _, _, _, k, hk => by simp only [nWord] at hk; omega

end Keys

section Follows

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram) (outP : CExpr R₀.signature → H)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

/-- **At every key the read cups and read caps have their letters at the running lifts of their turn coordinates**
(Lemmas 13.25, 14.34 and 14.37): at an expansion with read cups and with read caps unread at the rail words, when
the values of the table carry the letters read by the word nodes of the expression and have no repeated reference. -/
theorem cupCapFollows_keys (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (turns : List (ℕ × DecoSel R₀ ℕ)) (c : CExpr R₀.signature)
    (hW : LettersReadAt X ws P (fun k => (turns.lookup k).getD (.lit [])) c 0)
    (hnd : ∀ k σ, turns.lookup k = some σ → EvenProg.NoDupRef σ) :
    ∀ k < nWord c, CupCapFollows T X.letterOf P X ws (turnCoords X letterCup ws) outP (keyNodeL outP 1 c k).1
      (keyNodeL outP 1 c k).2 ((turns.lookup k).getD (.lit [])) := by
  intro k hk
  have hL := shapesAt_keyNodeL outP c 1 0 hW k hk
  rw [Nat.zero_add] at hL
  have hn : EvenProg.NoDupRef ((turns.lookup k).getD (.lit [])) := by
    cases e : turns.lookup k with
    | none => trivial
    | some σ => exact hnd k σ e
  generalize keyNodeL outP 1 c k = q at hL
  obtain ⟨lam, J⟩ := q
  cases J with
  | cup q =>
      exact cupCapFollows_route T X ws P outP letterCup letterCap rail hout hcupX hcapX hcup_r hcapR turns k lam _
        (nodeLetterFit_of_lettersRead turns (.cup q) k (turnCoords_eq_readSlots hcupX hcup_r (.cup q) trivial) hL) hn
  | cap q =>
      exact cupCapFollows_route T X ws P outP letterCup letterCap rail hout hcupX hcapX hcup_r hcapR turns k lam _
        (nodeLetterFit_of_lettersRead turns (.cap q) k (turnCoords_eq_readSlots hcupX hcup_r (.cap q) trivial) hL) hn
  | _ => trivial

end Follows

section Relabel

variable {R₀ : RecordDatum L}

/-- **A table with its members relabelled has the relabelled values at every key.** -/
theorem lookup_mapTable {G G' : Type} (f : G → G') (ts : List (ℕ × DecoSel R₀ G)) (k : ℕ) :
    ((ts.map fun t => (t.1, t.2.map f)).lookup k).getD (.lit []) = ((ts.lookup k).getD (.lit [])).map f := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨j, σ⟩ := t
      by_cases h : k = j
      · subst h
        simp [List.lookup]
      · have h1 : (k == j) = false := beq_false_of_ne h
        simp only [List.map_cons, List.lookup, h1]
        exact ih

/-- **The values of a relabelled table carry the letters read by the word nodes when those of the table do.** -/
theorem lettersReadAt_mapTable (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram)
    {G G' : Type} (f : G → G') (ts : List (ℕ × DecoSel R₀ G)) (c : CExpr R₀.signature) (off : ℕ)
    (h : LettersReadAt X ws P (fun k => (ts.lookup k).getD (.lit [])) c off) :
    LettersReadAt X ws P (fun k => ((ts.map fun t => (t.1, t.2.map f)).lookup k).getD (.lit [])) c off := by
  refine shapesAt_mono (fun J k hJ => ?_) c off h
  beta_reduce at hJ ⊢
  rw [lookup_mapTable]
  exact (lettersRead_congr (decoSelLetters_map P f _)).mpr hJ

/-- A term with its members relabelled has no repeated reference when the term has none. -/
theorem noDupRef_decoSelMap {G G' : Type} (f : G → G') :
    ∀ σ : DecoSel R₀ G, EvenProg.NoDupRef σ → EvenProg.NoDupRef (σ.map f)
  | .lit _, _ => trivial
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨noDupRef_decoSelMap f x h.1, noDupRef_decoSelMap f y h.2⟩
  | .dupRef _ _ _ _, h => h.elim

/-- **The values of a relabelled table have no repeated reference when those of the table have none.** -/
theorem noDupRef_mapTable {G G' : Type} (f : G → G') (ts : List (ℕ × DecoSel R₀ G))
    (h : ∀ k σ, ts.lookup k = some σ → EvenProg.NoDupRef σ) :
    ∀ k σ, (ts.map fun t => (t.1, t.2.map f)).lookup k = some σ → EvenProg.NoDupRef σ := by
  intro k σ hk
  have e := lookup_mapTable f ts k
  rw [hk, Option.getD_some] at e
  cases hl : ts.lookup k with
  | none =>
      rw [hl] at e
      subst e
      trivial
  | some τ =>
      rw [hl, Option.getD_some] at e
      subst e
      exact noDupRef_decoSelMap f τ (h k τ hl)

end Relabel

end SymPlGH.Record.Direct

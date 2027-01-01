module

public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords
public import SymPlGH.Paper.Section14PlusDiscFamilyInsPlain

/-!
# The colour letters at the sources of the subtrees of a detached tree (Section 14.10, Lemma 14.47)

The expansion of a subtree of a detached tree (`PlusCatalogue.treeMap`) reads the colour wire at its source, and the
written-out disc of a subtree (`detTree`) reads its port, the dual colour, the branch and the loop: all colour letters
(`treeMap_in`, `detTree_in`). The permutation of a word of colour letters is one when the colour letters have
permutation one (`wordPerm_colW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐋" => inLettersC P.X (𝐖)
local notation "𝐋o" => outLettersC P.X (𝐖)

/-- **A word of colour letters** of the datum. -/
def ColW (l : List (Fin P.R.letters)) : Prop := ∀ ℓ ∈ l, ∃ s c, ℓ = P.X.letterOf (Cat.colourLetter s c)

variable {Cat}

theorem ColW.append {u v : List (Fin P.R.letters)} (hu : ColW Cat u) (hv : ColW Cat v) : ColW Cat (u ++ v) := by
  intro ℓ h; rcases List.mem_append.mp h with h | h; exacts [hu ℓ h, hv ℓ h]

theorem colW_nil : ColW Cat [] := by intro ℓ h; cases h

theorem colW_letters (w : Word) (hw : ∀ a ∈ w, ∃ s c, a = Cat.colourLetter s c) :
    ColW Cat (w.map P.X.letterOf) := by
  intro ℓ h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨s, c, rfl⟩ := hw a ha
  exact ⟨s, c, rfl⟩

theorem wordPerm_colW {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) :
    ∀ {l : List (Fin P.R.letters)}, ColW Cat l → wordPerm T.σ l = 1
  | [], _ => rfl
  | ℓ :: l, h => by
      obtain ⟨s, c, rfl⟩ := h ℓ (by simp)
      rw [wordPerm_cons, hσc, mul_one]
      exact wordPerm_colW T hσc (fun x hx => h x (by simp [hx]))

variable (Cat)

/-- **Legs reading their letters**: the leg of the letter `a` reads `a` at its source and at its target. -/
def LegLetters (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) : Prop :=
  ∀ j o a, a ∈ Cat.letters → 𝐋 (leg i j o a) = [P.X.letterOf a] ∧ 𝐋o (leg i j o a) = [P.X.letterOf a]

variable {Cat ws}

theorem portWordAt_leafAddrD {a : Letter} (ha : a ∈ Cat.letters) :
    portWordAt (𝐖) (Cat.leafAddr ws a, false) = [a] := by
  simp [portWordAt, Cat.word_leafAddr ws a ha]

theorem legLetters_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i : ℕ) :
    LegLetters Cat ws (Cat.stdLegS ws sel starts) i := by
  intro j o a ha
  simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
  split_ifs <;> simp [inLettersC, outLettersC, portWordAt_leafAddrD ha]

theorem readsAt_in {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ} (hl : LegLetters Cat ws leg i) :
    ∀ (w : Word) (off : ℕ), Cat.Listed w → 𝐋 (Cat.readsAt ws (leg i j) off w) = w.map P.X.letterOf
  | [], _, _ => by simp [PlusCatalogue.readsAt, inLettersC, word_emptyPort]
  | a :: w, off, h => by
      have ha : a ∈ Cat.letters := h a (by simp)
      have h1 := readsAt_in (j := j) hl w (off + 1) (fun x hx => h x (by simp [hx]))
      simp only [PlusCatalogue.readsAt, inLettersC, (hl j off a ha).1, h1, List.map_cons, List.singleton_append]

theorem readsAt_out {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ} (hl : LegLetters Cat ws leg i) :
    ∀ (w : Word) (off : ℕ), Cat.Listed w → 𝐋o (Cat.readsAt ws (leg i j) off w) = w.map P.X.letterOf
  | [], _, _ => by simp [PlusCatalogue.readsAt, outLettersC, word_emptyPort]
  | a :: w, off, h => by
      have ha : a ∈ Cat.letters := h a (by simp)
      have h1 := readsAt_out (j := j) hl w (off + 1) (fun x hx => h x (by simp [hx]))
      simp only [PlusCatalogue.readsAt, outLettersC, (hl j off a ha).2, h1, List.map_cons, List.singleton_append]

theorem occAt_in {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ} (hl : LegLetters Cat ws leg i)
    {k : Option (Fin P.R.signature.coupons)} {u v : Word} (hu : Cat.Listed u)
    {e : CExpr P.R.signature} (he : Cat.occAt ws leg i j k u v = some e) : 𝐋 e = u.map P.X.letterOf := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at he
  obtain ⟨k, -, rfl⟩ := he
  simp only [PlusCatalogue.wrapOcc, inLettersC]
  exact readsAt_in hl u 0 hu

theorem occAt_out {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ} (hl : LegLetters Cat ws leg i)
    {k : Option (Fin P.R.signature.coupons)} {u v : Word} (hv : Cat.Listed v)
    {e : CExpr P.R.signature} (he : Cat.occAt ws leg i j k u v = some e) : 𝐋o e = v.map P.X.letterOf := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at he
  obtain ⟨k, -, rfl⟩ := he
  simp only [PlusCatalogue.wrapOcc, outLettersC]
  exact readsAt_out hl v u.length hv

theorem listed_colour (s c : Bool) : Cat.Listed [Cat.colourLetter s c] := by
  intro a ha; simp at ha; subst ha; exact Cat.colourLetter_mem s c

theorem listed_colour2 (s c c' : Bool) : Cat.Listed [Cat.colourLetter s c, Cat.colourLetter s c'] := by
  intro a ha; simp at ha; rcases ha with rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem identity_colourPort_letters (s c : Bool) :
    𝐋 (.identity (Cat.colourPort ws s c)) = [P.X.letterOf (Cat.colourLetter s c)] ∧
      𝐋o (.identity (Cat.colourPort ws s c)) = [P.X.letterOf (Cat.colourLetter s c)] := by
  have h : portWordAt (𝐖) (Cat.colourPort ws s c) = [Cat.colourLetter s c] :=
    portWordAt_leafAddrD (Cat.colourLetter_mem s c)
  simp only [inLettersC, outLettersC, h, List.map_cons, List.map_nil, and_self]

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {i : ℕ}

/-- **The source of the expansion of a subtree is the colour wire.** -/
theorem readoutMap_in (hl : LegLetters Cat ws leg i) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) {e : CExpr P.R.signature}, Cat.readoutMap ws leg i s k d p j = some e →
      𝐋 e = [P.X.letterOf (Cat.colourLetter s false)]
  | 0, p, j, e, h => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at h
      simpa using occAt_in hl (listed_colour s false) h
  | d + 1, p, j, e, h => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, inner, -, rfl⟩ := h
      have h : portWordAt (𝐖) (Cat.colourPort ws s false) = [Cat.colourLetter s false] :=
        portWordAt_leafAddrD (Cat.colourLetter_mem s false)
      simp [inLettersC, h]

/-- The letter of the colour wire of the side `s`. -/
abbrev colA (s : Bool) : Fin P.R.letters := P.X.letterOf (Cat.colourLetter s false)

mutual
/-- **The source of the expansion of a subtree is the colour wire.** -/
theorem treeMap_in (hl : LegLetters Cat ws leg i) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) {a : CExpr P.R.signature} {n : ℕ}, Cat.treeMap ws leg i s t j = some (a, n) →
      𝐋 a = [P.X.letterOf (Cat.colourLetter s false)]
  | .equality cs, j, _, _, h => by
      simp only [PlusCatalogue.treeMap] at h
      exact forestMap_in hl s cs j h
  | .crossing _ p inv c, j, _, _, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, -, he⟩ := h
      cases he
      have h : portWordAt (𝐖) (Cat.colourPort ws s false) = [Cat.colourLetter s false] :=
        portWordAt_leafAddrD (Cat.colourLetter_mem s false)
      simp [inLettersC, h]
  | .readout _ k p d, j, _, _, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, hh⟩ := h
      cases hh
      exact readoutMap_in leg hl s k d p j he
  | .corner _, _, _, _, h => by simp [PlusCatalogue.treeMap] at h

theorem forestMap_in (hl : LegLetters Cat ws leg i) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) {a : CExpr P.R.signature} {n : ℕ}, Cat.forestMap ws leg i s cs j = some (a, n) →
      𝐋 a = [P.X.letterOf (Cat.colourLetter s false)]
  | .nil, _, _, _, h => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, _, _, h => by
      simp only [PlusCatalogue.forestMap] at h
      exact treeMap_in hl s t j h
  | .cons t (.cons t' rest), j, _, _, h => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, -, rj, -, he⟩ := h
      cases he
      simpa [inLettersC] using occAt_in hl (listed_colour s false) hdup
end

theorem listed_detPortW (s : Bool) : Cat.Listed (detPort Cat s) := by
  intro a ha; simp [detPort] at ha; rcases ha with rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem idPorts_leaf_in {w : Word} (hw : Cat.Listed w) :
    𝐋 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) = w.map P.X.letterOf := by
  rw [(rot_idPorts_letters Cat ws _).1, pws_leafPorts w hw]

theorem cupPorts_in (ps : List (ℕ × Bool)) : 𝐋 (Cat.cupPorts ws ps) = [] := by
  match ps with
  | [] => simp [PlusCatalogue.cupPorts, inLettersC, word_emptyPort]
  | [p] => simp [PlusCatalogue.cupPorts, inLettersC]
  | p :: q :: qs => simp [PlusCatalogue.cupPorts, inLettersC]

/-- **The wraps by blocks keep the source of the written-out disc**, the port of the disc of a subtree. -/
theorem crossWraps_in (s : Bool) {D : Disc Letter (Section14Composite.Piece P)}
    (hD : 𝐋 (flatten Cat ws (D.term 𝐊)) = (detPort Cat s).map P.X.letterOf) :
    ∀ rs : List (ℕ × Bool), 𝐋 (flatten Cat ws ((crossWraps Cat ws s rs D).term 𝐊)) = (detPort Cat s).map P.X.letterOf
  | [] => hD
  | r :: rs => by
      simp only [crossWraps, List.foldr_cons, crossWrap, Disc.term, flatten, inLettersC]
      rw [idPorts_leaf_in (listed_detPortW s)]
      simp [plusKinds, cupPorts_in]

theorem readDisc0_in (hl : LegLetters Cat ws leg i) (s : Bool) (k p : ℕ) {j : ℕ} {e : CExpr P.R.signature}
    (he : Cat.occSelAt ws leg i j (Cat.readout s k) [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)) =
      some e) :
    𝐋 (flatten Cat ws ((readDisc0 Cat ws s k p e).term 𝐊)) = (detPort Cat s).map P.X.letterOf := by
  have h1 := occAt_in hl (listed_colour s false) he
  have hA : portWordAt (𝐖) (Cat.colourPort ws s false) = [Cat.colourLetter s false] :=
    portWordAt_leafAddrD (Cat.colourLetter_mem s false)
  have hA' : portWordAt (𝐖) (Cat.colourPort ws s true) = [Cat.colourLetter s true] :=
    portWordAt_leafAddrD (Cat.colourLetter_mem s true)
  simp [readDisc0, readCapPiece, Section14Composite.readPiece, Disc.term, flatten, inLettersC, h1, hA, hA', detPort]

theorem detRead_in (hl : LegLetters Cat ws leg i) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) {D : Disc Letter (Section14Composite.Piece P)}, detRead Cat ws leg i s k d p j G = some D →
      𝐋 (flatten Cat ws (D.term 𝐊)) = (detPort Cat s).map P.X.letterOf
  | 0, p, j, G, D, h => by
      simp only [detRead, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact readDisc0_in leg hl s k p he
  | d + 1, p, j, G, D, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, D', hD', rfl⟩ := h
      exact crossWraps_in s (detRead_in hl s k d _ j _ hD') _

theorem eqDisc_in (hl : LegLetters Cat ws leg i) (s : Bool) {j : ℕ} {dup : CExpr P.R.signature}
    (hdup : Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup) (Dr Dt : Disc Letter (Section14Composite.Piece P)) :
    𝐋 (flatten Cat ws ((eqDisc Cat ws s dup Dr Dt).term 𝐊)) = (detPort Cat s).map P.X.letterOf := by
  have h1 := occAt_in hl (listed_colour s false) hdup
  simp only [eqDisc, Disc.term, flatten, inLettersC, dupCupPiece]
  rw [idPorts_leaf_in (listed_colour s true), idPorts_leaf_in (listed_colour s false), h1]
  simp [detPort]

mutual
/-- **The source of the written-out disc of a subtree is its port**, the dual colour, the branch and the loop. -/
theorem detTree_in (hl : LegLetters Cat ws leg i) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) {D : Disc Letter (Section14Composite.Piece P)} {n : ℕ}, detTree Cat ws leg i s t j G = some (D, n) →
      𝐋 (flatten Cat ws (D.term 𝐊)) = (detPort Cat s).map P.X.letterOf
  | .equality cs, j, G, _, _, h => by
      simp only [detTree] at h
      exact detForest_in hl s cs j G h
  | .crossing _ p inv c, j, G, _, _, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc, hdc, he⟩ := h
      cases he
      exact crossWraps_in s (detTree_in hl s c j _ hdc) _
  | .readout _ k p d, j, G, _, _, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D, hD, he⟩ := h
      cases he
      exact detRead_in leg hl s k d p j G hD
  | .corner _, _, _, _, _, h => by simp [detTree] at h

theorem detForest_in (hl : LegLetters Cat ws leg i) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) {D : Disc Letter (Section14Composite.Piece P)} {n : ℕ},
      detForest Cat ws leg i s cs j G = some (D, n) →
      𝐋 (flatten Cat ws (D.term 𝐊)) = (detPort Cat s).map P.X.letterOf
  | .nil, _, _, _, _, h => by simp [detForest] at h
  | .cons t .nil, j, G, _, _, h => by
      simp only [detForest] at h
      exact detTree_in hl s t j G h
  | .cons t (.cons t' rest), j, G, _, _, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, -, rj, -, he⟩ := h
      cases he
      exact eqDisc_in leg hl s hdup _ _
end

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripShape
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigAlg

/-!
# The segments of the runs through a strip and through a crossing node (Section 14.10, Lemma 14.47;
Lemma 14.37)

A subterm sits at a position with the right lift it is read at and the first of its variables (`PosAtL`); the moves of
its composites are those of the expression there (`compMoves_posAtL`).

* **The strip** (`stripNodeC`): the letter `k` of the identity of `Y` reaches the letter `k` of `Y` of the target of
  the strip table along one band, moved by the top label of the enlarged child beside the identity
  (`stripSeg_chain`, `stripSeg_transport`).
* **The crossing node** (`crossNodeC`): the letter `k` of the identity of `Y` reaches the letter `k` of the cup of the
  inverse crossing along four bands, through the crossing of the colour wire; only the first is moved, by the top label
  of the child beside the identity (`crossSeg_chain`, `crossSeg_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Lifted

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A subterm at a position with its right lift and its first variable**: the numbers of its first leaf and of its
first composite, its first variable and the right lift it is read at, inside an expression read at `ρ`. -/
inductive PosAtL (ρ : H) (c : CExpr R₀.signature) : CExpr R₀.signature → ℕ → ℕ → ℕ → H → Prop
  | refl : PosAtL ρ c c 0 0 0 ρ
  | compL {f g : CExpr R₀.signature} {o i vb : ℕ} {ρ' : H} : PosAtL ρ c (.comp f g) o i vb ρ' →
      PosAtL ρ c f o (i + 1) vb ρ'
  | compR {f g : CExpr R₀.signature} {o i vb : ℕ} {ρ' : H} : PosAtL ρ c (.comp f g) o i vb ρ' →
      PosAtL ρ c g (o + leafCount f) (i + 1 + nComp f) (vb + nVars f) ρ'
  | tens_l {f g : CExpr R₀.signature} {o i vb : ℕ} {ρ' : H} : PosAtL ρ c (.tensor f g) o i vb ρ' →
      PosAtL ρ c f o i vb (permLift (outP g) ρ')
  | tens_r {f g : CExpr R₀.signature} {o i vb : ℕ} {ρ' : H} : PosAtL ρ c (.tensor f g) o i vb ρ' →
      PosAtL ρ c g (o + leafCount f) (i + nComp f) (vb + nVars f) ρ'

variable {T code act inProgram outP X ws}

theorem PosAtL.posAt {ρ : H} {c e : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} (h : PosAtL outP ρ c e o i vb ρd) :
    PosAt c e o i vb := by
  induction h with
  | refl => exact .refl
  | compL _ ih => exact .compL ih
  | compR _ ih => exact .compR ih
  | tens_l _ ih => exact .tens_l ih
  | tens_r _ ih => exact .tens_r ih

theorem length_compMoves_nComp (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) :
    (compMoves T code act inProgram outP X ws ρ c vb y).length = nComp c := by
  rw [length_compMoves T code act inProgram outP X ws ρ c vb y 0, length_compPairs]

/-- **The moves of the composites of a subterm at a position are those of the expression there.** -/
theorem compMoves_posAtL {ρ : H} {c e : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} (h : PosAtL outP ρ c e o i vb ρd)
    (y : List (Fin d)) :
    ∀ (j : ℕ) (m : ℕ → List (RT.Perms × Option (Fin RT.letters))),
      (compMoves T code act inProgram outP X ws ρd e vb y)[j]? = some m →
      (compMoves T code act inProgram outP X ws ρ c 0 y)[i + j]? = some m := by
  induction h with
  | refl => exact fun j m hm => by simpa using hm
  | @compL f g o i vb ρ' _ ih =>
      intro j m hm
      have := ih (j + 1) m (by
        simp only [compMoves, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]
        exact hm)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
  | @compR f g o i vb ρ' _ ih =>
      intro j m hm
      have hl := length_compMoves_nComp (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
        (ws := ws) ρ' f vb y
      have := ih (j + nComp f + 1) m (by
        simp only [compMoves, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega), show j + nComp f - (compMoves T code act inProgram outP X ws ρ' f vb y).length
          = j by omega]
        exact hm)
      rwa [show i + (j + nComp f + 1) = i + 1 + nComp f + j by omega] at this
  | @tens_l f g o i vb ρ' _ ih =>
      intro j m hm
      exact ih j m (by
        simp only [compMoves]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]
        exact hm)
  | @tens_r f g o i vb ρ' _ ih =>
      intro j m hm
      have hl := length_compMoves_nComp (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
        (ws := ws) (permLift (outP g) ρ') f vb y
      have := ih (j + nComp f) m (by
        simp only [compMoves]
        rw [List.getElem?_append_right (by omega), show j + nComp f -
          (compMoves T code act inProgram outP X ws (permLift (outP g) ρ') f vb y).length = j by omega]
        exact hm)
      rwa [show i + (j + nComp f) = i + nComp f + j by omega] at this

/-- **The move of a band of a subterm at a position** is the move of the letter of the source of the second arm of
its composite there. -/
theorem bandMoves_posAtL {ρ : H} {c e : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} (h : PosAtL outP ρ c e o i vb ρd)
    (y : List (Fin d)) {j : ℕ} {m : ℕ → List (RT.Perms × Option (Fin RT.letters))}
    (hm : (compMoves T code act inProgram outP X ws ρd e vb y)[j]? = some m) (k : ℕ) :
    bandMoves T code act inProgram outP X ws ρ c y (i + j) k = m k := by
  unfold bandMoves
  rw [List.getD_eq_getElem?_getD, compMoves_posAtL h y j m hm, Option.getD_some]

end Lifted

section Strip

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (I : IslandPorts R₀.signature)

/-- **The band of a strip joins the letter `j` of `Y` of the target of the strip table to the letter `j` of the
identity of `Y`**, at a position. -/
theorem stripSeg_join {c : CExpr R₀.signature} {Y : Word} {k : ℕ} {e : CExpr R₀.signature} {o₀ i₀ vb₀ : ℕ}
    (hpos : PosAt c (stripNodeC I Y k e) o₀ i₀ vb₀) {j : ℕ} (hj : j < (portWordAt ws (I.wp k)).length)
    (hj2 : j < (portWordAt ws (I.wp (k + 2))).length) :
    StepJoins ws passes c (.band i₀ j) (o₀, (portWordAt ws I.leg).length + j) (o₀ + 1, j) := by
  have hc0 : (compPairs ws (stripNodeC I Y k e) o₀)[0]? = some
      ((runTgt ws (CExpr.table (S := R₀.signature) (I.labSl Y) I.leg (I.wp (k + 2))) o₀).map Prod.fst,
        (runSrc ws (CExpr.tensor (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1))))) (o₀ + 1)).map
          Prod.fst) := by
    simp [stripNodeC, compPairs, leafCount]
  have hT : ((runTgt ws (CExpr.table (S := R₀.signature) (I.labSl Y) I.leg (I.wp (k + 2))) o₀).map Prod.fst)[j]? =
      some (o₀, (portWordAt ws I.leg).length + j) := by
    simp [runTgt, hj2]
  have hS : ((runSrc ws (CExpr.tensor (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1))))) (o₀ + 1)).map
      Prod.fst)[j]? = some (o₀ + 1, j) := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_left (by simp [lettersAt, hj])]
    simp [lettersAt, hj]
  have := compPairs_posAt hpos 0 _ hc0
  rw [Nat.add_zero] at this
  exact ⟨_, _, this, hT, hS⟩

/-- **The segment of a strip**: from the letter `j` of the identity of `Y` along the band of the strip to the letter
`j` of `Y` of the target of the strip table, moved by the top label of the enlarged child beside the identity of `Yᵛ`
(`armMove`). -/
theorem stripSeg {ρ : H} {c : CExpr R₀.signature} {Y : Word} {k : ℕ} {e : CExpr R₀.signature} {o₀ i₀ vb₀ : ℕ}
    {ρs : H} (hpos : PosAtL outP ρ c (stripNodeC I Y k e) o₀ i₀ vb₀ ρs) (y : List (Fin d)) {j : ℕ}
    (hj : j < (portWordAt ws (I.wp k)).length) (hj2 : j < (portWordAt ws (I.wp (k + 2))).length) :
    LetterChainOK ws passes c (o₀ + 1, j) [(.band i₀ j, false)] (o₀, (portWordAt ws I.leg).length + j) ∧
      chainTransport T code act inProgram outP X ws ρ c y [(.band i₀ j, false)] =
        (armMove T code act inProgram outP X ws (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1)))) ρs y vb₀ j)⁻¹ := by
  refine ⟨⟨_, stripSeg_join ws passes I hpos.posAt hj hj2, rfl⟩, ?_⟩
  have hm : (compMoves T code act inProgram outP X ws ρs (stripNodeC I Y k e) vb₀ y)[0]? =
      some (fun k' => srcMoves T code act inProgram outP X ws ρs
        (.tensor (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1))))) (vb₀ + 0) y k') := by
    simp [stripNodeC, compMoves, nVars, CExpr.varKinds]
  have hb := bandMoves_posAtL hpos y hm j
  rw [Nat.add_zero] at hb
  simp only [chainTransport, stepPerm, stepMoves, Bool.false_eq_true, ↓reduceIte, hb, one_mul]
  congr 1
  have hjl : j < inLen ws (CExpr.identity (S := R₀.signature) (I.wp k)) := hj
  simp only [srcMoves, hjl, ↓reduceIte, movesPerm, one_mul, Nat.add_zero, armMove]

end Strip

section Cross

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  (T : LiftedLetters RT Q.R.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr Q.R.signature → H) (X : CompressedExpansion Q.R.signature) (ws ws₀ : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (cs : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature)

theorem compMoves_crossNodeC_one (ρ : H) (vb : ℕ) (y : List (Fin d)) :
    (compMoves T code act inProgram outP X ws ρ (Cat.crossNodeC ws₀ cs Y Yd cj) vb y)[1]? =
      some (fun k => srcMoves T code act inProgram outP X ws ρ (.tensor (.identity Y) (.tensor cj (.identity Yd))) vb y k) := by
  simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
    PlusCatalogue.crossPinv, compMoves, nVars, CExpr.varKinds, PlusCatalogue.crossProgram]

theorem compMoves_crossNodeC_two (ρ : H) (vb : ℕ) (y : List (Fin d)) :
    (compMoves T code act inProgram outP X ws ρ (Cat.crossNodeC ws₀ cs Y Yd cj) vb y)[2]? =
      some (fun k => srcMoves T code act inProgram outP X ws (permLift (outP (.identity Yd)) ρ)
        (.tensor (.identity Y) (.identity (Cat.colourPort ws₀ cs false))) vb y k) := by
  simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
    PlusCatalogue.crossPinv, compMoves, nVars, CExpr.varKinds, PlusCatalogue.crossProgram]

theorem compMoves_crossNodeC_three (ρ : H) (vb : ℕ) (y : List (Fin d)) :
    (compMoves T code act inProgram outP X ws ρ (Cat.crossNodeC ws₀ cs Y Yd cj) vb y)[3]? =
      some (fun k => srcMoves T code act inProgram outP X ws
        (permLift (outP (.identity (Cat.emptyAddr ws₀, false))) (permLift (outP (.identity Yd)) ρ))
        (.comp (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
          (.tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y)))) vb y k) := by
  simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
    PlusCatalogue.crossPinv, compMoves, nVars, CExpr.varKinds, PlusCatalogue.crossProgram]

theorem compMoves_crossNodeC_four (ρ : H) (vb : ℕ) (y : List (Fin d)) :
    (compMoves T code act inProgram outP X ws ρ (Cat.crossNodeC ws₀ cs Y Yd cj) vb y)[4]? =
      some (fun k => srcMoves T code act inProgram outP X ws
        (permLift (outP (.identity (Cat.emptyAddr ws₀, false))) (permLift (outP (.identity Yd)) ρ))
        (.tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))) vb y k) := by
  simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
    PlusCatalogue.crossPinv, compMoves, nVars, CExpr.varKinds, PlusCatalogue.crossProgram]

theorem compPairs_crossNodeC_letters (o k : ℕ) (hk : k < (portWordAt ws Y).length) :
    (∃ Tl Sr, (compPairs ws (Cat.crossNodeC ws₀ cs Y Yd cj) o)[1]? = some (Tl, Sr) ∧
      Tl[k]? = some (o + 12, k) ∧ Sr[k]? = some (o + 15, k)) ∧
    (∃ Tl Sr, (compPairs ws (Cat.crossNodeC ws₀ cs Y Yd cj) o)[2]? = some (Tl, Sr) ∧
      Tl[k]? = some (o + 8, k) ∧ Sr[k]? = some (o + 12, k)) ∧
    (∃ Tl Sr, (compPairs ws (Cat.crossNodeC ws₀ cs Y Yd cj) o)[4]? = some (Tl, Sr) ∧
      Tl[k]? = some (o + 5, k) ∧ Sr[k]? = some (o + 8, k)) ∧
    (∃ Tl Sr, (compPairs ws (Cat.crossNodeC ws₀ cs Y Yd cj) o)[3]? = some (Tl, Sr) ∧
      Tl[k]? = some (o + 2, k) ∧ Sr[k]? = some (o + 5, k)) := by
  refine ⟨⟨_, _, by simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
      PlusCatalogue.idPorts, PlusCatalogue.crossPinv, compPairs]; exact ⟨rfl, rfl⟩, ?_, ?_⟩,
    ⟨_, _, by simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
      PlusCatalogue.idPorts, PlusCatalogue.crossPinv, compPairs]; exact ⟨rfl, rfl⟩, ?_, ?_⟩,
    ⟨_, _, by simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
      PlusCatalogue.idPorts, PlusCatalogue.crossPinv, compPairs]; exact ⟨rfl, rfl⟩, ?_, ?_⟩,
    ⟨_, _, by simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
      PlusCatalogue.idPorts, PlusCatalogue.crossPinv, compPairs]; exact ⟨rfl, rfl⟩, ?_, ?_⟩⟩ <;>
  simp [runTgt, runSrc, lettersAt, leafCount, PlusCatalogue.crossProgram, List.getElem?_append_left, hk] <;> omega

/-- The steps of the segment of a crossing node at the composite `i`, for the letter `k`. -/
def crossSegSteps (i k : ℕ) : List (FlowStep × Bool) :=
  [(.band (i + 1) k, false), (.band (i + 2) k, false), (.band (i + 4) k, false), (.band (i + 3) k, false)]

/-- **The segment of a crossing node**: from the letter `k` of the identity of `Y` beside the subtree, along the band
to the identity of `Y` of the crossing of the colour wire, the band into its inverse crossing and the two bands of the
inverse crossing, to the letter `k` of its cup; moved only at the first band, by the top label of the subtree beside
the identity of `Yd` (`armMove`). -/
theorem crossSeg (hactOne : ∀ t, act t 1 = 1) {ρ : H} {c : CExpr Q.R.signature} {o i vb : ℕ} {ρc : H}
    (hpos : PosAtL outP ρ c (Cat.crossNodeC ws₀ cs Y Yd cj) o i vb ρc) (y : List (Fin d)) {k : ℕ}
    (hk : k < (portWordAt ws Y).length) :
    LetterChainOK ws passes c (o + 15, k) (crossSegSteps i k) (o + 2, k) ∧
      chainTransport T code act inProgram outP X ws ρ c y (crossSegSteps i k) =
        (armMove T code act inProgram outP X ws (.identity Y) (.tensor cj (.identity Yd)) ρc y vb k)⁻¹ := by
  obtain ⟨⟨T1, S1, h1, t1, s1⟩, ⟨T2, S2, h2, t2, s2⟩, ⟨T4, S4, h4, t4, s4⟩, ⟨T3, S3, h3, t3, s3⟩⟩ :=
    compPairs_crossNodeC_letters Cat ws ws₀ cs Y Yd cj o k hk
  have g1 := compPairs_posAt hpos.posAt 1 _ h1
  have g2 := compPairs_posAt hpos.posAt 2 _ h2
  have g3 := compPairs_posAt hpos.posAt 3 _ h3
  have g4 := compPairs_posAt hpos.posAt 4 _ h4
  refine ⟨⟨_, ⟨_, _, g1, t1, s1⟩, _, ⟨_, _, g2, t2, s2⟩, _, ⟨_, _, g4, t4, s4⟩, _, ⟨_, _, g3, t3, s3⟩, rfl⟩, ?_⟩
  have b1 := bandMoves_posAtL hpos y (compMoves_crossNodeC_one Cat T code act inProgram outP X ws ws₀ cs Y Yd cj ρc vb y) k
  have b2 := bandMoves_posAtL hpos y (compMoves_crossNodeC_two Cat T code act inProgram outP X ws ws₀ cs Y Yd cj ρc vb y) k
  have b3 := bandMoves_posAtL hpos y (compMoves_crossNodeC_three Cat T code act inProgram outP X ws ws₀ cs Y Yd cj ρc vb y) k
  have b4 := bandMoves_posAtL hpos y (compMoves_crossNodeC_four Cat T code act inProgram outP X ws ws₀ cs Y Yd cj ρc vb y) k
  have hkl : k < inLen ws (CExpr.identity (S := Q.R.signature) Y) := hk
  have m2 : movesPerm (srcMoves T code act inProgram outP X ws (permLift (outP (.identity Yd)) ρc)
      (.tensor (.identity Y) (.identity (Cat.colourPort ws₀ cs false))) vb y k) = 1 := by
    simp only [srcMoves, hkl, ↓reduceIte, movesPerm, one_mul]
    exact moveAtOpt_one _
  have m3 : movesPerm (srcMoves T code act inProgram outP X ws
      (permLift (outP (.identity (Cat.emptyAddr ws₀, false))) (permLift (outP (.identity Yd)) ρc))
      (.comp (.tensor (.identity Y) (.tensor (Cat.crossProgram ws₀ cs false (Y.1, !Y.2)) (.identity Y)))
        (.tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y)))) vb y k) = 1 := by
    simp only [srcMoves, hkl, ↓reduceIte, movesPerm, one_mul]
    rw [topCL_occFree code act inProgram outP hactOne _ (by rfl)]
    exact moveAtOpt_one _
  have m4 : movesPerm (srcMoves T code act inProgram outP X ws
      (permLift (outP (.identity (Cat.emptyAddr ws₀, false))) (permLift (outP (.identity Yd)) ρc))
      (.tensor (.identity Y) (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.cap Y))) vb y k) = 1 := by
    simp only [srcMoves, hkl, ↓reduceIte, movesPerm, one_mul]
    rw [topCL_occFree code act inProgram outP hactOne _ (by rfl)]
    exact moveAtOpt_one _
  simp only [crossSegSteps, chainTransport, stepPerm, stepMoves, Bool.false_eq_true, ↓reduceIte, b1, b2, b3, b4,
    m2, m3, m4, inv_one, one_mul, mul_one]
  congr 1
  simp only [srcMoves, hkl, ↓reduceIte, movesPerm, one_mul, armMove, nVars, CExpr.varKinds, List.length_nil,
    Nat.add_zero]

end Cross

end SymPlGH.Paper.Section14Record

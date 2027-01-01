module

public import SymPlGH.Paper.Section14PlusDetachedSimStrand
public import SymPlGH.Paper.Section14PlusDetachedSimWrap
public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalvesS
public import SymPlGH.Paper.Section14PlusDiscRotMoves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLAlg

/-!
# A crossing of the branch simulated by the wraps of its blocks (Section 14.10, Lemma 14.47)

The expansion of a crossing of the branch by the port `Y` is
`(1_A ⊗ cup_Y) ; (crossRight_Y ⊗ 1_{Y^∨}) ; (1_Y ⊗ (c ⊗ 1_{Y^∨}))`, the subtree `c` between `Y` and `Y^∨`. Its letters
off the colour wires lie on the strands of the letters `u` of `Y` (`detCrossStrand`): up to the arm into the subtree
on the cup side, from there on on the identity side. In the disc, written out at any place, the strand `u` has a letter
on the cup side (`cupP u`), one on the identity side (`leftP u`), reached from the first with the move of the arm of
`1_Y`, and one on the dual side (`rightP u`), reached with no move. When the letter map is constant on the two sides of
every strand, the subtree is simulated by the disc inside, and the targets and the top labels correspond, the crossing
is simulated by the disc (`nodeSimS_detCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

/-- **The strand of a letter of the expansion of a crossing** by a port of `n` letters, its leaves from `o`, the
subtree with `m` leaves: the side (`true` after the arm into the subtree) and the letter of the port; none at the
colour letters. -/
def detCrossStrand (n o m : ℕ) (x : ℕ × ℕ) : Option (Bool × ℕ) :=
  if x.1 = o + 1 then (if x.2 < n then some (false, x.2) else none)
  else if o + 2 ≤ x.1 ∧ x.1 < o + 14 then (crossRightStrand n (o + 2) x).map fun u => (false, u)
  else if x.1 = o + 14 then (if x.2 < n then some (false, n - 1 - x.2) else none)
  else if x.1 = o + 15 then (if x.2 < n then some (true, x.2) else none)
  else if x.1 = o + 16 + m then (if x.2 < n then some (false, n - 1 - x.2) else none)
  else none

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐓" => TSideSim T code act inProgram outP X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) 1 cD yD

variable {s : Bool} {q : ℕ × Bool} {cj : CExpr P.R.signature}

local notation "𝐘d" => ((q.1, !q.2) : ℕ × Bool)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort ws s false)) (.cup q)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight ws s false [q]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity q) (.tensor cj (.identity 𝐘d))
local notation "𝐧" => (portWordAt 𝐖 q).length

theorem leafCount_crossRight1 : leafCount (Cat.crossRight ws s false [q]) = 12 := by
  simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
    leafCount, PlusCatalogue.crossProgram]

theorem dualPort_length : (portWordAt 𝐖 𝐘d).length = 𝐧 := by
  rcases q with ⟨a, b⟩
  cases b <;> simp [portWordAt, WordNode.dualWord]

theorem crossRight1_occFree : OccFree (Cat.crossRight ws s false [q]) = true := rfl

theorem runTgt_crossRight1 (hq : q.1 < Cat.n1 ws) (hcol : Cat.colourLetter s false ∈ Cat.letters) (o : ℕ) :
    (runTgt 𝐖 (Cat.crossRight ws s false [q]) o).map Prod.fst =
      (List.range 𝐧).map (fun j => (o + 10, j)) ++ [(o + 11, 0)] := by
  simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
    runTgt, lettersAt, leafCount, PlusCatalogue.crossProgram, colourPort_length hcol, Function.comp_def]

theorem runSrc_crossRight1 (hq : q.1 < Cat.n1 ws) (hcol : Cat.colourLetter s false ∈ Cat.letters) (o : ℕ) :
    (runSrc 𝐖 (Cat.crossRight ws s false [q]) o).map Prod.fst =
      [(o + 1, 0)] ++ (List.range 𝐧).map (fun j => (o + 2, j)) := by
  simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
    runSrc, lettersAt, leafCount, PlusCatalogue.crossProgram, colourPort_length hcol, Function.comp_def,
    bandIds_empty Cat ws]

theorem identity_fst (p : ℕ × Bool) (o : ℕ) :
    (runSrc 𝐖 (CExpr.identity (S := P.R.signature) p) o).map Prod.fst = (List.range (portWordAt 𝐖 p).length).map
      (fun j => (o, j)) ∧
    (runTgt 𝐖 (CExpr.identity (S := P.R.signature) p) o).map Prod.fst = (List.range (portWordAt 𝐖 p).length).map
      (fun j => (o, j)) := by
  simp [runSrc, runTgt, lettersAt, Function.comp_def]

theorem tside_identity {p : ℕ × Bool} {o i vb : ℕ} {l : H}
    (h : PosAt cT (.identity p) o i vb) : 𝐓 (.identity p) o vb l :=
  TSideSim.leaf h rfl (by intro e he; simp [leavesFrom] at he; subst he; simp)

theorem tside_cup {p : ℕ × Bool} {o i vb : ℕ} {l : H}
    (h : PosAt cT (.cup p) o i vb) : 𝐓 (.cup p) o vb l :=
  TSideSim.leaf h rfl (by intro e he; simp [leavesFrom] at he; subst he; simp)

set_option maxHeartbeats 8000000 in
/-- **A crossing of the branch simulated by the wraps of its blocks**, at any place of the disc: the letter map is
constant on the two sides of every strand, the strand `u` going from `cupP u` to `leftP u` with the move of the arm of
`1_Y` and to `rightP u` with no move; the subtree is simulated by the disc inside; the targets correspond through `σ`;
the top label of the disc is that of the disc inside at the lift past `Y^∨`. -/
theorem nodeSimS_detCross (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hq : q.1 < Cat.n1 ws)
    (hcol : Cat.colourLetter s false ∈ Cat.letters) {o i vb oD vbD oc vbc : ℕ} {l : H} {σ σc : ℕ → ℕ}
    {D Dc : CExpr P.R.signature}
    (ht : PosAt cT (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) o i vb)
    (hJ : NodeSimS T code act inProgram outP X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD σc cj Dc (o + 16) oc vb vbc
      (permLift (outP (.identity 𝐘d)) l) (permLift (outP (.identity 𝐘d)) l))
    (hcjin : ∀ o', (runSrc 𝐖 cj o').length = 1)
    (hio : inProgram (.identity q) = outP (.identity q))
    (cupP leftP rightP : ℕ → ℕ × ℕ)
    (hlm : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → (x.1 < o + 16 ∨ x.1 = o + 16 + leafCount cj) →
      ∃ a u, detCrossStrand 𝐧 o (leafCount cj) x = some (a, u) ∧ u < 𝐧 ∧ lm x = if a then leftP u else cupP u)
    (hband2 : ∀ u < 𝐧, 𝐰 (cupP u) (leftP u)
      (armMove T code act inProgram outP X 𝐖 (.identity q) (.tensor cj (.identity 𝐘d)) l yT vb u))
    (hright : ∀ u < 𝐧, 𝐰 (cupP u) (rightP u) 1)
    (htgtL : ∀ u < 𝐧, ((runTgt 𝐖 D oD).map Prod.fst)[σ u]? = some (leftP u))
    (htgtM : ∀ g z, ((runTgt 𝐖 Dc oc)[σc g]?).map Prod.fst = some z →
      ((runTgt 𝐖 D oD).map Prod.fst)[σ (𝐧 + g)]? = some z)
    (htgtR : ∀ v < 𝐧, ((runTgt 𝐖 D oD).map Prod.fst)[σ (𝐧 + (runTgt 𝐖 cj (o + 16)).length + v)]? =
      some (rightP (𝐧 - 1 - v)))
    (htopD : topCL code act inProgram outP D ((yD.drop vbD).take (CExpr.varKinds D).length) l =
      topCL code act inProgram outP Dc ((yD.drop vbc).take (CExpr.varKinds Dc).length)
        (permLift (outP (.identity 𝐘d)) l)) :
    NodeSimS T code act inProgram outP X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD σ (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) D o oD
      vb vbD l l := by
  have hYd := dualPort_length (Cat := Cat) (ws := ws) (q := q)
  -- the strands of the letters
  have hst : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → (x.1 < o + 16 ∨ x.1 = o + 16 + leafCount cj) →
      ∃ a u, detCrossStrand 𝐧 o (leafCount cj) x = some (a, u) ∧ lm x = if a then leftP u else cupP u := by
    intro x hx h1 h2
    obtain ⟨a, u, h, -, hl⟩ := hlm x hx h1 h2
    exact ⟨a, u, h, hl⟩
  have hnoU : ∀ x : ℕ × ℕ, o ≤ x.1 → (x.1 < o + 16 ∨ x.1 = o + 16 + leafCount cj) →
      detCrossStrand 𝐧 o (leafCount cj) x = none → ¬ U x := by
    intro x h1 h2 hn hx
    obtain ⟨a, u, h, -⟩ := hst x hx h1 h2
    rw [hn] at h; cases h
  -- the three layers
  have hP1 : PosAt cT 𝐂₁ o (i + 1) vb := ht.compL
  have hP2 : PosAt cT 𝐂₂ (o + 2) (i + 1 + nComp 𝐂₁ + 1) vb := ht.compR.compL
  have hP3 : PosAt cT 𝐂₃ (o + 2 + leafCount 𝐂₂) _ vb := ht.compR.compR
  have hlc2 : leafCount 𝐂₂ = 13 := by simp only [leafCount, leafCount_crossRight1]
  have T1 : 𝐓 𝐂₁ o vb l := TSideSim.tensor (tside_identity hP1.tens_l) (tside_cup hP1.tens_r)
  have TcR : 𝐓 (Cat.crossRight ws s false [q]) (o + 2) vb (permLift (outP (.identity 𝐘d)) l) := by
    refine TSideSim.ofStrand hP2.tens_l (bandsOne_of_occFree hact _ crossRight1_occFree)
      (crossRightStrand 𝐧 (o + 2)) cupP ?_ ?_ ?_
    · intro x h1 h2 hx
      rw [leafCount_crossRight1] at h2
      obtain ⟨a, u, h, hl⟩ := hst x hx (by omega) (Or.inl (by omega))
      simp only [detCrossStrand, if_neg (show x.1 ≠ o + 1 by omega), if_pos (show o + 2 ≤ x.1 ∧ x.1 < o + 14 from
        ⟨h1, by omega⟩), Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨u', hu', ha, hu⟩ := h
      subst ha; subst hu
      exact ⟨_, hu', by simpa using hl⟩
    · intro j A B k a b hj ha hb
      exact crossRight_band_strand hq hcol (o + 2) j k A B a b hj ha hb
    · intro st x z hs hn h1 h2
      exact crossRight_leaf_strand hq hcol hP2.tens_l hs hn h1 h2
  have T2 : 𝐓 𝐂₂ (o + 2) vb l := TSideSim.tensor TcR (tside_identity (hP2.tens_r))
  have T3 : 𝐓 𝐂₃ (o + 2 + leafCount 𝐂₂) vb l := by
    refine TSideSim.tensor (tside_identity hP3.tens_l) (TSideSim.tensor ?_ (tside_identity hP3.tens_r.tens_r))
    have hJT := hJ.toTSide
    rw [hlc2]
    exact hJT
  have hnv1 : nVars 𝐂₁ = 0 := rfl
  have hnv2 : nVars 𝐂₂ = 0 := rfl
  have hnvY : nVars (CExpr.identity (S := P.R.signature) q) = 0 := rfl
  -- equal strands, equal letters
  have hsame : ∀ a b : ℕ × ℕ, U a → U b → o ≤ a.1 → (a.1 < o + 16 ∨ a.1 = o + 16 + leafCount cj) →
      o ≤ b.1 → (b.1 < o + 16 ∨ b.1 = o + 16 + leafCount cj) →
      detCrossStrand 𝐧 o (leafCount cj) a = detCrossStrand 𝐧 o (leafCount cj) b → lm a = lm b := by
    intro a b hua hub ha1 ha2 hb1 hb2 he
    obtain ⟨a', u, h, hl⟩ := hst a hua ha1 ha2
    obtain ⟨a'', u', h', hl'⟩ := hst b hub hb1 hb2
    rw [he, h'] at h
    cases h
    rw [hl, hl']
  have hlen3 : (runSrc 𝐖 (CExpr.identity (S := P.R.signature) q) (o + 15)).length = 𝐧 := by
    simp [runSrc, lettersAt]
  have hlenT : (runTgt 𝐖 (Cat.crossRight ws s false [q]) (o + 2)).length = 𝐧 + 1 := by
    rw [← List.length_map (f := Prod.fst), runTgt_crossRight1 hq hcol]; simp
  have hcjin' : inLen 𝐖 cj = 1 := by rw [← length_runSrc 𝐖 cj (o + 16)]; exact hcjin _
  have hb23 : ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt 𝐖 𝐂₂ (o + 2)).map Prod.fst)[k]? = some a →
      ((runSrc 𝐖 𝐂₃ (o + 2 + leafCount 𝐂₂)).map Prod.fst)[k]? = some b → U a → U b →
      𝐰 (lm a) (lm b) (movesPerm (srcMoves T code act inProgram outP X 𝐖 l 𝐂₃ (vb + nVars 𝐂₂) yT k)) := by
    intro k a b ha hb hua hub
    rw [hlc2, show o + 2 + 13 = o + 15 by omega] at hb
    have eA : (runTgt 𝐖 𝐂₂ (o + 2)).map Prod.fst = (List.range 𝐧).map (fun j => (o + 12, j)) ++
        ([(o + 13, 0)] ++ (List.range 𝐧).map (fun j => (o + 14, j))) := by
      change (runTgt 𝐖 (Cat.crossRight ws s false [q]) (o + 2) ++
        runTgt 𝐖 (.identity 𝐘d) (o + 2 + leafCount (Cat.crossRight ws s false [q]))).map Prod.fst = _
      rw [List.map_append, runTgt_crossRight1 hq hcol, (identity_fst _ _).2, leafCount_crossRight1, hYd]
      simp only [List.append_assoc, List.singleton_append]
    have eB : (runSrc 𝐖 𝐂₃ (o + 15)).map Prod.fst = (List.range 𝐧).map (fun j => (o + 15, j)) ++
        ((runSrc 𝐖 cj (o + 16)).map Prod.fst ++ (List.range 𝐧).map (fun j => (o + 16 + leafCount cj, j))) := by
      change (runSrc 𝐖 (.identity q) (o + 15) ++ (runSrc 𝐖 cj (o + 15 + 1) ++
        runSrc 𝐖 (.identity 𝐘d) (o + 15 + 1 + leafCount cj))).map Prod.fst = _
      rw [List.map_append, List.map_append, (identity_fst _ _).1, (identity_fst _ _).1, hYd]
    rw [eA] at ha
    rw [eB] at hb
    have hcl : ((runSrc 𝐖 cj (o + 16)).map Prod.fst).length = 1 := by rw [List.length_map, hcjin]
    by_cases hk : k < 𝐧
    · rw [List.getElem?_append_left (by simp; omega), dtRange_get, if_pos hk] at ha
      rw [List.getElem?_append_left (by simp; omega), dtRange_get, if_pos hk] at hb
      cases ha; cases hb
      obtain ⟨a1, u1, h1, hl1⟩ := hst _ hua (by simp) (Or.inl (by simp))
      obtain ⟨a2, u2, h2, hl2⟩ := hst _ hub (by simp) (Or.inl (by simp))
      have e1 : detCrossStrand 𝐧 o (leafCount cj) (o + 12, k) = some (false, k) := by
        simp only [detCrossStrand, crossRightStrand]
        split_ifs <;> first | rfl | (exfalso; omega) | (simp; omega)
      have e2 : detCrossStrand 𝐧 o (leafCount cj) (o + 15, k) = some (true, k) := by
        simp only [detCrossStrand]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [e1, Option.some.injEq, Prod.mk.injEq] at h1
      rw [e2, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      rw [hl1, hl2, hnv2, Nat.add_zero,
        movesPerm_srcMoves_tensor T code act inProgram outP X 𝐖 _ _ _ _ _ _ (by simp [inLen]; omega)]
      simp only [srcMoves, movesPerm, one_mul, if_false, Bool.false_eq_true]
      exact hband2 k hk
    · by_cases hk2 : k = 𝐧
      · subst hk2
        rw [List.getElem?_append_right (by simp)] at ha
        simp at ha
        subst ha
        exact absurd hua (hnoU _ (by simp) (Or.inl (by simp)) (by
          simp only [detCrossStrand, crossRightStrand]
          split_ifs <;> first | rfl | (exfalso; omega)))
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
          dtRange_get] at ha
        simp only [List.length_map, List.length_range, List.length_singleton] at ha
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by rw [hcl]; simp at hk ⊢; omega),
          dtRange_get] at hb
        simp only [List.length_map, List.length_range, hcl] at hb
        split_ifs at ha hb with h1 h2 <;> try (cases ha) <;> try (cases hb)
        · rw [hsame _ _ hua hub (by simp) (Or.inl (by simp)) (by simp; omega) (Or.inr (by simp)) (by
            simp only [detCrossStrand]
            split_ifs <;> first | rfl | (exfalso; omega) | (congr 2; omega))]
          rw [srcMoves_tensor_right _ _ _ _ _ (by simp [inLen]; omega),
            srcMoves_tensor_right _ _ _ _ _ (by rw [hcjin']; simp [inLen]; omega)]
          simp only [srcMoves, movesPerm]
          exact WireMove.refl _
  have T23 : 𝐓 (.comp 𝐂₂ 𝐂₃) (o + 2) vb l := TSideSim.comp T2 (by rw [hnv2, Nat.add_zero]; exact T3) hb23
  have hb1 : ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt 𝐖 𝐂₁ o).map Prod.fst)[k]? = some a →
      ((runSrc 𝐖 (.comp 𝐂₂ 𝐂₃) (o + leafCount 𝐂₁)).map Prod.fst)[k]? = some b → U a → U b →
      𝐰 (lm a) (lm b) (movesPerm (srcMoves T code act inProgram outP X 𝐖 l (.comp 𝐂₂ 𝐂₃) (vb + nVars 𝐂₁) yT k)) := by
    intro k a b ha hb hua hub
    have eA : (runTgt 𝐖 𝐂₁ o).map Prod.fst = [(o, 0)] ++ ((List.range 𝐧).map (fun j => (o + 1, j)) ++
        ((List.range 𝐧).map (fun j => (o + 1, j))).reverse) := by
      simp [runTgt, lettersAt, colourPort_length hcol, leafCount, Function.comp_def, List.map_reverse]
    have eB : (runSrc 𝐖 (.comp 𝐂₂ 𝐂₃) (o + leafCount 𝐂₁)).map Prod.fst = [(o + 3, 0)] ++
        ((List.range 𝐧).map (fun j => (o + 4, j)) ++ (List.range 𝐧).map (fun j => (o + 14, j))) := by
      change (runSrc 𝐖 (Cat.crossRight ws s false [q]) (o + 2) ++
        runSrc 𝐖 (.identity 𝐘d) (o + 2 + leafCount (Cat.crossRight ws s false [q]))).map Prod.fst = _
      rw [List.map_append, runSrc_crossRight1 hq hcol, (identity_fst _ _).1, leafCount_crossRight1, hYd]
      rfl
    rw [eA] at ha
    rw [eB] at hb
    have hmv : movesPerm (srcMoves T code act inProgram outP X 𝐖 l (.comp 𝐂₂ 𝐂₃) (vb + nVars 𝐂₁) yT k) = 1 := by
      simp only [srcMoves]
      exact movesPerm_srcMoves_occFree T code act inProgram outP X 𝐖 hact 𝐂₂ rfl _ _ _ _
    rw [hmv]
    rcases k with _ | k
    · simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact absurd hua (hnoU _ (by simp) (Or.inl (by simp)) (by
        simp only [detCrossStrand]
        split_ifs <;> first | rfl | (exfalso; omega)))
    · simp only [List.singleton_append, List.getElem?_cons_succ] at ha hb
      rw [List.getElem?_append, dtRange_get, dtRange_get_rev] at ha
      rw [List.getElem?_append, dtRange_get, dtRange_get] at hb
      simp only [List.length_map, List.length_range] at ha hb
      split_ifs at ha hb <;> (try cases ha) <;> (try cases hb)
      all_goals (try (exfalso; omega))
      all_goals
        rw [hsame _ _ hua hub (by simp) (Or.inl (by simp <;> omega)) (by simp) (Or.inl (by simp <;> omega)) ?_]
      all_goals first
        | exact WireMove.refl _
        | (simp only [detCrossStrand, crossRightStrand]
           split_ifs <;> first | rfl | (exfalso; omega) | (simp <;> omega))
  have TE : 𝐓 (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) o vb l := TSideSim.comp T1 (by rw [hnv1, Nat.add_zero]; exact T23) hb1
  refine NodeSimS.ofTSide TE ?_ ?_ ?_
  · intro j x hx hux
    have e : runSrc 𝐖 (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) o = [((o, 0), false)] := by
      simp [runSrc, lettersAt, colourPort_length hcol]
    rw [e] at hx
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact absurd hux (hnoU _ (by simp) (Or.inl (by simp)) (by
        simp only [detCrossStrand]
        split_ifs <;> first | rfl | (exfalso; omega)))
    · simp at hx
  · intro k x hx hux
    have e : runTgt 𝐖 (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)) o = runTgt 𝐖 (CExpr.identity (S := P.R.signature) q) (o + 15) ++
        (runTgt 𝐖 cj (o + 16) ++ runTgt 𝐖 (CExpr.identity (S := P.R.signature) 𝐘d) (o + 16 + leafCount cj)) := by
      change runTgt 𝐖 𝐂₃ (o + leafCount 𝐂₁ + leafCount 𝐂₂) = _
      rw [hlc2]
      rfl
    rw [e] at hx
    have hl1 : (runTgt 𝐖 (CExpr.identity (S := P.R.signature) q) (o + 15)).length = 𝐧 := by simp [runTgt, lettersAt]
    by_cases hk : k < 𝐧
    · rw [List.getElem?_append_left (by rw [hl1]; exact hk)] at hx
      simp only [runTgt, lettersAt, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        Option.some.injEq] at hx
      subst hx
      obtain ⟨a, u, h, hl⟩ := hst _ hux (by simp) (Or.inl (by simp))
      have e2 : detCrossStrand 𝐧 o (leafCount cj) (o + 15, k) = some (true, k) := by
        simp only [detCrossStrand]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [e2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨leftP k, by rw [← List.getElem?_map, htgtL k hk], by rw [hl]; exact WireMove.refl _⟩
    · rw [List.getElem?_append_right (by rw [hl1]; omega), hl1] at hx
      by_cases hk2 : k - 𝐧 < (runTgt 𝐖 cj (o + 16)).length
      · rw [List.getElem?_append_left hk2] at hx
        obtain ⟨z, hz, hw⟩ := hJ.tgt (k - 𝐧) x hx hux
        refine ⟨z, ?_, hw⟩
        have := htgtM (k - 𝐧) z hz
        rw [show 𝐧 + (k - 𝐧) = k by omega] at this
        rw [← List.getElem?_map, this]
      · rw [List.getElem?_append_right (by omega)] at hx
        simp only [runTgt, lettersAt, List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        obtain ⟨hvl, hvv⟩ := List.getElem?_eq_some_iff.mp hv
        simp only [List.length_range, hYd] at hvl
        simp only [List.getElem_range] at hvv
        subst hvv
        obtain ⟨a, u, h, hl⟩ := hst _ hux (by simp <;> omega) (Or.inr (by simp <;> omega))
        have e3 : detCrossStrand 𝐧 o (leafCount cj) (o + 16 + leafCount cj, k - 𝐧 - (runTgt 𝐖 cj (o + 16)).length) =
            some (false, 𝐧 - 1 - (k - 𝐧 - (runTgt 𝐖 cj (o + 16)).length)) := by
          simp only [detCrossStrand]
          split_ifs <;> first | rfl | (exfalso; omega)
        rw [e3, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hr := htgtR (k - 𝐧 - (runTgt 𝐖 cj (o + 16)).length) hvl
        rw [show 𝐧 + (runTgt 𝐖 cj (o + 16)).length + (k - 𝐧 - (runTgt 𝐖 cj (o + 16)).length) = k by omega] at hr
        refine ⟨_, by rw [← List.getElem?_map, hr], ?_⟩
        rw [hl]
        simp only [Bool.false_eq_true, ite_false]
        exact hright _ (by omega)
  · -- the top label: the layers before the arm carry no local tensor
    have hnvE : (CExpr.varKinds (S := P.R.signature) (.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃))).length = nVars cj := by
      simp [CExpr.varKinds, nVars]
    rw [hnvE, htopD, ← hJ.top]
    rw [topCL_comp_free_left code act inProgram outP hact _ _ rfl, topCL_comp_free_left code act inProgram outP hact _ _ rfl,
      topCL_tensor_free_left code act inProgram outP hone hact _ _ rfl hio,
      topCL_tensor_free_right code act inProgram outP hact _ _ rfl]
    simp [nVars, CExpr.varKinds, List.take_take]

end SymPlGH.Paper.Section14Record

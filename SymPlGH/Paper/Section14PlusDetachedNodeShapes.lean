module

public import SymPlGH.Paper.Section14PlusDetachedNodeInv
public import SymPlGH.Paper.Section14PlusDetachedEqLam
public import SymPlGH.Paper.Section14PlusDetachedEqLevel
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRoot
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLRoot

/-!
# The three local tensors of a detached tree (Section 14.10, Lemma 14.47)

The inclusion of the wire, the equality tensor of one leg and the equality tensor of two legs of a detached tree are
local tensors with their legs (`wrapOcc`): their leaves, the letters at their ends, the bands (no move) and the
permutations of their outputs (colour letters, permutation `1`) (`Record.detNode_tensors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

theorem detWrapOcc_eq {i j : ℕ} {k : Option (Fin P.R.signature.coupons)} {u v : Word} {e : CExpr P.R.signature}
    (he : Cat.occAt r.program (rleg) i j k u v = some e) :
    ∃ k', e = Cat.wrapOcc r.program (rleg i j) k' u v := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at he
  obtain ⟨k', -, rfl⟩ := he
  exact ⟨k', rfl⟩

theorem detWrapOcc_facts (hact : ∀ t, act t 1 = 1) {i j : ℕ} (k : Fin P.R.signature.coupons) (u v : Word) :
    leafCount (Cat.wrapOcc r.program (rleg i j) k u v) = u.length + v.length + 3 ∧
    BandsOne T code act 𝐈 𝐎 P.X 𝐖 (Cat.wrapOcc r.program (rleg i j) k u v) ∧
    (∀ ρ vb y jj, movesPerm (srcMoves T code act 𝐈 𝐎 P.X 𝐖 ρ (Cat.wrapOcc r.program (rleg i j) k u v) vb y jj) = 1) := by
  have hf : ∀ off w, OccFree (Cat.readsAt r.program (rleg i j) off w) = true :=
    fun off w => occFree_readsAt Cat r.program (rleg i j) (fun o a => legPiece_stdLegS Cat r.program _ _ i j o a) off w
  refine ⟨?_, bandsOne_wrapOcc hact k (hf 0 u) (hf u.length v), ?_⟩
  · simp only [PlusCatalogue.wrapOcc, leafCount, leafCount_readsAt_rleg]; omega
  · intro ρ vb y jj
    simp only [PlusCatalogue.wrapOcc]
    rw [detSrcMoves_comp]
    exact movesPerm_srcMoves_occFree T code act 𝐈 𝐎 P.X 𝐖 hact _ (hf 0 u) ρ vb y jj

theorem detWrapOcc_runSrc_nil {i j : ℕ} (k : Fin P.R.signature.coupons) (v : Word) (o : ℕ) :
    runSrc 𝐖 (Cat.wrapOcc r.program (rleg i j) k [] v) o = [] := by
  simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr]

theorem detWrapOcc_runTgt_nil {i j : ℕ} (k : Fin P.R.signature.coupons) (u : Word) (o : ℕ) :
    runTgt 𝐖 (Cat.wrapOcc r.program (rleg i j) k u []) o = [] := by
  simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr]

/-- **The three local tensors of a detached tree.** -/
theorem Record.detNode_tensors (hact : ∀ t, act t 1 = 1)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {i : ℕ} {m : Letter} {jt : ℕ}
    {incl one two : CExpr P.R.signature}
    (hI : Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl)
    (hO : Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one)
    (h2 : Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two) :
    leafCount incl = (Cat.wl m).length + 5 ∧ leafCount one = 4 ∧ leafCount two = 5 ∧
    (∀ o', runSrc 𝐖 one o' = []) ∧ (∀ o', (runSrc 𝐖 two o').length = 2) ∧ (∀ o', runTgt 𝐖 two o' = []) ∧
    BandsOne T code act 𝐈 𝐎 P.X 𝐖 incl ∧ BandsOne T code act 𝐈 𝐎 P.X 𝐖 one ∧ BandsOne T code act 𝐈 𝐎 P.X 𝐖 two ∧
    (∀ ρ v y j, movesPerm (srcMoves T code act 𝐈 𝐎 P.X 𝐖 ρ incl v y j) = 1) ∧
    𝐎 incl = 1 ∧ 𝐎 one = 1 ∧ 𝐎 two = 1 := by
  have hoI := occAt_out (legLetters_stdLegS (Cat := Cat) (ws := r.program) _ _ i) (listed_colour2 _ _ _) hI
  have hoO := occAt_out (legLetters_stdLegS (Cat := Cat) (ws := r.program) _ _ i) (listed_colour _ _) hO
  have hi2 := occAt_in (legLetters_stdLegS (Cat := Cat) (ws := r.program) _ _ i) (listed_colour2 _ _ _) h2
  obtain ⟨kI, rfl⟩ := detWrapOcc_eq hI
  obtain ⟨kO, rfl⟩ := detWrapOcc_eq hO
  obtain ⟨k2, rfl⟩ := detWrapOcc_eq h2
  obtain ⟨lI, bI, sI⟩ := detWrapOcc_facts (T := T) (code := code) (act := act) hact kI (Cat.wl m)
    [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] (i := i) (j := 0)
  obtain ⟨lO, bO, -⟩ := detWrapOcc_facts (T := T) (code := code) (act := act) hact kO []
    [Cat.colourLetter (Cat.side m) false] (i := i) (j := 1)
  obtain ⟨l2, b2, -⟩ := detWrapOcc_facts (T := T) (code := code) (act := act) hact k2
    [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] (i := i) (j := jt)
  refine ⟨by rw [lI]; simp, by rw [lO]; simp, by rw [l2]; simp, fun o' => detWrapOcc_runSrc_nil _ _ o', ?_,
    fun o' => detWrapOcc_runTgt_nil _ _ o', bI, bO, b2, sI, ?_, ?_, ?_⟩
  · intro o'
    rw [length_runSrc, ← length_inLettersC P.X, hi2]; simp
  · exact outPC_colW hσc (by
      rw [hoI]; exact (colW_letters (Cat := Cat) _ (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> exact ⟨_, _, rfl⟩)))
  · exact outPC_colW hσc (by
      rw [hoO]; exact (colW_letters (Cat := Cat) _ (by intro a ha; simp at ha; subst ha; exact ⟨_, _, rfl⟩)))
  · have : outLettersC P.X 𝐖 (Cat.wrapOcc r.program (rleg i jt) k2
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] []) = [] := by
      rw [occAt_out (legLetters_stdLegS (Cat := Cat) (ws := r.program) _ _ i) (by intro a ha; simp at ha) h2]; rfl
    show wordPerm T.σ _ = 1
    rw [this]; rfl

variable (Cat K r) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter) (ext : ExtLetterEs)
  (T code act) (U : ℕ × ℕ → Prop) (yT yD : List (Fin d)) (Δr : Disc Letter (Section14Composite.Piece P))

local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (plusKinds Cat r.program))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term (plusKinds Cat r.program))
local notation "𝐭𝐜" => topCL code act 𝐈 𝐎

/-- **The facts of a detached tree beyond its three local tensors** (`Record.DetNodeFacts` without the shapes and
output permutations of `incl`, `one` and `two`, which hold always, `Record.detNode_tensors`). -/
def Record.DetNodeFactsR (i o : ℕ) : Prop :=
  ∀ (t : RTree) (w : ℕ) (m : Letter) (l : List Item) (incl one tm two : CExpr P.R.signature) (jt : ℕ),
    r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] → t.items = some l →
    Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl →
    Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one →
    Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) →
    Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two →
    (∀ q ∈ (Cat.ports r.program (dualItems l)).reverse, q.1 < Cat.n1 r.program) ∧
    𝐎 tm = 𝐎 (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) ∧
    (∀ (o' k : ℕ) (a : (ℕ × ℕ) × Bool), (runTgt 𝐖 tm o')[k]? = some a →
      ∃ dI, detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 o' (Record.gapPlan Cat K r) [] a.1 = some dI) ∧
    ¬ U (o + leafCount incl, 0) ∧ ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm, 0) ∧
    ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm + 1, 0) ∧
    (∀ x ∈ (runTgt 𝐖 one (o + leafCount incl + 1)).map Prod.fst, ¬ U x) ∧
    (∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), crossLeftIdx Cat r.program (Cat.side m) false
          (Cat.ports r.program (dualItems l)).reverse (o + leafCount incl + 1 + leafCount one + leafCount tm + 2) x =
          some g ∧ (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a) ∧
    (∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two +
        leafCount (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), identsLetter (portLens 𝐖 (Cat.ports r.program (dualItems l)))
          (x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
            leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
            leafCount two)) x.2 = some g ∧ (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a) ∧
    (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program (dualItems l)))
        (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
          leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
          leafCount two))[k]? = some x → U x.1 →
      ∃ a : (ℕ × ℕ) × Bool, (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[k]? = some a ∧ U a.1) ∧
    (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        (yT.drop vbT).take (nVars incl) = (yD.drop vbD).take (nVars incl) ∧
        (yT.drop (vbT + nVars incl)).take (nVars one) = (yD.drop (vbD + nVars incl)).take (nVars one) ∧
        (yT.drop (vbT + nVars incl + nVars one)).take (nVars tm) =
          (yD.drop (vbD + nVars incl + nVars one + nVars two)).take (nVars tm) ∧
        (∀ ρ, 𝐭𝐜 two ((yT.drop (vbT + nVars incl + nVars one + nVars tm)).take (nVars two)) ρ = 1) ∧
        (∀ ρ, 𝐭𝐜 two ((yD.drop (vbD + nVars incl + nVars one)).take (nVars two)) ρ = 1))

variable {Cat K r leg cands ext T code act U yT yD Δr}

theorem Record.detNodeFacts_of_R (hact : ∀ t, act t 1 = 1)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {i o : ℕ}
    (h : Record.DetNodeFactsR (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) (ext := ext) (T := T)
      (code := code) (act := act) (U := U) (yT := yT) (yD := yD) (Δr := Δr) i o) :
    Record.DetNodeFacts Cat K r leg cands ext T code act U yT yD Δr i o := by
  intro t w m l incl one tm two jt he hsrc hl hI hO htm h2
  obtain ⟨lI, lO, l2, sO, s2, t2, bI, bO, b2, mI, oI, oO, o2⟩ := Record.detNode_tensors hact hσc hI hO h2
  obtain ⟨hps, hoTm, htot, hR⟩ := h t w m l incl one tm two jt he hsrc hl hI hO htm h2
  exact ⟨hps, lI, lO, l2, sO, s2, t2, bI, bO, b2, mI, oI, oO, o2, hoTm, htot, hR⟩

local notation "𝐋𝐯" => leavesFrom (Record.plusD Cat K r) 0

theorem detColAt_identity (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {o' : ℕ} {s c : Bool}
    (he : (o', CExpr.identity (Cat.colourPort r.program s c)) ∈ 𝐋𝐯) : ¬ U (o', 0) := by
  intro hu
  have h := hU _ hu
  rw [colAt_of_leaf (leavesFrom_nodup _ 0) he 0] at h
  have hw : portWordAt 𝐖 (Cat.colourPort r.program s c) = [Cat.colourLetter s c] :=
    portWordAt_leafAddrD (Cat.colourLetter_mem s c)
  simp [leafLetterF, hw, colF_colourLetter] at h

/-- **The letters of a detached tree on its identities of the colour and at the output of `one` are not followed.** -/
theorem Record.detNode_colour (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {i o : ℕ}
    (hw : WrapNodeAt Cat K r i o) {s : Bool} {Y : List (ℕ × Bool)} {incl one tm two : CExpr P.R.signature}
    (hx : Record.xAt Cat K r i = detachedE Cat r.program s Y incl one tm two)
    (hO : Cat.occAt r.program (rleg) i 1 (Cat.eqOne s) [] [Cat.colourLetter s false] = some one) :
    ¬ U (o + leafCount incl, 0) ∧ ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm, 0) ∧
    ¬ U (o + leafCount incl + 1 + leafCount one + leafCount tm + 1, 0) ∧
    (∀ x ∈ (runTgt 𝐖 one (o + leafCount incl + 1)).map Prod.fst, ¬ U x) := by
  obtain ⟨c, hc, hsits⟩ := hw
  have hxc : Record.xAt Cat K r i = c := by simp [Record.xAt, hc]
  have hL : ∀ e ∈ leavesFrom (detachedE Cat r.program s Y incl one tm two) o, e ∈ 𝐋𝐯 := by
    rw [← hx, hxc]; exact hsits.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine detColAt_identity (s := s) (c := true) hU (hL _ ?_)
    unfold detachedE
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · refine detColAt_identity (s := s) (c := false) hU (hL _ ?_)
    unfold detachedE
    have h := List.mem_append_right (leavesFrom incl o) (List.mem_append_left (leavesFrom (CExpr.comp
      (.tensor (.identity (Cat.colourPort r.program s true)) (Cat.crossLeft r.program s false Y))
      (.tensor two (Cat.idPorts r.program Y))) (o + leafCount incl + leafCount (CExpr.tensor
        (.identity (Cat.colourPort r.program s true)) (.tensor (.comp one tm)
          (.identity (Cat.colourPort r.program s false)))))) (List.mem_append_right
        (leavesFrom (.identity (Cat.colourPort r.program s true)) (o + leafCount incl))
        (List.mem_append_right (leavesFrom (.comp one tm) (o + leafCount incl + 1))
          (List.mem_singleton_self (o + leafCount incl + 1 + leafCount (CExpr.comp one tm),
            CExpr.identity (S := P.R.signature) (Cat.colourPort r.program s false))))))
    convert h using 2
    all_goals (first | rfl | (simp only [leafCount]; omega))
  · refine detColAt_identity (s := s) (c := true) hU (hL _ ?_)
    unfold detachedE
    simp only [leavesFrom]
    refine List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inl ?_)))))))
    simp only [List.mem_singleton, Prod.mk.injEq, and_true, leafCount]
    omega
  · obtain ⟨k, rfl⟩ := detWrapOcc_eq hO
    intro x hx' hu
    have hleaf := (leavesFrom_leaf (isLeaf_stdLegSD (Cat := Cat) (r := r) (Record.fwdOut Cat K r)
      (Record.runStarts Cat K r) i 1 0 (Cat.colourLetter s false)) (o + leafCount incl + 1 + 2)).1
    have hmem : (o + leafCount incl + 1 + 2, rleg i 1 0 (Cat.colourLetter s false)) ∈ 𝐋𝐯 := by
      apply hL
      unfold detachedE
      simp only [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, leavesFrom]
      refine List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_)))))))))))))))
      simp only [List.length_nil]
      rw [(leavesFrom_leaf (isLeaf_stdLegSD (Cat := Cat) (r := r) (Record.fwdOut Cat K r)
        (Record.runStarts Cat K r) i 1 0 (Cat.colourLetter s false)) _).1]
      simp only [List.mem_singleton, Prod.mk.injEq, and_true, leafCount]
      try omega
    have hxr : x ∈ leafRunLetters 𝐖 (rleg i 1 0 (Cat.colourLetter s false)) (o + leafCount incl + 1 + 2) := by
      simp only [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, runTgt, List.map_append] at hx'
      simp only [leafRunLetters, List.map_append, List.mem_append]
      right
      simpa [runTgt, lettersAt, portWordAt, Cat.word_emptyAddr, leafCount, (leavesFrom_leaf (isLeaf_stdLegSD
        (Cat := Cat) (r := r) (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 1 0 (Cat.colourLetter s false)) 0).2,
        Nat.add_assoc] using hx'
    have := colAt_colourLeg hmem hxr
    rw [hU x hu] at this
    cases this

variable (Cat K r leg cands ext T code act U yT yD Δr) in
/-- **The facts of a detached tree beyond its three local tensors and its colour letters** (`Record.DetNodeFactsR`
without the letters on the identities of the colour and at the output of `one`, `Record.detNode_colour`). -/
def Record.DetNodeFactsR2 (i o : ℕ) : Prop :=
  ∀ (t : RTree) (w : ℕ) (m : Letter) (l : List Item) (incl one tm two : CExpr P.R.signature) (jt : ℕ),
    r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] → t.items = some l →
    Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl →
    Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one →
    Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) →
    Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two →
    (∀ q ∈ (Cat.ports r.program (dualItems l)).reverse, q.1 < Cat.n1 r.program) ∧
    𝐎 tm = 𝐎 (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) ∧
    (∀ (o' k : ℕ) (a : (ℕ × ℕ) × Bool), (runTgt 𝐖 tm o')[k]? = some a →
      ∃ dI, detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 o' (Record.gapPlan Cat K r) [] a.1 = some dI) ∧
    (∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), crossLeftIdx Cat r.program (Cat.side m) false
          (Cat.ports r.program (dualItems l)).reverse (o + leafCount incl + 1 + leafCount one + leafCount tm + 2) x =
          some g ∧ (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a) ∧
    (∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two +
        leafCount (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) →
      ∃ (g : ℕ) (a : (ℕ × ℕ) × Bool), identsLetter (portLens 𝐖 (Cat.ports r.program (dualItems l)))
          (x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
            leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
            leafCount two)) x.2 = some g ∧ (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a) ∧
    (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program (dualItems l)))
        (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
          leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
          leafCount two))[k]? = some x → U x.1 →
      ∃ a : (ℕ × ℕ) × Bool, (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[k]? = some a ∧ U a.1) ∧
    (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        (yT.drop vbT).take (nVars incl) = (yD.drop vbD).take (nVars incl) ∧
        (yT.drop (vbT + nVars incl)).take (nVars one) = (yD.drop (vbD + nVars incl)).take (nVars one) ∧
        (yT.drop (vbT + nVars incl + nVars one)).take (nVars tm) =
          (yD.drop (vbD + nVars incl + nVars one + nVars two)).take (nVars tm) ∧
        (∀ ρ, 𝐭𝐜 two ((yT.drop (vbT + nVars incl + nVars one + nVars tm)).take (nVars two)) ρ = 1) ∧
        (∀ ρ, 𝐭𝐜 two ((yD.drop (vbD + nVars incl + nVars one)).take (nVars two)) ρ = 1))


theorem Record.detNodeFactsR_of_R2 (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {i o : ℕ}
    (hw : WrapNodeAt Cat K r i o)
    (h : Record.DetNodeFactsR2 (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) (ext := ext) (T := T)
      (code := code) (act := act) (U := U) (yT := yT) (yD := yD) (Δr := Δr) i o) :
    Record.DetNodeFactsR (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) (ext := ext) (T := T)
      (code := code) (act := act) (U := U) (yT := yT) (yD := yD) (Δr := Δr) i o := by
  intro t w m l incl one tm two jt he hsrc hl hI hO htm h2
  obtain ⟨m', l', incl', one', tm', two', jt', hsrc', hl', hI', hO', htm', h2', hx⟩ := Record.xAt_detached hw he
  rw [hsrc, List.cons.injEq] at hsrc'
  obtain ⟨rfl, -⟩ := hsrc'
  rw [hl, Option.some.injEq] at hl'
  subst hl'
  rw [hI, Option.some.injEq] at hI'
  rw [hO, Option.some.injEq] at hO'
  rw [htm, Option.some.injEq, Prod.mk.injEq] at htm'
  obtain ⟨rfl, rfl⟩ := htm'
  rw [h2, Option.some.injEq] at h2'
  subst hI' hO' h2'
  obtain ⟨c1, c2, c3, c4⟩ := Record.detNode_colour hU hw hx hO
  obtain ⟨a1, a2, a3, a4⟩ := h t w m l incl one tm two jt he hsrc hl hI hO htm h2
  exact ⟨a1, a2, a3, c1, c2, c3, c4, a4⟩

end SymPlGH.Paper.Section14Record

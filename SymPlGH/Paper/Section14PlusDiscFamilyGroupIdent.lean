module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeIdent
public import SymPlGH.Paper.Section14RecordPlusRunsSimZigzag
public import SymPlGH.Paper.Section14DiscStageA

/-! # Simulation of grouped identities by single-letter identities

Each port contributes one leaf to the original identity string, even when
that port is empty. Its local letter number is shifted by the total lengths
of the ports strictly before it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws

private theorem identsLetter_next {ls : List ℕ} {j t k : ℕ} (n : ℕ)
    (h : identsLetter ls j t = some k) : identsLetter (n :: ls) (j+1) t = some (n+k) := by
  unfold identsLetter at h ⊢
  split at h
  · rename_i hv
    simp only [List.length_cons, Nat.succ_lt_succ_iff, List.getD_cons_succ, ite_eq_left hv,
      List.take_succ_cons, List.sum_cons, Nat.add_assoc]
    exact congrArg (Option.map (n + ·)) h
  · contradiction

theorem identsLetter_src : ∀ (ps : List (ℕ × Bool)) (o k : ℕ) (x : (ℕ × ℕ) × Bool),
    (runSrc 𝐖 (Cat.idPorts ws ps) o)[k]? = some x →
    o ≤ x.1.1 ∧ identsLetter (portLens 𝐖 ps) (x.1.1 - o) x.1.2 = some k
  | [], o, k, x, hx => by
    simp [PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws] at hx
  | p :: ps, o, k, x, hx => by
    by_cases hk : k < (portWordAt 𝐖 p).length
    · rw [runSrc_idPorts_head Cat ws p ps o hk, Option.some.injEq] at hx
      subst x
      simp [identsLetter, portLens, hk]
    · cases ps with
      | nil =>
        have hk' := (List.getElem?_eq_some_iff.mp hx).1
        exact absurd (by simpa [PlusCatalogue.idPorts, runSrc, lettersAt] using hk') hk
      | cons q ps =>
        change (runSrc 𝐖 (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) o)[k]? = some x at hx
        rw [runSrc, runSrc, show leafCount (CExpr.identity (S := P.R.signature) p) = 1 from rfl,
          List.getElem?_append_right (by simpa [lettersAt] using not_lt.mp hk),
          length_lettersAt] at hx
        obtain ⟨ho, hi⟩ := identsLetter_src (q :: ps) (o+1) _ x hx
        refine ⟨by omega, ?_⟩
        rw [show x.1.1 - o = x.1.1 - (o+1) + 1 by omega]
        simpa only [portLens, List.map_cons, Nat.add_sub_of_le (not_lt.mp hk)] using
          identsLetter_next (portWordAt 𝐖 p).length hi

theorem identsLetter_tgt (ps : List (ℕ × Bool)) (o k : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runTgt 𝐖 (Cat.idPorts ws ps) o)[k]? = some x) :
    o ≤ x.1.1 ∧ identsLetter (portLens 𝐖 ps) (x.1.1 - o) x.1.2 = some k := by
  rw [← runSrc_idPortsR] at hx
  exact identsLetter_src Cat ws ps o k x hx

theorem wireIdents_length (ps : List (ℕ × Bool)) (o : ℕ) :
    (runSrc 𝐖 (Cat.idPorts ws ps) o).length = (portLens 𝐖 ps).sum := by
  rw [runSrc_idPortsR]
  exact length_runTgt_idPortsR Cat ws ps o

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)} {ps qs : List (ℕ × Bool)}
  {oT oD vbT vbD iT : ℕ} {lT lD : H}

/-- The source and target of the identity string use the same offset. -/
theorem NodeSim.wireIdents (hact : ∀ t, act t 1 = 1)
    (ht : PosAt cT (Cat.idPorts ws ps) oT iT vbT)
    (hlen : (portLens 𝐖 ps).sum = qs.length)
    (hone : ∀ q ∈ qs, (portWordAt 𝐖 q).length = 1)
    (hm : ∀ (x : ℕ × ℕ) (i : ℕ), oT ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - oT) x.2 = some i → U x → lm x = (oD+i,0)) :
    NodeSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD (Cat.idPorts ws ps)
      (Cat.idPorts ws qs) oT oD vbT vbD lT lD where
  src j x hx hu := by
    obtain ⟨ho,hi⟩ := identsLetter_src Cat ws ps oT j x hx
    have hj := (List.getElem?_eq_some_iff.mp hx).1
    rw [wireIdents_length, hlen] at hj
    refine ⟨(oD+j,0), ?_, WireMove.of_eq (hm x.1 j ho hi hu).symm, ?_⟩
    · rw [wireIdent_src Cat ws qs hone oD j hj]
      rfl
    · rw [movesPerm_srcMoves_occFree T code act inProgram outP X 𝐖 hact _ (occFree_idPorts Cat ws ps),
        movesPerm_srcMoves_occFree T code act inProgram outP X 𝐖 hact _ (occFree_idPorts Cat ws qs)]
  tgt j x hx hu := by
    rw [← runSrc_idPortsR] at hx
    obtain ⟨ho,hi⟩ := identsLetter_src Cat ws ps oT j x hx
    have hj := (List.getElem?_eq_some_iff.mp hx).1
    rw [wireIdents_length, hlen] at hj
    refine ⟨(oD+j,0), ?_, WireMove.of_eq (hm x.1 j ho hi hu)⟩
    rw [← runSrc_idPortsR, wireIdent_src Cat ws qs hone oD j hj]
    rfl
  top := by
    rw [topCL_occFree code act inProgram outP hact _ (occFree_idPorts Cat ws ps),
      topCL_occFree code act inProgram outP hact _ (occFree_idPorts Cat ws qs)]
  bands i A B k a b hi := by simp [idPorts_compPairs_nil] at hi
  leaves st x z hs hnb hlo hhi _ _ := by
    refine (noLeafStepAt ht ?_ hs hnb hlo hhi).elim
    intro e he
    obtain ⟨q,hq⟩ := leavesFrom_idPorts_ident ws ps oT e he
    simp [hq]


end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRoot
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLeaves

/-! # Simulation of a word identity by its one-letter identities

The identity at the empty port has no boundary letters. For a nonempty string,
position `j` on both boundaries is letter zero of the leaf numbered `o + j`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws

theorem wireIdent_src : ∀ (ps : List (ℕ × Bool)),
    (∀ q ∈ ps, (portWordAt 𝐖 q).length = 1) → ∀ (o j : ℕ), j < ps.length →
    (runSrc 𝐖 (Cat.idPorts ws ps) o)[j]? = some ((o + j, 0), false)
  | [], _, _, _, h => absurd h (by simp)
  | [p], hp, o, j, hj => by
    have hj' : j = 0 := by simpa using hj
    subst j
    simp [PlusCatalogue.idPorts, runSrc, lettersAt, hp p (by simp)]
  | p :: q :: ps, hp, o, j, hj => by
    change (runSrc 𝐖 (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) o)[j]? = _
    have hl := hp p List.mem_cons_self
    rw [runSrc, runSrc, hl]
    cases j with
    | zero => rfl
    | succ j =>
      have ih := wireIdent_src (q :: ps) (fun a ha => hp _ (List.mem_cons_of_mem _ ha))
        (o + 1) j (Nat.lt_of_succ_lt_succ hj)
      simpa only [lettersAt, List.range_one, List.map_cons, List.map_nil, List.singleton_append, leafCount,
        List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1] using ih

private theorem wireIdent_in {p : ℕ × Bool} {o j : ℕ} {x : (ℕ × ℕ) × Bool}
    (hx : (lettersAt o (portWordAt 𝐖 p).length false)[j]? = some x) :
    j < (portWordAt 𝐖 p).length ∧ x = ((o,j), false) := by
  have hj : j < (portWordAt 𝐖 p).length := by simpa [lettersAt] using (List.getElem?_eq_some_iff.mp hx).1
  rw [lettersAt, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hx
  exact ⟨hj, hx.symm⟩

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)} {p : ℕ × Bool} {ps : List (ℕ × Bool)}
  {oT oD vbT vbD i : ℕ} {lT lD : H}

/-- The two boundaries agree with the given map. Both expressions have trivial
source moves and top labels, and the original identity contains no step. -/
theorem NodeSim.wireIdent (hact : ∀ t, act t 1 = 1)
    (ht : PosAt cT (.identity p) oT i vbT)
    (hlen : ps.length = (portWordAt 𝐖 p).length)
    (hone : ∀ q ∈ ps, (portWordAt 𝐖 q).length = 1)
    (hm : ∀ j < ps.length, U (oT,j) → lm (oT,j) = (oD+j,0)) :
    NodeSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD (.identity p)
      (Cat.idPorts ws ps) oT oD vbT vbD lT lD where
  src j x hx hu := by
    obtain ⟨hj,rfl⟩ := wireIdent_in Cat ws (p := p) (o := oT) hx
    rw [← hlen] at hj
    refine ⟨(oD+j,0), ?_, WireMove.of_eq (hm j hj hu).symm, ?_⟩
    · rw [wireIdent_src Cat ws ps hone oD j hj]
      rfl
    · exact (movesPerm_srcMoves_occFree T code act inProgram outP X 𝐖 hact _
        (occFree_idPorts Cat ws ps) lD vbD yD j).symm
  tgt j x hx hu := by
    obtain ⟨hj,rfl⟩ := wireIdent_in Cat ws (p := p) (o := oT) hx
    rw [← hlen] at hj
    refine ⟨(oD+j,0), ?_, WireMove.of_eq (hm j hj hu)⟩
    rw [← runSrc_idPortsR, wireIdent_src Cat ws ps hone oD j hj]
    rfl
  top := (topCL_occFree code act inProgram outP hact _ (occFree_idPorts Cat ws ps) _ lD).symm
  bands i A B k a b hi := by simp [compPairs] at hi
  leaves st x z hs hnb hlo hhi _ _ :=
    (noLeafStepAt ht (by simp [leavesFrom]) hs hnb hlo hhi).elim


end SymPlGH.Paper.Section14Record

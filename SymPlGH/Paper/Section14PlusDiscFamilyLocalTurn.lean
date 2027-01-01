module

public import SymPlGH.Paper.Section14DiscLocalPieces
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos

/-! Turns of local pieces and the extra cups of a local tensor in its port. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record} {D : CExpr P.R.signature}
  {cu : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)]}

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 2000000

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐒" => P.R.signature
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐓" => turnLetters P.X 𝐖 cu plusTabTurns
local notation "𝐍" => nTurns P.X 𝐖 cu

/-- A turn on an expression of the expansion comes from a cup, a cap, or the colour slot of a table. -/
theorem localTurn_leaf {c : CExpr 𝐒} {tb o m : ℕ} {x : ℕ × ℕ}
    (hx : (x, m) ∈ 𝐓 c tb o) :
    ∃ e ∈ leavesFrom c o, TurnLetterOf (P := P) 𝐖 e.2 e.1 x := by
  obtain ⟨o', e, _, he, -, hc⟩ := turnLetters_leaf P.X 𝐖 cu plusTabTurns c tb o x m hx
  refine ⟨(o', e), he, ?_⟩
  rcases hc with ⟨q, j, rfl, hj, hy, -⟩ | ⟨q, j, rfl, hj, hy, -⟩ | ⟨l, s, t, p, rfl, hp, hy, -⟩
  · refine .inl ⟨q, rfl, ?_⟩
    rw [hy, List.getD_eq_getElem _ _ hj]
    exact List.mem_map_of_mem (List.getElem_mem hj)
  · refine .inr (.inl ⟨q, rfl, ?_⟩)
    rw [hy, List.getD_eq_getElem _ _ hj]
    exact List.mem_map_of_mem (List.getElem_mem hj)
  · have hp' : p = (0, 0) := by simpa [plusTabTurns] using hp
    subst p
    exact .inr (.inr ⟨l, s, t, rfl, hy⟩)

/-- The starts and colour crossings of a local piece follow from its shape. -/
theorem LocalShape.startBlocks {ws : WordProgram} {a : Piece P} (ha : LocalShape Cat ws a) :
    StartBlocks Cat ws a.expr := by
  cases ha with
  | block lg k u v h => exact .block _ _ _ _ h
  | top s U lg₀ lg₁ lg₂ k₀ k₁ k₂ h₀ h₁ h₂ =>
    exact .comp (.block _ _ _ _ h₀) (.comp (.tensor (.identity _) (.tensor (.block _ _ _ _ h₁) (.identity _)))
      (.tensor (.comp (.tensor (.identity _) (.cup _)) (.tensor (.block _ _ _ _ h₂) (.identity _)))
        (.tensor (.identity _) (.identity _))))
  | readCap s k p lg kk h hp _ =>
    have hq : ∀ q ∈ [(Cat.flatAddr ws p, true)], q.1 < Cat.n1 ws := by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact flatAddr_lt_n1_of Cat ws hp
    exact .comp (.tensor (.identity _) (.comp (.tensor (.block _ _ _ _ h) (.identity _))
      (startBlocks_crossLeft Cat ws _ _ _ hq))) (.tensor (.cap _) (.identity _))
  | dupCup s lg kk h => exact .comp (.block _ _ _ _ h) (.tensor (.identity _) (.tensor (.cup _) (.identity _)))

/-- Every turn carried by the piece, at arbitrary offsets in the root, is on a colour wire. -/
theorem localShape_turnColour_at (hinj : Cat.LettersApart) (hX : ColTables Cat r.program D)
    {a : Piece P} {o tb m : ℕ} {x : ℕ × ℕ} (ha : LocalShape Cat r.program a)
    (hs : SitsAt Cat r.program D a.expr o) (hx : (x, m) ∈ 𝐓 a.expr tb o) :
    ColourTurnC Cat r.program D x := by
  obtain ⟨e, he, hy⟩ := localTurn_leaf hx
  exact localPiece_turnColour hinj hX ha hs e he x hy

/-- Every turn carried by a local piece is on a colour wire. -/
theorem localShape_turnColour (hinj : Cat.LettersApart)
    {a : Piece P} {tb m : ℕ} {x : ℕ × ℕ} (ha : LocalShape Cat r.program a)
    (hx : (x, m) ∈ 𝐓 a.expr tb 0) : ColourTurnC Cat r.program a.expr x :=
  localShape_turnColour_at hinj (startBlocks_colTablesAt Cat r.program ha.startBlocks 0)
    ha (subAt_self _) hx

private theorem cupPorts_turn_leaf {ws : WordProgram} :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ) (e : ℕ × CExpr 𝐒), e ∈ leavesFrom (Cat.cupPorts ws ps) o →
      (∃ q, e.2 = .identity q) ∨ ∃ j q, ps[j]? = some q ∧ e = (o + 2 * j, .cup q)
  | [], o, e, h => by
    simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_singleton] at h
    exact .inl ⟨_, by rw [h]⟩
  | [p], o, e, h => by
    simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_singleton] at h
    exact .inr ⟨0, p, rfl, h⟩
  | p :: q :: ps, o, e, h => by
    simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_append, leafCount, List.mem_singleton] at h
    rcases h with h | h | h | h
    · exact .inr ⟨0, p, rfl, h⟩
    · exact .inl ⟨_, by rw [h]⟩
    · rcases cupPorts_turn_leaf (q :: ps) (o + 1 + 1) e h with h | ⟨j, v, hj, he⟩
      · exact .inl h
      · exact .inr ⟨j + 1, v, hj, by rw [he, show o + 2 * (j+1) = o + 1 + 1 + 2*j by omega]⟩
    · exact .inl ⟨_, by rw [h]⟩

private theorem portPart_cup {ws : WordProgram} {t : Term Letter (Piece P)} (ht : InPort (plusKinds Cat ws) t)
    {a : Piece P} (ha : a ∈ t.parts) (hk : a.kind ≠ .local) :
    ∃ X, a = (plusKinds Cat ws).cup X := by
  induction ht with
  | ident w => simp [Term.parts] at ha
  | cup X => exact ⟨X, List.mem_singleton.mp ha⟩
  | atom b h => exact absurd ((List.mem_singleton.mp ha : a = b).symm ▸ h) hk
  | tensor _ _ ih₁ ih₂ => exact (List.mem_append.mp ha).elim ih₁ ih₂

/-- In a port the only possible non-colour turn comes from an extra cup, at a specified letter. -/
theorem inPort_turnCup (hinj : Cat.LettersApart) (hX : ColTables Cat r.program D)
    {t : Term Letter (Piece P)} (ht : InPort 𝐊 t) (hs : AtomShapes Cat r.program t)
    {o tb m : ℕ} {x : ℕ × ℕ} (hsit : SitsAt Cat r.program D (flatten Cat r.program t) o)
    (hx : (x, m) ∈ 𝐓 (flatten Cat r.program t) tb o) (hn : ¬ ColourTurnC Cat r.program D x) :
    ∃ X j a o', ((𝐊).cup X, o') ∈ atomsAt Cat r.program t o ∧ X[j]? = some a ∧
      a ∈ Cat.letters ∧ Cat.isColour a = false ∧ x = (o' + 2*j, 0) ∧
      (x.1, CExpr.cup (Cat.leafAddr r.program a, false)) ∈ leavesFrom D 0 := by
  obtain ⟨e, he, hy⟩ := localTurn_leaf hx
  have hem := hsit.2.1 _ he
  rcases leavesFrom_flatten (Cat := Cat) (wsr := r.program) t o e he with ⟨⟨a, o'⟩, ha, hleaf⟩ | ⟨q, hq⟩
  · have hm := (mem_atomsAt_iff Cat r.program t o a).mp ⟨o', ha⟩
    have hsh := ((atomShapes_iff Cat r.program t).mp hs).1 a hm
    by_cases hk : a.kind = .local
    · exact (hn (localPiece_turnColour hinj hX (hsh.1 hk).2.2.2 (atomsAt_sitsAt t o hsit _ ha) e hleaf x hy)).elim
    obtain ⟨X, rfl⟩ := portPart_cup ht hm hk
    rcases cupPorts_turn_leaf (Cat := Cat) (ws := r.program) (leafPorts Cat r.program X) o' e hleaf with
      ⟨q, hq⟩ | ⟨j, q, hj, rfl⟩
    · rw [hq] at hy
      rcases hy with ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ <;> cases h
    · rw [leafPorts, List.getElem?_map] at hj
      obtain ⟨a, hja, rfl⟩ := Option.map_eq_some_iff.mp hj
      have hal : a ∈ Cat.letters := hsh.2.2.2 a (List.mem_append_left _ (List.mem_of_getElem? hja))
      have hxx : x = (o' + 2*j, 0) := by
        rcases hy with ⟨_, -, hx⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩
        · simpa [runTgt, lettersAt, portWordAt, Cat.word_leafAddr r.program a hal] using hx
        · cases h
        · cases h
      refine ⟨X, j, a, o', ha, hja, hal, ?_, hxx, by rw [hxx]; exact hem⟩
      rw [hxx] at hn
      unfold ColourTurnC at hn
      have hc := colAt_of_mem (Cat := Cat) (ws := r.program) (leavesFrom_nodup D 0) hem 0
      simp only at hc
      rw [hc] at hn
      simpa [leafLetterF, portWordAt, Cat.word_leafAddr r.program a hal, colF, colourW_letter hinj hal] using hn
  · rw [hq] at hy
    rcases hy with ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ <;> cases h


end SymPlGH.Paper.Section14Composite

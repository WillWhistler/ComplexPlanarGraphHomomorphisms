module

public import SymPlGH.Paper.Section14PlusLegFront
public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTree

/-!
# The chain of a position read off the tokens of a symbolic disc (proof of Lemma 14.36)

Walking the steps of a position on the tokens of a symbolic disc (`legStep`, `legWalk`) collects its chain of index maps
as data (`LegRawD`): the strings and front lengths by which the constructions (C1) and (C2) shift, and for every pairing
its string `L` and the level of its position. At every disc of the pruned family of a disc spelled by the symbolic
disc, the data are those of its chain (`LegRawRel`, `wWalk_chainOf`). The walk reads only tokens, whose strings are
nodes of the program, never the spelled fronts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData}

/-- **An index map as read off the tokens**: `(0, w, 0)` a shift by the symbolic string `w`, `(1, [], f)` a shift by
the number `f`, `(2, L, c)` a pairing with its string `L` at the level `c`. -/
abbrev LegRawD := ℕ × List SItem × ℕ

/-- The state of the walk: the tokens from the current node on, the level, the steps still inside the current
construction, and the index maps read. -/
abbrev LegWState (P : PlusData) := List (DTok P) × ℕ × ℕ × List LegRawD

/-- The default token. -/
abbrev legDtok : DTok P := (0, [], none, [], 0)

/-- From a construction (C1) without a local tensor in its port to its construction: no step. -/
def legNorm (ts : List (DTok P)) : List (DTok P) :=
  if ((ts.head?.getD legDtok).1 = 0) then ts.drop 1 else ts

/-- **One step of a position on the tokens.** -/
def legStep (st : LegWState P) (s : Step) : LegWState P :=
  if st.2.2.1 ≠ 0 then (st.1, st.2.1 + 1, st.2.2.1 - 1, st.2.2.2) else
  let t := st.1.head?.getD legDtok
  if t.1 = 1 then (legNorm (takeDTrees (st.1.drop 1)).2, st.2.1 + 1, 0, st.2.2.2)
  else if t.1 = 7 then
    (if s = Step.tens_l then (legNorm (st.1.drop 1), st.2.1 + 1, 0, st.2.2.2)
    else (legNorm (takeDTrees (st.1.drop 1)).2, st.2.1 + 1, 0,
      st.2.2.2 ++ [(1, [], ((st.1.drop 1).head?.getD legDtok).2.2.2.2)]))
  else if t.1 = 8 then (legNorm (st.1.drop 1), st.2.1 + 1, 0, st.2.2.2 ++ [(0, t.2.1.getD 0 [], 0)])
  else if t.1 = 2 then
    (legNorm (takeDTrees (st.1.drop 1)).2, st.2.1 + 1, 3, st.2.2.2 ++ [(0, t.2.1.getD 1 [], 0)])
  else if t.1 = 4 then (legNorm (st.1.drop 1), st.2.1 + 1, 0, st.2.2.2 ++ [(2, t.2.1.getD 1 [], st.2.1)])
  else if t.1 = 5 then (legNorm (st.1.drop 1), st.2.1 + 1, 1, st.2.2.2)
  else ([], st.2.1 + 1, 0, st.2.2.2)

/-- The walk of a position from a state. -/
def legWalk (p : List Step) (st : LegWState P) : LegWState P := p.foldl legStep st

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The data of an index map for an index map**, at a disc at the position `Pf`: the shift by the spelled string,
the shift by the number, the pairing with its spelled string `L` at the level of its position, a prefix of `Pf`. -/
def LegRawRel (Pf : List Step) (r : LegRawD) : LegDesc Letter (Piece P) → Prop
  | .inl a => (r.1 = 0 ∧ (spellW Cat ws r.2.1).length = a) ∨ (r.1 = 1 ∧ r.2.2 = a)
  | .inr (k, q, _) => r.1 = 2 ∧ (spellW Cat ws r.2.1).length = k ∧ r.2.2 = q.length ∧ q <+: Pf

theorem legWalk_append (p q : List Step) (st : LegWState P) : legWalk (p ++ q) st = legWalk q (legWalk p st) := by
  simp [legWalk, List.foldl_append]

theorem legNorm_cons (t : DTok P) (ts : List (DTok P)) (h : t.1 ≠ 0) : legNorm (t :: ts) = t :: ts := by
  simp [legNorm, h]

theorem legNorm_body (b : SBody P) (R : List (DTok P)) : legNorm (Body.stoks Cat ws b ++ R) = Body.stoks Cat ws b ++ R := by
  cases b <;> simp [legNorm, Body.stoks]

theorem legNorm_local_none (p : List SItem) (b : SBody P) (R : List (DTok P)) :
    legNorm (Disc.stoks Cat ws (.local p none b) ++ R) = Body.stoks Cat ws b ++ R := by
  simp [legNorm, Disc.stoks]

theorem legTake_disc_snd (d : SDisc P) (R : List (DTok P)) :
    (takeDTrees (Disc.stoks Cat ws d ++ R)).2 = R := by
  rw [takeDTrees_disc]

theorem legTake_term_snd (t : STerm P) (R : List (DTok P)) :
    (takeDTrees (Term.stoks t ++ R)).2 = R := by
  rw [takeDTrees_term]

theorem legRawRel_mono {Pf Pf' : List Step} (h : Pf <+: Pf') : ∀ (r : LegRawD) (d : LegDesc Letter (Piece P)),
    LegRawRel Cat ws Pf r d → LegRawRel Cat ws Pf' r d
  | _, .inl _, h' => h'
  | _, .inr _, h' => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.trans h⟩

theorem legDtok_front (sd : SDisc P) :
    ((Disc.stoks Cat ws sd).head?.getD legDtok).2.2.2.2 = sFrontLen Cat ws sd := by
  rcases sd with ⟨_, _ | _, _⟩ | _ | _ | _ | _ <;> simp [Disc.stoks, sFrontLen]

theorem legDtok_front_app (sd : SDisc P) (R : List (DTok P)) :
    ((Disc.stoks Cat ws sd ++ R).head?.getD legDtok).2.2.2.2 = sFrontLen Cat ws sd := by
  rcases sd with ⟨_, _ | _, _⟩ | _ | _ | _ | _ <;> simp [Disc.stoks, sFrontLen]

theorem legStep_pend (ts : List (DTok P)) (c k : ℕ) (pds : List LegRawD) (s : Step) :
    legStep (ts, c, k + 1, pds) s = (ts, c + 1, k, pds) := by
  simp [legStep]

theorem legWalk_head (ts : List (DTok P)) (pos : List Step) (ds₀ : List (LegDesc Letter (Section14Composite.Piece P)))
    (pds₀ : List LegRawD) :
    ∃ rest extra pextra R', (pos, ds₀).1 = pos ++ rest ∧ (pos, ds₀).2 = ds₀ ++ extra ∧
      legWalk rest (ts, pos.length, 0, pds₀) = (R', (pos, ds₀).1.length, 0, pds₀ ++ pextra) ∧
      List.Forall₂ (LegRawRel Cat ws (pos, ds₀).1) pextra extra :=
  ⟨[], [], [], ts, by simp, by simp, by simp [legWalk], List.Forall₂.nil⟩

variable (leaf : Disc Letter (Section14Composite.Piece P) → Bool)

mutual
/-- **The walk of a position of the pruned family reads its chain**: at every disc of the pruned family of a disc
spelled by the symbolic disc, at the position `pos ++ rest` with the chain `ds₀ ++ extra`, the walk of `rest` from the
tokens of the symbolic disc reads index maps related to `extra`. -/
theorem legWalk_chainOf : ∀ (sd : SDisc P) (d : Disc Letter (Section14Composite.Piece P)), DRel Cat ws sd d →
    ∀ (pos : List Step) (ds₀ : List (LegDesc Letter (Section14Composite.Piece P))) (pds₀ : List LegRawD)
      (R : List (DTok P)) (e : List Step × List (LegDesc Letter (Section14Composite.Piece P))),
      e ∈ legChainOf List.length leaf pos ds₀ d →
      ∃ rest extra pextra R', e.1 = pos ++ rest ∧ e.2 = ds₀ ++ extra ∧
        legWalk rest (legNorm (Disc.stoks Cat ws sd ++ R), pos.length, 0, pds₀) =
          (R', e.1.length, 0, pds₀ ++ pextra) ∧ List.Forall₂ (LegRawRel Cat ws e.1) pextra extra
  | .local p none b, .local p' none b', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact legWalk_head Cat ws _ pos ds₀ pds₀
      · obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ := legBodyWalk_chainOf b b' h.2 pos ds₀ pds₀ R e he
        refine ⟨rest, extra, pextra, R', h1, h2, ?_, h4⟩
        rw [legNorm_local_none]
        exact h3
  | .local p (some l) b, .local p' (some l') b', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact legWalk_head Cat ws _ pos ds₀ pds₀
      · obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
          legBodyWalk_chainOf b b' h.2.2 (pos ++ [Step.compR]) ds₀ pds₀ R e he
        refine ⟨Step.compR :: rest, extra, pextra, R', by simp [h1], h2, ?_, h4⟩
        rw [show Step.compR :: rest = [Step.compR] ++ rest from rfl, legWalk_append]
        have hs : legWalk [Step.compR] (legNorm (Disc.stoks Cat ws (.local p (some l) b) ++ R), pos.length, 0, pds₀) =
            (Body.stoks Cat ws b ++ R, (pos ++ [Step.compR]).length, 0, pds₀) := by
          simp only [legWalk, List.foldl_cons, List.foldl_nil, Disc.stoks, List.cons_append]
          rw [legNorm_cons _ _ (by simp)]
          simp [legStep, List.append_assoc, legTake_term_snd, legNorm_body]
        rw [hs]
        exact h3
  | .wrap p X chi d, .wrap p' X' chi' d', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact legWalk_head Cat ws _ pos ds₀ pds₀
      · obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
          legWalk_chainOf d d' h.2.2.2 (pos ++ wrapSteps) (ds₀ ++ [.inl X'.length]) (pds₀ ++ [(0, X, 0)]) R e he
        refine ⟨wrapSteps ++ rest, .inl X'.length :: extra, (0, X, 0) :: pextra, R', by simp [h1], by simp [h2],
          ?_, List.Forall₂.cons (Or.inl ⟨rfl, by rw [h.2.1]⟩) h4⟩
        rw [legWalk_append]
        have hs : legWalk wrapSteps (legNorm (Disc.stoks Cat ws (.wrap p X chi d) ++ R), pos.length, 0, pds₀) =
            (legNorm (Disc.stoks Cat ws d ++ R), (pos ++ wrapSteps).length, 0, pds₀ ++ [(0, X, 0)]) := by
          simp only [legWalk, wrapSteps, List.foldl_cons, List.foldl_nil, Disc.stoks, List.cons_append]
          rw [legNorm_cons _ _ (by simp)]
          simp [legStep, List.append_assoc, legTake_term_snd, wrapSteps]
        rw [hs]
        simpa [List.append_assoc] using h3
  | .bend X, .bend X', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legChainOf, List.mem_singleton] at he
      subst he
      exact legWalk_head Cat ws _ pos ds₀ pds₀
  | .pairing d L Y Rr a, .pairing d' L' Y' Rr' a', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact legWalk_head Cat ws _ pos ds₀ pds₀
      · have he' : e ∈ legChainOf List.length leaf (pos ++ [Step.compL])
            (ds₀ ++ [.inr (L'.length, pos, .pairing d' L' Y' Rr' a')]) d' := by
          split_ifs at he
          · exact List.mem_of_mem_tail he
          · exact he
        obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
          legWalk_chainOf d d' h.1 (pos ++ [Step.compL]) _ (pds₀ ++ [(2, L, pos.length)]) R e he'
        refine ⟨Step.compL :: rest, .inr (L'.length, pos, .pairing d' L' Y' Rr' a') :: extra,
          (2, L, pos.length) :: pextra, R', by simp [h1], by simp [h2],
          ?_, List.Forall₂.cons (show LegRawRel Cat ws e.1 _ _ from ⟨rfl, by rw [h.2.1], rfl, ⟨Step.compL :: rest, by simp [h1]⟩⟩) h4⟩
        rw [show Step.compL :: rest = [Step.compL] ++ rest from rfl, legWalk_append]
        have hs : legWalk [Step.compL] (legNorm (Disc.stoks Cat ws (.pairing d L Y Rr a) ++ R), pos.length, 0, pds₀) =
            (legNorm (Disc.stoks Cat ws d ++ R), (pos ++ [Step.compL]).length, 0, pds₀ ++ [(2, L, pos.length)]) := by
          simp only [legWalk, List.foldl_cons, List.foldl_nil, Disc.stoks, List.cons_append]
          rw [legNorm_cons _ _ (by simp)]
          simp [legStep]
        rw [hs]
        simpa [List.append_assoc] using h3
  | .bendFront p d X, .bendFront p' d' X', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact legWalk_head Cat ws _ pos ds₀ pds₀
      · obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
          legWalk_chainOf d d' h.2.1 (pos ++ bendFrontSteps) ds₀ pds₀ R e he
        refine ⟨bendFrontSteps ++ rest, extra, pextra, R', by simp [h1], h2, ?_, h4⟩
        rw [legWalk_append]
        have hs : legWalk bendFrontSteps (legNorm (Disc.stoks Cat ws (.bendFront p d X) ++ R), pos.length, 0, pds₀) =
            (legNorm (Disc.stoks Cat ws d ++ R), (pos ++ bendFrontSteps).length, 0, pds₀) := by
          simp only [legWalk, bendFrontSteps, List.foldl_cons, List.foldl_nil, Disc.stoks, List.cons_append]
          rw [legNorm_cons _ _ (by simp)]
          simp [legStep, bendFrontSteps]
        rw [hs]
        exact h3
  | .local _ none _, .local _ (some _) _, h, _, _, _, _, _, _ => h.elim
  | .local _ (some _) _, .local _ none _, h, _, _, _, _, _, _ => h.elim
  | .local _ o _, .wrap _ _ _ _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .local _ o _, .bend _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .local _ o _, .pairing _ _ _ _ _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .local _ o _, .bendFront _ _ _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .wrap _ _ _ _, .local _ o _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .wrap _ _ _ _, .bend _, h, _, _, _, _, _, _ => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h, _, _, _, _, _, _ => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h, _, _, _, _, _, _ => h.elim
  | .bend _, .local _ o _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .bend _, .wrap _ _ _ _, h, _, _, _, _, _, _ => h.elim
  | .bend _, .pairing _ _ _ _ _, h, _, _, _, _, _, _ => h.elim
  | .bend _, .bendFront _ _ _, h, _, _, _, _, _, _ => h.elim
  | .pairing _ _ _ _ _, .local _ o _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h, _, _, _, _, _, _ => h.elim
  | .pairing _ _ _ _ _, .bend _, h, _, _, _, _, _, _ => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h, _, _, _, _, _, _ => h.elim
  | .bendFront _ _ _, .local _ o _, h, _, _, _, _, _, _ => by cases o <;> exact h.elim
  | .bendFront _ _ _, .wrap _ _ _ _, h, _, _, _, _, _, _ => h.elim
  | .bendFront _ _ _, .bend _, h, _, _, _, _, _, _ => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h, _, _, _, _, _, _ => h.elim

theorem legBodyWalk_chainOf : ∀ (sb : SBody P) (b : Body Letter (Section14Composite.Piece P)),
    BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) sb b →
    ∀ (pos : List Step) (ds₀ : List (LegDesc Letter (Section14Composite.Piece P))) (pds₀ : List LegRawD)
      (R : List (DTok P)) (e : List Step × List (LegDesc Letter (Section14Composite.Piece P))),
      e ∈ legBodyChainOf List.length leaf pos ds₀ b →
      ∃ rest extra pextra R', e.1 = pos ++ rest ∧ e.2 = ds₀ ++ extra ∧
        legWalk rest (Body.stoks Cat ws sb ++ R, pos.length, 0, pds₀) =
          (R', e.1.length, 0, pds₀ ++ pextra) ∧ List.Forall₂ (LegRawRel Cat ws e.1) pextra extra
  | .nil, .nil, _, _, _, _, _, e, he => by simp [legBodyChainOf] at he
  | .disc d r, .disc d' r', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legBodyChainOf, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
          legWalk_chainOf d d' h.1 (pos ++ [Step.tens_l]) ds₀ pds₀ (Body.stoks Cat ws r ++ R) e he
        refine ⟨Step.tens_l :: rest, extra, pextra, R', by simp [h1], h2, ?_, h4⟩
        rw [show Step.tens_l :: rest = [Step.tens_l] ++ rest from rfl, legWalk_append]
        have hs : legWalk [Step.tens_l] (Body.stoks Cat ws (.disc d r) ++ R, pos.length, 0, pds₀) =
            (legNorm (Disc.stoks Cat ws d ++ (Body.stoks Cat ws r ++ R)), (pos ++ [Step.tens_l]).length, 0, pds₀) := by
          simp [legWalk, legStep, Body.stoks, List.append_assoc]
        rw [hs]
        exact h3
      · obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
          legBodyWalk_chainOf r r' h.2 (pos ++ [Step.tens_r]) (ds₀ ++ [.inl (dFrontLen List.length d')])
            (pds₀ ++ [(1, [], sFrontLen Cat ws d)]) R e he
        refine ⟨Step.tens_r :: rest, .inl (dFrontLen List.length d') :: extra,
          (1, [], sFrontLen Cat ws d) :: pextra, R', by simp [h1], by simp [h2], ?_, List.Forall₂.cons ?_ h4⟩
        · rw [show Step.tens_r :: rest = [Step.tens_r] ++ rest from rfl, legWalk_append]
          have hs : legWalk [Step.tens_r] (Body.stoks Cat ws (.disc d r) ++ R, pos.length, 0, pds₀) =
              (Body.stoks Cat ws r ++ R, (pos ++ [Step.tens_r]).length, 0, pds₀ ++ [(1, [], sFrontLen Cat ws d)]) := by
            simp only [legWalk, List.foldl_cons, List.foldl_nil, Body.stoks, List.cons_append, legStep, List.head?_cons,
              Option.getD_some]
            simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc, legTake_disc_snd, legNorm_body,
              legDtok_front_app]
            simp
          rw [hs]
          simpa [List.append_assoc] using h3
        · refine Or.inr ⟨rfl, ?_⟩
          show sFrontLen Cat ws d = _
          rw [sFrontLen_rel d d' h.1, dFrontLen_length]
  | .leg w r, .leg w' r', h, pos, ds₀, pds₀, R, e, he => by
      simp only [legBodyChainOf] at he
      obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
        legBodyWalk_chainOf r r' h.2 (pos ++ [Step.tens_r]) (ds₀ ++ [.inl w'.length]) (pds₀ ++ [(0, w, 0)]) R e he
      refine ⟨Step.tens_r :: rest, .inl w'.length :: extra, (0, w, 0) :: pextra, R', by simp [h1], by simp [h2], ?_,
        List.Forall₂.cons (Or.inl ⟨rfl, by rw [h.1]⟩) h4⟩
      rw [show Step.tens_r :: rest = [Step.tens_r] ++ rest from rfl, legWalk_append]
      have hs : legWalk [Step.tens_r] (Body.stoks Cat ws (.leg w r) ++ R, pos.length, 0, pds₀) =
          (Body.stoks Cat ws r ++ R, (pos ++ [Step.tens_r]).length, 0, pds₀ ++ [(0, w, 0)]) := by
        simp [legWalk, legStep, Body.stoks, legNorm_body]
      rw [hs]
      simpa [List.append_assoc] using h3
  | .nil, .disc _ _, h, _, _, _, _, _, _ => h.elim
  | .nil, .leg _ _, h, _, _, _, _, _, _ => h.elim
  | .disc _ _, .nil, h, _, _, _, _, _, _ => h.elim
  | .disc _ _, .leg _ _, h, _, _, _, _, _, _ => h.elim
  | .leg _ _, .nil, h, _, _, _, _, _, _ => h.elim
  | .leg _ _, .disc _ _, h, _, _, _, _, _, _ => h.elim
end

end SymPlGH.Paper.Section14Record

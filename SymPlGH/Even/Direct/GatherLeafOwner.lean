module

public import SymPlGH.Even.Direct.GatherLeafRuns
public import SymPlGH.Even.Direct.GatherBigonExit

/-!
# The leaf-labelled replay through the ungluing and exit of the vacuum of a gathered owner

See Theorem 14.10 and Lemmas 14.11 and 14.23. A run of the gather with labelled words prescribed on
the names of its later steps carries
the leaf-labelled replay through a run of the steps of the clearing, the prescribed words being empty on the names of
those steps (`LeafRun.ofSteps`). The vacuum of a gathered owner is unglued onto the born wire of the slot `0` of its
step, which reads its own letter node, and moved out through the last strip of the stem of `Q`, the exit continuing the
born wire onto the second wire of the exit (`ReplayTable.FoldedExtraction.leafRun_exitOwner`); the word prescribed on
the born wire is its leaf-labelled word, and nothing is prescribed on the second wire of the exit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **A run of steps with nothing prescribed carries prescribed words on the names of the later
steps** (Section 14): the
events of the steps name ribbons before the later steps, and the drawings have no ribbon named at the later steps. -/
theorem LeafRun.ofSteps {oldLetters : List ℕ} {b k₁ k₂ : ℕ} {Bl : ℕ → LabelledWord} {m m' : Macro}
    {E : List WiringEvent} (h : LeafRun oldLetters (SweepFrom b k₁) (SweepFrom b k₂) (fun _ => []) m m' E)
    (hk : k₁ ≤ k₂) (names : NamesBefore b k₂ E) (slots : SlotsBelow b k₁ m) (slots' : SlotsBelow b k₂ m')
    (born : ∀ k j, k₁ ≤ k → k < k₂ → Bl (sweepName b k j) = []) :
    LeafRun oldLetters (SweepFrom b k₁) (SweepFrom b k₂) Bl m m' E := by
  intro L rep fresh
  classical
  let P : ℕ → Prop := fun x => ∃ k j, k₂ ≤ k ∧ x = sweepName b k j
  have offP : ∀ x, (x < b ∨ ∃ k j, k < k₂ ∧ x = sweepName b k j) → ¬ P x := by
    rintro x hx ⟨k, j, hk', rfl⟩
    exact ne_sweepName_of_before (hx.imp_right fun ⟨k', j', a, e'⟩ => ⟨k', j', by omega, e'⟩) j rfl
  let L' : ℕ → LabelledWord := fun x => if P x then [] else L x
  have rep' : LeafReplaysOn oldLetters m L' := by
    intro e he hold
    have hP := offP e ((slots e he).imp_right fun ⟨k, j, a, e'⟩ => ⟨k, j, by omega, e'⟩)
    simp only [L', hP, ↓reduceIte]
    exact rep e he hold
  have fresh' : ∀ x, SweepFrom b k₁ x → L' x = [] := by
    rintro x ⟨k, j, hk₁, rfl⟩
    by_cases hP : P (sweepName b k j)
    · simp only [L', hP, ↓reduceIte]
    · simp only [L', hP, ↓reduceIte]
      have lt : k < k₂ := by
        by_contra hge
        exact hP ⟨k, j, by omega, rfl⟩
      rw [fresh _ ⟨k, j, hk₁, rfl⟩]
      exact born k j hk₁ lt
  obtain ⟨r', -⟩ := h L' rep' fresh'
  have in_names : ∀ e ∈ recordNames E, ¬ P e := by
    intro e he
    obtain ⟨ev, hev, hm⟩ := List.mem_flatMap.mp he
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hm
    exact offP _ (names ev hev iv hiv)
  have agree : ∀ x, ¬ P x → replayRecord L E x = replayRecord L' E x :=
    replayRecord_agree P E (fun x hx => by simp only [L', hx, ↓reduceIte]) in_names
  refine ⟨fun e he hold => ?_, fun x hx => ?_⟩
  · have hP := offP e (slots' e he)
    rw [agree e hP]
    exact r' e he hold
  · obtain ⟨k, j, hk, rfl⟩ := hx
    rw [replayRecord_off _ L E fun hm => in_names _ hm ⟨k, j, hk, rfl⟩]
    exact fresh _ ⟨k, j, by omega, rfl⟩

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction}

/-- **The ungluing and exit of the vacuum of a gathered owner carry the leaf-labelled replay**
(Section 14): the owner `v`, its last factor the vacuum `ω` on its current, unglued onto the born wire of the
slot `0` of the step `kk`, whose prescribed word is the letter of its letter node, and the vacuum moved out through the
last strip of the stem of `Q`, nothing being prescribed on the second wire of the exit. -/
theorem leafRun_exitOwner {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc) {d : ℕ}
    (bg : M.WhiteBigonAt d) (pre : List StripLink) (y₁ y₂ : ℕ)
    (hstem : D.stem (M.bigonQ d) = pre ++ [(y₁,y₂,legName (M.name (M.bigonQ d)),false)])
    (v : MacroVertex) (rest : List MacroVertex) (hold : D.old.Perm (v :: rest)) {vb J : Expr} {ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (gv : T.GatherNode D.m v)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m))) (yWord : D.m.1.word y = [(X.vacLetter ω,true)])
    (hf : ∀ p ∈ v.2, M.SameFace (M.pair (M.bigonQ d)) (D.rf p.1) ∧ M.SameFace (D.rf p.1) (M.pair (M.bigonQ d)))
    (bornR : (B (sweepName b kk 0)).map Prod.fst = [(X.vacLetter ω,true)])
    (Bl : ℕ → LabelledWord) (bornL : Bl (sweepName b kk 0) = unglueLeaf D.m y)
    (unbornL : Bl (sweepName b (kk + 1) 1) = []) :
    LeafRun T.oldLetters (SweepFrom b kk) (SweepFrom b (kk + 2)) Bl D.m
      (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0) (M.pair (M.bigonQ d)))
        (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0) (sweepName b (kk + 1) 1)).m
      (exitEvents (sweepName b kk 0) 1 (sweepName b (kk + 1) 1)) := by
  set Q := M.bigonQ d with hQ
  set r := sweepName b kk 0 with hr
  set D₂ := unglueD D v rest vb J (X.currentCup ω) ω x y r (M.pair Q) with hD₂
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := G.written
  have col := W.coloured
  obtain ⟨⟨-, qB, -, -⟩, ⟨-, qS, -, -⟩, -, -⟩ := bg.byShore col W.shored
  have hω : ω ∈ T.vacua false := (gv.2.2.1 _ hv).vacua_last
  have hκ : ∀ u t, Valid T.alphabet.dim (WordNode.dualWord (D.m.1.word y)) u → Valid T.alphabet.dim (D.m.1.word y) t →
      T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord (D.m.1.word y) ++ D.m.1.word y) (u ++ t) [] =
        if t = u.reverse then 1 else 0 := by
    rw [yWord]; exact X.cup_entries hω
  have hone : (D.m.1.word y).length = 1 := by rw [yWord]; rfl
  have fresh : r ∉ D.m.2.1.map Prod.fst := G.slots.fresh 0
  have fWhite : M.count ≠ 0 → M.pair Q ∈ M.darts ∧ M.black (M.pair Q) = false := fun _ =>
    ⟨List.mem_range.mpr (col.pair_white qB).1, (col.pair_white qB).2⟩
  have hn : D.m.2.2.Perm (v :: ((M.corners T.L D.hostIn ++ M.copies T.L D.legs ++
      ([] : List (List ℕ)).map (copyNode T.L) ++ T.stemPhysical M D.root D.stem D.fringe) ++ rest)) :=
    (W.nodes.trans ((List.Perm.refl _).append hold)).trans List.perm_middle
  have rWord : macroWord D₂.m r = D.m.1.word y :=
    (unglueWriteLast_spec T.alphabet D.m W.wf hn hv hx hb hsrc htgt fresh hκ hone).2.2.2.2.1
  have oldY : ∀ a ∈ D.m.1.word y, a.1 ∈ T.oldLetters := by
    rw [yWord]
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact X.letterOld false ω hω
  -- the ungluing
  have run₁ := leafRun_unglueD T D (NamesOK.of_wellFormed W.wf) v rest vb J (X.currentCup ω) ω x y b kk 0 (M.pair Q)
    fresh Bl bornL
  have G₂ := G.unglue v rest hold hv gv hx hb hsrc htgt yWord (M.pair Q) hf fWhite 0 bornR
  -- the exit
  have W₂ : WrittenData T M D₂.m D₂.hostIn D₂.legs (T.stemPhysical M D₂.root D₂.stem D₂.fringe) D₂.old D₂.root
      D₂.stem D₂.fringe := G₂.written
  have vac : ((.inl ω,[(r,false)]) : MacroVertex) ∈ D₂.old := by
    show _ ∈ rest ++ [_, _]
    simp
  have hstem₂ : D₂.stem Q = pre ++ [(y₁,y₂,legName (M.name Q),false)] := hstem
  obtain ⟨-, wℓ, -, -, rIn⟩ := T.exitVac_layout M D₂.m D₂.hostIn D₂.legs _ D₂.old D₂.root D₂.stem D₂.fringe W₂ qB
    pre y₁ y₂ hstem₂ vac
  have oldR : ∀ a ∈ macroWord D₂.m r, a.1 ∈ T.oldLetters := by rw [rWord]; exact oldY
  have new : ∀ e ∈ [sweepName b (kk + 1) 0, sweepName b (kk + 1) 1], e ∉ D₂.m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact G₂.slots.fresh 0
    · exact G₂.slots.fresh 1
  have run₂ := T.leafRun_exitD M D₂ Q pre y₁ y₂ ω r wℓ rIn oldR b (kk + 1) new Bl unbornL
  have len : (macroWord D₂.m r).length = 1 := by rw [rWord, yWord]; rfl
  rw [len] at run₂
  exact (run₁.trans run₂).congrE (List.nil_append _)

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct

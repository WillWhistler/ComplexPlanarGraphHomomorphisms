module

public import SymPlGH.Even.Direct.GatherBigonBundle
public import SymPlGH.Even.Direct.GatherExitPlanar

/-!
# The exit of the vacuum of a gathered owner through the stem of `Q`

Theorem 14.10 and Lemma 14.23. The two mates of the deleted
corners of a white bigon lie on its white face (`LiveMap.WhiteBigonAt.pair_sameFace`). An owner of the gathered interior
whose last factor is a vacuum `ω` of the bank `false` is unglued onto a born wire on the face of the mate of `Q`, and
the vacuum leaves through the last strip of the stem of `Q`, of the shore `true` (`GatherFacts.exitOwner`): the steps
carry the facts of the gather, the event of the exit continuing the born wire onto the second wire of the exit, the
owner with its factor unglued is natural for the passage of `A_L`, and the nodes natural before stay so. When the owner
reads the first side of the last link of `Q` last, the exit keeps the drawing plane (`exitLocal_planar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The mates of the deleted corners of a white bigon lie on its white face** (Theorem 14.10). -/
theorem LiveMap.WhiteBigonAt.pair_sameFace {M : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d) :
    M.SameFace (M.pair (M.bigonQ d)) (M.pair (M.bigonP d)) ∧
      M.SameFace (M.pair (M.bigonP d)) (M.pair (M.bigonQ d)) := by
  have elt : M.face d < M.count := col.face_lt d b.lt
  have one : M.SameFace d (M.face d) := ⟨1, rfl⟩
  have two : M.SameFace (M.face d) d := ⟨1, b.two⟩
  unfold LiveMap.bigonP LiveMap.bigonQ
  cases M.shore (M.pair d)
  · simp only [Bool.false_eq_true, ↓reduceIte, col.pairPair d b.lt, col.pairPair _ elt]
    exact ⟨two, one⟩
  · simp only [↓reduceIte, col.pairPair d b.lt, col.pairPair _ elt]
    exact ⟨one, two⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **An exit next to the owner keeps the drawing plane** (Theorem 14.10 and Lemma 14.23): the owner
reads the first side of the
last link of the stem and then the wire of the vacuum, last. -/
theorem exitLocal_planar (M : LiveMap) (D : ClearData) (hW : D.Written T M) {i : ℕ} (hi : i ∈ M.blackDarts)
    (pre : List StripLink) (y₁ y₂ : ℕ) (hstem : D.stem i = pre ++ [(y₁,y₂,legName (M.name i),false)]) {ω r : ℕ}
    (vac : (.inl ω,[(r,false)]) ∈ D.old) {owner : MacroVertex} (hown : owner ∈ D.old)
    (ne : owner ≠ (.inl ω,[(r,false)])) (Zn : List ℕ) (hnames : owner.2.map Prod.fst = Zn ++ [y₁, r]) (x r'' : ℕ)
    (new : ∀ e ∈ [x,r''], e ∉ D.m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    D.m.toMap.IsPlanar → (T.exitD M D i pre y₁ y₂ ω r x r'').m.toMap.IsPlanar := by
  intro planar
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨hn, -⟩ := T.exitVac_layout M D.m D.hostIn D.legs _ D.old D.root D.stem D.fringe W hi pre y₁ y₂ hstem vac
  have inX : owner ∈ M.corners T.L D.hostIn ++ M.copies T.L D.legs ++ (linkNodes (T.strip (M.shore i)) (D.root i) pre ++
      ((D.fringe i).flatMap (FringeLeaf.nodes T) ++ (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap
        fun k => linkNodes (T.strip (M.shore k)) (D.root k) (D.stem k) ++ (D.fringe k).flatMap (FringeLeaf.nodes T))) ++
      D.old.erase (.inl ω,[(r,false)]) :=
    List.mem_append_right _ ((List.mem_erase_of_ne ne).mpr hown)
  exact T.exitVac_isPlanar_owner D.m W.wf planar (M.shore i) (legName (M.name i)) (linkEnd (D.root i) pre) y₁ y₂ ω r x
    r'' owner Zn hnames _ (hn.trans ((List.perm_cons_erase inX).append_left _)) new xr''

namespace FoldedExtraction

variable {T} {X : T.FoldedExtraction}

/-- **The exit of the vacuum of a gathered owner** (Section 14): the owner `v`, its last factor
the vacuum `ω` on its current, unglued onto the born wire `r` (the slot `0` of the step `kk`) on the face of the mate
of `Q`, and the vacuum moved out through the last strip of the stem of `Q`; the steps carry the facts of the gather
when the exit keeps the drawing plane, the event of the exit continuing the born wire onto the second wire of the exit,
on which no wire is born; the owner with its factor unglued is natural for the passage of `A_L`, the nodes
`Oi` beside it natural for it stay so, the other old nodes keep the words at their ports, the program is extended, the
old names keep their faces, and the old nodes are the others, the owner and the vacuum. -/
theorem GatherFacts.exitOwner {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc) {d : ℕ}
    (bg : M.WhiteBigonAt d) (pre : List StripLink) (y₁ y₂ : ℕ)
    (hstem : D.stem (M.bigonQ d) = pre ++ [(y₁,y₂,legName (M.name (M.bigonQ d)),false)])
    (v : MacroVertex) (rest : List MacroVertex) (hold : D.old.Perm (v :: rest)) {vb J : Expr} {ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (gv : T.GatherNode D.m v)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m))) (yWord : D.m.1.word y = [(X.vacLetter ω,true)])
    (typedJ : J.Typed D.m.1) (hvb : T.FactorNatural D.m.1 false vb)
    (natJ : IsNaturalMap T.alphabet.dim T.q (T.pass false) (J.src D.m.1) (J.tgt D.m.1) (J.eval T.alphabet D.m.1))
    (hf : ∀ p ∈ v.2, M.SameFace (M.pair (M.bigonQ d)) (D.rf p.1) ∧ M.SameFace (D.rf p.1) (M.pair (M.bigonQ d)))
    (bornR : (B (sweepName b kk 0)).map Prod.fst = [(X.vacLetter ω,true)])
    (unbornR'' : B (sweepName b (kk + 1) 1) = [])
    (planarExit : (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0) (M.pair (M.bigonQ d))).Written
        T M →
      SlotsBelow b (kk + 1)
        (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0) (M.pair (M.bigonQ d))).m →
      (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0) (M.pair (M.bigonQ d))).m.toMap.IsPlanar →
      (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0) (M.pair (M.bigonQ d))) (M.bigonQ d)
        pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0) (sweepName b (kk + 1) 1)).m.toMap.IsPlanar)
    (Oi : List MacroVertex) (inRest : ∀ u ∈ Oi, u ∈ rest)
    (natOi : ∀ u ∈ Oi, IsNaturalState T.alphabet.dim T.q (T.pass false) (u.2.flatMap (portWord (macroWord D.m)))
      (nodeState T.alphabet D.m.1 (macroWord D.m) u)) :
    X.GatherFacts ws M D₀ (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
      (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
      (sweepName b (kk + 1) 1)) b k₀ (kk + 2) e₀ B (E ++ exitEvents (sweepName b kk 0) 1 (sweepName b (kk + 1) 1)) sc ∧
    (∀ u ∈ Oi ++ [((.inr (unglueLast (X.currentCup ω) x (D.m.1.length + 1) vb J y D.m.1.length),
        v.2 ++ [(sweepName b kk 0,true)]) : MacroVertex)],
      IsNaturalState T.alphabet.dim T.q (T.pass false)
        (u.2.flatMap (portWord (macroWord (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
          (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
          (sweepName b (kk + 1) 1)).m)))
        (nodeState T.alphabet (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
          (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
          (sweepName b (kk + 1) 1)).m.1
          (macroWord (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
            (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
            (sweepName b (kk + 1) 1)).m) u)) ∧
    (∀ u ∈ rest, ∀ p ∈ u.2, macroWord (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
      (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
      (sweepName b (kk + 1) 1)).m p.1 = macroWord D.m p.1) ∧
    (∃ more : WordProgram, (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
      (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
      (sweepName b (kk + 1) 1)).m.1 = D.m.1 ++ more) ∧
    (∀ e ∈ D.m.2.1.map Prod.fst, (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
      (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
      (sweepName b (kk + 1) 1)).rf e = D.rf e) ∧
    (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0) (M.pair (M.bigonQ d))) (M.bigonQ d) pre
      y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0) (sweepName b (kk + 1) 1)).old =
      (rest ++ [((.inr (unglueLast (X.currentCup ω) x (D.m.1.length + 1) vb J y D.m.1.length),
        v.2 ++ [(sweepName b kk 0,true)]) : MacroVertex)]) ++
        [(.inl ω,[(sweepName b (kk + 1) 1,false)])] := by
  set Q := M.bigonQ d with hQ
  set r := sweepName b kk 0 with hr
  set D₂ := unglueD D v rest vb J (X.currentCup ω) ω x y r (M.pair Q) with hD₂
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := G.written
  have col := W.coloured
  obtain ⟨⟨-, qB, -, -⟩, ⟨-, qS, -, -⟩, -, -⟩ := bg.byShore col W.shored
  have hω : ω ∈ T.vacua false := (gv.2.2.1 _ hv).vacua_last
  have hω' : ω ∈ T.vacua (!M.shore Q) := by rw [qS]; exact hω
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
  -- the ungluing, on the run and on the run from the data
  have G₂ := G.unglue v rest hold hv gv hx hb hsrc htgt yWord (M.pair Q) hf fWhite 0 bornR
  have N₀ := GatherFacts.start (X := X) G.written G.faces G.slots G.empty G.helen G.pre B
  have N₂ := N₀.unglue v rest hold hv gv hx hb hsrc htgt yWord (M.pair Q) hf fWhite 0 bornR
  -- the exit
  have W₂ : WrittenData T M D₂.m D₂.hostIn D₂.legs (T.stemPhysical M D₂.root D₂.stem D₂.fringe) D₂.old D₂.root
      D₂.stem D₂.fringe := G₂.written
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have vac : ((.inl ω,[(r,false)]) : MacroVertex) ∈ D₂.old := by
    show _ ∈ rest ++ [_, _]
    simp
  have oldR : ∀ a ∈ macroWord D₂.m r, a.1 ∈ T.oldLetters := by rw [rWord]; exact oldY
  have basedR : PathChain T.letterPath 1 (macroWord D₂.m r) := by
    rw [rWord, yWord]; exact X.vacLetter_pathChain hω true
  have rStem : ∀ k ∈ M.blackDarts, r ∉ chainYs (D₂.stem k) := fun k hk h =>
    fresh (stem_in k hk r (List.mem_append_right _ h))
  have rLeaf : ∀ k ∈ M.blackDarts, ∀ f ∈ D₂.fringe k, r ∉ leafOld f := fun k hk f hf h =>
    fresh (leafIn k hk f hf r (leafOld_mem_ribbons f r h))
  have rFace : M.SameFace (M.pair Q) (D₂.rf r) := by
    show M.SameFace (M.pair Q) (Function.update D.rf r (M.pair Q) r)
    rw [Function.update_self]
    exact ⟨0, rfl⟩
  have len : (macroWord D₂.m r).length = 1 := by rw [rWord, yWord]; rfl
  have hstem₂ : D₂.stem Q = pre ++ [(y₁,y₂,legName (M.name Q),false)] := hstem
  have G₃ := G₂.exit qB pre y₁ y₂ hstem₂ hω' vac oldR basedR rStem rLeaf rFace unbornR''
    (planarExit G₂.written G₂.slots)
  rw [len] at G₃
  have N₃ := N₂.exit qB pre y₁ y₂ hstem₂ hω' vac oldR basedR rStem rLeaf rFace unbornR''
    (planarExit G₂.written G₂.slots)
  -- the owner with its factor unglued, natural after the ungluing and kept by the exit
  have natU := unglueLast_natural D.m W.wf hn false hv hx hb hsrc htgt fresh typedJ hvb natJ oldY hκ hone
  have M₂ := GatherFacts.start (X := X) G₂.written G₂.faces G₂.slots G₂.empty G₂.helen G₂.pre B
  have M₃ := M₂.exit qB pre y₁ y₂ hstem₂ hω' vac oldR basedR rStem rLeaf rFace unbornR''
    (planarExit G₂.written G₂.slots)
  have inD₃ : ∀ u ∈ D₂.old, u ≠ (.inl ω,[(r,false)]) → u ∈ (T.exitD M D₂ Q pre y₁ y₂ ω r
      (sweepName b (kk + 1) 0) (sweepName b (kk + 1) 1)).m.2.2 := fun u hu ne =>
    G₃.written.nodes.symm.subset (List.mem_append_right _ (List.mem_append_left _ ((List.mem_erase_of_ne ne).mpr hu)))
  have owner'In : ((.inr (unglueLast (X.currentCup ω) x (D.m.1.length + 1) vb J y D.m.1.length), v.2 ++ [(r,true)]) :
      MacroVertex) ∈ D₂.old := by
    show _ ∈ rest ++ [_, _]
    simp
  have uD : ∀ u ∈ rest, u ∈ D.m.2.2 := fun u uRest =>
    W.nodes.symm.subset (List.mem_append_right _ (hold.symm.subset (List.mem_cons_of_mem _ uRest)))
  have uNe : ∀ u ∈ rest, u ≠ (.inl ω,[(r,false)]) := by
    intro u uRest e
    have h := W.wf.ports u (uD u uRest) (r,false) (by rw [e]; simp)
    exact fresh h
  have words₃ : ∀ u ∈ rest, ∀ p ∈ u.2, macroWord (T.exitD M D₂ Q pre y₁ y₂ ω r (sweepName b (kk + 1) 0)
      (sweepName b (kk + 1) 1)).m p.1 = macroWord D.m p.1 := fun u uRest =>
    N₃.portWords W.wf G.slots (uD u uRest) (inD₃ u (List.mem_append_left _ uRest) (uNe u uRest))
  obtain ⟨more₃, hm₃, -⟩ := N₃.record.prog
  have r''Fresh : sweepName b (kk + 1) 1 ∉ D₂.m.2.1.map Prod.fst := G₂.slots.fresh 1
  have namesD₂ : ∀ e ∈ D.m.2.1.map Prod.fst, e ∈ D₂.m.2.1.map Prod.fst := fun e he =>
    ((unglueWriteLast_spec T.alphabet D.m W.wf hn hv hx hb hsrc htgt fresh hκ hone).2.2.2.2.2.1 e).mpr (Or.inl he)
  refine ⟨by simpa using G₃, fun u hu => ?_, words₃, ⟨more₃, hm₃⟩, fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    · -- a node natural before stays so
      have uRest := inRest u hu
      exact N₃.natural W.wf G.slots (uD u uRest) (inD₃ u (List.mem_append_left _ uRest) (uNe u uRest)) (natOi u hu)
    · rw [List.mem_singleton] at hu
      subst hu
      have uD₂ : ((.inr (unglueLast (X.currentCup ω) x (D.m.1.length + 1) vb J y D.m.1.length), v.2 ++ [(r,true)]) :
          MacroVertex) ∈ D₂.m.2.2 :=
        W₂.nodes.symm.subset (List.mem_append_right _ owner'In)
      exact M₃.natural W₂.wf G₂.slots uD₂ (inD₃ _ owner'In (by simp)) natU
  · -- the faces of the ribbons of the data are kept
    have er : e ≠ r := fun h => fresh (h ▸ he)
    have er'' : e ≠ sweepName b (kk + 1) 1 := fun h => r''Fresh (h ▸ namesD₂ e he)
    show (if e = sweepName b (kk + 1) 1 then M.rotBefore Q else Function.update D.rf r (M.pair Q) e) = D.rf e
    simp only [er'', ↓reduceIte]
    exact Function.update_of_ne er _ _
  · -- the old nodes: the others, the owner and the moved vacuum
    have vacNot : ((.inl ω,[(r,false)]) : MacroVertex) ∉ rest := fun h => uNe _ h rfl
    show (rest ++ [_, ((.inl ω,[(r,false)]) : MacroVertex)]).erase ((.inl ω,[(r,false)]) : MacroVertex) ++ _ = _
    rw [List.erase_append_right _ vacNot]
    simp

end FoldedExtraction

end ReplayTable

end SymPlGH.Record.Direct

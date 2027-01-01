module

public import SymPlGH.Even.Direct.GatherRuns
public import SymPlGH.Even.Direct.GatherFuseRecord
public import SymPlGH.Even.Direct.OppositeSteps

/-!
# The ungluing of a vacuum on the data of a written drawing

See Section 14. On the data of a written drawing during the
gather of a white bigon, the ungluing writer replaces an owner `J (ω_B ⊗ ω)` written by the gather by the owner
`(J ⊗ S)(ω_B ⊗ cup)`, `S` the leg through the current cup `κ` of the vacuum, reading the born wire `r` after its ports,
and the vacuum `ω` standing alone on `r` (`ReplayTable.unglueD`). The physical material and every word are kept, so the
step keeps the written drawing; the born wire lies on the face of the owner; the value is kept; the owner and the vacuum
are nodes the gather writes; the born wire is the slot of the step, its labelled word that of the current of the vacuum
(`ReplayTable.unglueD_spec`). The cup factors of the unglued owner read words of old letters
(`ReplayTable.unglueD_cupsOld`). A face assignment changed only off the ribbons of the drawing keeps the clauses of the
stems and the fringe leaves (`StemFaces.of_off`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **A face assignment changed off the ribbons of the drawing** keeps the clauses of the stems and the fringe leaves;
the clauses of the darts and of the old nodes are those of the new drawing. -/
theorem StemFaces.of_off {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    {rf : ℕ → ℕ} (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {m' : Macro} {old' : List MacroVertex} {rf' : ℕ → ℕ}
    (off : ∀ e ∈ m.2.1.map Prod.fst, rf' e = rf e)
    (darts : M.count ≠ 0 → ∀ e ∈ m'.ribbonNames, (∃ a ∈ macroWord m' e, a.1 ∈ T.oldLetters) →
      rf' e ∈ M.darts ∧ M.black (rf' e) = false)
    (olds : ∀ v ∈ old', ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (rf' p.1) (rf' p'.1)) :
    StemFaces T M m' old' stem fringe rf' := by
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  refine ⟨darts, olds, fun k hk f hf => ?_, fun k hk link hl => ?_⟩
  · obtain ⟨a, b⟩ := F.leaves k hk f hf
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    have linkIn : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := by
      intro l hl
      have h₁ : l.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      have h₂ : l.2.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      simp only [leafRibbons, List.mem_cons, List.mem_append]
      exact ⟨Or.inr (Or.inr (Or.inr h₁)), Or.inr (Or.inr (Or.inr h₂))⟩
    refine ⟨by rw [off _ (leafIn k hk f hf _ inputIn)]; exact a, fun l hl => ?_⟩
    rw [off _ (leafIn k hk f hf _ (linkIn l hl).1), off _ (leafIn k hk f hf _ (linkIn l hl).2)]
    exact b l hl
  · obtain ⟨w, wD, rw', a, b⟩ := F.stems k hk link hl
    have h₁ : link.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨link, hl, by simp⟩
    have h₂ : link.2.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨link, hl, by simp⟩
    have o₁ := off _ (stem_in k hk _ (List.mem_append_right _ h₁))
    have o₂ := off _ (stem_in k hk _ (List.mem_append_right _ h₂))
    refine ⟨w, wD, rw', ?_, ?_⟩
    · split_ifs with h
      · rw [o₂]; simpa [h] using a
      · rw [o₁]; simpa [h] using a
    · split_ifs with h
      · rw [o₁]; simpa [h] using b
      · rw [o₂]; simpa [h] using b

namespace ReplayTable

/-- The last factor of an owner in the owner form, when it is a coupon, is a vacuum of the bank `false`. -/
theorem OwnerForm.vacua_last {ws : WordProgram} {vb J : Expr} {ω x y : ℕ}
    (h : T.OwnerForm ws (.comp (.tensor vb (.coupon ω x y)) J)) : ω ∈ T.vacua false := by
  obtain ⟨vb', va', J', eR, -, ha', -⟩ := h
  simp only [Expr.comp.injEq, Expr.tensor.injEq] at eR
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eR
  rcases ha' with (⟨w, hw, -⟩ | ⟨l, hl, x', y', hxy⟩) | ⟨w, hw⟩
  · cases hw
  · simp only [Expr.coupon.injEq] at hxy
    rw [hxy.1]; exact hl
  · cases hw

/-- **The ungluing of the last factor of an owner on the data** (Section 14): the owner `v` replaced by the owner with
its last factor unglued onto the born wire `r` through the current cup `κ`, and the vacuum `ω` on `r`, the wire lying on
the face `f`. -/
def unglueD (D : ClearData) (v : MacroVertex) (rest : List MacroVertex) (vb J : Expr) (κ ω x y r f : ℕ) : ClearData :=
  { D with
    m := unglueWriteLast D.m v vb J κ ω x y r
    old := rest ++ [(.inr (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length), v.2 ++ [(r,true)]),
      (.inl ω,[(r,false)])]
    rf := Function.update D.rf r f }

/-- **The ungluing of a vacuum on the data keeps the written drawing** (Section 14): the value is
kept; the face assignment, the plane drawing, the slots and the empty word are kept, the born wire `r` being the slot
`j` of the step `kk` on the face `f` of the owner; the owner and the vacuum are nodes the gather writes and the record
clauses of a step of the gather hold, the labelled word of `r` being that of the current `y` of the vacuum; and the step
is typed when the owner is and the vacuum is typed on its current. -/
theorem unglueD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M)
    (v : MacroVertex) (rest : List MacroVertex) (hold : D.old.Perm (v :: rest)) {vb J : Expr} {κ ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (gv : T.GatherNode D.m v)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (hκold : κ ∈ T.oldLabels)
    (hκ : ∀ u t, Valid T.alphabet.dim (WordNode.dualWord (D.m.1.word y)) u → Valid T.alphabet.dim (D.m.1.word y) t →
      T.alphabet.coupon κ [] (WordNode.dualWord (D.m.1.word y) ++ D.m.1.word y) (u ++ t) [] =
        if t = u.reverse then 1 else 0)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m)))
    (y_old : ∀ a ∈ D.m.1.word y, a.1 ∈ T.oldLetters) (yBased : PathChain T.letterPath 1 (D.m.1.word y))
    (f : ℕ) (hf : ∀ p ∈ v.2, M.SameFace f (D.rf p.1) ∧ M.SameFace (D.rf p.1) f)
    (fWhite : M.count ≠ 0 → f ∈ M.darts ∧ M.black f = false)
    (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) (e₀ b kk j : ℕ) (B : ℕ → LabelledWord)
    (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length)
    (bornR : (B (sweepName b kk j)).map Prod.fst = D.m.1.word y) (hone : (D.m.1.word y).length = 1) :
    let D' := unglueD D v rest vb J κ ω x y (sweepName b kk j) f
    macroDenote T.alphabet D.m = macroDenote T.alphabet D'.m ∧
      D'.Written T M ∧ D'.Faces T M ∧ (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b (kk + 1) D'.m ∧
      D'.m.1.word e₀ = [] ∧ e₀ < D'.m.1.length ∧ (∃ more, D'.m.1 = ws ++ more) ∧ ω ∈ T.vacua false ∧
      macroWord D'.m (sweepName b kk j) = D.m.1.word y ∧
      T.GatherRecord ws e₀ b kk (kk + 1) B D D' [] ∧
      (∀ R : RouteTyping, NodeTypedAt T R D.m v →
        (R.listOne ω = false → (([] : Word), D.m.1.word y) ∈ R.types ω) →
        (R.listOne κ = false → (([] : Word), WordNode.dualWord (D.m.1.word y) ++ D.m.1.word y) ∈ R.types κ) →
        TypedStep T R D.m D'.m) := by
  intro D'
  set r := sweepName b kk j with hr
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have F : StemFaces T M D.m D.old D.stem D.fringe D.rf := hF
  set C := M.corners T.L D.hostIn ++ M.copies T.L D.legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
    T.stemPhysical M D.root D.stem D.fringe with hC
  have hn : D.m.2.2.Perm (v :: (C ++ rest)) :=
    (W.nodes.trans ((List.Perm.refl C).append hold)).trans List.perm_middle
  have vD : v ∈ D.m.2.2 := hn.symm.subset List.mem_cons_self
  have vOld : v ∈ D.old := hold.symm.subset List.mem_cons_self
  have fresh : r ∉ D.m.2.1.map Prod.fst := slots.fresh j
  obtain ⟨val, wf', nodes', prog, rWord, names', words'⟩ :=
    unglueWriteLast_spec T.alphabet D.m W.wf hn hv hx hb hsrc htgt fresh hκ hone
  have within := W.wf.recipes v vD _ hv
  have ix : x < D.m.1.length := within.1.2.1
  have iy : y < D.m.1.length := within.1.2.2
  have hcup := cupCoupon_unglue T.alphabet D.m iy ix hx hκ
  have hω : ω ∈ T.vacua false := (gv.2.2.1 _ hv).vacua_last
  -- the owner form after the ungluing
  have form₁ := ownerForm_append T D.m.1 (unglueWords D.m y) _ within (gv.2.2.1 _ hv)
  obtain ⟨vb', va', J', eR, hb', -, nat⟩ := form₁
  simp only [Expr.comp.injEq, Expr.tensor.injEq] at eR
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eR
  have formU : T.OwnerForm D'.m.1 (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length) :=
    ownerForm_unglueLast hcup hb' nat
  have prog' : D'.m.1 = D.m.1 ++ unglueWords D.m y := prog
  have keepW : ∀ e ∈ D.m.2.1.map Prod.fst, macroWord D'.m e = macroWord D.m e := words'
  have namesD : ∀ e ∈ D'.m.2.1.map Prod.fst, e ∈ D.m.2.1.map Prod.fst ∨ e = r := fun e he => (names' e).mp he
  have rWord' : macroWord D'.m r = D.m.1.word y := rWord
  have portName : ∀ p ∈ v.2, p.1 ∈ D.m.2.1.map Prod.fst := fun p hp => W.wf.ports v vD p hp
  -- the written drawing
  have W' : D'.Written T M := by
    refine W.oldStep T wf' (nodes'.trans ?_) fun e he _ => keepW e he
    show ((C ++ rest) ++ _).Perm (C ++ (rest ++ _))
    rw [List.append_assoc]
  -- the faces
  have off : ∀ e ∈ D.m.2.1.map Prod.fst, Function.update D.rf r f e = D.rf e := fun e he =>
    Function.update_of_ne (fun h => fresh (by rw [← h]; exact he)) _ _
  have F' : D'.Faces T M := by
    refine StemFaces.of_off W F off (fun hc e he hold' => ?_) fun u hu p hp p' hp' => ?_
    · show Function.update D.rf r f e ∈ M.darts ∧ M.black (Function.update D.rf r f e) = false
      rcases namesD e he with h | rfl
      · rw [off e h]
        rw [keepW e h] at hold'
        exact F.darts hc e h hold'
      · rw [Function.update_self]
        exact fWhite hc
    · show M.SameFace (Function.update D.rf r f p.1) (Function.update D.rf r f p'.1)
      rcases List.mem_append.mp hu with hu | hu
      · have uOld : u ∈ D.old := hold.symm.subset (List.mem_cons_of_mem _ hu)
        have inN : ∀ q ∈ u.2, q.1 ∈ D.m.2.1.map Prod.fst := fun q hq =>
          W.wf.ports u (W.nodes.symm.subset (List.mem_append_right _ uOld)) q hq
        rw [off _ (inN p hp), off _ (inN p' hp')]
        exact F.olds u uOld p hp p' hp'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · have side : ∀ q ∈ v.2 ++ [(r,true)], Function.update D.rf r f q.1 = D.rf q.1 ∧ q ∈ v.2 ∨
              Function.update D.rf r f q.1 = f := by
            intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact Or.inl ⟨off _ (portName q hq), hq⟩
            · rw [List.mem_singleton] at hq
              subst hq
              exact Or.inr (Function.update_self _ _ _)
          rcases side p hp with ⟨e₁, hp₁⟩ | e₁ <;> rcases side p' hp' with ⟨e₂, hp₂⟩ | e₂ <;> rw [e₁, e₂]
          · exact F.olds v vOld p hp₁ p' hp₂
          · exact (hf p hp₁).2
          · exact (hf p' hp₂).1
          · exact ⟨0, rfl⟩
        · simp only [List.mem_singleton] at hp hp'
          rw [hp, hp']
          exact ⟨0, rfl⟩
  -- the record
  have opp : OldOpposite T.oldLetters D.m → OldOpposite T.oldLetters D'.m := by
    intro opp
    have opp₁ : OldOpposite T.oldLetters (D.m.extendWords (unglueWords D.m y)) :=
      opp.extendWords (NamesOK.of_wellFormed W.wf) _
    refine opp₁.replaceRegion [v] [(.inr (unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length), v.2 ++ [(r,true)]),
      (.inl ω,[(r,false)])] [] [(r,D.m.1.length + 2)]
      (show [v].Subperm (D.m.extendWords (unglueWords D.m y)).2.2 from
        (List.sublist_append_left [v] (C ++ rest)).subperm.trans hn.symm.subperm)
      (fun q hq _ _ => ?_) (fun e he => ?_)
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact Or.inl (Or.inl hq)
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
      subst he
      left
      simp
  have record : T.GatherRecord ws e₀ b kk (kk + 1) B D D' [] := by
    refine ⟨fun e he => ?_, fun u hu => ?_, ⟨unglueWords D.m y, prog', fun n hn' => ?_⟩, opp,
      fun based e he hold' => ?_,
      wiringWellFormed_nil, fun _ hev => absurd hev List.not_mem_nil, fun _ hev => absurd hev List.not_mem_nil,
      fun L rep fresh' => ⟨fun e he hold' => ?_, fun k j' hk => fresh' k j' (by omega)⟩⟩
    · rcases namesD e he with h | rfl
      · exact Or.inl ⟨h, keepW e h⟩
      · exact Or.inr ⟨kk, j, le_rfl, by omega, rfl⟩
    · rcases List.mem_append.mp hu with hu | hu
      · exact Or.inl (hold.symm.subset (List.mem_cons_of_mem _ hu))
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · refine ⟨unglueLast_recordNode D.m v hv gv.1 within hκold r, fun ⟨l, el⟩ => (by cases el),
            fun recipe hr' => ?_, fun p hp a ha => ?_⟩
          · simp only [Sum.inr.injEq] at hr'
            subst hr'
            exact formU
          · rcases List.mem_append.mp hp with hp | hp
            · rw [keepW _ (portName p hp)] at ha
              exact gv.2.2.2 p hp a ha
            · rw [List.mem_singleton] at hp
              subst hp
              rw [rWord'] at ha
              exact y_old a ha
        · exact GatherNode.vacuum hω fun a ha => by rw [rWord'] at ha; exact y_old a ha
    · have refY : ws.length ≤ y ∨ ∀ a ∈ ws.word y, T.LetterOK a.1 := by
        by_cases hy : ws.length ≤ y
        · exact Or.inl hy
        · right
          intro a ha
          obtain ⟨more, hm⟩ := pre
          rw [← WordProgram.word_append ws more (by omega), ← hm] at ha
          exact Or.inl (y_old a ha)
      have wsLe : ws.length ≤ D.m.1.length := by
        obtain ⟨more, hm⟩ := pre
        rw [hm, List.length_append]
        omega
      simp only [unglueWords, List.mem_cons, List.not_mem_nil, or_false] at hn'
      rcases hn' with rfl | rfl | rfl
      · exact refY
      · exact ⟨Or.inl wsLe, refY⟩
      · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hone
        show T.LetterOK ((D.m.1.word y).headD (0, false)).1
        rw [hc]
        exact Or.inl (y_old c (by rw [hc]; exact List.mem_singleton_self _))
    · rcases namesD e he with h | rfl
      · rw [keepW e h] at hold' ⊢
        exact based e h hold'
      · rw [rWord']
        exact yBased
    · rcases namesD e he with h | rfl
      · rw [keepW e h] at hold' ⊢
        exact rep e h hold'
      · show (L r).map Prod.fst = macroWord D'.m r
        rw [fresh' kk j le_rfl, rWord']
        exact bornR
  refine ⟨val, W', F', fun pl => unglueWriteLast_isPlanar D.m W.wf hn vb J κ ω x y r fresh pl, fun e he => ?_, ?_, ?_,
    ?_,
    hω, rWord', record, fun R typedV vacTyped cupTyped =>
      unglueWriteLast_typed R D.m W.wf hn hv hsrc fresh typedV vacTyped (T.vacuaOld false ω hω) hx hκold cupTyped
        hone⟩
  · rcases namesD e he with h | rfl
    · exact (slots e h).imp_right fun ⟨k, j', hk, e'⟩ => ⟨k, j', by omega, e'⟩
    · exact Or.inr ⟨kk, j, by omega, rfl⟩
  · rw [prog', WordProgram.word_append _ _ helen]; exact empty
  · rw [prog']; simp; omega
  · obtain ⟨more, hm⟩ := pre
    exact ⟨more ++ unglueWords D.m y, by rw [prog', hm, List.append_assoc]⟩

/-- **The cup factors of the owner with its last factor unglued read words of old letters** after the step, when those
of the owner it splits do: the new cup reads the current of the vacuum. -/
theorem unglueD_cupsOld (D : ClearData) (v : MacroVertex) (rest : List MacroVertex) {vb J : Expr} {κ ω x y : ℕ}
    (r f : ℕ) (within : (Expr.comp (.tensor vb (.coupon ω x y)) J).Within D.m.1.length)
    (y_old : ∀ a ∈ D.m.1.word y, a.1 ∈ T.oldLetters)
    (cups : ∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (D.m.1.word w)) :
    ∀ vb' va J₀, unglueLast κ x (D.m.1.length + 1) vb J y D.m.1.length = .comp (.tensor vb' va) J₀ →
      (∀ w, vb' = .cup w → MagicBlocks.OnWord T.oldLetters ((unglueD D v rest vb J κ ω x y r f).m.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters ((unglueD D v rest vb J κ ω x y r f).m.1.word w) := by
  intro vb' va J₀ e
  simp only [unglueLast, Expr.comp.injEq, Expr.tensor.injEq] at e
  obtain ⟨⟨e₁, e₂⟩, -⟩ := e
  obtain ⟨⟨ib, -, iy⟩, -⟩ := within
  have prog : (unglueD D v rest vb J κ ω x y r f).m.1 = D.m.1 ++ unglueWords D.m y := rfl
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [← e₁] at hw
    subst hw
    rw [prog, WordProgram.word_append _ _ ib]
    exact cups w rfl
  · rw [← e₂] at hw
    cases hw
    rw [prog, WordProgram.word_append _ _ iy]
    exact y_old

end ReplayTable

end SymPlGH.Record.Direct

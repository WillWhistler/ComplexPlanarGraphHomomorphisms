module

public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyRd
public import SymPlGH.Paper.Section14PlusColourTurnKindsConverse
public import SymPlGH.Paper.Section14PlusWrapCrossDropKind
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKinds
public import SymPlGH.Paper.Section14PlusWrapPosition

/-!
# The colour turns at the crossings of a crossing wrap are the readers of colour letters (Lemma 14.36, Rule 2)

At a key of `D⁺` whose disc is a crossing wrap `.wrap p Y χ da`, the expansion `chiE` of the crossings `χ` stands in
the closed expression at the position of `χ` in the term of the key. The crossings have no variable, so every reader
slot of `chiE` is a turn coordinate of `χ` (`plus_readSlots_sub`), hence a turn coordinate of the closed expression
(`wordCoords_shift_sub`); there the indicator of the colour turns is the colour bit of the letter read
(`plusColourCoords_eq_colF`). So replacing the readers at the colour turns replaces, in `chiE`, exactly the readers of
the colour letters (`plusCross_chi_kindDrops`).

* `mem_readSlots_of_kindIdx`: a label of reader kind is a reader slot;
* `wordCoords_shift_sub`: the turn coordinates of a subexpression, shifted by its coordinate, are turn coordinates;
* `plus_readSlots_sub`: every reader slot of an expansion of `D⁺` is a turn coordinate or a variable;
* `varKinds_flatten_of_shape`: the crossings of a crossing wrap have no variable;
* `plusCross_chi_kindDrops`: **the colour turns at the crossings of a crossing wrap are its readers of colour letters**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

/-! ## Reader slots and turn coordinates, generically -/

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **A label of the kind of a reader is a reader slot.** -/
theorem mem_readSlots_of_kindIdx : ∀ {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) (a : Fin n),
    (Expr.kindIdx e).getD j 0 = a.succ → j ∈ readSlots e
  | _, _, .coupon _, j, a, h => by
      rcases j with _ | j <;> simp [Expr.kindIdx] at h <;> exact absurd h.symm (Fin.succ_ne_zero a)
  | _, _, .id _, j, a, h => by
      rcases j with _ | j <;> simp [Expr.kindIdx] at h <;> exact absurd h.symm (Fin.succ_ne_zero a)
  | _, _, .read b, j, a, h => by
      rcases j with _ | _ | j
      · simp [Expr.kindIdx] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · simp [readSlots]
      · simp [Expr.kindIdx] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
  | _, _, .comp f g, j, a, h => by
      rcases j with _ | j
      · simp [Expr.kindIdx] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (j + 1) 0 = a.succ at h
        rw [List.getD_cons_succ] at h
        by_cases hj : j < (Expr.kindIdx f).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD] at h
          have := mem_readSlots_of_kindIdx f j a h
          simp only [readSlots, List.mem_append, List.mem_map]
          exact Or.inl ⟨j, this, rfl⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj),
            ← List.getD_eq_getElem?_getD] at h
          have := mem_readSlots_of_kindIdx g _ a h
          rw [Expr.length_kindIdx] at this hj
          simp only [readSlots, List.mem_append, List.mem_map]
          exact Or.inr ⟨_, this, by omega⟩
  | _, _, .tensor f g, j, a, h => by
      rcases j with _ | j
      · simp [Expr.kindIdx] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (j + 1) 0 = a.succ at h
        rw [List.getD_cons_succ] at h
        by_cases hj : j < (Expr.kindIdx f).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD] at h
          have := mem_readSlots_of_kindIdx f j a h
          simp only [readSlots, List.mem_append, List.mem_map]
          exact Or.inl ⟨j, this, rfl⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj),
            ← List.getD_eq_getElem?_getD] at h
          have := mem_readSlots_of_kindIdx g _ a h
          rw [Expr.length_kindIdx] at this hj
          simp only [readSlots, List.mem_append, List.mem_map]
          exact Or.inr ⟨_, this, by omega⟩

/-- A cast of the source keeps the kinds of the labels. -/
theorem kindIdx_castSource' {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    Expr.kindIdx (castSource h e) = Expr.kindIdx e := by
  subst h; rfl

/-- A cast of the source keeps the number of labels. -/
theorem arity_castSource' {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    Expr.arity (castSource h e) = Expr.arity e := by
  subst h; rfl

/-- A cast of the source keeps the coordinates of the positions. -/
theorem offAt_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (p : List Step) :
    offAt (castSource h e) p = offAt e p := by
  subst h; rfl

variable (X : CompressedExpansion S) (ws : WordProgram) {wp : CExpr S → List ℕ}

/-- **The turn coordinates of a subexpression, shifted by its coordinate, are turn coordinates of the expression.** -/
theorem wordCoords_shift_sub : ∀ (p : List Step) {c g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ},
    compressedSub c p = some g → CExpr.expandVars X ws c = some (E, ps) →
      ∀ y ∈ wordCoords ws X wp g, offAt E.2.2 p + y ∈ wordCoords ws X wp c
  | [], c, g, E, ps, hp, _ => by
      simp only [compressedSub, Option.some.injEq] at hp
      subst hp
      intro y hy
      rw [offAt_nil, Nat.zero_add]
      exact hy
  | s :: p, c, g, E, ps, hp, he => by
      cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
      · obtain ⟨u, v, w, e, f, a, b, h₁, h₂, rfl, -⟩ := expandVars_comp_inv he
        intro y hy
        have := wordCoords_shift_sub p hp h₁ y hy
        dsimp only at this
        simp only [wordCoords, List.mem_append, List.mem_map, offAt]
        exact Or.inl ⟨_, this, by omega⟩
      · obtain ⟨u, v, w, e, f, a, b, h₁, h₂, rfl, -⟩ := expandVars_comp_inv he
        intro y hy
        have := wordCoords_shift_sub p hp h₂ y hy
        dsimp only at this
        simp only [wordCoords, List.mem_append, List.mem_map, offAt, arityC_eq ws h₁]
        exact Or.inr ⟨_, this, by omega⟩
      · obtain ⟨u, v, u', v', e, f, a, b, h₁, h₂, rfl, -⟩ := expandVars_tensor_inv he
        intro y hy
        have := wordCoords_shift_sub p hp h₁ y hy
        dsimp only at this
        simp only [wordCoords, List.mem_append, List.mem_map, offAt]
        exact Or.inl ⟨_, this, by omega⟩
      · obtain ⟨u, v, u', v', e, f, a, b, h₁, h₂, rfl, -⟩ := expandVars_tensor_inv he
        intro y hy
        have := wordCoords_shift_sub p hp h₂ y hy
        dsimp only at this
        simp only [wordCoords, List.mem_append, List.mem_map, offAt, arityC_eq ws h₁]
        exact Or.inr ⟨_, this, by omega⟩

/-- An expansion of an expression with no variable kind has no variable. -/
theorem vars_nil_of_varKinds {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) (hv : CExpr.varKinds c = []) : ps = [] := by
  have := CExpr.length_varKinds X ws c h
  rw [hv] at this
  exact List.eq_nil_of_length_eq_zero this.symm

end Generic

/-! ## The crossings of a crossing wrap have no variable -/

section NoVars

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem varKinds_crossDualExpr (s : Bool) (ps : List (ℕ × Bool)) :
    CExpr.varKinds (crossDualExpr Cat ws s ps) = [] := by
  simp [crossDualExpr, CExpr.varKinds]

theorem varKinds_flatten_chiTerm (s : Bool) (ps : List (ℕ × Bool)) :
    CExpr.varKinds (flatten Cat ws (chiTerm Cat ws s ps)) = [] := by
  simp [chiTerm, flatten, Section14Composite.crossPiece, crossDualPiece, CExpr.varKinds, varKinds_crossDualExpr]

theorem varKinds_flatten_sideChi (q : ℕ × Bool) : ∀ o : Option (RotSide P),
    CExpr.varKinds (flatten Cat ws (sideChi Cat ws q o)) = []
  | none => by simp [sideChi, flatten]
  | some _ => by
      simp [sideChi, flatten, Section14Composite.crossPiece, crossDualPiece, CExpr.varKinds, varKinds_crossDualExpr]

/-- **The crossings of a crossing wrap have no variable.** -/
theorem varKinds_flatten_of_shape {p : Word} {chi : Term Letter (Section14Composite.Piece P)} {Y : Word}
    (h : PlusCrossChiShape Cat ws p chi Y) : CExpr.varKinds (flatten Cat ws chi) = [] := by
  rcases h with ⟨s, q, -, rfl, -⟩ | ⟨oR, oL, q, -, rfl, -⟩
  · exact varKinds_flatten_chiTerm Cat ws s [q]
  · simp [rotChi, flatten, CExpr.varKinds, varKinds_flatten_sideChi]

end NoVars

/-! ## Reader slots of an expansion of `D⁺` -/

section PlusSlots

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (ws : WordProgram)

set_option maxHeartbeats 4000000 in
/-- **Every reader slot of an expansion of `D⁺` is a turn coordinate or a variable.** -/
theorem plus_readSlots_sub : ∀ (c : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v}
    {ps : List ℕ}, CExpr.expandVars (plusX X R ex) ws c = some (E, ps) →
      ∀ j ∈ readSlots E.2.2, j ∈ wordCoords ws (plusX X R ex) (plusWp X R ex ws) c ∨ j ∈ ps
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro j hj
      simp [readSlots] at hj
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro j hj
      exact Or.inr hj
  | .table l s t, E, ps, h => fun j hj => Or.inl (by
      change j ∈ plusWp X R ex ws (.table l s t)
      rw [plusWp_eq_readSlots X R ex ws (.table l s t) trivial h]
      exact hj)
  | .identity w, E, ps, h => fun j hj => Or.inl (by
      change j ∈ plusWp X R ex ws (.identity w)
      rw [plusWp_eq_readSlots X R ex ws (.identity w) trivial h]
      exact hj)
  | .cup w, E, ps, h => fun j hj => Or.inl (by
      change j ∈ plusWp X R ex ws (.cup w)
      rw [plusWp_eq_readSlots X R ex ws (.cup w) trivial h]
      exact hj)
  | .cap w, E, ps, h => fun j hj => Or.inl (by
      change j ∈ plusWp X R ex ws (.cap w)
      rw [plusWp_eq_readSlots X R ex ws (.cap w) trivial h]
      exact hj)
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro j hj
      right
      rwa [readSlots_readsOn] at hj
  | .comp f g, E, ps, h => by
      obtain ⟨u, v, w, e, e', pf, pg, h₁, h₂, rfl, rfl⟩ := expandVars_comp_inv h
      intro j hj
      simp only [readSlots, List.mem_append, List.mem_map] at hj
      simp only [wordCoords, List.mem_append, List.mem_map, arityC_eq ws h₁]
      rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rcases plus_readSlots_sub f h₁ i hi with h' | h'
        · exact Or.inl (Or.inl ⟨i, h', rfl⟩)
        · exact Or.inr (Or.inl ⟨i, h', rfl⟩)
      · rcases plus_readSlots_sub g h₂ i hi with h' | h'
        · exact Or.inl (Or.inr ⟨i, h', rfl⟩)
        · exact Or.inr (Or.inr ⟨i, h', rfl⟩)
  | .tensor f g, E, ps, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, h₁, h₂, rfl, rfl⟩ := expandVars_tensor_inv h
      intro j hj
      simp only [readSlots, List.mem_append, List.mem_map] at hj
      simp only [wordCoords, List.mem_append, List.mem_map, arityC_eq ws h₁]
      rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rcases plus_readSlots_sub f h₁ i hi with h' | h'
        · exact Or.inl (Or.inl ⟨i, h', rfl⟩)
        · exact Or.inr (Or.inl ⟨i, h', rfl⟩)
      · rcases plus_readSlots_sub g h₂ i hi with h' | h'
        · exact Or.inl (Or.inr ⟨i, h', rfl⟩)
        · exact Or.inr (Or.inr ⟨i, h', rfl⟩)

end PlusSlots

/-! ## The colour turns at the crossings of a key -/

section Key

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)

set_option maxHeartbeats 4000000 in
/-- **The colour turns at the crossings of a crossing wrap are its readers of colour letters** (Lemma 14.36, the colour
summands at Rule 2): at a key of a closed text of the flattened term of `Δ` whose disc is the crossing wrap
`.wrap p Y χ da` at the path of the key, with the crossings `χ` of the shape of a crossing wrap, when the expansion of
the key stands at the coordinate `o` of the closed expression with the expansion `chiE` of `χ`, the coordinates of the
colour turns agree at the readers of `chiE` with the colour bit of the letters they read. -/
theorem plusCross_chi_kindDrops {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) {k : PlusDiscKey X}
    (hsub : (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)))
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : k.1 = .wrap p Y chi da) (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi Y)
    {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up))
    (ed : Expr (𝐔).signature up vd) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) {pχ : List ℕ}
    (hχ : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ))
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)}
    {labE : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) t.E} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ ρ' : Equiv.Perm (ClassVariant D DL DR C)}
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) lab ρ t.E labE k.2.1 W o ρ') :
    KindDrops (fun i => (𝐜𝐪 r₀) (i + (4 + Expr.arity eP + Expr.arity cupE) + o))
      (colF (concreteCat X)) chiE := by
  intro j a hj
  have hjs := mem_readSlots_of_kindIdx chiE j a hj
  have hjl := lt_arity_of_kindIdx_succ chiE hj
  have hps := vars_nil_of_varKinds _ _ hχ (varKinds_flatten_of_shape _ _ hshape)
  subst hps
  have hw : j ∈ wordCoords ws (plusX X (routeTyping X) (concExtra X))
      (plusWp X (routeTyping X) (concExtra X) ws) (flatten (concreteCat X) r₀.program chi) := by
    rcases plus_readSlots_sub X (routeTyping X) (concExtra X) ws _ hχ j hjs with h | h
    · exact h
    · exact absurd h List.not_mem_nil
  subst hws hc
  have hsub' : (Δ.term (𝐊 r₀)).sub (k.2.1 ++ [Step.compR, Step.compL, Step.tens_l]) = some chi := by
    rw [sub_path hsub, hk]
    simp [Disc.term, Term.sub]
  have hcs := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsub'
  have hroot := wordCoords_shift_sub (plusX X (routeTyping X) (concExtra X)) _ _ hcs t.hE j hw
  have hoff : offAt t.E (k.2.1 ++ [Step.compR, Step.compL, Step.tens_l]) =
      o + (4 + Expr.arity eP + Expr.arity cupE) := by
    rw [(hdisc.offAt_append _).1]
    simp only [offAt, offAt_castSource, offAt_nil, Expr.arity]
    omega
  rw [hoff] at hroot
  have hlt : j + (4 + Expr.arity eP + Expr.arity cupE) <
      Expr.arity (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) := by
    simp only [Expr.arity, arity_castSource']
    omega
  have hk1 := (DiscAt.kindIdx_getD hdisc).2 _ hlt
  have hk2 : (Expr.kindIdx (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)).getD
      (j + (4 + Expr.arity eP + Expr.arity cupE)) 0 = (Expr.kindIdx chiE).getD j 0 := by
    rw [show j + (4 + Expr.arity eP + Expr.arity cupE) =
      ((j + 1) + 1) + (1 + Expr.arity (Expr.tensor eP cupE)) by simp only [Expr.arity]; omega]
    rw [kindIdx_comp_right, kindIdx_castSource', kindIdx_comp_left _ _ (by simp only [Expr.arity]; omega),
      kindIdx_tensor_left _ _ hjl]
  have hE := plusColourCoords_eq_colF (Cat := concreteCat X) (r := r₀) (plusCatalogue_lettersApart X _ _)
    (plusCatalogue_wordsListed X _ _ r₀.program) t.hE (j := j + (4 + Expr.arity eP + Expr.arity cupE) + o) (a := a)
    (by rw [show j + (4 + Expr.arity eP + Expr.arity cupE) + o = o + (4 + Expr.arity eP + Expr.arity cupE) + j by
      omega]; exact hroot)
    (hk1.trans (hk2.trans hj))
  exact hE

end Key

end SymPlGH.Paper.Section14Record

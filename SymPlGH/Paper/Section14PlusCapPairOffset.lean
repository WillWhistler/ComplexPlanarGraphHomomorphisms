module

public import SymPlGH.Paper.Section14PlusCapGroupIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosCap

/-! # Reader coordinates in a compressed pairing -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable


set_option maxHeartbeats 1200000

theorem c1Cap_pair_shift {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {X : CompressedExpansion S}
    {c f l w r : CExpr S} {p : List Step} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hp : compressedSub c p = some (.comp f (.tensor l (.tensor w r))))
    (he : CExpr.expandVars X ws c = some (E, ps)) :
    ∃ (Ew : Σ u v, OExpr S u v) (qs : List ℕ), CExpr.expandVars X ws w = some (Ew,qs) ∧ ∀ q,
      offAt E.2.2 ((p ++ [.compR,.tens_r,.tens_l]) ++ q) =
        subArity E.2.2 (p ++ [.compL]) + arityC ws X l + 3 + offAt E.2.2 p + offAt Ew.2.2 q := by
  rw [compressedSub_subArity hp he]
  induction p generalizing c E ps with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst c
    obtain ⟨u,v,w',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
    obtain ⟨u₁,v₁,u₂,v₂,e₁,e₂,a₁,b₁,h₂,hg,heq,-⟩ := expandVars_tensor_inv hf
    cases heq
    obtain ⟨u₃,v₃,u₄,v₄,e₃,e₄,a₂,b₂,hw,hr,heq,-⟩ := expandVars_tensor_inv hg
    cases heq
    refine ⟨_, _, hw, fun q => ?_⟩
    simp only [List.nil_append, List.cons_append, offAt, arityC_eq ws h₁, arityC_eq ws h₂]
    omega
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    · obtain ⟨u,v,w',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
      obtain ⟨ew,qs,hw,ho⟩ := ih hp h₁
      refine ⟨ew,qs,hw,fun q => ?_⟩
      simp only [List.cons_append, offAt, ho]; omega
    · obtain ⟨u,v,w',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
      obtain ⟨ew,qs,hw,ho⟩ := ih hp hf
      refine ⟨ew,qs,hw,fun q => ?_⟩
      simp only [List.cons_append, offAt, ho]; omega
    · obtain ⟨u,v,u',v',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_tensor_inv he
      obtain ⟨ew,qs,hw,ho⟩ := ih hp h₁
      refine ⟨ew,qs,hw,fun q => ?_⟩
      simp only [List.cons_append, offAt, ho]; omega
    · obtain ⟨u,v,u',v',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_tensor_inv he
      obtain ⟨ew,qs,hw,ho⟩ := ih hp hf
      refine ⟨ew,qs,hw,fun q => ?_⟩
      simp only [List.cons_append, offAt, ho]; omega

section Pair

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (hd : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
  {c : CExpr P.R.signature} {u v : List (Fin P.R.letters)} {E : Expr P.R.signature u v} {ps : List ℕ}
  {d : Disc Letter (Section14Composite.Piece P)} {Lw Y Rw : Word} {pp : Section14Composite.Piece P}
  {p : List Step}
  (hp : compressedSub c p = some (flatten Cat ws ((Disc.pairing d Lw Y Rw pp).term (plusKinds Cat ws))))
  (he : CExpr.expandVars P.X (Cat.plusProgram ws) c = some (⟨u, v, E⟩, ps))
  (hL : Cat.Listed Lw)

include hp he hL in
theorem c1Cap_pair_offAt :
    ∃ (Ew : Σ u v, OExpr P.R.signature u v) (qs : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) pp.expr = some (Ew,qs) ∧ ∀ q,
      offAt E ((p ++ [.compR,.tens_r,.tens_l]) ++ q) =
        subArity E (p ++ [.compL]) + Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) + 3 +
          offAt E p + offAt Ew.2.2 q := by
  change compressedSub c p = some (.comp (flatten Cat ws (d.term (plusKinds Cat ws)))
      (.tensor (flatten Cat ws (.ident Lw)) (.tensor pp.expr (flatten Cat ws (.ident Rw))))) at hp
  have hh := c1Cap_pair_shift hp he
  rw [arityC_eq _ (expandVars_flatten_ident Cat ws Lw hL)] at hh
  exact hh

include hp he hL in
theorem c1Cap_plusCapV_close {qp : ℕ × Bool} (hq : pp.expr = .cap qp) {i : ℕ}
    (hi : i < 2 * (portWordAt (Cat.plusProgram ws) qp).length) :
    (plusCapV Cat ws hd E p (.pairing d Lw Y Rw pp))[i]? =
      some (offAt E (p ++ [.compR,.tens_r,.tens_l]) + (3*i+3)) := by
  obtain ⟨ew,qs,hw,ho⟩ := c1Cap_pair_offAt Cat ws hp he hL
  specialize ho []
  rw [List.append_nil, offAt_nil, Nat.add_zero] at ho
  rw [plusCapV, hq, List.getElem?_map, readsSlots_getElem? _ i (by simp [WordNode.dualWord]; omega),
    Option.map_some, ho]
  exact congrArg some (by omega)

theorem c1Cap_plusCapV_eq_rot {Yr : Word} (hy : Y = WordNode.dualWord Yr)
    (hq : pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws Yr))
    (hY : Cat.Listed Yr) :
    plusCapV Cat ws hd E p (.pairing d Lw Y Rw pp) =
      (rotCoords P.R P.X.letterOf hd Yr).map
        (· + (subArity E (p ++ [.compL]) + Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) +
          3 + offAt E p)) := by
  rw [plusCapV, hq, hy, dualWord_dualWord_fv]
  cases Yr with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil =>
      have hx := portWordAt_leaf Cat ws x (hY _ (by simp))
      simp only [Section14Composite.leafPorts, List.map_cons, List.map_nil, PlusCatalogue.capPorts, hx,
        rotCoords, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro n _
      omega
    | cons => rfl

include hp he hL in
theorem c1Cap_plusCapV_rotate
    (hc : ∀ a, P.X.cap a = some (readCap P.X.letterOf (letterCapOf P.X.letterOf hd) a))
    {Yr : Word} (hy : Y = WordNode.dualWord Yr)
    (hq : pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws Yr))
    (hY : Cat.Listed Yr) {j : ℕ} (hj : j < Yr.length) :
    let V := plusCapV Cat ws hd E p (.pairing d Lw Y Rw pp)
    let v := offAt E ((p ++ [.compR,.tens_r,.tens_l]) ++ rotCapPath Yr j)
    V[Yr.length - 1 - j]? = some (v + 3) ∧ V[Yr.length + j]? = some (v + 6) := by
  obtain ⟨ew,qs,hw,ho⟩ := c1Cap_pair_offAt Cat ws hp he hL
  obtain ⟨_, hcap⟩ := expandVars_capPorts_leaf Cat ws hd hc Yr hY
  rw [hq,hcap] at hw
  have hh := (Prod.mk.inj (Option.some.inj hw)).1
  subst ew
  specialize ho (rotCapPath Yr j)
  dsimp only at ho
  obtain ⟨h₁,h₂⟩ := rotCoords_legs P.R P.X.letterOf hd Yr j hj
  dsimp only
  rw [c1Cap_plusCapV_eq_rot Cat ws hd hy hq hY, List.getElem?_map, List.getElem?_map, h₁, h₂,
    Option.map_some, Option.map_some, ho]
  constructor <;> exact congrArg some (by omega)

end Pair


end SymPlGH.Paper.Section14Record

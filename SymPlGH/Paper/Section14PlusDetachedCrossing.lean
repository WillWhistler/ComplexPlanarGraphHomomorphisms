module

public import SymPlGH.Paper.Section14PlusDenKeyed
public import SymPlGH.Paper.Section14PlusDetachedReadout
public import SymPlGH.Paper.Section14RecordPlusClose
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14DiscBitsDetached
public import SymPlGH.Paper.Section14CompositeCupBlocksWord
public import SymPlGH.Paper.Section14CompositeTreeCuts
public import SymPlGH.Paper.Section14DiscLinkedRot
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesExpand
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3BendExp

/-!
# The crossing of a detached tree: its disc simulates its bent map (proof of Lemma 14.36, with Lemma 14.43)

The bent map of a crossing by the string `Y` of a node, round the map `φ` of the subtree below, and the wraps of the disc
of the subtree by the blocks of `Y`, are brought to the same form: parts with no prescribed code, then the bent map of
the subtree between `Y` and `Y^∨`. On the side of the bent map the loop passes `Y^∨` after `φ`; it is moved before `φ`
by the interchange with a part acting trivially on the register (`CodedE.alike_interchange`), and the dual colour
passes `Y` before `φ`. On the side of the wraps the parts with no code of the blocks come first (`wrapsFree`). The two
parts with no code before the bent map of the subtree have the same value (`CrossBeforeValue`), and the part of the bent
map after the map splits at the string (`CrossAfterValue`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped Kronecker

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The parts with no code -/

/-- **The part of the bent map of a crossing after the map, split at the string**: the dual colour passing `Y` from its
left, the identity of the string `Yc` of the subtree, the loop passing `Y^∨` from its right; then the part of the bent
map of the subtree after its map, between `Y` and `Y^∨`. -/
def afterSplit (s : Bool) (Y Yd : ℕ × Bool) (Yc : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (.tensor (crossDualExpr Cat ws s [Y]) (.tensor (Cat.idPorts ws Yc) (Cat.crossLeft ws s false [Yd])))
    (.tensor (.identity Y) (.tensor (bentFree Cat ws s Yc) (.identity Yd)))

/-- **The part of the bent map of a crossing before the map of the subtree**: the cup of `Y Y^∨` beside the branch, the
branch passing `Y` from its left, then the dual colour passing `Y` from its left and the loop passing `Y^∨` from its
right. -/
def beforeT (s : Bool) (Y Yd : ℕ × Bool) : CExpr P.R.signature :=
  .comp (.comp (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (.tensor (.identity (Cat.colourPort ws s false)) (.cup Y)) (.identity (Cat.colourPort ws s false))))
      (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (.tensor (Cat.crossRight ws s false [Y]) (.identity Yd)) (.identity (Cat.colourPort ws s false)))))
    (.tensor (crossDualExpr Cat ws s [Y]) (.tensor (.identity (Cat.colourPort ws s false)) (Cat.crossLeft ws s false [Yd])))

/-- **The parts with no code of a wrap (C2)** by the string of a port: the cup of the string beside the port, then the
crossings beside the dual string. -/
def wrapFree (s : Bool) (q : ℕ × Bool) : CExpr P.R.signature :=
  .comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s))) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q]))))
    (.tensor (flatten Cat ws (chiTerm Cat ws s [q]))
      (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q])))))

/-- **The parts with no code of the wraps by the blocks of a string**, the first block outermost: those of the first
wrap, then those of the further wraps between the first block and its dual. -/
def wrapsFree (s : Bool) : (ℕ × Bool) → List (ℕ × Bool) → CExpr P.R.signature
  | q, [] => wrapFree Cat ws s q
  | q, q' :: qs => .comp (wrapFree Cat ws s q)
      (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q])))
        (.tensor (wrapsFree s q' qs) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q]))))))


/-! ## Retyping -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {Dt' : PTData S d}

/-- An expression retyped along equalities of words. -/
def castE {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) : Expr S u' v' := hu ▸ hv ▸ e

theorem heq_castE {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) : HEq (castE hu hv e) e := by
  subst hu hv; rfl

theorem alike_free_of_heq {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} (hu : u = u') (hv : v = v')
    (h : HEq e e') : (CodedE.free (Dt := Dt') e).Alike (CodedE.free e') := by
  subst hu hv; cases h; exact CodedE.Alike.refl _

theorem heq_one_words {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ) {w w' : List (Fin n)} (h : w = w') :
    HEq (1 : Matrix (WordIdx dim w) (WordIdx dim w) 𝕜) (1 : Matrix (WordIdx dim w') (WordIdx dim w') 𝕜) := by
  subst h; rfl

theorem sigma3_inj {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (h : (⟨u, v, e⟩ : Σ u v, Expr S u v) = ⟨u', v', e'⟩) : u = u' ∧ v = v' ∧ HEq e e' := by
  cases h; exact ⟨rfl, rfl, HEq.rfl⟩

theorem heq_tensor_cross {u v u' v' u₁ v₁ u₁' v₁' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'} {f' : Expr S u₁ v₁}
    {g' : Expr S u₁' v₁'} (hu : u = u₁) (hv : v = v₁) (hu' : u' = u₁') (hv' : v' = v₁') (hf : HEq f f')
    (hg : HEq g g') : HEq (Expr.tensor f g) (Expr.tensor f' g') := by
  subst hu hv hu' hv'; cases hf; cases hg; rfl

theorem heq_comp_right {u v w w' : List (Fin n)} (f : Expr S u v) {g : Expr S v w} {g' : Expr S v w'} (hw : w = w')
    (h : HEq g g') : HEq (Expr.comp f g) (Expr.comp f g') := by
  subst hw; cases h; rfl

theorem cast_free {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    (CodedE.free (Dt := Dt') e).cast hu hv = CodedE.free (castE hu hv e) := by
  subst hu hv; rfl

theorem den_castE_regTrivial {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (h : ∀ ρ, Dt'.den ρ e (fun _ => none) = (1 : Matrix Dt'.R.Reg Dt'.R.Reg Dt'.L.K) ⊗ₖ Expr.value Dt'.dim Dt'.mat e) :
    ∀ ρ, Dt'.den ρ (castE hu hv e) (fun _ => none) =
      (1 : Matrix Dt'.R.Reg Dt'.R.Reg Dt'.L.K) ⊗ₖ Expr.value Dt'.dim Dt'.mat (castE hu hv e) := by
  subst hu hv; exact h

variable {X : CompressedExpansion S} {ws' : WordProgram} (α : PlusVarKey → Option (Fin d))

theorem keyedE_comp_right' {f : CExpr S} {u v w : List (Fin n)} {ef : Expr S u v} (eg : Expr S v w) {pf : List ℕ}
    (hf : CExpr.expandVars X ws' f = some (⟨u, v, ef⟩, pf)) (K : List PlusVarKey)
    (h : ∀ p ∈ armCoords (Expr.arity ef) pf [], p < Expr.arity (Expr.comp ef eg)) :
    keyedE Dt' α (Expr.comp ef eg) K (armCoords (Expr.arity ef) pf []) h =
      (keyedE Dt' α ef K pf (lt_of_expand hf)).comp (CodedE.free eg) :=
  keyedE_comp_right Dt' α ef eg K pf (nodup_of_expand hf) (lt_of_expand hf) h

theorem keyedE_comp_left' {g : CExpr S} {u v w : List (Fin n)} (ef : Expr S u v) {eg : Expr S v w} {pg : List ℕ}
    (hg : CExpr.expandVars X ws' g = some (⟨v, w, eg⟩, pg)) (K : List PlusVarKey)
    (h : ∀ p ∈ armCoords (Expr.arity ef) [] pg, p < Expr.arity (Expr.comp ef eg)) :
    keyedE Dt' α (Expr.comp ef eg) K (armCoords (Expr.arity ef) [] pg) h =
      (CodedE.free ef).comp (keyedE Dt' α eg K pg (lt_of_expand hg)) :=
  keyedE_comp_left Dt' α ef eg K pg (nodup_of_expand hg) (lt_of_expand hg) h

theorem keyedE_tensor_right' {f : CExpr S} {u v u' v' : List (Fin n)} {ef : Expr S u v} (eg : Expr S u' v')
    {pf : List ℕ} (hf : CExpr.expandVars X ws' f = some (⟨u, v, ef⟩, pf)) (K : List PlusVarKey)
    (h : ∀ p ∈ armCoords (Expr.arity ef) pf [], p < Expr.arity (Expr.tensor ef eg)) :
    keyedE Dt' α (Expr.tensor ef eg) K (armCoords (Expr.arity ef) pf []) h =
      (keyedE Dt' α ef K pf (lt_of_expand hf)).tensor (CodedE.free eg) :=
  keyedE_tensor_right Dt' α ef eg K pf (nodup_of_expand hf) (lt_of_expand hf) h

theorem keyedE_tensor_left' {g : CExpr S} {u v u' v' : List (Fin n)} (ef : Expr S u v) {eg : Expr S u' v'}
    {pg : List ℕ} (hg : CExpr.expandVars X ws' g = some (⟨u', v', eg⟩, pg)) (K : List PlusVarKey)
    (h : ∀ p ∈ armCoords (Expr.arity ef) [] pg, p < Expr.arity (Expr.tensor ef eg)) :
    keyedE Dt' α (Expr.tensor ef eg) K (armCoords (Expr.arity ef) [] pg) h =
      (CodedE.free ef).tensor (keyedE Dt' α eg K pg (lt_of_expand hg)) :=
  keyedE_tensor_left Dt' α ef eg K pg (nodup_of_expand hg) (lt_of_expand hg) h

end Generic

/-! ## The words of the expansions of the parts -/

section Words

variable {X : CompressedExpansion P.R.signature}

theorem inv_identity {q : ℕ × Bool} {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (.identity q) = some (⟨u, v, e⟩, ps)) :
    u = (portWordAt (Cat.plusProgram ws) q).map X.letterOf ∧ v = (portWordAt (Cat.plusProgram ws) q).map X.letterOf ∧
      HEq e (Expr.id (S := P.R.signature) ((portWordAt (Cat.plusProgram ws) q).map X.letterOf)) ∧ ps = [] := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hE, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := sigma3_inj hE
  exact ⟨h1.symm, h2.symm, h3.symm, rfl⟩

theorem inv_cup {q : ℕ × Bool} {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (.cup q) = some (⟨u, v, e⟩, ps)) :
    u = [] ∧ v = (portWordAt (Cat.plusProgram ws) q ++ WordNode.dualWord (portWordAt (Cat.plusProgram ws) q)).map
      X.letterOf ∧ ps = [] := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e₀, -, hE, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := sigma3_inj hE
  exact ⟨h1.symm, h2.symm, rfl⟩

theorem inv_cap {q : ℕ × Bool} {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (.cap q) = some (⟨u, v, e⟩, ps)) :
    u = (WordNode.dualWord (portWordAt (Cat.plusProgram ws) q) ++ portWordAt (Cat.plusProgram ws) q).map X.letterOf ∧
      v = [] ∧ ps = [] := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e₀, -, hE, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := sigma3_inj hE
  exact ⟨h1.symm, h2.symm, rfl⟩

variable (X) in
theorem inv_idPorts (Dt : PTData P.R.signature d) :
    ∀ (qs : List (ℕ × Bool)) {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ},
      CExpr.expandVars X (Cat.plusProgram ws) (Cat.idPorts ws qs) = some (⟨u, v, e⟩, ps) →
        u = (Cat.pws ws qs).map X.letterOf ∧ v = (Cat.pws ws qs).map X.letterOf ∧ ps = [] ∧
          HEq (Expr.value Dt.dim Dt.mat e)
            (1 : Matrix (WordIdx Dt.dim ((Cat.pws ws qs).map X.letterOf)) (WordIdx Dt.dim ((Cat.pws ws qs).map X.letterOf))
              Dt.L.K)
  | [], u, v, e, ps, h => by
      obtain ⟨rfl, rfl, he, rfl⟩ := inv_identity Cat ws h
      cases eq_of_heq he
      have hw : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map X.letterOf = [] := by
        rw [portWordAt_emptyAddr_plus Cat ws]; rfl
      have hp : (Cat.pws ws []).map X.letterOf = [] := rfl
      exact ⟨hw.trans hp.symm, hw.trans hp.symm, rfl, heq_one_words Dt.dim (hw.trans hp.symm)⟩
  | [q], u, v, e, ps, h => by
      obtain ⟨rfl, rfl, he, rfl⟩ := inv_identity Cat ws h
      cases eq_of_heq he
      have hp : (Cat.pws ws [q]).map X.letterOf = (portWordAt (Cat.plusProgram ws) q).map X.letterOf := by
        simp [PlusCatalogue.pws]
      exact ⟨hp.symm, hp.symm, rfl, heq_one_words Dt.dim hp.symm⟩
  | q :: q' :: qs, u, v, e, ps, h => by
      rw [show Cat.idPorts ws (q :: q' :: qs) = .tensor (.identity q) (Cat.idPorts ws (q' :: qs)) from rfl] at h
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, rfl, rfl, h₁, h₂, he, rfl⟩ := cexpand_tensor_inv h
      obtain ⟨rfl, rfl, he₁, rfl⟩ := inv_identity Cat ws h₁
      obtain ⟨rfl, rfl, rfl, hv₂⟩ := inv_idPorts Dt (q' :: qs) h₂
      cases eq_of_heq he₁
      cases eq_of_heq he
      have hp : Cat.pws ws (q :: q' :: qs) = portWordAt (Cat.plusProgram ws) q ++ Cat.pws ws (q' :: qs) := by
        simp [PlusCatalogue.pws]
      rw [hp, List.map_append]
      refine ⟨rfl, rfl, by simp [armCoords], heq_of_eq ?_⟩
      simp only [Expr.value, eq_of_heq hv₂, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem inv_crossProgram {s c : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) {u v : List (Fin P.R.letters)}
    {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (Cat.crossProgram ws s c q) = some (⟨u, v, e⟩, ps)) :
    u = (portWordAt (Cat.plusProgram ws) q ++ [Cat.colourLetter s c]).map X.letterOf ∧
      v = (Cat.colourLetter s c :: portWordAt (Cat.plusProgram ws) q).map X.letterOf ∧ ps = [] := by
  have h1 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false) =
      portWordAt (Cat.plusProgram ws) q ++ [Cat.colourLetter s c] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws _ hq, PlusCatalogue.word_portNode Cat ws _ hq]
  have h2 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c false, false) =
      Cat.colourLetter s c :: portWordAt (Cat.plusProgram ws) q := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws _ hq, PlusCatalogue.word_portNode Cat ws _ hq]
  simp only [PlusCatalogue.crossProgram, CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e₀, -, hE, rfl⟩ := h
  obtain ⟨hu, hv, -⟩ := sigma3_inj hE
  rw [← hu, ← hv, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

theorem inv_crossLeft_one {s c : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) {u v : List (Fin P.R.letters)}
    {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (Cat.crossLeft ws s c [q]) = some (⟨u, v, e⟩, ps)) :
    u = (portWordAt (Cat.plusProgram ws) q ++ [Cat.colourLetter s c]).map X.letterOf ∧
      v = (Cat.colourLetter s c :: portWordAt (Cat.plusProgram ws) q).map X.letterOf ∧ ps = [] := by
  rw [show Cat.crossLeft ws s c [q] = .comp (.tensor (.identity (Cat.emptyAddr ws, false)) (Cat.crossProgram ws s c q))
      (.tensor (.identity (Cat.colourPort ws s c)) (.identity q)) from rfl] at h
  obtain ⟨m, e₁, e₂, p₁, p₂, h₁, h₂, rfl, rfl⟩ := cexpand_comp_inv h
  obtain ⟨a₁, b₁, a₂, b₂, f₁, f₂, r₁, r₂, rfl, rfl, k₁, k₂, -, rfl⟩ := cexpand_tensor_inv h₁
  obtain ⟨c₁, d₁, c₂, d₂, g₁, g₂, t₁, t₂, hm, rfl, l₁, l₂, -, rfl⟩ := cexpand_tensor_inv h₂
  obtain ⟨rfl, rfl, -, rfl⟩ := inv_identity Cat ws k₁
  obtain ⟨rfl, rfl, rfl⟩ := inv_crossProgram Cat ws hq k₂
  obtain ⟨rfl, rfl, -, rfl⟩ := inv_identity Cat ws l₁
  obtain ⟨rfl, rfl, -, rfl⟩ := inv_identity Cat ws l₂
  refine ⟨by simp [portWordAt_emptyAddr_plus Cat ws], by simp [portWordAt_colourPort Cat ws], by simp [armCoords]⟩

theorem inv_crossRight_one {s c : Bool} {q : ℕ × Bool} {u v : List (Fin P.R.letters)}
    {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (Cat.crossRight ws s c [q]) = some (⟨u, v, e⟩, ps)) :
    u = (Cat.colourLetter s c :: portWordAt (Cat.plusProgram ws) q).map X.letterOf ∧
      v = (portWordAt (Cat.plusProgram ws) q ++ [Cat.colourLetter s c]).map X.letterOf ∧ ps = [] := by
  rw [show Cat.crossRight ws s c [q] = .comp (.tensor (Cat.crossPinv ws s c q) (.identity (Cat.emptyAddr ws, false)))
      (.tensor (.identity q) (.identity (Cat.colourPort ws s c))) from rfl] at h
  have hps : ps = [] := ps_nil_of_expand h (by simp [plusVarCount, PlusCatalogue.crossPinv, PlusCatalogue.crossProgram])
  obtain ⟨m, e₁, e₂, p₁, p₂, h₁, h₂, rfl, rfl⟩ := cexpand_comp_inv h
  obtain ⟨a₁, b₁, a₂, b₂, f₁, f₂, r₁, r₂, rfl, rfl, k₁, k₂, -, -⟩ := cexpand_tensor_inv h₁
  obtain ⟨c₁, d₁, c₂, d₂, g₁, g₂, t₁, t₂, -, rfl, l₁, l₂, -, -⟩ := cexpand_tensor_inv h₂
  obtain ⟨rfl, rfl, -, rfl⟩ := inv_identity Cat ws k₂
  obtain ⟨rfl, rfl, -, rfl⟩ := inv_identity Cat ws l₁
  obtain ⟨rfl, rfl, -, rfl⟩ := inv_identity Cat ws l₂
  rw [show Cat.crossPinv ws s c q = .comp (.tensor (.cup q) (.tensor (.identity (Cat.colourPort ws s c)) (.identity q)))
      (.comp (.tensor (.identity q) (.tensor (Cat.crossProgram ws s c (q.1, !q.2)) (.identity q)))
        (.tensor (.identity q) (.tensor (.identity (Cat.colourPort ws s c)) (.cap q)))) from rfl] at k₁
  obtain ⟨m', e₁', e₂', p₁', p₂', h₁', -, rfl, -⟩ := cexpand_comp_inv k₁
  obtain ⟨a₁', b₁', a₂', b₂', f₁', f₂', r₁', r₂', rfl, -, k₁', k₂', -, -⟩ := cexpand_tensor_inv h₁'
  obtain ⟨rfl, -, -⟩ := inv_cup Cat ws k₁'
  obtain ⟨c₁', d₁', c₂', d₂', g₁', g₂', t₁', t₂', rfl, -, l₁', l₂', -, -⟩ := cexpand_tensor_inv k₂'
  obtain ⟨rfl, -, -, -⟩ := inv_identity Cat ws l₁'
  obtain ⟨rfl, -, -, -⟩ := inv_identity Cat ws l₂'
  refine ⟨by simp [portWordAt_emptyAddr_plus Cat ws, portWordAt_colourPort Cat ws], by simp [portWordAt_colourPort Cat ws], hps⟩

theorem inv_crossDual_one {s : Bool} {q : ℕ × Bool} {u v : List (Fin P.R.letters)}
    {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (crossDualExpr Cat ws s [q]) = some (⟨u, v, e⟩, ps)) :
    u = (Cat.colourLetter s true :: portWordAt (Cat.plusProgram ws) q).map X.letterOf ∧
      v = (portWordAt (Cat.plusProgram ws) q ++ [Cat.colourLetter s true]).map X.letterOf ∧ ps = [] := by
  have hps : ps = [] := ps_nil_of_expand h (by
    simp [crossDualExpr, plusVarCount, plusVarCount_idPorts, plusVarCount_crossLeft])
  unfold crossDualExpr at h
  obtain ⟨m, e₁, e₂, p₁, p₂, h₁, h₂, rfl, rfl⟩ := cexpand_comp_inv h
  obtain ⟨m', e₁', e₂', p₁', p₂', -, h₂', rfl, -⟩ := cexpand_comp_inv h₂
  obtain ⟨a₁, b₁, a₂, b₂, f₁, f₂, r₁, r₂, rfl, -, k₁, k₂, -, -⟩ := cexpand_tensor_inv h₁
  obtain ⟨rfl, -, -, -⟩ := inv_identity Cat ws k₁
  obtain ⟨c₁, d₁, c₂, d₂, g₁, g₂, t₁, t₂, rfl, -, l₁, l₂, -, -⟩ := cexpand_tensor_inv k₂
  obtain ⟨rfl, -, -, -⟩ := inv_identity Cat ws l₁
  obtain ⟨rfl, -, -⟩ := inv_cup Cat ws l₂
  obtain ⟨a₃, b₃, a₄, b₄, f₃, f₄, r₃, r₄, -, rfl, k₃, k₄, -, -⟩ := cexpand_tensor_inv h₂'
  obtain ⟨-, rfl, -⟩ := inv_cap Cat ws k₃
  obtain ⟨c₃, d₃, c₄, d₄, g₃, g₄, t₃, t₄, -, rfl, l₃, l₄, -, -⟩ := cexpand_tensor_inv k₄
  obtain ⟨-, rfl, -, -⟩ := inv_identity Cat ws l₃
  obtain ⟨-, rfl, -, -⟩ := inv_identity Cat ws l₄
  refine ⟨by simp [portWordAt_colourPort Cat ws], by simp [portWordAt_colourPort Cat ws], hps⟩

end Words

variable (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool)

/-- **The part of the bent map of a crossing after the map splits at the string** of the node `p`: wherever the part of
the bent map after the map expands, the split part expands between the same words with the same value. -/
def CrossAfterValue : Prop :=
  ∀ (p : ℕ) (inv : Bool) (Yc : List (ℕ × Bool)), p < ws.length → (∀ q ∈ Yc, Cat.PortOK ws q) →
    ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws)
          (bentFree Cat ws s ((Cat.flatAddr ws p, !inv) :: (Yc ++ [(Cat.flatAddr ws p, inv)]))) = some (⟨u, v, e⟩, ps) →
        ∃ (e' : Expr P.R.signature u v) (ps' : List ℕ),
          CExpr.expandVars X (Cat.plusProgram ws)
              (afterSplit Cat ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, inv) Yc) = some (⟨u, v, e'⟩, ps') ∧
            Expr.value Dt.dim Dt.mat e' = Expr.value Dt.dim Dt.mat e

/-- **The parts with no code before the bent map of the subtree agree**: the part of the bent map of a crossing by the
string of the node `p` before the map of the subtree, and the parts with no code of the wraps by the blocks of the
string cut at any positions, have the same words and the same value. -/
def CrossBeforeValue : Prop :=
  ∀ (p : ℕ) (inv : Bool) (cuts : List ℕ) (q : ℕ × Bool) (qs : List (ℕ × Bool)), p < ws.length →
    (refsCut Cat ws (p + 1) p (!inv) cuts).map (fun r => (Cat.flatAddr ws r.1, r.2)) = q :: qs →
    ∀ (u v u' v' : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (e' : Expr P.R.signature u' v')
      (ps ps' : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (beforeT Cat ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, inv)) =
          some (⟨u, v, e⟩, ps) →
        CExpr.expandVars X (Cat.plusProgram ws) (wrapsFree Cat ws s q qs) = some (⟨u', v', e'⟩, ps') →
          u = u' ∧ v = v' ∧ HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')


/-- The map of a crossing, with the two legs `Y` and `Y^∨` of the string. -/
def crossTb (Y Yd : ℕ × Bool) (φ : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup Y))
    (.comp (.tensor (Cat.crossRight ws s false [Y]) (.identity Yd)) (.tensor (.identity Y) (.tensor φ (.identity Yd))))

theorem crossT_eq (p : ℕ) (inv : Bool) (φ : CExpr P.R.signature) :
    crossT Cat ws s p inv φ = crossTb Cat ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, inv) φ := by
  cases inv <;> rfl

theorem ports_crossItems (p : ℕ) (inv : Bool) (l : List Item) :
    Cat.ports ws (dualItems (crossItems p inv l)) =
      (Cat.flatAddr ws p, !inv) :: (Cat.ports ws (dualItems l) ++ [(Cat.flatAddr ws p, inv)]) := by
  cases inv <;> simp [crossItems, dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts]

/-- **The bent map of a crossing**, in the form: parts with no code, then the bent map of the subtree between the
string and its dual. -/
theorem tSide (hD : DetHyps Cat ws Dt X s) (hA : CrossAfterValue Cat ws Dt X s) {p : ℕ} (hp : p < ws.length)
    (inv : Bool) (Yc : List (ℕ × Bool)) (hYc : ∀ q ∈ Yc, Cat.PortOK ws q) (φ : CExpr P.R.signature) (K : List PlusVarKey)
    {uT vT : List (Fin P.R.letters)} {eT : Expr P.R.signature uT vT} {psT : List ℕ}
    (hT : CExpr.expandVars X (Cat.plusProgram ws) (bentE Cat ws s ((Cat.flatAddr ws p, !inv) :: (Yc ++
      [(Cat.flatAddr ws p, inv)])) (crossTb Cat ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, inv) φ)) =
        some (⟨uT, vT, eT⟩, psT)) :
    ∃ (ub vb : List (Fin P.R.letters)) (eb : Expr P.R.signature ub vb) (pb : List ℕ)
      (hb : CExpr.expandVars X (Cat.plusProgram ws) (bentE Cat ws s Yc φ) = some (⟨ub, vb, eb⟩, pb))
      (uB vB : List (Fin P.R.letters)) (eB : Expr P.R.signature uB vB) (psB : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (beforeT Cat ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, inv)) =
        some (⟨uB, vB, eB⟩, psB) ∧
      ∃ F : CodedE Dt uT ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++
          (ub ++ (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf)),
        F.Alike (CodedE.free eB) ∧
        ∀ α, (keyedE Dt α eT K psT (lt_of_expand hT)).Alike (F.comp ((keyedE Dt α eb K pb (lt_of_expand hb)).wh
          ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf)
          ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf))) := by
  -- the bent map, part by part
  rw [show bentE Cat ws s ((Cat.flatAddr ws p, !inv) :: (Yc ++ [(Cat.flatAddr ws p, inv)]))
      (crossTb Cat ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, inv) φ) =
      .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor (crossTb Cat ws s (Cat.flatAddr ws p, !inv)
        (Cat.flatAddr ws p, inv) φ) (.identity (Cat.colourPort ws s false))))
      (bentFree Cat ws s ((Cat.flatAddr ws p, !inv) :: (Yc ++ [(Cat.flatAddr ws p, inv)]))) from rfl] at hT
  obtain ⟨v₁, eA, eBF, pA, pBF, hA1, hBF, rfl, rfl⟩ := cexpand_comp_inv hT
  obtain rfl : pBF = [] := ps_nil_of_expand hBF (plusVarCount_bentFree Cat ws s _)
  obtain ⟨a₁, b₁, a₂, b₂, eI, eR, pI, pR, rfl, rfl, hI, hR, heA, rfl⟩ := cexpand_tensor_inv hA1
  obtain ⟨rfl, rfl, heI, rfl⟩ := inv_identity Cat ws hI
  cases eq_of_heq heI
  obtain ⟨c₁, d₁, c₂, d₂, eφT, eIA, pφT, pIA, rfl, rfl, hφT, hIA, heR, rfl⟩ := cexpand_tensor_inv hR
  obtain ⟨rfl, rfl, heIA, rfl⟩ := inv_identity Cat ws hIA
  cases eq_of_heq heIA
  cases eq_of_heq heR
  cases eq_of_heq heA
  unfold crossTb at hφT
  obtain ⟨m₁, eC1, eRest, pC1, pRest, hC1, hRest, rfl, rfl⟩ := cexpand_comp_inv hφT
  obtain rfl : pC1 = [] := ps_nil_of_expand hC1 (by simp [plusVarCount])
  obtain ⟨m₂, eC2, eC3, pC2, pC3, hC2, hC3, rfl, rfl⟩ := cexpand_comp_inv hRest
  obtain rfl : pC2 = [] := ps_nil_of_expand hC2 (by simp [plusVarCount, plusVarCount_crossRight])
  obtain ⟨g₁, h₁, g₂, h₂, eIY, eφ2, pIY, pφ2, rfl, rfl, hIY, hφ2, heC3, rfl⟩ := cexpand_tensor_inv hC3
  obtain ⟨rfl, rfl, heIY, rfl⟩ := inv_identity Cat ws hIY
  cases eq_of_heq heIY
  obtain ⟨uφ, vφ, g₃, h₃, eφ, eIYd, pφ, pIYd, rfl, rfl, hφ, hIYd, heφ2, rfl⟩ := cexpand_tensor_inv hφ2
  obtain ⟨rfl, rfl, heIYd, rfl⟩ := inv_identity Cat ws hIYd
  cases eq_of_heq heIYd
  cases eq_of_heq heφ2
  cases eq_of_heq heC3
  -- the branch passing the string: the input of the map is the colour
  obtain ⟨x₁, x₂, x₃, x₄, eCR, eYd', pCR, pYd', hm₁, hm₂, hCR, hYd', heC2, -⟩ := cexpand_tensor_inv hC2
  obtain ⟨rfl, rfl, -, -⟩ := inv_identity Cat ws hYd'
  obtain ⟨rfl, rfl, -⟩ := inv_crossRight_one Cat ws hCR
  have huφ : uφ = [X.letterOf (Cat.colourLetter s false)] := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.append_cancel_left_eq, List.cons_append, List.nil_append] at hm₂
    exact List.append_cancel_right hm₂
  -- the part after the map, split at the string
  obtain ⟨eAS, psAS, hAS, hval⟩ := hA p inv Yc hp hYc _ _ eBF [] hBF
  unfold afterSplit at hAS
  obtain ⟨mK, eKo, eR2, pKo, pR2, hKo, hR2, rfl, rfl⟩ := cexpand_comp_inv hAS
  obtain ⟨k1u, k1v, ru, rv, ek1, erest, pk1, prest, hu1, rfl, hk1, hrest, heKo, -⟩ := cexpand_tensor_inv hKo
  obtain ⟨rfl, rfl, -⟩ := inv_crossDual_one Cat ws hk1
  obtain ⟨yu, yv, k2u, k2v, eYc, ek2, pYc, pk2, rfl, rfl, hYc, hk2, herest, -⟩ := cexpand_tensor_inv hrest
  obtain ⟨rfl, rfl, -, hvYc⟩ := inv_idPorts Cat ws X Dt Yc hYc
  obtain ⟨rfl, rfl, -⟩ := inv_crossLeft_one Cat ws (flatAddr_lt_n1 Cat hp) hk2
  cases eq_of_heq herest
  obtain ⟨z₁, z₂, z₃, z₄, eIY2, ebr, pIY2, pbr, hu2, rfl, hIY2, hbr, heR2, -⟩ := cexpand_tensor_inv hR2
  obtain ⟨rfl, rfl, heIY2, -⟩ := inv_identity Cat ws hIY2
  cases eq_of_heq heIY2
  obtain ⟨ubf, vbf, z₅, z₆, ebfc, eIYd2, pbfc, pIYd2, rfl, rfl, hbfc, hIYd2, hebr, -⟩ := cexpand_tensor_inv hbr
  obtain ⟨rfl, rfl, heIYd2, -⟩ := inv_identity Cat ws hIYd2
  cases eq_of_heq heIYd2
  cases eq_of_heq hebr
  obtain rfl : pbfc = [] := ps_nil_of_expand hbfc (plusVarCount_bentFree Cat ws s _)
  have hvφ : vφ = (Cat.pws ws Yc).map X.letterOf := by
    simp only [portWordAt_colourPort Cat ws, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.cons.injEq, true_and,
      List.append_cancel_left_eq] at hu1
    exact List.append_cancel_right hu1
  have hub : ubf = (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++
      (vφ ++ (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf) := by
    simp only [portWordAt_colourPort Cat ws, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.append_cancel_left_eq] at hu2 ⊢
    rw [hvφ]
    have h' : (X.letterOf (Cat.colourLetter s true) :: (List.map X.letterOf (Cat.pws ws Yc) ++
        [X.letterOf (Cat.colourLetter s false)])) ++
        List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)) =
        ubf ++ List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)) := by
      simpa using hu2
    exact (List.append_cancel_right h').symm
  -- the words of the string, the colour and the dual colour
  have hwA : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf =
      [X.letterOf (Cat.colourLetter s false)] := by rw [portWordAt_colourPort Cat ws]; rfl
  have hwAv : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf =
      [X.letterOf (Cat.colourLetter s true)] := by rw [portWordAt_colourPort Cat ws]; rfl
  -- the bent map of the subtree
  have hbA : CExpr.expandVars X (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor φ (.identity (Cat.colourPort ws s false)))) = some (⟨_, _, Expr.tensor
        (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf))
        (Expr.tensor eφ (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)))⟩,
        armCoords _ [] (armCoords _ pφ [])) := expandVars_tensor_of (Xe := X) (ws := Cat.plusProgram ws) (f := .identity (Cat.colourPort ws s true))
    (e := Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf)) (pf := []) rfl
    (expandVars_tensor_of hφ (g := .identity (Cat.colourPort ws s false))
      (e' := Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) (pg := []) rfl)
  have hb : CExpr.expandVars X (Cat.plusProgram ws) (bentE Cat ws s Yc φ) = some (⟨_, vbf, Expr.comp
      (Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf))
        (Expr.tensor eφ (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf))))
      (castSource hub ebfc)⟩, armCoords _ (armCoords _ [] (armCoords _ pφ [])) []) :=
    expandVars_comp_of hbA hbfc hub
  -- the part before the map
  have hKm : (Cat.colourLetter s true :: portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++
      ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv) ++ [Cat.colourLetter s false]).map X.letterOf) =
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++
        (((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++ (uφ ++
          (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf)) ++
          (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf) := by
    rw [hwA, hwAv, huφ]; simp
  have hBe := expandVars_comp_of
    (expandVars_comp_of (expandVars_tensor_of (Xe := X) (ws := Cat.plusProgram ws)
        (f := .identity (Cat.colourPort ws s true)) (pf := [])
        (e := Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf)) rfl
        (expandVars_tensor_of hC1 (g := .identity (Cat.colourPort ws s false)) (pg := [])
          (e' := Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) rfl))
      (expandVars_tensor_of (Xe := X) (ws := Cat.plusProgram ws)
        (f := .identity (Cat.colourPort ws s true)) (pf := [])
        (e := Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf)) rfl
        (expandVars_tensor_of hC2 (g := .identity (Cat.colourPort ws s false)) (pg := [])
          (e' := Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) rfl)) rfl)
    (expandVars_tensor_of hk1 (expandVars_tensor_of (Xe := X) (ws := Cat.plusProgram ws)
      (f := .identity (Cat.colourPort ws s false)) (pf := [])
      (e := Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) rfl hk2)) hKm
  -- the crossings of the dual colour with `Y` and of the loop with `Y^∨`, retyped
  have hk1u : (Cat.colourLetter s true :: portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf =
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf := by rw [hwAv]; rfl
  have hk1v : (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv) ++ [Cat.colourLetter s true]).map X.letterOf =
      (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf := by rw [hwAv]; simp
  have hk2u : (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv) ++ [Cat.colourLetter s false]).map X.letterOf =
      (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf := by rw [hwA]; simp
  have hk2v : (Cat.colourLetter s false :: portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf =
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf := by rw [hwA]; rfl
  set k₁ := castE hk1u hk1v ek1 with hk₁
  set k₂ := castE hk2u hk2v ek2 with hk₂
  have hperm : wordPerm Dt.σ ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf ++
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf) =
      wordPerm Dt.σ ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf) := by
    rw [wordPerm_append, wordPerm_append, hwA]
    simp [hD.sigma_colour false]
  have hreg := den_castE_regTrivial hk2u hk2v ek2
    (hD.crossLeft_regTrivial (Cat.plusProgram ws) false [(Cat.flatAddr ws p, inv)] ek2 pk2 hk2)
  have hKin : ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++
      (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf) ++
      (uφ ++ ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) =
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++
        (((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++ (uφ ++
          (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf)) ++
          (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf) := by simp
  have hK : ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf) ++
      (uφ ++ ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf)) =
      (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++
        (((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++ (uφ ++
          (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) ++
          (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf) := by simp
  let Kin : CodedE Dt _ _ := (CodedE.free k₁).tensor ((CodedE.idW uφ).tensor (CodedE.free k₂))
  let F : CodedE Dt _ _ := (((CodedE.free eC1).wh ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map
      X.letterOf) ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)).comp
    ((CodedE.free eC2).wh ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf)
      ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf))).comp (Kin.cast hKin hK)
  refine ⟨_, _, _, _, hb, _, _, _, _, hBe, F, ?_, ?_⟩
  · simp only [F, Kin, CodedE.wh, CodedE.idW, cast_free, CodedE.tensor_free, CodedE.comp_free]
    refine alike_free_of_heq rfl (by rw [hwAv, hwA, huφ]; simp) (heq_comp_right _ (by rw [hwAv, hwA, huφ]; simp) ?_)
    refine (heq_castE _ _ _).trans (HEq.trans ?_ (heq_castSource _ _).symm)
    exact heq_tensor_cross hk1u.symm hk1v.symm (by rw [hk2u, hwA, huφ]) (by rw [hk2v, hwA, huφ])
      (heq_castE _ _ _) (heq_tensor_cross (by rw [hwA, huφ]) (by rw [hwA, huφ]) hk2u.symm hk2v.symm
        (heq_id (by rw [hwA, huφ])) (heq_castE _ _ _))
  · intro α
    have hbB : CExpr.expandVars X (Cat.plusProgram ws) (.tensor φ (.identity (Cat.colourPort ws s false))) =
        some (⟨_, _, Expr.tensor eφ (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map
          X.letterOf))⟩, armCoords _ pφ []) := expandVars_tensor_of hφ rfl
    rw [keyedE_comp_right' α _ hA1, keyedE_tensor_left' α _ hR, keyedE_tensor_right' α _ hφT,
      keyedE_comp_left' α _ hRest, keyedE_comp_left' α _ hC3, keyedE_tensor_left' α _ hφ2,
      keyedE_tensor_right' α _ hφ, keyedE_comp_right' α _ hbA, keyedE_tensor_left' α _ hbB,
      keyedE_tensor_right' α _ hφ]
    set Φ := keyedE Dt α eφ K pφ (lt_of_expand hφ) with hΦ
    -- the part after the map
    have hRin : (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++
        (((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++ (vφ ++
          (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) ++
          (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf) =
        ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++
          (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf) ++
        (vφ ++ ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf ++
          (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf)) := by simp
    have hKo : ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf) ++
        (vφ ++ ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf ++
          (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)) =
        (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf ++
          (((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf ++ (vφ ++
            (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf)) ++
            (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf) := by simp
    let Kout : CodedE Dt _ _ := (CodedE.free k₁).tensor ((CodedE.idW vφ).tensor (CodedE.free k₂))
    let R : CodedE Dt _ _ := ((CodedE.free (castSource hub ebfc)).wh
      ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)).map X.letterOf)
      ((portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, inv)).map X.letterOf)).cast hRin rfl
    have hKo' : (CodedE.free (Dt := Dt) eKo).Alike (Kout.cast hKo rfl) := by
      refine (alike_free_of_heq hu1 rfl heKo).trans (CodedE.Alike.trans ?_ (CodedE.alike_cast _ _ _).symm)
      rw [← CodedE.tensor_free, ← CodedE.tensor_free]
      exact (alike_free_of_heq hk1u hk1v (heq_castE _ _ _).symm).tensor
        ((CodedE.alike_free _ _ hvφ.symm hvφ.symm (hvYc.trans (heq_one_words Dt.dim hvφ.symm))).tensor
          (alike_free_of_heq hk2u hk2v (heq_castE _ _ _).symm))
    have hR2' : (CodedE.free (Dt := Dt) eR2).Alike R := by
      refine (alike_free_of_heq hu2 rfl heR2).trans (CodedE.Alike.trans ?_ (CodedE.alike_cast _ _ _).symm)
      rw [← CodedE.tensor_free, ← CodedE.tensor_free]
      exact CodedE.Alike.wh _ _ (alike_free_of_heq hub.symm rfl (heq_castSource hub ebfc)).symm
    have h1 : (CodedE.free (Dt := Dt) eBF).Alike ((Kout.cast hKo rfl).comp R) := by
      refine (CodedE.alike_free _ _ rfl rfl (heq_of_eq hval.symm)).trans ?_
      rw [← CodedE.comp_free]
      exact hKo'.comp hR2'
    -- the chain
    refine ((CodedE.Alike.refl _).comp h1).trans ?_
    refine (((CodedE.alike_wh_comp _ _ _ _).trans ((CodedE.Alike.refl _).comp
      (CodedE.alike_wh_comp _ _ _ _))).comp (CodedE.Alike.refl _)).trans ?_
    refine (((CodedE.alike_comp_assoc _ _ _).symm).comp (CodedE.Alike.refl _)).trans ?_
    refine (CodedE.alike_comp_assoc _ _ _).trans ?_
    refine CodedE.Alike.trans ?_ (CodedE.alike_comp_assoc _ _ _).symm
    refine (CodedE.Alike.refl _).comp ?_
    refine ((CodedE.alike_wh_wh Φ _ _ _ _).comp ((CodedE.alike_cast _ _ _).comp (CodedE.Alike.refl R))).trans ?_
    refine (CodedE.alike_comp_assoc _ _ _).symm.trans ?_
    refine ((CodedE.alike_interchange Φ k₁ k₂ hperm hreg).comp (CodedE.Alike.refl R)).trans ?_
    refine (CodedE.alike_comp_assoc _ _ _).trans ?_
    refine (CodedE.alike_cast _ _ _).symm.comp ?_
    refine ((CodedE.alike_wh_wh Φ _ _ _ _).symm.comp (CodedE.alike_cast _ _ _)).trans ?_
    exact (CodedE.alike_wh_comp _ _ _ _).symm


/-! ## The wraps by the blocks -/

/-- The wraps by the strings of a list of ports, the first outermost. -/
def wrapsP : List (ℕ × Bool) → Disc Letter (Section14Composite.Piece P) → Disc Letter (Section14Composite.Piece P)
  | [], D => D
  | q :: qs, D => crossWrap Cat ws s [q] (wrapsP qs D)

theorem crossWraps_eq (D : Disc Letter (Section14Composite.Piece P)) :
    ∀ rs : List (ℕ × Bool), crossWraps Cat ws s rs D = wrapsP Cat ws s (rs.map fun r => (Cat.flatAddr ws r.1, r.2)) D
  | [] => rfl
  | r :: rs => by
      show crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) = _
      rw [crossWraps_eq D rs]; rfl

/-- The word of the block of a port, in letters of the datum. -/
def blockW (q : ℕ × Bool) : List (Fin P.R.letters) :=
  (Cat.pws ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q]))).map X.letterOf

/-- The word of the dual of the block of a port. -/
def blockWd (q : ℕ × Bool) : List (Fin P.R.letters) :=
  (Cat.pws ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q])))).map X.letterOf

/-- The words of the blocks, the first first. -/
def blocksL : (ℕ × Bool) → List (ℕ × Bool) → List (Fin P.R.letters)
  | q, [] => blockW Cat ws X q
  | q, q' :: qs => blockW Cat ws X q ++ blocksL q' qs

/-- The words of the duals of the blocks, the first last. -/
def blocksR : (ℕ × Bool) → List (ℕ × Bool) → List (Fin P.R.letters)
  | q, [] => blockWd Cat ws X q
  | q, q' :: qs => blocksR q' qs ++ blockWd Cat ws X q

theorem flatten_crossWrap (q : ℕ × Bool) (D : Disc Letter (Section14Composite.Piece P)) :
    flatten Cat ws (Disc.term (plusKinds Cat ws) (crossWrap Cat ws s [q] D)) =
      .comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s)))
          (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q]))))
        (.comp (.tensor (flatten Cat ws (chiTerm Cat ws s [q]))
            (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q])))))
          (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q])))
            (.tensor (flatten Cat ws (Disc.term (plusKinds Cat ws) D))
              (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q]))))))) :=
  rfl

theorem plusVarCount_chiTerm (q : ℕ × Bool) : plusVarCount (flatten Cat ws (chiTerm Cat ws s [q])) = 0 := by
  simp [chiTerm, flatten, Section14Composite.crossPiece, crossDualPiece, crossDualExpr, plusVarCount,
    plusVarCount_idPorts, plusVarCount_crossRight, plusVarCount_crossLeft]

/-- **One wrap**: the parts with no code first, then the disc inside between the block and its dual. -/
theorem wrapStep (K : List PlusVarKey) (q : ℕ × Bool) (D : Disc Letter (Section14Composite.Piece P))
    {uD vD : List (Fin P.R.letters)} {eD : Expr P.R.signature uD vD} {psD : List ℕ}
    (hD : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws)
      (crossWrap Cat ws s [q] D))) = some (⟨uD, vD, eD⟩, psD)) :
    ∃ (uI vI : List (Fin P.R.letters)) (eI : Expr P.R.signature uI vI) (pI : List ℕ)
      (hI : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws) D)) =
        some (⟨uI, vI, eI⟩, pI))
      (m : List (Fin P.R.letters)) (eWA : Expr P.R.signature uD m)
      (eWB : Expr P.R.signature m (blockW Cat ws X q ++ (uI ++ blockWd Cat ws X q)))
      (eX : Expr P.R.signature (blockW Cat ws X q) (blockW Cat ws X q))
      (eXd : Expr P.R.signature (blockWd Cat ws X q) (blockWd Cat ws X q)),
      CExpr.expandVars X (Cat.plusProgram ws) (wrapFree Cat ws s q) =
        some (⟨uD, _, Expr.comp eWA eWB⟩, armCoords (Expr.arity eWA) [] []) ∧
      CExpr.expandVars X (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q]))) =
        some (⟨_, _, eX⟩, []) ∧
      CExpr.expandVars X (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws
        (dualStr (plusKinds Cat ws) (Cat.pws ws [q])))) = some (⟨_, _, eXd⟩, []) ∧
      (CodedE.free (Dt := Dt) eX).Alike (CodedE.idW (blockW Cat ws X q)) ∧
      (CodedE.free (Dt := Dt) eXd).Alike (CodedE.idW (blockWd Cat ws X q)) ∧
      ∀ α, (keyedE Dt α eD K psD (lt_of_expand hD)).Alike
        (((CodedE.free eWA).comp (CodedE.free eWB)).comp
          ((keyedE Dt α eI K pI (lt_of_expand hI)).wh (blockW Cat ws X q) (blockWd Cat ws X q))) := by
  rw [flatten_crossWrap] at hD
  obtain ⟨m, eWA, eR, pWA, pR, hWA, hR, rfl, rfl⟩ := cexpand_comp_inv hD
  obtain rfl : pWA = [] := ps_nil_of_expand hWA (by simp [plusVarCount, plusVarCount_idPorts, plusVarCount_cupPorts])
  obtain ⟨m', eWB, eC, pWB, pC, hWB, hC, rfl, rfl⟩ := cexpand_comp_inv hR
  obtain rfl : pWB = [] := ps_nil_of_expand hWB (by simp [plusVarCount, plusVarCount_idPorts, plusVarCount_chiTerm])
  obtain ⟨a₁, b₁, a₂, b₂, eX, eR2, pX, pR2, rfl, rfl, hX, hR2, heC, rfl⟩ := cexpand_tensor_inv hC
  obtain ⟨rfl, rfl, rfl, hvX⟩ := inv_idPorts Cat ws X Dt _ hX
  obtain ⟨uI, vI, a₃, b₃, eI, eXd, pI, pXd, rfl, rfl, hI, hXd, heR2, rfl⟩ := cexpand_tensor_inv hR2
  obtain ⟨rfl, rfl, rfl, hvXd⟩ := inv_idPorts Cat ws X Dt _ hXd
  cases eq_of_heq heR2
  cases eq_of_heq heC
  have hXa : (CodedE.free (Dt := Dt) eX).Alike (CodedE.idW (blockW Cat ws X q)) :=
    CodedE.alike_free _ _ rfl rfl hvX
  have hXda : (CodedE.free (Dt := Dt) eXd).Alike (CodedE.idW (blockWd Cat ws X q)) :=
    CodedE.alike_free _ _ rfl rfl hvXd
  refine ⟨uI, vI, eI, pI, hI, _, eWA, eWB, eX, eXd, expandVars_comp_of hWA hWB rfl, hX, hXd, hXa, hXda,
    fun α => ?_⟩
  rw [keyedE_comp_left' α _ hR, keyedE_comp_left' α _ hC, keyedE_tensor_left' α _ hR2, keyedE_tensor_right' α _ hI]
  exact ((CodedE.Alike.refl _).comp ((CodedE.Alike.refl _).comp (hXa.tensor ((CodedE.Alike.refl _).tensor hXda)))).trans
    (CodedE.alike_comp_assoc _ _ _).symm

/-- **The wraps by the blocks**: the parts with no code of all the wraps first, then the disc inside between the
blocks and their duals. -/
theorem dSide (Δ : Disc Letter (Section14Composite.Piece P)) (K : List PlusVarKey) :
    ∀ (qs : List (ℕ × Bool)) (q : ℕ × Bool) {uD vD : List (Fin P.R.letters)} {eD : Expr P.R.signature uD vD}
      {psD : List ℕ} (hD : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws)
        (wrapsP Cat ws s (q :: qs) Δ))) = some (⟨uD, vD, eD⟩, psD)),
      ∃ (uΔ vΔ : List (Fin P.R.letters)) (eΔ : Expr P.R.signature uΔ vΔ) (pΔ : List ℕ)
        (hΔ : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) =
          some (⟨uΔ, vΔ, eΔ⟩, pΔ))
        (uF vF : List (Fin P.R.letters)) (eF : Expr P.R.signature uF vF) (psF : List ℕ),
        CExpr.expandVars X (Cat.plusProgram ws) (wrapsFree Cat ws s q qs) = some (⟨uF, vF, eF⟩, psF) ∧
        ∃ G : CodedE Dt uD (blocksL Cat ws X q qs ++ (uΔ ++ blocksR Cat ws X q qs)),
          G.Alike (CodedE.free eF) ∧
          ∀ α, (keyedE Dt α eD K psD (lt_of_expand hD)).Alike
            (G.comp ((keyedE Dt α eΔ K pΔ (lt_of_expand hΔ)).wh (blocksL Cat ws X q qs) (blocksR Cat ws X q qs)))
  | [], q, uD, vD, eD, psD, hD => by
      obtain ⟨uI, vI, eI, pI, hI, m, eWA, eWB, eX, eXd, hWF, -, -, -, -, hal⟩ := wrapStep Cat ws Dt X s K q Δ hD
      refine ⟨uI, vI, eI, pI, hI, _, _, _, _, hWF, (CodedE.free eWA).comp (CodedE.free eWB), ?_, hal⟩
      show ((CodedE.free eWA).comp (CodedE.free (Dt := Dt) eWB)).Alike (CodedE.free (Expr.comp eWA eWB))
      rw [CodedE.comp_free]
      exact CodedE.Alike.refl _
  | q' :: qs, q, uD, vD, eD, psD, hD => by
      obtain ⟨uI, vI, eI, pI, hI, m, eWA, eWB, eX, eXd, hWF, hX, hXd, hXa, hXda, hal⟩ :=
        wrapStep Cat ws Dt X s K q _ hD
      obtain ⟨uΔ, vΔ, eΔ, pΔ, hΔ, uF, vF, eF, psF, hF, G', hG'F, hG'⟩ := dSide Δ K qs q' hI
      have hmid : blockW Cat ws X q ++ (uF ++ blockWd Cat ws X q) = blockW Cat ws X q ++ (uI ++ blockWd Cat ws X q) := by
        rw [hG'F.1]
      have hFe := expandVars_comp_of hWF (expandVars_tensor_of hX (expandVars_tensor_of hF hXd)) hmid
      have hw : blockW Cat ws X q ++ ((blocksL Cat ws X q' qs ++ (uΔ ++ blocksR Cat ws X q' qs)) ++
          blockWd Cat ws X q) = (blockW Cat ws X q ++ blocksL Cat ws X q' qs) ++
          (uΔ ++ (blocksR Cat ws X q' qs ++ blockWd Cat ws X q)) := by simp
      refine ⟨uΔ, vΔ, eΔ, pΔ, hΔ, _, _, _, _, hFe,
        ((((CodedE.free eWA).comp (CodedE.free eWB)).comp (G'.wh (blockW Cat ws X q) (blockWd Cat ws X q))).cast
          rfl hw), ?_, fun α => ?_⟩
      · have hcK : (CodedE.free (Dt := Dt) (castSource hmid (Expr.tensor eX (Expr.tensor eF eXd)))).Alike
            ((CodedE.free eF).wh (blockW Cat ws X q) (blockWd Cat ws X q)) := by
          refine (alike_free_of_heq hmid.symm rfl (heq_castSource _ _)).trans ?_
          rw [← CodedE.tensor_free, ← CodedE.tensor_free]
          exact hXa.tensor ((CodedE.Alike.refl _).tensor hXda)
        refine (CodedE.alike_cast _ _ _).trans ?_
        rw [← CodedE.comp_free, ← CodedE.comp_free]
        exact (CodedE.Alike.refl _).comp ((CodedE.Alike.wh _ _ hG'F).trans hcK.symm)
      · refine (hal α).trans ?_
        refine ((CodedE.Alike.refl _).comp (CodedE.Alike.wh _ _ (hG' α))).trans ?_
        refine ((CodedE.Alike.refl _).comp (CodedE.alike_wh_comp _ _ _ _)).trans ?_
        refine (CodedE.alike_comp_assoc _ _ _).symm.trans ?_
        exact (CodedE.alike_cast _ _ _).symm.comp (CodedE.alike_wh_wh (keyedE Dt α eΔ K pΔ (lt_of_expand hΔ))
          (blockW Cat ws X q) (blockWd Cat ws X q) (blocksL Cat ws X q' qs) (blocksR Cat ws X q' qs))


/-! ## The blocks spell the string -/

theorem listed_oflat (q : ℕ) (b : Bool) : Cat.Listed (oflat Cat ws q b) := by
  rw [oflat_eq_flatW]
  intro a ha
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨x, -, hx⟩ := ha
  exact Cat.wl_listed x a hx

theorem listed_dualWord {w : Word} (h : Cat.Listed w) : Cat.Listed (WordNode.dualWord w) := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  exact Cat.letters_dual x (h x hx)

theorem blocks_words :
    ∀ (rs : List (ℕ × Bool)) (r : ℕ × Bool), (∀ r' ∈ r :: rs, r'.1 < ws.length) →
      blocksL Cat ws X (Cat.flatAddr ws r.1, r.2) (rs.map fun r => (Cat.flatAddr ws r.1, r.2)) =
          ((r :: rs).flatMap fun r => oflat Cat ws r.1 r.2).map X.letterOf ∧
        blocksR Cat ws X (Cat.flatAddr ws r.1, r.2) (rs.map fun r => (Cat.flatAddr ws r.1, r.2)) =
          (WordNode.dualWord ((r :: rs).flatMap fun r => oflat Cat ws r.1 r.2)).map X.letterOf
  | rs, r, hr => by
      have hr1 : r.1 < ws.length := hr r (by simp)
      have h1 : blockW Cat ws X (Cat.flatAddr ws r.1, r.2) = (oflat Cat ws r.1 r.2).map X.letterOf := by
        unfold blockW
        rw [pws_flat_single hr1, pws_leafPorts _ (listed_oflat Cat ws r.1 r.2)]
      have h2 : blockWd Cat ws X (Cat.flatAddr ws r.1, r.2) =
          (WordNode.dualWord (oflat Cat ws r.1 r.2)).map X.letterOf := by
        unfold blockWd
        rw [pws_flat_single hr1, dualStr_eq, pws_leafPorts _ (listed_dualWord Cat (listed_oflat Cat ws r.1 r.2))]
      cases rs with
      | nil => exact ⟨by simp [blocksL, h1], by simp [blocksR, h2]⟩
      | cons r' rs =>
        obtain ⟨ih1, ih2⟩ := blocks_words rs r' (fun x hx => hr x (List.mem_cons_of_mem _ hx))
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, blocksL, h1]
          rw [ih1]
          simp
        · simp only [List.map_cons, blocksR, h2]
          rw [ih2]
          simp [dualWord_append_t]

theorem blocks_spell (hB : Backward ws) {p : ℕ} (hp : p < ws.length) (b : Bool) (cuts : List ℕ)
    {r : ℕ × Bool} {rs : List (ℕ × Bool)} (hrs : refsCut Cat ws (p + 1) p b cuts = r :: rs) :
    blocksL Cat ws X (Cat.flatAddr ws r.1, r.2) (rs.map fun r => (Cat.flatAddr ws r.1, r.2)) =
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, b)).map X.letterOf ∧
      blocksR Cat ws X (Cat.flatAddr ws r.1, r.2) (rs.map fun r => (Cat.flatAddr ws r.1, r.2)) =
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !b)).map X.letterOf := by
  have hlt : ∀ r' ∈ r :: rs, r'.1 < ws.length := by
    rw [← hrs]; exact refsCut_lt Cat ws hB (p + 1) p b cuts hp
  have aux : ∀ L : List (ℕ × Bool), (L.flatMap fun r => oflat Cat ws r.1 r.2) =
      Cat.flatW (L.flatMap fun r => Item.word ws (.node r.1 r.2)) := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih => rw [List.flatMap_cons, ih, oflat_eq_flatW, List.flatMap_cons, PlusCatalogue.flatW,
        PlusCatalogue.flatW, PlusCatalogue.flatW, List.flatMap_append]
  have hsum : ((r :: rs).flatMap fun r => oflat Cat ws r.1 r.2) = oflat Cat ws p b := by
    rw [← hrs, aux, refsCut_spellW (Cat := Cat) hB (p + 1) p b cuts hp, ← oflat_eq_flatW]
  obtain ⟨h1, h2⟩ := blocks_words Cat ws X rs r hlt
  rw [h1, h2, hsum, portWordAt_flatAddr Cat ws hp, portWordAt_flatAddr Cat ws hp]
  refine ⟨rfl, ?_⟩
  cases b <;> simp [oflat, dualWord_dualWord_t]

/-- **The core of the case of a crossing.** -/
theorem crossCore_of (hB : Backward ws) (hD : DetHyps Cat ws Dt X s) (hA : CrossAfterValue Cat ws Dt X s)
    (hBf : CrossBeforeValue Cat ws Dt X s) : CrossCore Cat ws Dt X s := by
  intro p inv cuts l φ Δ K hp hPort hIH
  rw [crossT_eq, ports_crossItems, crossWraps_eq]
  obtain ⟨r, rs, hrs⟩ : ∃ r rs, refsCut Cat ws (p + 1) p (!inv) cuts = r :: rs := by
    cases h : refsCut Cat ws (p + 1) p (!inv) cuts with
    | nil => exact absurd h (refsCut_ne_nil (Cat := Cat) (ws := ws) _ _ _ _)
    | cons r rs => exact ⟨r, rs, rfl⟩
  rw [hrs, List.map_cons]
  intro uT vT uD vD eT eD psT psD hT hDe
  obtain ⟨ub, vb, eb, pb, hb, uB, vB, eB, psB, hBe, F, hFB, hTal⟩ :=
    tSide Cat ws Dt X s hD hA hp inv _ hPort φ K hT
  obtain ⟨uΔ, vΔ, eΔ, pΔ, hΔ, uF, vF, eF, psF, hFe, G, hGF, hDal⟩ :=
    dSide Cat ws Dt X s Δ K (rs.map fun r => (Cat.flatAddr ws r.1, r.2)) (Cat.flatAddr ws r.1, r.2) hDe
  obtain ⟨hu₁, hv₁, hden⟩ := hIH ub vb uΔ vΔ eb eΔ pb pΔ hb hΔ
  obtain ⟨huBF, hvBF, hval⟩ := hBf p inv cuts _ _ hp (by rw [hrs, List.map_cons]) _ _ _ _ eB eF psB psF hBe hFe
  obtain ⟨hs₁, hs₂⟩ := blocks_spell Cat ws X hB hp (!inv) cuts hrs
  rw [Bool.not_not] at hs₂
  have key : ∀ α, (keyedE Dt α eT K psT (lt_of_expand hT)).Alike (keyedE Dt α eD K psD (lt_of_expand hDe)) := by
    intro α
    have hF : F.Alike G := hFB.trans ((CodedE.alike_free eB eF huBF hvBF hval).trans hGF.symm)
    have hI : (keyedE Dt α eb K pb (lt_of_expand hb)).Alike (keyedE Dt α eΔ K pΔ (lt_of_expand hΔ)) :=
      ⟨hu₁, hv₁, fun ρ => hden ρ α⟩
    exact (hTal α).trans ((hF.comp ((CodedE.Alike.wh _ _ hI).trans
      (CodedE.alike_wh_words _ hs₁.symm hs₂.symm))).trans (hDal α).symm)
  exact ⟨(key fun _ => none).1, (key fun _ => none).2.1, fun ρ α => (key α).2.2 ρ⟩

end SymPlGH.Paper.Section14Record

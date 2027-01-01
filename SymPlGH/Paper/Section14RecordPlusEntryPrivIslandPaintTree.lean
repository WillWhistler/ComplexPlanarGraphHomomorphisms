module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintNode
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTree

/-!
# Colourings of the tree of a detached node (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The tree of a detached node of `D⁺` (`PlusCatalogue.treeMap`) takes any colour at its source and the colours `Tg` at
its target whenever, at every crossing node on its frontier at the right lift `ρc`, the first variable `vbc` and the
place `p` of its target, the colour of the letter `k` of `Y` is that of the letter `m - 1 - k` of `Yd` pushed by the
move of the identity of `Y` past the subtree (`TreeEqs`, `paintOK_treeMap`): an equality tensor and a listed readout
take any colours, and a crossing node is coloured by `paintOK_crossNodeC`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

theorem length_portWordAt_flip (ws : WordProgram) (n : ℕ) (b : Bool) :
    (portWordAt ws (n, !b)).length = (portWordAt ws (n, b)).length := by
  cases b <;> simp [portWordAt, length_dualWord]

section Tree

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  (T : LiftedLetters RT Q.R.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr Q.R.signature → H) (X : CompressedExpansion Q.R.signature) (ws : WordProgram)
  (y : List (Fin d)) (s : Bool)

/-- **The crossing nodes on the frontier of a tree have their crossings in the catalogue**: the two words of the
table crossing the dual of `Y` have one letter more than `Y`, and the subtree reads one letter. -/
def CrossOK (tm : CExpr Q.R.signature) (ρ : H) : Prop :=
  ∀ (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (oc ic vbc : ℕ) (ρc : H) (p : ℕ),
    TgtIn ws outP tm ρ (Cat.crossNodeC ws₀ s Y Yd cj) oc ic vbc ρc p →
    (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false true, false)).length = (portWordAt ws Y).length + 1 ∧
    (portWordAt ws (Cat.catAddr ws₀ Y.1 (!Y.2) s false false, false)).length = (portWordAt ws Y).length + 1 ∧
    Yd = (Y.1, !Y.2) ∧ inLen ws cj = 1

/-- **The target equations of a tree**: at every crossing node on its frontier, the colour of the letter `k` of `Y`
is that of the letter `m - 1 - k` of `Yd` pushed by the move of the identity of `Y` past the subtree. -/
def TreeEqs (tm : CExpr Q.R.signature) (ρ : H) (vb : ℕ) (Tg : ℕ → SiteColour) : Prop :=
  ∀ (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (oc ic vbc : ℕ) (ρc : H) (p : ℕ),
    TgtIn ws outP tm ρ (Cat.crossNodeC ws₀ s Y Yd cj) oc ic vbc ρc p → ∀ k < (portWordAt ws Y).length,
      Tg (p + k) = SiteColour.push
        (armMove T code act inProgram outP X ws (.identity Y) (.tensor cj (.identity Yd)) ρc y (vb + vbc) k)
        (Tg (p + (portWordAt ws Y).length + (runTgt ws cj 0).length + ((portWordAt ws Y).length - 1 - k)))

variable {Cat ws₀ T code act inProgram outP X ws y s}

theorem CrossOK.sub {tm : CExpr Q.R.signature} {ρ : H} (h : CrossOK Cat ws₀ outP ws s tm ρ)
    {e : CExpr Q.R.signature} {o i vb : ℕ} {ρe : H} {p : ℕ} (he : TgtIn ws outP tm ρ e o i vb ρe p) :
    CrossOK Cat ws₀ outP ws s e ρe :=
  fun Y Yd cj oc ic vbc ρc p' hc => h Y Yd cj _ _ _ ρc _ (he.trans hc)

theorem TreeEqs.sub {tm : CExpr Q.R.signature} {ρ : H} {vb₀ : ℕ} {Tg : ℕ → SiteColour}
    (h : TreeEqs Cat ws₀ T code act inProgram outP X ws y s tm ρ vb₀ Tg)
    {e : CExpr Q.R.signature} {o i vb : ℕ} {ρe : H} {p : ℕ} (he : TgtIn ws outP tm ρ e o i vb ρe p) :
    TreeEqs Cat ws₀ T code act inProgram outP X ws y s e ρe (vb₀ + vb) (fun j => Tg (p + j)) := by
  intro Y Yd cj oc ic vbc ρc p' hc k hk
  have := h Y Yd cj _ _ _ ρc _ (he.trans hc) k hk
  simp only [Nat.add_assoc] at this ⊢
  exact this

set_option hygiene false in
local notation "𝐏𝐎" => PaintOK T code act inProgram outP X ws (plusPasses ws) y (fun _ _ => True)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (hleg : ∀ i j o a, legPiece (leg i j o a) = true)
  (hactOne : ∀ t, act t 1 = 1)
  (hcol : (portWordAt ws (Cat.colourPort ws₀ s false)).length = 1)
  (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)

include hleg in
/-- **A local tensor of the tree with its legs takes any colours.** -/
theorem paintOK_occAt {i j : ℕ} {k : Option (Fin Q.R.signature.coupons)} {u v : Word} {e : CExpr Q.R.signature}
    (he : Cat.occAt ws₀ leg i j k u v = some e) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour) : 𝐏𝐎 ρ e vb o S Tg := by
  unfold PlusCatalogue.occAt at he
  obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp he
  exact paintOK_wrapOcc Cat ws₀ (leg i j) (hleg i j) kk u v ρ vb o S Tg

include hactOne hcol hemp in
/-- **A crossing node of the tree is coloured** from its subtree and its target equation. -/
theorem paintOK_crossNode_tree {Y Yd : ℕ × Bool} {cj : CExpr Q.R.signature} {ρ : H} {vb o : ℕ} {Tg : ℕ → SiteColour}
    (hok : CrossOK Cat ws₀ outP ws s (Cat.crossNodeC ws₀ s Y Yd cj) ρ)
    (heq : TreeEqs Cat ws₀ T code act inProgram outP X ws y s (Cat.crossNodeC ws₀ s Y Yd cj) ρ vb Tg)
    (hcj : ∀ (vb' o' : ℕ) (Tg' : ℕ → SiteColour) (S' : ℕ → SiteColour),
      CrossOK Cat ws₀ outP ws s cj (permLift (outP (.identity Yd)) ρ) →
      TreeEqs Cat ws₀ T code act inProgram outP X ws y s cj (permLift (outP (.identity Yd)) ρ) vb' Tg' →
      𝐏𝐎 (permLift (outP (.identity Yd)) ρ) cj vb' o' S' Tg')
    (S : ℕ → SiteColour) : 𝐏𝐎 ρ (Cat.crossNodeC ws₀ s Y Yd cj) vb o S Tg := by
  obtain ⟨hs, ht, hYd, hin⟩ := hok Y Yd cj 0 0 0 ρ 0 .refl
  have hYdl : (portWordAt ws Yd).length = (portWordAt ws Y).length := by
    rw [hYd]; exact length_portWordAt_flip ws Y.1 Y.2
  -- the subtree on the frontier of the node
  have hsub : TgtIn ws outP (Cat.crossNodeC ws₀ s Y Yd cj) ρ cj
      (leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        (leafCount (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
          (leafCount (CExpr.identity (S := Q.R.signature) Y) + 0)))
      _ (nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
        (nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
          (nVars (CExpr.identity (S := Q.R.signature) Y) + 0)))
      (permLift (outP (.identity Yd)) ρ) ((runTgt ws (CExpr.identity (S := Q.R.signature) Y) 0).length + 0) :=
    .compR (.compR (.tens_r (.tens_l .refl)))
  have hv0 : nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ s false)) (.cup Y)) +
      (nVars (CExpr.tensor (S := Q.R.signature) (Cat.crossRight ws₀ s false [Y]) (.identity Yd)) +
        (nVars (CExpr.identity (S := Q.R.signature) Y) + 0)) = 0 := by
    have := nVars_crossRightY (Cat := Cat) (ws₀ := ws₀) s Y
    simp only [nVars, CExpr.varKinds, List.length_append] at this ⊢
    simp [this]
  have hm0 : (runTgt ws (CExpr.identity (S := Q.R.signature) Y) 0).length + 0 = (portWordAt ws Y).length := by
    simp [runTgt, lettersAt]
  have hcjP := hcj vb (o + 16) (fun j => Tg ((portWordAt ws Y).length + j))
  have hc1 := hok.sub hsub
  have hc2 := heq.sub hsub
  rw [hv0, Nat.add_zero, hm0] at hc2
  have key := paintOK_crossNodeC (Cat := Cat) (ws₀ := ws₀) hactOne s Y Yd cj hcol
    (length_portWordAt_flip ws Y.1 Y.2) hs ht hemp hYdl hin ρ vb o Tg
    (fun j => Tg ((portWordAt ws Y).length + j))
    (fun j => Tg ((portWordAt ws Y).length + (runTgt ws cj 0).length + j))
    (fun S' => hcjP S' hc1 hc2)
    (fun k hk => by
      have := heq Y Yd cj 0 0 0 ρ 0 .refl k hk
      simpa using this) S
  refine paintOK_congr_vec (fun j hj => ?_) (fun _ _ => rfl) key
  simp only [vcat]
  vtac

include hleg hactOne hcol hemp in
/-- **A listed readout with its absorbed crossings is coloured** from its target equations. -/
theorem paintOK_readoutMap (i : ℕ) (k : ℕ) :
    ∀ (dd p j : ℕ) (e : CExpr Q.R.signature), Cat.readoutMap ws₀ leg i s k dd p j = some e →
      ∀ (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), CrossOK Cat ws₀ outP ws s e ρ →
        TreeEqs Cat ws₀ T code act inProgram outP X ws y s e ρ vb Tg → 𝐏𝐎 ρ e vb o S Tg
  | 0, p, j, e, he, ρ, vb, o, S, Tg, _, _ => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at he
      exact paintOK_occAt leg hleg he ρ vb o S Tg
  | dd + 1, p, j, e, he, ρ, vb, o, S, Tg, hok, heq => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨x, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          exact paintOK_crossNode_tree hactOne hcol hemp hok heq
            (fun vb' o' Tg' S' h1 h2 => paintOK_readoutMap i k dd z j inner hinner _ vb' o' S' Tg' h1 h2) S

include hleg hactOne hcol hemp

mutual
/-- **The tree of a detached node takes any colour at its source and the colours of its target satisfying its target
equations.** -/
theorem paintOK_treeMap (i : ℕ) : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') →
    ∀ (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), CrossOK Cat ws₀ outP ws s tm ρ →
      TreeEqs Cat ws₀ T code act inProgram outP X ws y s tm ρ vb Tg → 𝐏𝐎 ρ tm vb o S Tg
  | .equality cs, j, tm, j', h, ρ, vb, o, S, Tg, hok, heq => by
      rw [PlusCatalogue.treeMap] at h
      exact paintOK_forestMap i cs j tm j' h ρ vb o S Tg hok heq
  | .crossing key p inv c, j, tm, j', h, ρ, vb, o, S, Tg, hok, heq => by
      rw [treeMap_crossing] at h
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact paintOK_crossNode_tree hactOne hcol hemp hok heq
        (fun vb' o' Tg' S' h1 h2 => paintOK_treeMap i c j cj.1 cj.2 hcj _ vb' o' S' Tg' h1 h2) S
  | .readout _ k p dd, j, tm, j', h, ρ, vb, o, S, Tg, hok, heq => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      exact paintOK_readoutMap leg hleg hactOne hcol hemp i k dd p j e he ρ vb o S Tg hok heq
  | .corner _, j, tm, j', h, _, _, _, _, _, _, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The further legs of an equality tensor take any colour at their source and the colours of their target
satisfying their target equations.** -/
theorem paintOK_forestMap (i : ℕ) : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') →
    ∀ (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour), CrossOK Cat ws₀ outP ws s tm ρ →
      TreeEqs Cat ws₀ T code act inProgram outP X ws y s tm ρ vb Tg → 𝐏𝐎 ρ tm vb o S Tg
  | .nil, j, tm, j', h, _, _, _, _, _, _, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h, ρ, vb, o, S, Tg, hok, heq => by
      rw [PlusCatalogue.forestMap] at h
      exact paintOK_treeMap i t j tm j' h ρ vb o S Tg hok heq
  | .cons t (.cons t' rest), j, tm, j', h, ρ, vb, o, S, Tg, hok, heq => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine paintOK_comp (W := fun _ => SiteColour.bot) (paintOK_occAt leg hleg hdup ρ vb o S _) ?_
      have hR : TgtIn ws outP (.comp dup (.tensor rj.1 tj.1)) ρ rj.1 (leafCount dup + 0) (1 + nComp dup + 0)
          (nVars dup + 0) (permLift (outP tj.1) ρ) 0 := .compR (.tens_l .refl)
      have hT : TgtIn ws outP (.comp dup (.tensor rj.1 tj.1)) ρ tj.1 (leafCount dup + (leafCount rj.1 + 0))
          (1 + nComp dup + (nComp rj.1 + 0)) (nVars dup + (nVars rj.1 + 0)) ρ ((runTgt ws rj.1 0).length + 0) :=
        .compR (.tens_r .refl)
      refine paintOK_tensor (Sf := fun _ => SiteColour.bot) (Tf := fun j => Tg (0 + j))
        (Sg := fun _ => SiteColour.bot) (Tg' := fun j => Tg ((runTgt ws rj.1 0).length + j))
        (paintOK_forestMap i (.cons t' rest) tj.2 rj.1 rj.2 hrj _ _ _ _ _ (hok.sub hR) (heq.sub hR))
        (paintOK_treeMap i t (j + 1) tj.1 tj.2 htj _ _ _ _ _ (hok.sub hT) (by
          have := heq.sub hT
          rwa [Nat.add_zero, ← Nat.add_assoc] at this))
        (fun j _ => by simp) (fun j => by rw [length_runTgt_any rj.1 _ 0]) (fun _ _ => rfl) (fun _ => rfl)
end

end Tree

end SymPlGH.Paper.Section14Record
